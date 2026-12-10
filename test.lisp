;;; The checks of cl-cordis, run by check.sh. DIR, from the environment, is a
;;; directory the checks may write component files in.

(defpackage #:cordis-sandbox (:use #:cl))

(defpackage #:cl-cordis/test
  (:use #:cl)
  (:export #:run-all #:fresh))

(in-package #:cl-cordis/test)

;; What the image holds before any component: the checks' components define over these.
(defun cordis-sandbox::greet () "as loaded")
(defparameter cordis-sandbox::*knob* 1)

(defvar *pass* 0)
(defvar *fail* 0)
(defvar *tests* '())
(defvar *verbose* (member "-v" sb-ext:*posix-argv* :test #'string=))
(defvar *dir* (let ((d (sb-ext:posix-getenv "DIR")))
                (cond ((or (null d) (string= d "")) "/tmp/")
                      ((char= #\/ (char d (1- (length d)))) d)
                      (t (concatenate 'string d "/")))))

(defun ok (name pass &optional detail)
  (if pass (incf *pass*) (incf *fail*))
  (format t "~a ~a~%" (if pass "ok  " "FAIL") name)
  (when (and detail (or (not pass) *verbose*)) (format t "       ~a~%" detail))
  (finish-output)
  ;; mutants.sh: the first failed check is the answer, the rest would only cost time
  (when (and (not pass) (sb-ext:posix-getenv "FIRST_FAIL"))
    (sb-ext:exit :code 1 :abort t)))

;; A check that runs longer than this is failed, and the image ends: a check that hangs holds the
;; runtime, so the checks after it would say nothing. The whole clean run takes under 2 s.
(defvar *check-limit* (let ((s (sb-ext:posix-getenv "CHECK_LIMIT")))
                        (if (and s (string/= s "")) (parse-integer s) 5)))

(defun watch (name done)
  "Start a thread that fails the check NAME and ends the image unless DONE (a cons) is set within the limit."
  (sb-thread:make-thread
   (lambda ()
     (loop repeat (* *check-limit* 100)
           until (car done)
           do (sleep 0.01))
     (unless (car done)
       (format t "FAIL ~a~%       did not end in ~d s (CHECK_LIMIT)~%" name *check-limit*)
       (finish-output)
       (sb-ext:exit :code 1 :abort t)))
   :name "check watchdog"))

(defmacro deftest (name &body body)
  `(push (cons ,name (lambda () ,@body)) *tests*))

(defun wait-for (predicate &optional (seconds 10))
  (loop repeat (* seconds 200)
        do (when (funcall predicate) (return t))
           (sleep 0.005)))

;;; ---- what the checks' components leave behind ----

(defvar *events* '())
(defvar *events-lock* (sb-thread:make-mutex :name "events"))

(defun note (x)
  (sb-thread:with-mutex (*events-lock*) (push x *events*))
  x)

(defun events (&optional without)
  (sb-thread:with-mutex (*events-lock*)
    (remove without (reverse *events*) :test (lambda (w e) (and w (consp e) (eql w (second e)))))))

(defun noted-p (x) (member x (events) :test #'equal))

(defmacro undoable (tag)
  "An effect that notes (:do TAG), with an inverse that notes (:undo TAG)."
  `(cordis:effect (lambda () (note (list :do ,tag)) (lambda () (note (list :undo ,tag))))))

(defmacro with-runtime ((&key root) &body body)
  `(progn
     (sb-thread:with-mutex (*events-lock*) (setf *events* '()))
     (cordis:start :root ,root)
     (unwind-protect (progn ,@body) (cordis:stop))))

(defmacro apply-of (&body body)
  `(lambda (config) (declare (ignorable config)) ,@body))

(defun comp (name &key inject provide apply abandon-on-error)
  (cordis:make-component :name name :inject inject :provide provide :apply apply
                         :abandon-on-error abandon-on-error))

(defun states (&rest fibers) (mapcar #'cordis:fiber-state fibers))

(defun put (name text)
  "Write TEXT as the file NAME in the checks' directory; its path."
  (let ((path (concatenate 'string *dir* name)))
    (with-open-file (out path :direction :output :if-exists :supersede :external-format :utf-8)
      (write-string text out))
    path))

(defun sandbox (name) (find-symbol (string-upcase name) :cordis-sandbox))
(defun sandbox-call (name &rest args)
  (let ((s (sandbox name))) (and s (fboundp s) (apply s args))))
(defun sandbox-fbound (name) (let ((s (sandbox name))) (and s (fboundp s) t)))
(defun sandbox-value (name) (let ((s (sandbox name))) (if (and s (boundp s)) (symbol-value s) :unbound)))

;;; ---- effects ----

(deftest "L1"
  (with-runtime ()
    (let ((f (cordis:use (comp "a" :apply (apply-of (undoable 1) (undoable 2) (undoable 3))))))
      (cordis:settle)
      (let ((up (cordis:fiber-state f)))
        (cordis:retire f)
        (ok "L1 a component's effects are undone when it is unloaded, the newest first"
            (and (eq up :active) (eq (cordis:fiber-state f) :inactive) (null (cordis:fibers))
                 (equal (events) '((:do 1) (:do 2) (:do 3) (:undo 3) (:undo 2) (:undo 1))))
            (format nil "~a; ~s" up (events)))
        (let ((refused (handler-case (progn (cordis:in-fiber (f) (undoable :late)) nil)
                         (cordis:cordis-error (e) (princ-to-string e)))))
          (ok "L2 an effect for a component that is not installed is refused before it runs"
              (and refused (search "not installed" refused) (not (noted-p '(:do :late))))
              refused))))))

(deftest "L3"
  (with-runtime ()
    (let ((f (cordis:use (comp "a" :apply (apply-of
                                            (undoable 1)
                                            (cordis:effect (lambda () (lambda () (error "cannot close the file"))))
                                            (undoable 3))))))
      (cordis:settle)
      (cordis:retire f)
      (ok "L3 an inverse that fails is recorded, and the inverses behind it still run"
          (and (equal (events) '((:do 1) (:do 3) (:undo 3) (:undo 1)))
               (= 1 (length (cordis:fiber-failures f)))
               (search "cannot close" (first (cordis:fiber-failures f)))
               (eq (cordis:fiber-state f) :inactive))
          (format nil "~s; failures ~s" (events) (cordis:fiber-failures f))))))

(deftest "N1"
  (with-runtime ()
    (let* ((child nil)
           (parent (cordis:use (comp "parent"
                                     :apply (apply-of
                                              (undoable :p1)
                                              (setf child (cordis:use (comp "child" :apply (apply-of (undoable :c)))))
                                              (undoable :p2))))))
      (cordis:settle)
      (let ((up (states parent child)) (count (length (cordis:fibers))))
        (cordis:retire parent)
        (ok "N1 a component a component instantiates is one of its effects: it is taken out in its turn when the parent is unloaded"
            (and (equal up '(:active :active)) (= count 2) (null (cordis:fibers))
                 (equal (events :c) '((:do :p1) (:do :p2) (:undo :p2) (:undo :p1)))
                 (equal (member '(:undo :p2) (events) :test #'equal) '((:undo :p2) (:undo :c) (:undo :p1))))
            (format nil "~s" (events)))))))

(deftest "N2"
  (with-runtime ()
    (let* ((child nil)
           (parent (cordis:use (comp "parent"
                                     :apply (apply-of
                                              (setf child (cordis:use (comp "child" :provide '(:ck)
                                                                            :apply (apply-of (cordis:provide :ck 1) (undoable :c)))))))))
           (reader (cordis:use (comp "reader" :inject '(:ck) :apply (apply-of (undoable :r))))))
      (cordis:settle)
      (let ((up (states parent child reader)))
        (cordis:retire parent)
        (ok "N2 what reads a key a child provides stops before the parent's inverses run, the child's among them"
            (and (equal up '(:active :active :active))
                 (equal (events) '((:do :c) (:do :r) (:undo :r) (:undo :c)))
                 (eq (cordis:fiber-state reader) :inactive)
                 (equal (mapcar #'cordis:fiber-id (cordis:fibers)) '("reader")))
            (format nil "~s ~s ~s" up (events) (mapcar #'cordis:fiber-id (cordis:fibers))))))))

(deftest "N3"
  (dolist (path '(:retire :replace))
    (with-runtime ()
      (let* ((balance 0)
             (neighbor (cordis:use (comp "neighbor" :apply (apply-of (undoable :neighbor)))))
             (counted (comp "child" :apply
                            (apply-of (cordis:revertible (incf balance)
                                        (decf balance)
                                        (note :undo-child)
                                        (cordis:retire neighbor)))))
             (child nil)
             (host (cordis:use (comp "host" :apply
                                     (apply-of (undoable :host)
                                               (unless child
                                                 (setf child (cordis:use (if (eq path :retire)
                                                                            (comp "child")
                                                                            counted)))))))))
        (when (eq path :retire) (cordis:replace-component child counted))
        (let ((before balance))
          (ecase path
            (:retire (cordis:retire host))
            (:replace (cordis:replace-component host (comp "host" :apply (apply-of (note :new-host))))))
          (ok (format nil "N3 ~a: an inverse can retire a neighbor without restarting the exiting subtree" path)
              (and (= before 1) (zerop balance) (null (cordis:faults))
                   (null (cordis:find-fiber "child")) (null (cordis:find-fiber "neighbor"))
                   (equal (cordis:fibers) (when (eq path :replace) (list host)))
                   (equal (events) (append '((:do :neighbor) (:do :host) :undo-child
                                             (:undo :neighbor) (:undo :host))
                                           (when (eq path :replace) '(:new-host)))))
              (format nil "effect balance ~d -> ~d; fibers ~s; events ~s; faults ~s"
                      before balance (cordis:fibers) (events) (cordis:faults))))))))

(deftest "S7A-726-stop-reentry"
  (dolist (path '(:inverse :watcher))
    (with-runtime ()
      (let* ((balance 0) (applies 0) (applies-in-stop nil) (saw-clear nil)
             (neighbor (cordis:use (comp "neighbor")))
             (child-component (comp "child" :apply
                                    (apply-of
                                     (when (eq path :inverse)
                                       (cordis:effect (lambda ()
                                                        (lambda ()
                                                          (cordis:retire neighbor)
                                                          (setf applies-in-stop applies))))))))
             (child nil)
             (host (cordis:use (comp "host" :provide '(:host)
                                     :apply (apply-of
                                              (incf applies)
                                              (cordis:provide :host t)
                                              (cordis:revertible (incf balance) (decf balance))
                                              (setf child (cordis:use child-component))))))
             (old-child child)
             (off (when (eq path :watcher)
                    (cordis:watch (lambda (key)
                                    (when (and (eq key :host) (not saw-clear))
                                      ;; Registered after the initial apply: the first write is the clear.
                                      (setf saw-clear t)
                                      (cordis:retire neighbor)
                                      (setf applies-in-stop applies)))))))
        (unwind-protect (cordis:rebuild host) (when off (funcall off)))
        (let ((at-return (list applies-in-stop applies balance (states host child) (cordis:faults)))
              (correct-children (and (not (eq child old-child)) (equal (cordis:fibers) (list host child)))))
          (cordis:retire host)
          (ok (format nil "S7A-726-stop-reentry ~a can retire a neighbor without restarting the stopping host" path)
              (and (equal at-return '(1 2 1 (:active :active) nil)) correct-children
                   (zerop balance) (null (cordis:fibers)))
              (format nil "at return ~s; after retire balance ~d, fibers ~s" at-return balance (cordis:fibers))))))))

(deftest "S7A-726-apply-reentry"
  (dolist (path '(:direct :nested))
    (with-runtime ()
      (let* ((attempts 0) (peer nil)
             (dep (cordis:use (comp "dep" :provide '(:dep)
                                    :apply (apply-of (undoable :dep) (cordis:provide :dep t)))))
             (neighbor (cordis:use (comp "neighbor")))
             (reader (cordis:use (comp "reader" :inject '(:k) :apply (apply-of (note (cordis:inject :k)))))))
        (flet ((rebuild-dep ()
                 (handler-case (progn (cordis:rebuild dep) (note :accepted))
                   (cordis:cordis-error () (note :refused)))))
          (let* ((provider (comp "provider" :inject '(:dep) :provide '(:k) :abandon-on-error t
                                 :apply (apply-of
                                          (if (= 1 (incf attempts))
                                              (progn
                                                (when (eq path :nested)
                                                  ;; A newer dependent would stop before the still-applying provider.
                                                  (cordis:in-fiber (nil)
                                                    (setf peer (cordis:use (comp "peer" :inject '(:dep)
                                                                                 :apply (apply-of (undoable :peer)))))
                                                    (cordis:rebuild reader)
                                                    (cordis:use (comp "inner" :apply (apply-of (rebuild-dep))))))
                                                (cordis:retire neighbor)
                                                (when (eq path :direct) (rebuild-dep))
                                                (cordis:provide :k :pending)
                                                (cordis:rebuild reader)
                                                (error "provider apply failed"))
                                              (cordis:provide :k :inner)))))
                 (failure (handler-case (cordis:use provider)
                            (cordis:component-abandoned (e) e)))
                 (observed (list attempts (states dep (cordis:find-fiber "provider") reader) (events))))
            (ok (format nil "S7A-726-apply-reentry ~a cascade cannot stop a fiber still applying" path)
                (and (typep failure 'cordis:component-abandoned) (null (cordis:find-fiber "neighbor"))
                     (equal observed (list 1 '(:active :failed :inactive)
                                           (if peer '((:do :dep) (:do :peer) :refused) '((:do :dep) :refused))))
                     (or (eq path :direct) (and peer (eq (cordis:fiber-state peer) :active)))
                     (null (cordis:parked)))
                (format nil "result ~a; observed ~s" failure observed))))))))

;;; ---- coeffects ----

(defun db-component (url)
  (comp "db" :provide '(:db) :apply (apply-of (cordis:provide :db url) (undoable :pool))))

(deftest "C1"
  (with-runtime ()
    (let* ((app (cordis:use (comp "app" :inject '(:db)
                                  :apply (apply-of
                                           (note (list :app-up (cordis:inject :db)))
                                           (cordis:effect
                                            (lambda () (lambda () (note (list :app-down (cordis:inject :db))))))))))
           (before (progn (cordis:settle) (cordis:fiber-state app)))
           (why (cordis:blocked))
           (db (cordis:use (db-component "pg"))))
      (cordis:settle)
      (ok "C1 a component that needs a key waits until a component provides it, and is installed then; no order of loading is arranged"
          (and (eq before :inactive) (equal why '(("app" :missing :db)))
               (equal (states app db) '(:active :active))
               (equal (events) '((:do :pool) (:app-up "pg"))))
          (format nil "~a ~s; ~s; ~s" before why (states app db) (events)))
      (cordis:retire db)
      (ok "C2 when a provider leaves, what needs it is unloaded first and still reads the key in its own inverses; then the provider's inverses run"
          (and (eq (cordis:fiber-state app) :inactive)
               (equal (nthcdr 2 (events)) '((:app-down "pg") (:undo :pool))))
          (format nil "~s" (events)))
      (cordis:use (db-component "pg2"))
      (cordis:settle)
      (ok "C3 the key is provided again by another fiber: what needs it is installed again, against the new one"
          (and (eq (cordis:fiber-state app) :active) (equal (car (last (events))) '(:app-up "pg2")))
          (format nil "~s" (events))))))

(deftest "C4"
  (with-runtime (:root '((:mine 0)))
    (let* ((a (cordis:use (comp "a" :provide '(:k) :apply (apply-of (cordis:provide :k 1)))))
           (second (handler-case (progn (cordis:use (comp "b" :provide '(:k))) nil)
                     (cordis:provision-conflict (e) (princ-to-string e))))
           (same-id (handler-case (progn (cordis:use (comp "a")) nil)
                      (cordis:duplicate-id (e) (princ-to-string e))))
           (by-root (handler-case (progn (cordis:provide :k 2) nil)
                      (cordis:not-root (e) (princ-to-string e))))
           (over-root (handler-case (progn (cordis:use (comp "c" :provide '(:mine))) nil)
                        (cordis:provision-conflict (e) (princ-to-string e)))))
      (cordis:settle)
      (ok "C4 a key has one source: a second component that declares it, a second fiber with a loaded id, a component that declares a root key, and the root setting a key it was not started with are refused, and nothing changes"
          (and (eq (cordis:fiber-state a) :active)
               second (search "provides already" second)
               same-id (search "loaded already" same-id)
               by-root (search "is not a root key" by-root)
               over-root (search "provides already" over-root)
               (equal (multiple-value-list (cordis:value :mine)) '(0 t))
               (= 1 (length (cordis:fibers)))
               (equal (multiple-value-list (cordis:value :k)) '(1 t)))
          (format nil "~a; ~a; ~a; ~a" second same-id by-root over-root)))
    (let ((peek (cordis:use (comp "peek" :apply (apply-of (note (list :read (cordis:inject :k))))))))
      (let ((report (first (cordis:parked-report))))
        (cordis:respond peek 'cordis:abandon)
        (let ((rogue (cordis:use (comp "rogue" :apply (apply-of (cordis:provide :z 1))))))
          (let ((report2 (first (cordis:parked-report))))
            (cordis:respond rogue 'cordis:abandon)
            (cordis:settle)
            (ok "C6 a component that reads a key, or sets one, that it does not declare stops there"
                (and (equal (getf report :id) "peek") (search "does not declare" (getf report :error))
                     (equal (getf report2 :id) "rogue") (search "without declaring" (getf report2 :error))
                     (typep (cordis:fiber-error peek) 'cordis:undeclared-access)
                     (equal (states peek rogue) '(:failed :failed))
                     (not (noted-p '(:read 1)))
                     (equal (multiple-value-list (cordis:value :z)) '(nil nil)))
                (format nil "~s; ~s; ~s" report report2 (states peek rogue)))))))))

(deftest "C7"
  (with-runtime (:root '((:root-key 1)))
    (let* ((a (cordis:use (comp "a" :provide '(:k) :apply (apply-of (cordis:provide :k 1) (cordis:provide :k 2)))))
           (r (cordis:use (comp "r" :inject '(:k)
                                :apply (apply-of (note (list :up (cordis:inject :k)))
                                                 (cordis:effect (lambda () (lambda () (note (list :down (cordis:inject :k)))))))))))
      (cordis:settle)
      (let ((first (events)))
        (cordis:in-fiber (a) (cordis:provide :k 3))
        (let ((after (events)))
          (let ((r2 (cordis:use (comp "r2" :inject '(:root-key)
                                      :apply (apply-of (note (list :r2 (cordis:inject :root-key))))))))
            (cordis:provide :root-key 2)
            (ok "C7 a component sets its key again: while it activates, nothing restarts; once it is active, what reads the key restarts, before the set returns, and reads the new value; a key the root sets again restarts its readers too"
                (and (equal first '((:up 2)))
                     (equal after '((:up 2) (:down 2) (:up 3)))
                     (equal (states a r r2) '(:active :active :active))
                     (equal (remove-if-not (lambda (e) (eq (first e) :r2)) (events)) '((:r2 1) (:r2 2))))
                (format nil "~s; ~s; ~s" first after (events)))))))))

(deftest "C8"
  (with-runtime ()
    (let ((lazy (cordis:use (comp "lazy" :provide '(:k :j) :apply (apply-of (undoable :l) (cordis:provide :k 1))))))
      (let ((report (first (cordis:parked-report))))
        (cordis:respond lazy 'cordis:abandon)
        (cordis:settle)
        (ok "C8 a component whose apply returns without setting a key it provides stops there; ABANDON undoes what it did and leaves it failed"
            (and (equal (getf report :id) "lazy")
                 (search "returned without setting :J" (getf report :error))
                 (eq (cordis:fiber-state lazy) :failed)
                 (equal (events) '((:do :l) (:undo :l)))
                 (equal (multiple-value-list (cordis:value :k)) '(nil nil)))
            (format nil "~s; ~s ~s" report (cordis:fiber-state lazy) (events)))))))

(deftest "C5"
  (with-runtime ()
    (let ((a (cordis:use (comp "a" :inject '(:b) :provide '(:a) :apply (apply-of (cordis:provide :a 1)))))

          (b (cordis:use (comp "b" :inject '(:a) :provide '(:b) :apply (apply-of (cordis:provide :b 2)))))
          (c (cordis:use (comp "c" :apply (apply-of (undoable :c)))))
          (d (cordis:use (comp "d" :inject '(:b)))))
      (cordis:settle)
      (ok "C5 two components that need each other are never installed, and are named; the others are not held up"
          (and (equal (states a b c d) '(:inactive :inactive :active :inactive))
               (equal (cordis:blocked) '(("a" :cycle) ("b" :cycle) ("d" :waits :b "b"))))
          (format nil "~s ~s" (states a b c d) (cordis:blocked))))))

;;; ---- one operation at a time ----

(deftest "O1"
  (with-runtime ()
    (let* ((gate (sc:make-chan))
           (db (cordis:use (db-component "pg")))
           (app nil)
           (loader (sb-thread:make-thread
                    (lambda ()
                      (setf app (cordis:use (comp "app" :inject '(:db)
                                                  :apply (apply-of (undoable 1) (sc:recv gate) (undoable 2)))))))))
      (wait-for (lambda () (noted-p '(:do 1))))
      (let ((leaver (sb-thread:make-thread (lambda () (cordis:retire db)))))
        (sleep 0.05)
        (let ((held (events)) (during (cordis:fiber-state db)))
          (sc:send gate t)
          (sb-thread:join-thread loader)
          (sb-thread:join-thread leaver)
          (ok "O1 one operation runs at a time: a provider taken out while a reader activates waits for that activation, then the reader stops first"
              (and (equal held '((:do :pool) (:do 1))) (eq during :active)
                   (equal (events) '((:do :pool) (:do 1) (:do 2) (:undo 2) (:undo 1) (:undo :pool)))
                   (eq (cordis:fiber-state app) :inactive)
                   (equal (mapcar #'cordis:fiber-id (cordis:fibers)) '("app")))
              (format nil "held ~s ~a; ~s" held during (events))))))))

(deftest "O2"
  (with-runtime ()
    (cordis:use (comp "guest" :abandon-on-error t))
    (let* ((svc (cordis:use (comp "svc" :apply (apply-of (undoable 1) (error "the port is taken")))))
           (queued nil)
           (refusals (list (handler-case (progn (cordis:use (comp "other")) nil)
                             (cordis:component-parked (e) (princ-to-string e)))
                           (handler-case (progn (cordis:retire svc) nil)
                             (cordis:component-parked (e) (princ-to-string e)))
                           (handler-case (progn (cordis:provide :k 1) nil)
                             (cordis:component-parked (e) (princ-to-string e))))))
      (let ((held (list (cordis:fiber-state svc) (length (cordis:fibers)) (events))))
        (cordis:respond svc 'cordis:abandon)
        (setf queued (cordis:use (comp "other" :apply (apply-of (undoable :o)))))
        (cordis:retire svc)
        (ok "O2 while an apply is parked, every other operation is refused at once and changes nothing; once it is answered they run again"
            (and (every (lambda (r) (and r (search "svc is parked" r))) refusals)
                 (equal held '(:loading 2 ((:do 1))))
                 (eq (cordis:fiber-state queued) :active)
                 (equal (mapcar #'cordis:fiber-id (cordis:fibers)) '("guest" "other"))
                 (equal (events) '((:do 1) (:undo 1) (:do :o))))
            (format nil "~s; held ~s; ~s" refusals held (events)))))))

(deftest "O3"
  (with-runtime ()
    (let* ((gate (sc:make-chan))
           (refused nil) (late nil)
           (first (sb-thread:make-thread
                   (lambda ()
                     (cordis:use (comp "slow" :apply (apply-of (when (eq (sc:recv gate) :fail) (error "it broke")))))))))
      (wait-for (lambda () (cordis:find-fiber "slow")))
      (let ((waiter (sb-thread:make-thread
                     (lambda ()
                       (handler-case (setf late (cordis:use (comp "late")))
                         (cordis:component-parked (e) (setf refused (princ-to-string e))))))))
        (sleep 0.05)
        (sc:send gate :fail)
        (sb-thread:join-thread waiter)
        (sb-thread:join-thread first)
        (let ((loaded (mapcar #'cordis:fiber-id (cordis:fibers))))
          (cordis:respond "slow" 'cordis:abandon)
          (cordis:settle)
          (ok "O3 an operation queued behind one that then parks is refused as well, and is not run after the answer"
              (and refused (search "slow is parked" refused) (null late)
                   (equal loaded '("slow"))
                   (equal (mapcar #'cordis:fiber-id (cordis:fibers)) '("slow")))
              (format nil "~a ~s ~s" refused loaded (mapcar #'cordis:fiber-id (cordis:fibers)))))))))

(deftest "O5"
  (with-runtime ()
    (let* ((gate (sc:make-chan)) (armed nil) (rebuilt nil) (late nil)
           (svc (cordis:use (comp "svc" :apply (apply-of (undoable :s) (when armed (sc:recv gate) (error "it broke")))))))
      (setf armed t)
      (let ((rebuilder (sb-thread:make-thread
                        (lambda ()
                          (setf rebuilt (handler-case (progn (cordis:rebuild svc :abandon t) :returned)
                                          (cordis:component-abandoned (e) (princ-to-string e))))))))
        ;; held: svc's apply waits at the gate while a load is queued behind its rebuild
        (wait-for (lambda () (= 2 (count '(:do :s) (events) :test #'equal))))
        (let ((waiter (sb-thread:make-thread
                       (lambda ()
                         (setf late (handler-case (cordis:use (comp "late" :apply (apply-of (undoable :l))))
                                      (cordis:component-parked (e) (princ-to-string e))))))))
          (wait-for (lambda () (cordis::runtime-ops (cordis::runtime))))
          (sc:send gate :go)
          (sb-thread:join-thread rebuilder)
          (sb-thread:join-thread waiter)
          (let ((held (list (length (cordis:parked)) (cordis:fiber-state svc) (events))))
            (when (cordis:parked) (cordis:respond svc 'cordis:abandon))
            (setf armed nil)
            (cordis:rebuild svc)
            (ok "O5 a rebuild that abandons a failing apply parks nothing: it signals component-abandoned, the fiber is left failed, a load queued behind it runs, and a later rebuild starts it again"
                (and (stringp rebuilt) (search "svc failed and was abandoned: it broke" rebuilt)
                     late (not (stringp late)) (eq (cordis:fiber-state late) :active)
                     (equal held '(0 :failed ((:do :s) (:undo :s) (:do :s) (:undo :s) (:do :l))))
                     (eq (cordis:fiber-state svc) :active))
                (format nil "rebuilt ~s; late ~s; held ~s; now ~s" rebuilt late held (cordis:fiber-state svc)))))))))

(deftest "O6"
  (with-runtime ()
    (let* ((entered (sc:make-chan)) (gate (sc:make-chan))
           (provider (cordis:use (comp "provider" :provide '(:k)
                                       :apply (apply-of (cordis:provide :k 1))))))
      (cordis:use (comp "reader" :inject '(:k)
                        :apply (apply-of (note (list :up (cordis:inject :k)))
                                         (cordis:revertible nil (note (list :down (cordis:inject :k)))))))
      (let ((loader (sb-thread:make-thread
                     (lambda ()
                       (cordis:use (comp "held" :apply (apply-of (sc:send entered t) (sc:recv gate))))))))
        (sc:recv entered)
        (let (returned published held)
          (unwind-protect
               (let ((server (sb-thread:make-thread
                              (lambda () (cordis:in-fiber (provider) (cordis:provide :k 2 :wait nil))))))
                 (setf returned (sb-thread:join-thread server)
                       published (multiple-value-list (cordis:value :k))
                       held (events)))
            (sc:send gate t)
            (sb-thread:join-thread loader))
          (ok "O6 a serving thread can publish while another apply is held, then the readers restart after it finishes"
              (and (eql returned 2) (equal published '(2 t)) (equal held '((:up 1)))
                   (cordis:settle) (equal (events) '((:up 1) (:down 1) (:up 2))))
              (format nil "returned ~s, published ~s, held ~s, settled ~s" returned published held (events))))))))

(deftest "O7"
  (with-runtime ()
    (let ((provider (cordis:use (comp "provider" :provide '(:k)
                                      :apply (apply-of (cordis:provide :k 1))))))
      (cordis:use (comp "reader" :inject '(:k) :apply (apply-of (note (cordis:inject :k)))))
      (let ((idle (cordis:settle)))
        (cordis:in-fiber (provider) (cordis:provide :k 2 :wait nil))
        (ok "O7 a non-waiting provide starts reconciliation when the runner is idle"
            (and idle (cordis:settle) (equal (events) '(1 2)))
            (format nil "idle ~s, reader saw ~s" idle (events)))))))

(deftest "O8"
  (with-runtime ()
    (let ((fiber
            (cordis:use
             (comp "remote" :provide '(:k)
                   :apply (apply-of
                           (let ((owner cordis:*fiber*))
                             (sb-thread:join-thread
                              (sb-thread:make-thread
                               (lambda ()
                                 (cordis:in-fiber (owner)
                                   (cordis:provide :k 7 :wait nil)
                                   (undoable :remote)))))))))))
      (let ((active (eq (cordis:fiber-state fiber) :active))
            (published (multiple-value-list (cordis:value :k)))
            (applied (events)))
        (cordis:retire fiber)
        (ok "O8 an apply can wait for a serving thread to provide its key and register an effect on its fiber"
            (and active (equal published '(7 t))
                 (equal applied '((:do :remote)))
                 (equal (events) '((:do :remote) (:undo :remote)))
                 (not (nth-value 1 (cordis:value :k))))
            (format nil "active ~s, published ~s, effects ~s" active published (events)))))))

(deftest "O9a"
  (with-runtime ()
    (let ((cause (make-condition 'simple-error :format-control "guest start failed")))
      (cordis:changes :guest-key (lambda (value present) (note (list :key value present))))
      (let* ((result (handler-case
                         (cordis:use (comp "guest" :provide '(:guest-key) :abandon-on-error t
                                           :apply (apply-of (undoable :first)
                                                            (cordis:provide :guest-key 7)
                                                            (undoable :second)
                                                            (error cause))))
                       (cordis:component-abandoned (e) e)))
             (fiber (cordis:find-fiber "guest"))
             (parked (cordis:parked))
             (held (list (and fiber (cordis:fiber-state fiber)) (events))))
        (when parked (cordis:respond fiber 'cordis:abandon))
        (ok "O9a an opted-in use reports its original apply error after reverse undo and key clear, leaving a failed fiber without parking"
            (and (typep result 'cordis:component-abandoned)
                 (eq cause (cordis:component-abandoned-cause result))
                 (eq cause (and fiber (cordis:fiber-error fiber)))
                 (null parked)
                 (equal held '(:failed ((:key nil nil) (:do :first) (:key 7 t) (:do :second)
                                        (:undo :second) (:undo :first) (:key nil nil)))))
            (format nil "result ~a; parked ~s; held ~s" result (length parked) held))))))

(deftest "O9b"
  (with-runtime ()
    (let* ((cause (make-condition 'simple-error :format-control "woken guest failed"))
           (entered (sc:make-chan)) (gate (sc:make-chan))
           (guest (cordis:use (comp "guest" :inject '(:dependency) :abandon-on-error t
                                    :apply (apply-of (undoable (cordis:inject :dependency))
                                                     (sc:send entered t)
                                                     (sc:recv gate)
                                                     (error cause)))))
           (before (list (cordis:fiber-state guest) (cordis:blocked) (events)))
           (provider (sb-thread:make-thread
                      (lambda ()
                        (handler-case
                            (cordis:use (comp "provider" :provide '(:dependency)
                                              :apply (apply-of (note :provider) (cordis:provide :dependency 7))))
                          (cordis:cordis-error (e) e))))))
      (sc:recv entered)
      (let* ((late (sb-thread:make-thread
                    (lambda ()
                      (handler-case (cordis:use (comp "late" :apply (apply-of (note :late))))
                        (cordis:cordis-error (e) e)))))
             (queued (wait-for (lambda ()
                                 (let ((rt (cordis::runtime)))
                                   (cordis::locked (rt) (cordis::runtime-ops rt)))))))
        (sc:send gate t)
        (let* ((provided (sb-thread:join-thread provider))
               (loaded (sb-thread:join-thread late))
               (parked (cordis:parked))
               (held (list (cordis:fiber-state guest) (events))))
          (when parked (cordis:respond guest 'cordis:abandon))
          (ok "O9b a blocked opted-in use returns normally; a later provision wakes it, its failure neither parks nor fails the provider, and a queued load runs after undo"
              (and (equal before '(:inactive (("guest" :missing :dependency)) nil))
                   queued
                   (eq provided (cordis:find-fiber "provider"))
                   (eq :active (cordis:fiber-state provided))
                   (eq loaded (cordis:find-fiber "late"))
                   (eq :active (cordis:fiber-state loaded))
                   (eq guest (cordis:find-fiber "guest"))
                   (eq cause (cordis:fiber-error guest))
                   (null parked)
                   (equal held '(:failed (:provider (:do 7) (:undo 7) :late))))
              (format nil "before ~s; provider ~a; late ~a; parked ~s; held ~s"
                      before provided loaded (length parked) held)))))))

(deftest "S7A-4.3-replace"
  (with-runtime ()
    (let* ((old (comp "svc" :provide '(:k)
                       :apply (apply-of (cordis:provide :k config) (undoable :old))))
           (candidate (comp "svc" :provide '(:k)
                             :apply (apply-of (cordis:provide :k config) (undoable :new)
                                              (when (eq config :bad) (error "candidate failed")))))
           (svc (cordis:use old :config :old))
           (failure (handler-case (cordis:replace-component svc candidate :config :bad)
                      (cordis:component-abandoned (e) (princ-to-string e)))))
      (ok "S7A-4.3-replace a failing candidate cleans up, restores the old root fiber, and reports the failure without parking"
          (and (stringp failure) (search "candidate failed" failure)
               (eq (cordis:find-fiber "svc") svc) (eq (cordis:fiber-state svc) :active)
               (eq (cordis:value :k) :old) (null (cordis:parked))
               (equal (events) '((:do :old) (:undo :old) (:do :new) (:undo :new) (:do :old))))
          (format nil "failure ~s; state ~s; value ~s; events ~s"
                  failure (cordis:fiber-state svc) (cordis:value :k) (events)))
      (ok "S7A-4.3-replace a later successful replacement installs the candidate on the same root fiber"
          (and (eq (cordis:replace-component svc candidate :config :new) svc)
               (eq (cordis:find-fiber "svc") svc) (eq (cordis:fiber-state svc) :active)
               (eq (cordis:value :k) :new)
               (equal (nthcdr 5 (events)) '((:undo :old) (:do :new))))))))

(deftest "S7A-4.3-replace-entry"
  (with-runtime ()
    (let* ((old (comp "svc" :provide '(:k)
                       :apply (apply-of (cordis:provide :k config) (undoable :old))))
           (candidate (comp "svc" :provide '(:k)
                            :apply (apply-of (cordis:provide :k config) (undoable :new)
                                             (when (eq config :bad) (error "candidate failed")))))
           (loaded (cordis:apply-config (list (list :id "svc" :component old :config :old))))
           (svc (cordis:find-fiber "svc"))
           (failure (handler-case (cordis:replace-component svc candidate :config :bad)
                      (cordis:component-abandoned (e) (princ-to-string e))))
           (failed-value (cordis:value :k)) (failed-same-fiber (cordis:find-fiber "svc"))
           (failed-state (cordis:fiber-state svc)) (failed-parked (cordis:parked))
           (same-after-failure (cordis:apply-config (list (list :id "svc" :component old :config :old))))
           (replaced (cordis:replace-component svc candidate :config :new))
           (success-value (cordis:value :k)) (success-same-fiber (cordis:find-fiber "svc"))
           (success-state (cordis:fiber-state svc))
           (same-after-success (cordis:apply-config (list (list :id "svc" :component candidate :config :new))))
           (rebuilt (cordis:apply-config (list (list :id "svc" :component old :config :old))))
           (svc2 (cordis:find-fiber "svc")) (rebuild-value (cordis:value :k))
           (replaced-keep (cordis:replace-component svc2 candidate))
           (keep-value (cordis:value :k))
           (same-keep (cordis:apply-config (list (list :id "svc" :component candidate :config :old))))
           (disabled (cordis:apply-config (list (list :id "svc" :component candidate :config :old :disabled t))))
           (gone (cordis:find-fiber "svc")) (entries-after (cordis:entries))
           (refused (handler-case (progn (cordis:replace-component svc2 candidate) nil)
                      (cordis:cordis-error (e) (princ-to-string e)))))
      (ok "S7A-4.3-replace-entry a failing candidate on an apply-config entry restores the old component and leaves the entry saying the old spec"
          (and (equal loaded '(("svc" :loaded)))
               (stringp failure) (search "candidate failed" failure)
               (eq failed-same-fiber svc) (eq failed-state :active)
               (eq failed-value :old) (null failed-parked) (null same-after-failure))
          (format nil "failure ~s; value ~s; same ~s" failure failed-value same-after-failure))
      (ok "S7A-4.3-replace-entry success on an entry keeps the fiber and records the new component and config, so the new spec changes nothing"
          (and (eq replaced svc) (eq success-same-fiber svc)
               (eq success-state :active) (eq success-value :new)
               (null same-after-success))
          (format nil "value ~s; same ~s" success-value same-after-success))
      (ok "S7A-4.3-replace-entry the old spec still rebuilds the entry to the old component on a new fiber"
          (and (equal rebuilt '(("svc" :rebuilt))) (not (eq svc2 svc)) (eq rebuild-value :old))
          (format nil "rebuilt ~s; value ~s" rebuilt rebuild-value))
      (ok "S7A-4.3-replace-entry a replacement without :config keeps the entry's config"
          (and (eq replaced-keep svc2) (eq keep-value :old) (null same-keep))
          (format nil "value ~s; same ~s" keep-value same-keep))
      (ok "S7A-4.3-replace-entry a disabled entry has no fiber to replace"
          (and (equal disabled '(("svc" :disabled))) (null gone)
               (equal entries-after '("svc"))
               (stringp refused) (search "not an installed component" refused))
          (format nil "disabled ~s; refused ~s" disabled refused)))))

;;; ---- observing: bendcord's watch, changes, status, active, faults ----

(deftest "O1"
  (with-runtime (:root '((:r 1)))
    (let* ((listener (lambda (key) (note (list :wrote key (nth-value 1 (cordis:value key))))))
           (off (cordis:watch listener))
           (a (cordis:use (comp "a" :provide '(:k :j) :apply (apply-of (cordis:provide :j 1) (cordis:provide :k 1))))))
      (cordis:settle)
      (cordis:provide :r 2)
      (let ((off2 (cordis:watch listener)))
        (cordis:in-fiber (a) (cordis:provide :k 2))
        (funcall off2))
      (cordis:retire a)
      (cordis:settle)
      (funcall off)
      (cordis:provide :r 3)
      (ok "O1 a watcher is called with the key at each write: a component's set, the root's set, and at a stop one clear for each key the component declares, in the order it declares them, the key already empty; a listener registered twice is called twice, and each registration is removed alone"
          (equal (events) '((:wrote :j nil) (:wrote :k nil) (:wrote :r t)
                            (:wrote :k t) (:wrote :k t)
                            (:wrote :k nil) (:wrote :j nil)))
          (format nil "~s" (events))))))

(deftest "O2"
  (with-runtime ()
    (let* ((off (cordis:changes :k (lambda (value present) (note (list :k value present)))))
           (a (cordis:use (comp "a" :provide '(:k :other)
                                    :apply (apply-of (cordis:provide :k 1) (cordis:provide :other 9) (cordis:provide :k 2))))))
      (cordis:settle)
      (cordis:retire a)
      (cordis:settle)
      (funcall off)
      (let ((b (cordis:use (comp "b" :provide '(:k) :apply (apply-of (cordis:provide :k 3))))) (late '()))
        (cordis:settle)
        (funcall (cordis:changes :k (lambda (value present) (push (list value present) late))))
        (cordis:retire b)
        (ok "O2 changes tells what a key holds now, then after each write to that key and no other: each set, a set while the component activates too, and the clear at its stop; ended, it tells nothing more; started on a key that is set, it tells the value first"
            (and (equal (events) '((:k nil nil) (:k 1 t) (:k 2 t) (:k nil nil)))
                 (equal late '((3 t))))
            (format nil "~s; ~s" (events) late))))))

(deftest "O3"
  (with-runtime ()
    (let* ((none (multiple-value-list (cordis:status "late")))
           (late (cordis:use (comp "late" :inject '(:k) :apply (apply-of nil))))
           (waiting (list (cordis:status "late") (cordis:active)))
           (bad (cordis:use (comp "bad" :apply (apply-of (error "no disk")))))
           (parked (cordis:status "bad")))
      (declare (ignorable late))
      (cordis:respond bad 'cordis:abandon)
      (cordis:use (comp "a" :provide '(:k) :apply (apply-of (cordis:provide :k 1))))
      (cordis:settle)
      (multiple-value-bind (state why) (cordis:status "bad")
        (ok "O3 status is nil for an id that is not loaded, :blocked for a component that waits for a key or is still in its apply, :active once it is, :failed with why once it failed; active lists the active ids in the order they activated, not the order they were loaded"
            (and (equal none '(nil))
                 (equal waiting '(:blocked nil))
                 (eq parked :blocked)
                 (eq state :failed) (search "no disk" (princ-to-string why))
                 (equal (list (cordis:status "a") (cordis:status "late")) '(:active :active))
                 (equal (cordis:active) '("a" "late")))
            (format nil "~s ~s ~s ~s ~s ~s" none waiting parked state why (cordis:active)))))))

(deftest "O4"
  (with-runtime ()
    (let* ((x (cordis:use (comp "x" :apply (apply-of (undoable 1)
                                                     (cordis:effect (lambda () (lambda () (error "cannot close x"))))
                                                     (undoable 2)))))
           (y (cordis:use (comp "y" :apply (apply-of (cordis:effect (lambda () (lambda () (error "cannot close y")))))))))
      (cordis:settle)
      (let ((before (cordis:faults)))
        (cordis:retire x)
        (cordis:settle)
        (let ((one (cordis:faults)))
          (cordis:retire y)
          (cordis:settle)
          (ok "O4 faults lists every inverse that failed while its component stopped, with the component's id, oldest first; the component's other inverses still ran"
              (and (null before)
                   (equal one '(("x" . "cannot close x")))
                   (equal (cordis:faults) '(("x" . "cannot close x") ("y" . "cannot close y")))
                   (equal (events) '((:do 1) (:do 2) (:undo 2) (:undo 1))))
              (format nil "~s ~s ~s; ~s" before one (cordis:faults) (events))))))))

;;; ---- a component that fails ----

(deftest "F1"
  (with-runtime (:root '((:cfg 1)))
    (let* ((steady (cordis:use (comp "steady" :apply (apply-of (undoable :s)))))
           (svc (cordis:use (comp "svc" :inject '(:cfg) :apply (apply-of (undoable 1) (undoable 2)
                                                                       (error "the port is taken")
                                                                       (undoable 3))))))
      (let ((report (first (cordis:parked-report))) (held (events :s)))
        (cordis:respond svc 'cordis:abandon)
        (cordis:settle)
        (ok "F1 a component whose apply fails stops where it failed, with nothing undone; ABANDON undoes what it had done and leaves it failed; the others go on"
            (and report (equal (getf report :id) "svc") (search "port is taken" (getf report :error))
                 (member 'cordis:abandon (getf report :restarts)) (member 'cordis:retry (getf report :restarts))
                 (getf report :stack)
                 (equal held '((:do 1) (:do 2)))
                 (equal (events :s) '((:do 1) (:do 2) (:undo 2) (:undo 1)))
                 (equal (states svc steady) '(:failed :active))
                 (search "port" (princ-to-string (cordis:fiber-error svc)))
                 (null (cordis:parked))
                 (equal (first (first (cordis:blocked))) "svc") (eq (second (first (cordis:blocked))) :failed))
            (format nil "~s~%       held ~s; ~s; ~s" report held (events :s) (states svc steady)))
        ;; what it reads changes
        (cordis:provide :cfg 2)
        (cordis:settle)
        (let ((stays (list (cordis:fiber-state svc) (length (cordis:parked)) (count '(:do 1) (events) :test #'equal))))
          (cordis:revive svc)
          (cordis:settle)
          (let ((again (length (cordis:parked))))
            (cordis:respond svc 'cordis:abandon)
            (cordis:settle)
            (ok "F2 a failed component stays out when what it reads changes; REVIVE lets it activate again"
                (and (equal stays '(:failed 0 1))
                     (= again 1) (eq (cordis:fiber-state svc) :failed)
                     (= 2 (count '(:do 1) (events) :test #'equal)))
                (format nil "stays ~s; parked again ~a; ~s" stays again (events :s)))))))))

(deftest "F3"
  (with-runtime ()
    (let ((svc (cordis:use (comp "svc" :apply (apply-of
                                                (undoable 1)
                                                (note (list :got (restart-case (error "no credential")
                                                                   (use-value (v) v))))
                                                (undoable 2))))))
      (cordis:settle)
      (let ((offered (getf (first (cordis:parked-report)) :restarts)))
        (cordis:respond svc 'use-value "CRED")
        (cordis:settle)
        (ok "F3 a parked component is answered with a restart of its own code: it goes on from the failed form, and what it had installed is not installed twice"
            (and (member 'use-value offered)
                 (eq (cordis:fiber-state svc) :active)
                 (equal (events) '((:do 1) (:got "CRED") (:do 2))))
            (format nil "~s; ~a ~s" offered (cordis:fiber-state svc) (events)))))))

(deftest "F4"
  (with-runtime ()
    (setf (fdefinition 'cordis-sandbox::port) (lambda () (error "the port is taken")))
    (unwind-protect
         (let ((svc (cordis:use (comp "svc" :apply (apply-of
                                                     (undoable 1)
                                                     (note (list :port (funcall 'cordis-sandbox::port))))))))
           (cordis:settle)
           (let ((parked (length (cordis:parked))))
             (setf (fdefinition 'cordis-sandbox::port) (lambda () 8080))
             (cordis:respond svc 'cordis:retry)
             (cordis:settle)
             (ok "F4 a function is redefined while a component is parked; RETRY undoes what it had installed and installs it again with the new function"
                 (and (= parked 1) (eq (cordis:fiber-state svc) :active)
                      (equal (events) '((:do 1) (:undo 1) (:do 1) (:port 8080))))
                 (format nil "~a ~s" (cordis:fiber-state svc) (events)))))
      (fmakunbound 'cordis-sandbox::port))))

(deftest "F5"
  (with-runtime ()
    (let ((svc (cordis:use (comp "svc" :apply (apply-of (undoable 1) (error "the port is taken"))))))
      (let* ((parked (length (cordis:parked)))
             (refused (handler-case (progn (cordis:retire svc) nil)
                        (cordis:component-parked (e) (princ-to-string e)))))
        (cordis:respond svc 'cordis:abandon)
        (cordis:retire svc)
        (ok "F5 a parked component is taken out after it is answered: RETIRE is refused while it is parked, and takes it out after ABANDON"
            (and (= parked 1) refused (null (cordis:parked)) (null (cordis:fibers))
                 (equal (events) '((:do 1) (:undo 1))))
            (format nil "~a ~s" refused (events)))))))

(deftest "RF1"
  (with-runtime (:root '((:cfg 1)))
    (let* ((report nil) (cause (make-condition 'simple-error :format-control "connection lost"))
           (steady (cordis:use (comp "steady" :apply (apply-of (undoable :steady)))))
           (db (cordis:use (comp "db" :inject '(:cfg) :provide '(:db)
                                 :apply (apply-of
                                          (setf report (cordis:failure-reporter))
                                          (cordis:provide :db (cordis:inject :cfg))
                                          (undoable :db)
                                          (cordis:use (comp "child" :apply (apply-of (undoable :child))))))))
           (app (cordis:use (comp "app" :inject '(:db)
                                  :apply (apply-of (note (list :app-up (cordis:inject :db)))
                                                   (cordis:revertible nil (note (list :app-down (cordis:inject :db)))))))))
      (funcall report cause)
      (funcall report "duplicate")
      (cordis:settle)
      (cordis:provide :cfg 2)
      (ok "RF1 runtime failure keeps its cause, stops dependents before the provider, and stays out of the plan"
          (and (eq db (cordis:find-fiber "db"))
               (equal (multiple-value-list (cordis:status "db")) (list :failed cause))
               (equal (states db app steady) '(:failed :inactive :active))
               (null (cordis:find-fiber "child"))
               (not (nth-value 1 (cordis:value :db)))
               (equal (events) '((:do :steady) (:do :db) (:do :child) (:app-up 1)
                                 (:app-down 1) (:undo :child) (:undo :db))))
          (format nil "~s; ~s" (states db app steady) (events)))
      (cordis:revive db)
      (ok "RF1 revive restores the failed component, its children and its consumers"
          (and (equal (states db app steady) '(:active :active :active))
               (eq :active (cordis:status "child"))
               (equal (nthcdr 7 (events)) '((:do :db) (:app-up 2) (:do :child))))
          (format nil "~s; ~s" (states db app steady) (events))))))

(deftest "RF2"
  (with-runtime ()
    (let* ((report nil) (applies 0) (entered (sc:make-chan)) (release (sc:make-chan))
           (svc (cordis:use (comp "svc" :apply (apply-of (incf applies) (setf report (cordis:failure-reporter))))))
           (old report)
           (loader (sb-thread:make-thread
                    (lambda ()
                      (cordis:use (comp "held" :apply (apply-of (sc:send entered t) (sc:recv release)))))))
           (rebuilder nil) (server nil) (queued nil) (returned nil) (held nil))
      (unwind-protect
           (when (sc:recv entered :timeout 1)
             (setf rebuilder (sb-thread:make-thread (lambda () (cordis:rebuild svc))))
             (let ((rt (cordis::runtime)))
               (setf queued (wait-for (lambda () (cordis::locked (rt) (cordis::runtime-ops rt))) 1)))
             (setf server (sb-thread:make-thread
                           (lambda ()
                             (let ((cordis::*runtime* nil))
                               (funcall old "superseded"))
                             :returned))
                   returned (sb-thread:join-thread server :timeout 1 :default :timed-out)
                   held (cordis:status "svc")))
        (sc:send release t)
        (sb-thread:join-thread loader)
        (when rebuilder (sb-thread:join-thread rebuilder))
        (when (and server (eq returned :timed-out)) (sb-thread:join-thread server)))
      (ok "RF2 a serving thread returns while the runner is held; its report behind rebuild cannot fail the same fiber's new activation"
          (and queued (eq returned :returned) (eq held :active) (cordis:settle)
               (eq svc (cordis:find-fiber "svc")) (eq :active (cordis:status "svc")) (= applies 2))
          (format nil "queued ~s, returned ~s, held ~s, now ~s, applies ~d"
                  (and queued t) returned held (cordis:status "svc") applies)))))

(deftest "RF3"
  (with-runtime ()
    (let* ((trigger (sc:make-chan)) (returned (sc:make-chan)) (exited (sc:make-chan))
           (svc (cordis:use (comp "svc" :apply (apply-of
                                                (let ((report (cordis:failure-reporter)))
                                                  (cordis:thread
                                                   (lambda ()
                                                     (unwind-protect
                                                          (progn (sc:recv trigger)
                                                                 (sc:send returned (handler-case
                                                                                       (progn (funcall report "lost") :returned)
                                                                                     (cordis:component-parked () :refused)))
                                                                 (sc:recv trigger))
                                                       (sc:send exited t)))))))))
           (stuck (cordis:use (comp "stuck" :apply (apply-of (error "park here"))))))
      (sc:send trigger t)
      (let ((sent (sc:recv returned :timeout 1))
            (held (cordis:status "svc"))
            (refused (handler-case (progn (cordis:use (comp "late")) nil)
                       (cordis:component-parked () t))))
        (cordis:respond stuck 'cordis:abandon)
        (ok "RF3 an owned thread queues while an unrelated apply is parked, then the runner cancels it on failure"
            (and (eq sent :returned) (eq held :active) refused (cordis:settle)
                 (equal (states svc stuck) '(:failed :failed))
                 (equal (multiple-value-list (cordis:status "svc")) '(:failed "lost"))
                 (sc:recv exited :timeout 1))
            (format nil "sent ~s, held ~s, refused ~s, now ~s" sent held refused (states svc stuck)))))))

(deftest "RF4"
  (with-runtime ()
    (let* ((applies 0) (report nil)
           (svc (cordis:use (comp "svc" :apply (apply-of
                                                (incf applies)
                                                (setf report (cordis:failure-reporter))
                                                (when (= applies 1)
                                                  (funcall report "first attempt")
                                                  (error "retry me")))))))
      (cordis:respond svc 'cordis:retry)
      (cordis:settle)
      (let ((after-retry (cordis:status "svc")))
        (funcall report "second attempt")
        (ok "RF4 Retry gives the same fiber a fresh reporter and makes the first attempt's queued report stale"
            (and (eq after-retry :active) (= applies 2) (cordis:settle)
                 (equal (multiple-value-list (cordis:status "svc")) '(:failed "second attempt")))
            (format nil "after retry ~s; now ~s" after-retry (multiple-value-list (cordis:status "svc"))))))))

(deftest "RF5"
  (with-runtime ()
    (let* ((cause (make-condition 'simple-error :format-control "apply failed"))
           (good (cordis:use (comp "good" :apply (apply-of
                                                  (funcall (cordis:failure-reporter) "reported during apply")
                                                  (undoable :good)))))
           (bad (cordis:use (comp "bad" :apply (apply-of
                                                (funcall (cordis:failure-reporter) "not the apply cause")
                                                (error cause))))))
      (cordis:respond bad 'cordis:abandon)
      (ok "RF5 reports inside apply take effect only after successful apply; abandonment keeps its own cause"
          (and (cordis:settle) (equal (states good bad) '(:failed :failed))
               (equal (cordis:fiber-error good) "reported during apply") (eq (cordis:fiber-error bad) cause)
               (equal (events) '((:do :good) (:undo :good))))
          (format nil "~s; ~s" (states good bad) (events))))))

(deftest "RF6"
  (let ((report nil))
    (with-runtime ()
      (let ((svc (cordis:use (comp "svc" :apply (apply-of (setf report (cordis:failure-reporter)))))))
        (cordis:retire svc)
        (funcall report "already retired")
        (ok "RF6 a stopped attempt cannot be failed" (and (cordis:settle) (null (cordis:fiber-error svc))))))
    (ok "RF6 a reporter cannot start a runner on its closed runtime"
        (handler-case (null (funcall report "already closed")) (error () nil)))))

(deftest "RF7"
  (with-runtime ()
    (let* ((report nil) (seen nil)
           (db (cordis:use (comp "db" :provide '(:db)
                                 :apply (apply-of (setf report (cordis:failure-reporter))
                                                  (cordis:provide :db t)))))
           (app (cordis:use (comp "app" :inject '(:db) :provide '(:app)
                                  :apply (apply-of (cordis:provide :app t))))))
      (let ((unwatch-error (cordis:watch (lambda (key) (when (eq key :app) (error "watch failed")))))
            (unwatch-seen (cordis:watch (lambda (key) (push key seen)))))
        (unwind-protect
             (progn
               (funcall report "db lost")
               (cordis:settle)
               (ok "RF7 a throwing observer neither aborts the failure cascade nor hides the clear from later observers"
                   (and (equal (multiple-value-list (cordis:status "db")) '(:failed "db lost"))
                        (equal (states db app) '(:failed :inactive))
                        (null (cordis:active))
                        (not (nth-value 1 (cordis:value :db)))
                        (equal (reverse seen) '(:app :db))
                        (equal (cordis:faults) '(("app" . "watch failed"))))
                   (format nil "states ~s; active ~s; notifications ~s; faults ~s"
                           (states db app) (cordis:active) (reverse seen) (cordis:faults))))
          (funcall unwatch-seen)
          (funcall unwatch-error))))))

(deftest "R1"
  (with-runtime ()
    (let* ((n 0)
           (db (cordis:use (comp "db" :provide '(:db)
                                 :apply (apply-of (cordis:provide :db (incf n)) (undoable :pool)))))
           (app (cordis:use (comp "app" :inject '(:db)
                                  :apply (apply-of
                                           (note (list :app-up (cordis:inject :db)))
                                           (cordis:effect (lambda () (lambda () (note :app-down)))))))))
      (cordis:settle)
      (cordis:rebuild db)
      (cordis:settle)
      (ok "R1 REBUILD unloads a fiber and installs it again: what needs it is unloaded first and installed again after, and the fibers are the same"
          (and (equal (states db app) '(:active :active))
               (eq db (cordis:find-fiber "db")) (eq app (cordis:find-fiber "app"))
               (equal (events) '((:do :pool) (:app-up 1) :app-down (:undo :pool) (:do :pool) (:app-up 2))))
          (format nil "~s ~s" (states db app) (events))))))

;;; ---- a thread ----

(defun threads-named (name)
  (count name (sb-thread:list-all-threads) :key #'sb-thread:thread-name :test #'equal))

(deftest "T1"
  (with-runtime ()
    (let ((f (cordis:use (comp "ticker" :apply (apply-of
                                                 (cordis:thread (lambda ()
                                                                  (undoable :from-thread)
                                                                  (loop (note :tick) (sc:pause 0.01)))
                                                                :name "ticker thread"))))))
      (cordis:settle)
      (wait-for (lambda () (> (count :tick (events)) 3)))
      (let ((running (threads-named "ticker thread")))
        (cordis:retire f)
        (let ((ticks (count :tick (events))))
          (sleep 0.1)
          (ok "T1 a thread a component starts is one of its effects: unloading cancels it where it waits and waits for it; an effect made in the thread is the component's"
              (and (= running 1) (zerop (threads-named "ticker thread"))
                   (= ticks (count :tick (events)))
                   (noted-p '(:undo :from-thread)))
              (format nil "running ~a, after ~a; ticks ~a then ~a" running (threads-named "ticker thread")
                      ticks (count :tick (events)))))))))

;;; ---- definitions ----

(defun definer (name &rest texts)
  (comp name :apply (apply-of (dolist (text texts) (cordis:eval-form (read-from-string text) text)))))

(deftest "D1"
  (with-runtime ()
    (let ((as-loaded #'cordis-sandbox::greet) (seen '()))
      (flet ((see () (push (list (sandbox-call "greet") (sandbox-fbound "extra-a")) seen)))
        (let ((a (cordis:use (definer "a" "(defun cordis-sandbox::greet () \"from a\")"
                               "(defun cordis-sandbox::extra-a () 1)"))))
          (cordis:settle)
          (let ((b (cordis:use (definer "b" "(defun cordis-sandbox::greet () \"from b\")"))))
            (cordis:settle)
            (see)
            (cordis:retire a) (see)
            (cordis:retire b) (see)))
        (let ((first-order (reverse seen)) (back (eq as-loaded #'cordis-sandbox::greet)))
          (setf seen '())
          (let ((a (cordis:use (definer "a" "(defun cordis-sandbox::greet () \"from a\")"))))
            (cordis:settle)
            (let ((b (cordis:use (definer "b" "(defun cordis-sandbox::greet () \"from b\")"))))
              (cordis:settle)
              (cordis:retire b) (see)
              (cordis:retire a) (see)))
          (ok "D1 two components define one function: whichever leaves first, the function is the other's, and with both gone it is the function the image had"
              (and (equal first-order '(("from b" t) ("from b" nil) ("as loaded" nil)))
                   back
                   (equal (reverse seen) '(("from a" nil) ("as loaded" nil)))
                   (eq as-loaded #'cordis-sandbox::greet)
                   (null (cordis:definitions)))
              (format nil "~s ~a; ~s" first-order back (reverse seen))))))))

(deftest "D4"
  (with-runtime ()
    (let* ((name 'cordis-sandbox::greet) (original (fdefinition name))
           (a (cordis:use (comp "a")))
           (b (cordis:use (comp "b"))))
      (cordis:settle)
      (let ((a-child (cordis:in-fiber (a) (cordis:use (comp "a-child"))))
            (b-child (cordis:in-fiber (b) (cordis:use (comp "b-child")))))
        (cordis:settle)
        (loop for (fiber value) in (list (list a :a) (list b :b) (list a-child :a-child) (list b-child :b-child))
              do (cordis:in-fiber (fiber) (cordis:eval-form `(defun ,name () ,value))))
        (ok "D4 scoped undo takes the newest descendant layer without changing a newer foreign definition"
          (and (eq :b-child (sandbox-call "greet")) (cordis:undo-definition-in a name)
               (eq :b-child (sandbox-call "greet"))
               (equal '("b-child" "b" "a") (mapcar #'second (cordis:definitions)))))
        (ok "D4 scoped undo includes the root, then refuses to take a foreign layer"
          (and (cordis:undo-definition-in a name)
               (not (cordis:undo-definition-in a name)) (eq :b-child (sandbox-call "greet"))))
        (cordis:retire a-child)
        (ok "D4 undo of the visible layer restores the next layer, and retirement restores the original"
          (and (cordis:undo-definition-in b-child name) (eq :b (sandbox-call "greet"))
               (progn (cordis:retire b) (eq original (fdefinition name)))
               (not (cordis:definitions))))))))

(deftest "D5"
  (with-runtime ()
    (let* ((name 'cordis-sandbox::greet)
           (original (fdefinition name))
           (owner (cordis:use (definer "owner" "(defun cordis-sandbox::greet () :owner)")))
           (remove-layer (fdefinition 'cordis::remove-layer))
           (entered nil) (undone nil) (at-retire nil))
      (cordis:settle)
      (flet ((retire-and-observe ()
               (cordis:retire owner)
               (setf at-retire (fdefinition name))))
        (unwind-protect
             (progn
               (setf (fdefinition 'cordis::remove-layer)
                     (lambda (rt place layer)
                       (unless entered
                         (setf entered t)
                         ;; With undo paused before restoration, let the runner
                         ;; retire the owner if the runtime lock is not held.
                         (unless (sb-thread:holding-mutex-p (cordis::runtime-lock rt))
                           (retire-and-observe)))
                       (funcall remove-layer rt place layer)))
               (setf undone (cordis:undo-definition-in owner name)))
          (setf (fdefinition 'cordis::remove-layer) remove-layer))
        (unless at-retire (retire-and-observe)))
      (ok "D5 retirement cannot leave the owner's definition effective while undo is restoring it"
          (and entered undone (eq original at-retire))
          (format nil "at retire return: ~s" (funcall at-retire))))))

(deftest "D3"
  (with-runtime ()
    (let* ((take-out nil)
           (f (cordis:use (comp "binder"
                                :apply (apply-of
                                         (cordis:bind-function 'cordis-sandbox::greet (lambda () "bound"))
                                         (setf take-out (cordis:bind-function 'cordis-sandbox::extra (lambda () 2))))))))
      (cordis:settle)
      (let ((during (list (sandbox-call "greet") (sandbox-call "extra"))))
        (funcall take-out)
        (let ((early (sandbox-fbound "extra")))
          (cordis:retire f)
          (ok "D3 a function bound by a component is taken out with it, or before it by the function BIND-FUNCTION returns"
              (and (equal during '("bound" 2)) (not early) (equal (sandbox-call "greet") "as loaded"))
              (format nil "~s ~a ~s" during early (sandbox-call "greet"))))))))

(deftest "D2"
  (with-runtime ()
    (let ((f (cordis:use (definer "vars" "(defparameter cordis-sandbox::*knob* 7)"

                           "(defparameter cordis-sandbox::*knob* 2)"
                           "(defvar cordis-sandbox::*fresh* 5)"
                           "(defmacro cordis-sandbox::twice (x) (list '* 2 x))"))))
      (cordis:settle)
      (let ((during (list (sandbox-value "*knob*") (sandbox-value "*fresh*")
                          (and (sandbox-fbound "twice") (eval (list (sandbox "twice") 21)))
                          (cordis:definition-source 'cordis-sandbox::twice)
                          (count '(:variable cordis-sandbox::*knob*) (cordis:definitions) :key #'first :test #'equal))))
        (cordis:retire f)
        (ok "D2 a variable and a macro a component defines are taken out with it: the variable has the value it had, or none; a variable set twice is held once"
            (and (equal during '(2 5 42 "(defmacro cordis-sandbox::twice (x) (list '* 2 x))" 1))
                 (equal (list (sandbox-value "*knob*") (sandbox-value "*fresh*") (sandbox-fbound "twice"))
                        '(1 :unbound nil)))
            (format nil "~s; then ~s" during
                    (list (sandbox-value "*knob*") (sandbox-value "*fresh*") (sandbox-fbound "twice"))))))))

;;; ---- components in files, and the configuration ----

(defun db-file (url)
  (put "db.lisp" (format nil "(in-package :cordis-sandbox)~%(cordis:component :provide (:db))~%(defun db-url () ~s)~%(cordis:provide :db (db-url))~%" url)))

(defun app-file ()
  (put "app.lisp" "(in-package :cordis-sandbox)
(cordis:component :inject (:db))
(defparameter *app-db* (cordis:inject :db))
(defun app-banner () (format nil \"app on ~a\" *app-db*))
"))

(defun log-file ()
  (put "log.lisp" "(in-package :cordis-sandbox)
(cordis:component)
(cl-cordis/test::note :log-loaded)
(defun log-line (x) (format nil \"log: ~a\" x))
"))

(defun specs (&rest ids)
  (loop for id in ids
        collect (if (consp id)
                    (list :id (first id) :file (concatenate 'string *dir* (first id) ".lisp") :disabled t)
                    (list :id id :file (concatenate 'string *dir* id ".lisp")))))

(deftest "E1"
  (with-runtime ()
    (db-file "pg://1") (app-file) (log-file)
    (let* ((did (cordis:apply-config (specs "app" "log" "db")))
           (settled (cordis:settle))
           (app (cordis:find-fiber "app")) (logger (cordis:find-fiber "log"))
           (first (list (sandbox-call "app-banner") (sandbox-call "log-line" 1))))
      (db-file "pg://2")
      (let ((again (cordis:apply-config (specs "app" "log" "db"))))
        (cordis:settle)
        (ok "E1 components in files are loaded from a list in any order; after one file changes, the same list rebuilds that entry alone, and what needs it is installed again"
            (and settled
                 (equal did '(("app" :loaded) ("log" :loaded) ("db" :loaded)))
                 (equal first '("app on pg://1" "log: 1"))
                 (equal again '(("db" :rebuilt)))
                 (equal (sandbox-call "app-banner") "app on pg://2")
                 (eq app (cordis:find-fiber "app")) (eq logger (cordis:find-fiber "log"))
                 (= 1 (count :log-loaded (events)))
                 (equal (cordis:apply-config (specs "app" "log" "db")) '()))
            (format nil "~s ~s; ~s ~s" did first again (sandbox-call "app-banner"))))
      (let* ((removed (cordis:apply-config (specs "app" "db")))
             (no-log (not (sandbox-fbound "log-line")))
             (off (cordis:apply-config (specs '("app") "db")))
             (no-app (not (sandbox-fbound "app-banner")))
             (on (cordis:apply-config (specs "app" "db"))))
        (cordis:settle)
        (ok "E2 an entry left out of the list is taken out, and one marked disabled is unloaded until the mark is cleared"
            (and (equal removed '(("log" :removed))) no-log
                 (equal off '(("app" :disabled))) no-app
                 (equal on '(("app" :rebuilt))) (equal (sandbox-call "app-banner") "app on pg://2")
                 (equal (cordis:entries) '("app" "db")))
            (format nil "~s ~a; ~s ~a; ~s" removed no-log off no-app on)))
      (put "broken.lisp" "(in-package :cordis-sandbox)\n(defun no-header () 1)\n")
      (let ((refused (handler-case (progn (cordis:apply-config (specs "broken" "db")) nil)
                       (cordis:cordis-error (e) (princ-to-string e)))))
        (ok "E3 a list with a file that cannot be a component is refused before anything is changed"
            (and refused (search "does not start with" refused)
                 (equal (cordis:entries) '("app" "db"))
                 (equal (sandbox-call "app-banner") "app on pg://2"))
            refused)))))

(deftest "E8"
  (with-runtime ()
    (let* ((seen '())
           (c (comp "svc" :apply (lambda (config) (push (getf config :n) seen)))))
      (cordis:apply-config (list (list :id "svc" :component c :config '(:n 1))))
      (cordis:settle)
      (cordis:amend-entry "svc" '(:n 2))
      (let ((same (cordis:apply-config (list (list :id "svc" :component c :config '(:n 2))))))
        (cordis:rebuild (cordis:find-fiber "svc"))
        (ok "E8 an entry's config is amended without a rebuild: the same config then changes nothing, and the next rebuild is given it"
            (and (null same) (equal (reverse seen) '(1 2)))
            (format nil "~s ~s" same (reverse seen)))))))

(defparameter *packages* '(:cordis-sandbox))

(defun write-lines (name lines)
  (put name (format nil "~{~a~%~}" lines)))

(deftest "E4"
  (let (before after live direct)
    (cordis:start)
    (unwind-protect
         (progn
           (setf before (cordis:image :packages *packages*))
           ;; a history: load, change a file, take out, disable, bring back, change again
           (db-file "pg://1") (app-file) (log-file)
           (cordis:apply-config (specs "log" "app"))
           (cordis:apply-config (specs "db" "app" "log"))
           (cordis:settle)
           (db-file "pg://2")
           (cordis:apply-config (specs "db" '("app")))
           (cordis:settle)
           (cordis:apply-config (specs '("db") "app" "log"))
           (cordis:settle)
           (db-file "pg://3")
           (cordis:apply-config (specs "app" "db" "log"))
           (cordis:settle)
           (setf live (cordis:image :packages *packages*)))
      (cordis:stop))
    (cordis:start)
    (unwind-protect
         (progn
           (setf after (cordis:image :packages *packages*))
           (cordis:apply-config (specs "app" "db" "log"))
           (cordis:settle)
           (setf direct (cordis:image :packages *packages*)))
      (cordis:stop))
    (write-lines "live.image" (cordis:image-lines live))
    (with-open-file (out (concatenate 'string *dir* "final.specs") :direction :output :if-exists :supersede)
      (prin1 (specs "app" "db" "log") out))
    (ok "E4 with every component taken out, the image holds what it held before the first: the same functions, the same values"
        (and before (null (cordis:image-diff before after :identity t)))
        (format nil "~{~a~^~%       ~}" (cordis:image-diff before after :identity t)))
    (ok "E5 after a history of loads, changes and removals, the image holds what loading the last list alone gives"
        (and live (find "function CORDIS-SANDBOX::APP-BANNER" (cordis:image-lines live) :test #'search)
             (find "pg://3" (cordis:image-lines live) :test #'search)
             (null (cordis:image-diff live direct)))
        (format nil "~{~a~^~%       ~}" (or (cordis:image-diff live direct) (cordis:image-lines live))))))

(deftest "E6"
  (with-runtime ()
    (put "leaky.lisp" "(in-package :cordis-sandbox)
(cordis:component)
(defun honest () 1)
(setf (symbol-function 'sneaky) (lambda () 2))
(setf *knob* 99)
")
    (let ((before (cordis:image :packages *packages*)))
      (cordis:apply-config (specs "leaky"))
      (cordis:settle)
      (cordis:apply-config '())
      (let ((diff (cordis:image-diff before (cordis:image :packages *packages*) :identity t)))
        (fmakunbound 'cordis-sandbox::sneaky)
        (setf cordis-sandbox::*knob* 1)
        (ok "E6 what a component changes outside its effects stays after it: the comparison of the image names each such change"
            (equal (sort (copy-list diff) #'string<)
                   '("+ function CORDIS-SANDBOX::SNEAKY as loaded"
                     "+ variable CORDIS-SANDBOX::*KNOB* = 99"
                     "- variable CORDIS-SANDBOX::*KNOB* = 1"))
            (format nil "~s" diff))))))

;;; ---- the cores, against bendcord's TypeScript ----

(defun case-file ()
  (with-open-file (in (merge-pathnames "test/cases/cordis.sexp" (asdf:system-source-directory "cl-cordis")))
    (let ((*read-eval* nil)) (read in))))

;;; ---- keys by prefix, and interception ----

(deftest "I1"
  (with-runtime (:root '(("vet/root" "root")))
    (flet ((voter (name)
             (comp name :provide (list (format nil "vet/~a" name) (format nil "x/~a" name))
                        :apply (apply-of (cordis:provide (format nil "vet/~a" name) name)
                                         (cordis:provide (format nil "x/~a" name) :no)))))
      (let ((b (cordis:use (voter "b"))) (a (cordis:use (voter "a"))))
        (cordis:settle)
        (let ((first (mapcar #'cdr (cordis:providing "vet/"))))
          (cordis:rebuild b)
          (cordis:settle)
          (let ((second (mapcar #'cdr (cordis:providing "vet/"))))
            (cordis:retire a)
            (cordis:settle)
            (let ((third (cordis:providing "vet/")))
              (ok "I1 the keys with a prefix, in the order their providers activated: the root's first; a fiber rebuilt goes last; one unloaded is gone"
                  (and (equal first '("root" "b" "a")) (equal second '("root" "a" "b"))
                       (equal third '(("vet/root" . "root") ("vet/b" . "b"))))
                  (format nil "~s ~s ~s" first second third)))))))))

(deftest "I2"
  (with-runtime ()
    (let* ((reads 0)
           (union (lambda (a b) (append a (remove-if (lambda (x) (member x a)) b))))
           (svc (comp "svc" :provide '(:fs) :apply (apply-of (cordis:merge-rule :fs union) (cordis:provide :fs t))))
           (user (cordis:make-component :name "user" :inject '(:fs) :metadata '(:fs (:read))
                                        :apply (apply-of (incf reads))))
           (s (cordis:use svc))
           (outer (cordis:use (comp "outer") :intercept '(:fs (:write))))
           (u nil))
      (cordis:settle)
      (setf u (cordis:in-fiber (outer) (cordis:use user :intercept '(:fs (:exec)))))
      (cordis:settle)
      (let* ((seen (cordis:in-fiber (u) (cordis:metadata :fs)))
             (derived (cordis:in-fiber (u)
                        (cordis:with-intercept (:fs '(:net))
                          (cordis:with-intercept (:fs '(:read :tmp))
                            (cordis:metadata :fs)))))
             (after (cordis:in-fiber (u) (cordis:metadata :fs)))
             (root (cordis:metadata :fs))
             (other (cordis:in-fiber (u)
                      (cordis:with-intercept (:fs '(:net))
                        (sb-thread:join-thread
                         (sb-thread:make-thread (lambda () (cordis:in-fiber (u) (cordis:metadata :fs))))))))
             (state (cordis:fiber-state u)))
        (ok "I2 a key's metadata is what the reading component declares merged by the key's rule with what each context adds, outermost first: the fibers from the root down, then each with-intercept; a derived context ends with its body, reaches no other thread, and reloads nothing"
            (and (equal seen '(:read :write :exec)) (equal derived '(:read :write :exec :net :tmp)) (equal after seen)
                 (null root) (equal other seen) (= reads 1) (eq state :active))
            (format nil "seen ~s derived ~s after ~s root ~s other ~s; ~d activations, ~a" seen derived after root other reads state))
        (let ((twice (handler-case (progn (cordis:merge-rule :fs union) nil)
                       (cordis:provision-conflict (e) (princ-to-string e)))))
          (cordis:retire s)
          (cordis:settle)
          (let ((without (cordis:in-fiber (u) (cordis:metadata :fs))))
            (ok "I3 a key has one merge rule, and it leaves with the fiber that gave it; a key without one keeps the innermost value"
                (and twice (search "merge rule already" twice) (equal without '(:exec)))
                (format nil "~a; ~s" twice without))))))))

(deftest "I4"
  (with-runtime ()
    (let ((boxed (comp "boxed")))
      (cordis:apply-config (list (list :id "boxed" :component boxed :intercept '(:k 1))))
      (let* ((f1 (cordis:find-fiber "boxed"))
             (one (cordis:in-fiber (f1) (cordis:metadata :k)))
             (same (cordis:apply-config (list (list :id "boxed" :component boxed :intercept '(:k 1)))))
             (changed (cordis:apply-config (list (list :id "boxed" :component boxed :intercept '(:k 2)))))
             (f2 (cordis:find-fiber "boxed"))
             (two (cordis:in-fiber (f2) (cordis:metadata :k))))
        (ok "I4 an entry of the list carries the intercept its fiber is loaded with; the same intercept changes nothing, another one loads the entry again"
            (and (eql one 1) (null same) (equal changed '(("boxed" :rebuilt))) (eql two 2) (not (eq f1 f2)))
            (format nil "~s ~s ~s ~s" one same changed two))))))

;;; ---- hooks ----

(defun wrapper (tag &key short)
  "A wrapper that marks the input with >TAG on the way in and TAG(...) on the way out; with SHORT, an input holding \"short\" never reaches INNER."
  (lambda (inner x)
    (if (and short (search "short" x))
        (format nil "~a(short:~a)" tag x)
        (format nil "~a(~a)" tag (funcall inner (format nil "~a>~a" x tag))))))

(defun wrapping (name &rest more &key (hook "h") (tag name) short &allow-other-keys)
  (declare (ignore more))
  (cordis:make-component :name name :wrap (list (cons hook (wrapper tag :short short)))))

(defun hook-h ()
  (cordis:define-hook "h" (lambda (x) (format nil "default(~a)" x))))

(deftest "H1"
  (with-runtime ()
    (hook-h)
    (let ((bare (cordis:chain "h" "x")))
      (cordis:use (wrapping "a"))
      (cordis:use (wrapping "b" :short t))
      (cordis:use (wrapping "c"))
      (cordis:settle)
      (let ((three (cordis:chain "h" "x")) (short (cordis:chain "h" "short")) (order (cordis:chain-of "h")))
        (ok "H1 a hook's chain runs the wrappers outermost first, in the order their fibers were loaded, over the default; a wrapper may answer without its inner"
            (and (equal bare "default(x)") (equal three "a(b(c(default(x>a>b>c))))")
                 (equal short "a(b(short:short>a))")

                 (equal order '(("a" :active) ("b" :active) ("c" :active))))
            (format nil "~s ~s ~s ~s" bare three short order))))))

(deftest "H2"
  (with-runtime ()
    (hook-h)
    (cordis:define-hook "g" (lambda (x) x))
    (let ((b-old (cordis:make-component :name "b" :wrap (list (cons "h" (wrapper "b")) (cons "g" (wrapper "b")))))
          (b-new (wrapping "b" :tag "B"))
          (a (wrapping "a"))
          (c (cordis:make-component :name "c" :inject '(:later) :wrap (list (cons "h" (wrapper "c"))))))
      (cordis:apply-config (list (list :id "a" :component a) (list :id "b" :component b-old) (list :id "c" :component c)))
      (cordis:settle)
      (let ((waiting (cordis:chain "h" "x")) (seen (cordis:chain-of "h")))
        (cordis:use (comp "late" :provide '(:later) :apply (apply-of (cordis:provide :later t))))
        (cordis:settle)
        (let ((all (cordis:chain "h" "x")))
          (cordis:apply-config (list (list :id "a" :component a) (list :id "b" :component b-new) (list :id "c" :component c)))
          (cordis:settle)
          (let ((replaced (cordis:chain "h" "x")) (g (cordis:chain-of "g")))
            (cordis:retire (cordis:find-fiber "b"))
            (cordis:settle)
            (let ((retired (cordis:chain "h" "x")) (left (mapcar #'first (cordis:chain-of "h"))))
              (ok "H2 a fiber that is not active is passed over and keeps its place; a new version put in by the list keeps the old one's place, and leaves the chains of the hooks it no longer wraps; a fiber taken out leaves the chain"
                  (and (equal waiting "a(b(default(x>a>b)))") (equal (third seen) '("c" :inactive))
                       (equal all "a(b(c(default(x>a>b>c))))")
                       (equal replaced "a(B(c(default(x>a>B>c))))") (null g)
                       (equal retired "a(c(default(x>a>c)))") (equal left '("a" "c")))
                  (format nil "~s ~s ~s ~s ~s ~s ~s" waiting seen all replaced g retired left)))))))))

(deftest "S7A-4.3-replace-hooks"
  (with-runtime ()
    (dolist (hook '("shared" "old-only" "new-only"))
      (cordis:define-hook hook (lambda (x) (format nil "default(~a)" x))))
    (flet ((chains ()
             (loop for hook in '("shared" "old-only" "new-only")
                   collect (list (mapcar #'first (cordis:chain-of hook)) (cordis:chain hook "x")))))
      (let* ((old (cordis:make-component :name "old" :provide '(:k)
                                         :wrap (list (cons "shared" (wrapper "old"))
                                                     (cons "old-only" (wrapper "old")))
                                         :apply (apply-of (cordis:provide :k config))))
             (candidate (cordis:make-component :name "new" :provide '(:k)
                                               :wrap (list (cons "shared" (wrapper "new"))
                                                           (cons "new-only" (wrapper "new")))
                                               :apply (apply-of (cordis:provide :k config)
                                                                (when (eq config :bad) (error "candidate failed")))))
             (svc (cordis:use old :id "svc" :config :old)))
        (cordis:use (cordis:make-component :name "neighbor"
                                           :wrap (loop for hook in '("shared" "old-only" "new-only")
                                                       collect (cons hook (wrapper "neighbor")))))
        (let* ((before (chains))
               (failure (handler-case (cordis:replace-component svc candidate :config :bad)
                          (cordis:cordis-error (e) e)))
               (rolled-back (chains)))
          (ok "S7A-4.3-replace-hooks failure restores the old wrapper, order and results, including the old-only hook"
              (and (typep failure 'cordis:component-abandoned)
                   (search "candidate failed" (princ-to-string failure))
                   (eq (cordis:find-fiber "svc") svc) (eq (cordis:fiber-state svc) :active)
                   (eq (cordis:value :k) :old) (null (cordis:parked))
                   (equal before '((("svc" "neighbor") "old(neighbor(default(x>old>neighbor)))")
                                   (("svc" "neighbor") "old(neighbor(default(x>old>neighbor)))")
                                   (("neighbor") "neighbor(default(x>neighbor))")))
                   (equal rolled-back before))
              (format nil "failure ~a; before ~s; rolled back ~s" failure before rolled-back))
          (let* ((replaced (handler-case (cordis:replace-component svc candidate)
                             (cordis:cordis-error (e) e)))
                 (after (chains)))
            (ok "S7A-4.3-replace-hooks success keeps the shared position, leaves the old-only hook and appends on the new-only hook"
                (and (eq replaced svc) (eq (cordis:find-fiber "svc") svc)
                     (eq (cordis:fiber-state svc) :active) (eq (cordis:value :k) :old)
                     (equal after '((("svc" "neighbor") "new(neighbor(default(x>new>neighbor)))")
                                    (("neighbor") "neighbor(default(x>neighbor))")
                                    (("neighbor" "svc") "neighbor(new(default(x>neighbor>new)))"))))
                (format nil "replacement ~a; chains ~s" replaced after))))))))

(deftest "S7A-4.3-replace-after-retire"
  (with-runtime ()
    (hook-h)
    (flet ((wrapped (name)
             (cordis:make-component :name name :wrap (list (cons "h" (wrapper name))))))
      (let* ((before (cordis:use (wrapped "before")))
             (kept (cordis:use (wrapped "kept")))
             (svc (cordis:use (wrapped "svc")))
             (after (cordis:use (wrapped "after")))
             (candidate (comp "candidate" :apply (apply-of (cordis:retire before) (error "candidate failed"))))
             (failure (handler-case (cordis:replace-component svc candidate)
                        (cordis:component-abandoned (e) e)))
             (order (mapcar #'first (cordis:chain-of "h"))))
        (ok "S7A-4.3-replace-after-retire rollback restores the relative order of surviving wrappers"
            (and failure (null (cordis:find-fiber "before")) (eq (cordis:find-fiber "after") after)
                 (eq (cordis:find-fiber "kept") kept) (equal order '("kept" "svc" "after")))
            (format nil "failure ~a; order ~s" failure order))))))

(deftest "S7A-4.3-replace-both-fail"
  (with-runtime ()
    (let* ((broken nil)
           (old (comp "svc" :apply (apply-of (when broken (error "old apply failed")))))
           (candidate (comp "candidate" :apply (apply-of (setf broken t) (error "candidate failed"))))
           (svc (cordis:use old))
           (failure (handler-case (cordis:replace-component svc candidate)
                      (cordis:component-abandoned (e) (princ-to-string e)))))
      (multiple-value-bind (state why) (cordis:status "svc")
        (ok "S7A-4.3-replace-both-fail the caller sees both failures and the old fiber keeps its own failure"
            (and failure (search "candidate failed" failure) (search "old apply failed" failure)
                 (eq state :failed) (search "old apply failed" (princ-to-string why)) (null (cordis:parked)))
            (format nil "reported ~s; state ~s; stored ~a" failure state why))))))

(deftest "S7A-4.3-replace-child"
  (with-runtime ()
    (hook-h)
    (let* ((parent (cordis:use (comp "host")))
           (old (cordis:make-component :name "svc" :wrap (list (cons "h" (wrapper "old")))))
           (new (cordis:make-component :name "svc" :wrap (list (cons "h" (wrapper "new")))))
           (svc (cordis:in-fiber (parent) (cordis:use old)))
           (bad (comp "bad" :apply (apply-of (cordis:retire parent))))
           (failed (handler-case (cordis:replace-component svc bad)
                     (cordis:cordis-error (e) e))))
      (ok "S7A-4.3-replace-child a candidate cannot retire its host and a failed child replacement restores the old child"
          (and (typep failed 'cordis:component-abandoned) (search "host" (princ-to-string failed))
               (eq (cordis:find-fiber "host") parent) (eq (cordis:find-fiber "svc") svc)
               (eq (cordis:status "svc") :active) (search "old" (cordis:chain "h" "x")))
          (format nil "failure ~a; parent ~s; child ~s" failed (cordis:status "host") (cordis:status "svc")))
      (let ((replaced (handler-case (cordis:replace-component svc new)
                        (cordis:cordis-error (e) e))))
        (ok "S7A-4.3-replace-child a successful replacement lives under the same host and leaves with it"
            (and (eq replaced svc) (search "new" (cordis:chain "h" "x"))
                 (progn (cordis:retire parent) (null (cordis:find-fiber "svc")))
                 (null (cordis:chain-of "h")))
            (format nil "replacement ~a; chain ~s" replaced (cordis:chain-of "h")))))))

(deftest "S7A-4.3-replace-dirty-candidate"
  (with-runtime (:root '((:r :old) (:side :before) (:final :before)))
    (hook-h)
    (let* ((host (cordis:use (comp "host")))
           (old (cordis:make-component
                 :name "svc" :inject '(:r) :wrap (list (cons "h" (wrapper "old")))
                 :apply (apply-of (let ((r (cordis:inject :r)))
                                    (undoable (list :old r))
                                    (when (eq r :new)
                                      (cordis:in-fiber (nil) (cordis:provide :side :after)))))))
           (svc (cordis:in-fiber (host) (cordis:use old)))
           (candidate (comp "candidate" :inject '(:r)
                            :apply (apply-of (let ((r (cordis:inject :r)))
                                               (undoable (list :candidate r))
                                               (if (eq r :old)
                                                   (let ((rt (cordis::runtime)))
                                                     ;; Queue the probe without a concurrent caller or a timing assumption.
                                                     (cordis::locked (rt)
                                                       (push (cordis::make-op :fn (lambda () (note (list :queued (not (null cordis::*abandon*))))))
                                                             (cordis::runtime-ops rt)))
                                                     (cordis:in-fiber (nil) (cordis:provide :r :new)))
                                                   (error "candidate reapply failed")))))))
      (cordis:use (comp "side-reader" :inject '(:side)
                        :apply (apply-of (when (eq (cordis:inject :side) :after)
                                           (note :side)
                                           (cordis:in-fiber (nil) (cordis:provide :final :after))))))
      (cordis:use (comp "final-reader" :inject '(:final)
                        :apply (apply-of (when (eq (cordis:inject :final) :after) (note :final)))))
      (let* ((result (handler-case (cordis:replace-component svc candidate)
                       (cordis:component-abandoned (e) (princ-to-string e))))
             (at-return (list (cordis:fiber-state svc) (length (cordis:parked))
                              (remove :queued (events) :key (lambda (e) (and (consp e) (car e))))))
             (restored (and (eq (cordis:find-fiber "svc") svc) (search "old" (cordis:chain "h" "x"))))
             (retired (handler-case (cordis:retire host)
                        (cordis:component-parked (e) (princ-to-string e)))))
        (ok "S7A-4.3-replace-dirty-candidate a failed dirty reapply restores the child and settles rollback writes before returning"
            (and (stringp result) (search "candidate reapply failed" result)
                 (equal at-return '(:active 0 ((:do (:old :old)) (:undo (:old :old))
                                               (:do (:candidate :old)) (:undo (:candidate :old))
                                               (:do (:candidate :new)) (:undo (:candidate :new))
                                               (:do (:old :new)) :side :final)))
                 restored (eq (cordis:value :r) :new)
                 (eq retired host) (null (cordis:find-fiber "svc"))
                 (equal (last (events) 3) '(:final (:queued nil) (:undo (:old :new)))))
            (format nil "replacement ~s; at return ~s; retire host ~s; events ~s"
                    result at-return retired (events)))))))

(deftest "S7A-4.3-replace-dirty-rollback"
  (with-runtime (:root '((:r :old)))
    (let* ((restoring nil)
           (old (comp "svc" :inject '(:r)
                      :apply (apply-of (let ((r (cordis:inject :r)))
                                         (note (list :old r))
                                         (case r
                                           (:new (error "restored reapply failed"))
                                           (:middle (cordis:in-fiber (nil) (cordis:provide :r :new)))
                                           (:old (when restoring
                                                   (cordis:in-fiber (nil) (cordis:provide :r :middle)))))))))
           (svc (cordis:use old))
           (candidate (comp "candidate" :apply (apply-of (setf restoring t) (error "candidate failed"))))
           (failure (handler-case (cordis:replace-component svc candidate)
                      (cordis:component-abandoned (e) (princ-to-string e)))))
      (multiple-value-bind (state why) (cordis:status "svc")
        (ok "S7A-4.3-replace-dirty-rollback an old apply failing in the rollback cascade is abandoned and reported"
            (and (stringp failure) (search "candidate failed" failure) (search "restored reapply failed" failure)
                 (eq state :failed) (search "restored reapply failed" (princ-to-string why))
                 (eq (cordis:value :r) :new) (null (cordis:parked))
                 (equal (events) '((:old :old) (:old :old) (:old :middle) (:old :new))))
            (format nil "replacement ~s; state ~s; stored ~a; parked ~d; events ~s"
                    failure state why (length (cordis:parked)) (events)))))))

(deftest "S7A-4.3-replace-dirty-cause"
  (with-runtime (:root '((:r :old)))
    (let* ((cause (make-condition 'simple-error :format-control "candidate reapply failed"))
           (svc (cordis:use (comp "svc")))
           (waiting (cordis:use (cordis:make-component :name "waiting" :inject '(:k) :abandon-on-error t
                                                     :apply (apply-of (error "waiting failed")))))
           (candidate (comp "candidate" :inject '(:r) :provide '(:k)
                            :apply (apply-of
                                     (when (eq (cordis:inject :r) :new) (error cause))
                                     (cordis:provide :k :candidate)
                                     (cordis:in-fiber (nil) (cordis:provide :r :new)))))
           (failure (handler-case (cordis:replace-component svc candidate)
                      (cordis:component-abandoned (e) e))))
      (ok "S7A-4.3-replace-dirty-cause a woken component keeps its own error and cannot steal the candidate error"
          (and failure (eq cause (cordis:component-abandoned-cause failure))
               (search "candidate reapply failed" (princ-to-string failure))
               (eq (cordis:status "svc") :active) (eq (cordis:status "waiting") :failed)
               (search "waiting failed" (princ-to-string (cordis:fiber-error waiting))))
          (format nil "reported ~a; candidate cause ~a; waiting cause ~a" failure cause (cordis:fiber-error waiting))))))

(deftest "S7A-4.3-replace-woken-error"
  (with-runtime ()
    (let* ((svc (cordis:use (comp "svc")))
           (waiting (cordis:use (cordis:make-component :name "waiting" :inject '(:k) :abandon-on-error t
                                                     :apply (apply-of (error "waiting failed")))))
           (new (comp "svc" :provide '(:k) :apply (apply-of (cordis:provide :k :new))))
           (result (handler-case (cordis:replace-component svc new)
                     (cordis:component-abandoned (e) e))))
      (ok "S7A-4.3-replace-woken-error a committed candidate does not report another component's failure"
          (and (eq result svc) (eq (cordis:value :k) :new) (eq (cordis:fiber-state waiting) :failed))
          (format nil "result ~a; waiting ~a" result waiting)))))

(deftest "S7A-4.3-replace-rollback-host"
  (with-runtime (:root '((:r :old)))
    (let* ((cause (make-condition 'simple-error :format-control "candidate failed"))
           (restore nil)
           (host (cordis:use (comp "host" :inject '(:r))))
           (old (comp "svc" :apply (apply-of (when restore (cordis:in-fiber (nil) (cordis:provide :r :new))))))
           (svc (cordis:in-fiber (host) (cordis:use old)))
           (failure (handler-case (cordis:replace-component svc (comp "candidate" :apply (apply-of (setf restore t) (error cause))))
                      (cordis:component-abandoned (e) e))))
      (ok "S7A-4.3-replace-rollback-host a host restart during rollback is reported with the original candidate condition"
          (and failure (eq cause (cordis:component-abandoned-cause failure))
               (search "candidate failed" (princ-to-string failure)) (search "left with its host" (princ-to-string failure))
               (not (cordis:find-fiber "svc")) (eq (cordis:status "host") :active))
          (format nil "reported ~a; child ~a" failure (cordis:find-fiber "svc"))))))

(deftest "S7A-4.3-replace-dirty-host"
  (with-runtime (:root '((:r :old)))
    (let* ((host (cordis:use (comp "host" :inject '(:r) :apply (apply-of (note (cordis:inject :r))))))
           (svc (cordis:in-fiber (host) (cordis:use (comp "svc"))))
           (candidate (comp "candidate" :apply (apply-of (cordis:in-fiber (nil) (cordis:provide :r :new)))))
           (failure (handler-case (cordis:replace-component svc candidate)
                      (cordis:cordis-error (e) (princ-to-string e)))))
      (ok "S7A-4.3-replace-dirty-host a normal dirty restart of the host settles and cannot commit a retired child"
          (and (stringp failure) (search "left with its host" failure)
               (eq (cordis:value :r) :new) (eq (cordis:fiber-state host) :active)
               (null (cordis:find-fiber "svc")) (null (cordis:parked)) (equal (events) '(:old :new)))
          (format nil "replacement ~s; host ~s; events ~s" failure host (events))))))

(deftest "S7A-4.3-replace-during-stop"
  (with-runtime ()
    (let* ((neighbor (cordis:use (comp "neighbor")))
           (old (comp "svc" :apply (apply-of (note :old)
                                             (cordis:effect (lambda () (lambda () (cordis:retire neighbor)))))))
           (new (comp "svc" :apply (apply-of (note :new))))
           (svc (cordis:use old)))
      (cordis:replace-component svc new)
      (ok "S7A-4.3-replace-during-stop reentrant retirement during release does not activate the old component again"
          (and (null (cordis:find-fiber "neighbor")) (equal (events) '(:old :new)))
          (format nil "events ~s" (events))))))

(deftest "S7A-4.3-replace-before-stop"
  (with-runtime ()
    (let* ((neighbor (cordis:use (comp "neighbor")))
           (svc (cordis:use (comp "svc" :provide '(:k) :apply (apply-of (cordis:provide :k :old)))))
           (late-component (comp "late" :inject '(:k) :apply (apply-of (note (cordis:inject :k)))))
           (late nil))
      (cordis:use (comp "dependent" :inject '(:k)
                        :apply (apply-of
                                 (cordis:effect
                                  (lambda ()
                                    (lambda ()
                                      (unless late
                                        (cordis:in-fiber (nil) (setf late (cordis:use late-component)))
                                        (cordis:retire neighbor))))))))
      (cordis:replace-component svc (comp "candidate" :provide '(:k) :apply (apply-of (cordis:provide :k :new))))
      (ok "S7A-4.3-replace-before-stop a dependent's inverse cannot start new readers of the outgoing version"
          (and late (eq (cordis:fiber-state late) :active) (null (cordis:find-fiber "neighbor"))
               (equal (events) '(:new)))
          (format nil "late reader saw ~s" (events))))))

(deftest "S7A-4.3-replace-after-rejoin"
  (with-runtime ()
    (hook-h)
    (let* ((before (cordis:make-component :name "before" :wrap (list (cons "h" (wrapper "before")))))
           (spec (list :id "before" :component before :config 0)))
      (cordis:apply-config (list spec))
      (let* ((prior (cordis:find-fiber "before"))
             (kept (cordis:use (cordis:make-component :name "kept" :wrap (list (cons "h" (wrapper "kept"))))))
             (svc (cordis:use (cordis:make-component :name "svc" :wrap (list (cons "h" (wrapper "old"))))))
             (during nil)
             (candidate (comp "candidate" :apply (apply-of
                                                   (cordis:apply-config (list (list :id "before" :component before :config 1)))
                                                   (setf during (mapcar #'first (cordis:chain-of "h")))
                                                   (error "candidate failed"))))
             (failure (handler-case (cordis:replace-component svc candidate)
                        (cordis:component-abandoned (e) e)))
             (order (mapcar #'first (cordis:chain-of "h"))))
        (ok "S7A-4.3-replace-after-rejoin a reconfigured predecessor keeps its place and a reserved old-only wrapper stays hidden"
            (and failure (not (eq (cordis:find-fiber "before") prior)) (eq kept (cordis:find-fiber "kept"))
                 (equal during '("before" "kept")) (equal order '("before" "kept" "svc")))
            (format nil "during ~s; after ~s" during order))))))

(deftest "S7A-4.3-replace-hidden-hook"
  (with-runtime ()
    (hook-h)
    (let* ((old (cordis:make-component :name "svc" :provide '(:k) :wrap (list (cons "h" (wrapper "old")))
                                       :apply (apply-of (cordis:provide :k :old))))
           (new (comp "svc" :provide '(:k) :apply (apply-of (cordis:provide :k :new))))
           (svc (cordis:use old))
           (observed nil)
           (reader (cordis:use (comp "reader" :inject '(:k) :apply (apply-of (setf observed (cordis:chain "h" "x")))))))
      (cordis:replace-component svc new)
      (ok "S7A-4.3-replace-hidden-hook a dependent starting on the candidate cannot invoke a reserved old-only wrapper"
          (and (eq (cordis:fiber-state reader) :active) (equal observed (cordis:chain "h" "x"))
               (not (search "old" observed)))
          (format nil "observed ~s; reader ~s" observed (cordis:fiber-state reader))))))

(deftest "S7A-4.3-replace-rollback-blocked"
  (with-runtime ()
    (let* ((source (cordis:use (comp "source" :provide '(:old-key) :apply (apply-of (cordis:provide :old-key 1)))))
           (svc (cordis:use (comp "svc" :inject '(:old-key))))
           (candidate (comp "candidate" :apply (apply-of (cordis:retire source) (error "candidate failed"))))
           (failure (handler-case (cordis:replace-component svc candidate)
                      (cordis:component-abandoned (e) (princ-to-string e)))))
      (ok "S7A-4.3-replace-rollback-blocked report what prevents the old component from recovering without reviving a retired provider"
          (and failure (search "candidate failed" failure) (search "OLD-KEY" failure :test #'char-equal)
               (eq (cordis:status "svc") :blocked) (null (cordis:find-fiber "source")) (null (cordis:parked)))
          (format nil "failure ~s; blocked ~s" failure (cordis:blocked))))))

(deftest "S7A-4.3-replace-uncommitted-key"
  (with-runtime ()
    (let* ((neighbor (cordis:use (comp "neighbor")))
           (old (comp "svc" :provide '(:k) :apply (apply-of (cordis:provide :k :old))))
           (svc (cordis:use old))
           (reader (cordis:use (comp "reader" :inject '(:k) :apply (apply-of (note (cordis:inject :k))))))
           (candidate (comp "candidate" :provide '(:k) :apply (apply-of
                                                               (cordis:provide :k :candidate)
                                                               (cordis:retire neighbor)
                                                               (error "candidate failed"))))
           (failure (handler-case (cordis:replace-component svc candidate)
                      (cordis:component-abandoned (e) e))))
      (ok "S7A-4.3-replace-uncommitted-key reentrant reconciliation cannot start consumers on an applying provider"
          (and failure (null (cordis:find-fiber "neighbor")) (eq (cordis:value :k) :old)
               (eq (cordis:in-fiber (reader) (cordis:inject :k)) :old)
               (equal (events) '(:old :old)))
          (format nil "failure ~a; reader saw ~s" failure (events))))))

(deftest "S7A-4.3-replace-hook-admission"
  (with-runtime ()
    (hook-h)
    (cordis:define-hook "g" #'identity)
    (let* ((old (cordis:make-component :name "old" :wrap (list (cons "h" (wrapper "old")))
                                       :apply (apply-of (undoable :old))))
           (svc (cordis:use old :id "svc")))
      (dolist (bad-hook '("missing" "g"))
        (let* ((candidate (cordis:make-component :name "new"
                                                 :wrap (list (cons "g" (wrapper "new"))
                                                             (cons bad-hook (wrapper "bad")))
                                                 :apply (apply-of (undoable :new))))
               (failure (handler-case (cordis:replace-component svc candidate)
                          (cordis:cordis-error (e) e))))
          (ok (format nil "S7A-4.3-replace-hook-admission refuses ~a before disturbing the old component"
                      (if (equal bad-hook "g") "a duplicate hook" "an unknown hook"))
              (and (if (equal bad-hook "g")
                       (and (typep failure 'cordis:cordis-error) (search "wraps a hook twice" (princ-to-string failure)))
                       (and (typep failure 'cordis:unknown-hook) (search "missing" (princ-to-string failure))))
                   (eq (cordis:find-fiber "svc") svc) (eq (cordis:fiber-state svc) :active)
                   (equal (events) '((:do :old)))
                   (equal (cordis:chain "h" "x") "old(default(x>old))")
                   (null (cordis:chain-of "g")) (equal (cordis:chain "g" "x") "x"))
              (format nil "failure ~a; events ~s" failure (events))))))))

(deftest "H3"
  (with-runtime ()
    (hook-h)
    (let* ((kept nil)
           (f (cordis:use (cordis:make-component :name "keeper"
                                                 :wrap (list (cons "h" (lambda (inner x) (setf kept inner) (funcall inner x))))))))
      (cordis:settle)
      (let* ((first (cordis:chain "h" "x"))
             (ended (handler-case (progn (funcall kept "late") :ran) (cordis:stale-inner (e) (cordis:stale-inner-reason e)))))
        (cordis:rebuild f)
        (cordis:settle)
        (let ((stale (handler-case (progn (funcall kept "later") :ran) (cordis:stale-inner (e) (cordis:stale-inner-reason e)))))
          (ok "H3 an inner called after its call ended is refused as ended; one kept from an earlier activation of its fiber, as stale"
              (and (equal first "default(x)") (eq ended :ended) (eq stale :stale))
              (format nil "~s ~s ~s" first ended stale)))))))

(deftest "H4"
  (with-runtime ()
    (hook-h)
    (flet ((refused (thunk) (handler-case (progn (funcall thunk) nil) (cordis:cordis-error (e) (list (type-of e) (princ-to-string e))))))
      (let ((unknown (refused (lambda () (cordis:use (wrapping "u" :hook "nope")))))
            (twice (refused (lambda () (cordis:use (cordis:make-component :name "t" :wrap (list (cons "h" (wrapper "t")) (cons "h" (wrapper "t2"))))))))
            (call (refused (lambda () (cordis:chain "nope" "x")))))
        (ok "H4 a component that wraps a hook nobody declared, or one hook twice, is refused before it loads; running an undeclared hook is an error"
            (and (eq (first unknown) 'cordis:unknown-hook) (search "nope" (second unknown))
                 (search "twice" (second twice)) (eq (first call) 'cordis:unknown-hook)
                 (null (cordis:fibers)) (null (cordis:chain-of "h")))
            (format nil "~s ~s ~s ~s" unknown twice call (cordis:fibers)))))))

(deftest "H5"
  (with-runtime ()
    (cordis:define-hook "who" (lambda (x) (list x (cordis:config :tag))))
    (cordis:use (cordis:make-component :name "w" :wrap (list (cons "who" (lambda (inner x) (list (cordis:config :tag) (funcall inner x))))))
                :config '(:tag :wrapper))
    (let ((caller (cordis:use (comp "caller") :config '(:tag :caller))))
      (cordis:settle)
      (let ((got (cordis:in-fiber (caller) (cordis:chain "who" 1))))
        (ok "H5 a wrapper runs as its own fiber, the default as the caller"
            (equal got '(:wrapper (1 :caller)))
            (format nil "~s" got))))))

(deftest "H6"
  (with-runtime ()
    (hook-h)
    (cordis:use (cordis:make-component
                 :name "loader"
                 :wrap (list (cons "h" (lambda (inner x)
                                         (unless (cordis:find-fiber "late")
                                           (cordis:in-fiber (nil) (cordis:use (wrapping "late")))
                                           (cordis:settle))
                                         (format nil "L(~a)" (funcall inner x)))))))
    (cordis:use (wrapping "b"))
    (cordis:settle)
    (let* ((during (cordis:chain "h" "x")) (after (cordis:chain "h" "x")))
      (ok "H6 a call runs the chain it found when it started: a wrapper loaded during the call runs from the next call on"
          (and (equal during "L(b(default(x>b)))") (equal after "L(b(late(default(x>b>late))))"))
          (format nil "~s ~s" during after)))))

(deftest "H7"
  (with-runtime ()
    (hook-h)
    (let ((path (put "wrap-file.lisp"
                     (format nil "(in-package #:cordis-sandbox)~%(cordis:component :wrap ((\"h\" . file-wrap)))~%(defun file-wrap (inner x) (format nil \"file(~~a)\" (funcall inner x)))~%"))))
      (cordis:apply-config (list (list :id "wrap-file" :file path)))
      (cordis:settle)
      (let ((got (cordis:chain "h" "x")))
        (cordis:apply-config '())
        (cordis:settle)
        (ok "H7 a component file names its wrappers in its header, functions its body defines; they leave with it"
            (and (equal got "file(default(x))") (equal (cordis:chain "h" "x") "default(x)") (not (sandbox-fbound "file-wrap")))
            (format nil "~s ~s" got (cordis:chain "h" "x")))))))

(deftest "H8"
  (with-runtime ()
    (let ((a (cordis:use (comp "a"))) (b (cordis:use (comp "b"))))
      (cordis:settle)
      (let* ((id (cordis:fiber-id a))
             (other-id (cordis:fiber-id b))
             (token (cordis:open-invocation id))
             (fields (cordis:encode-invocation-token token))
             (decoded (cordis:decode-invocation-token fields))
             (unissued (cordis:decode-invocation-token
                        (list :activation (getf fields :activation)
                              :call (1+ (getf fields :call))
                              :position (getf fields :position))))
             (other (cordis:open-invocation other-id)))
        (ok "H8 endpoint calls start on an empty snapshot and round-trip through their public fields"
            (and (= 0 (getf fields :call)) (= 1 (getf fields :position))
                 (equal fields (cordis:encode-invocation-token decoded))
                 (equal '(:resolved (:default)) (cordis:resolve-invocation id decoded))))
        (ok "H8 an unknown fiber has no call record, and wrong-fiber and unissued tokens keep the core outcomes"
            (and (null (cordis:open-invocation "unknown"))
                 (null (cordis:resolve-invocation "unknown" decoded))
                 (equal '(:stale) (cordis:resolve-invocation other-id decoded))
                 (equal '(:unissued) (cordis:resolve-invocation id unissued))))
        (cordis:end-invocation "unknown" decoded)
        (cordis:end-invocation other-id decoded)
        (cordis:end-invocation id unissued)
        (ok "H8 ending a wrong-fiber or unissued token leaves the calls intact and does not issue a call"
            (and (equal '(:resolved (:default)) (cordis:resolve-invocation other-id other))
                 (equal '(:resolved (:default)) (cordis:resolve-invocation id token))
                 (equal '(:unissued) (cordis:resolve-invocation id unissued))))
        (cordis:end-invocation id decoded)
        (cordis:end-invocation id decoded)
        (ok "H8 ending the decoded token ends the original call and is idempotent"
            (equal '(:ended) (cordis:resolve-invocation id token)))
        (cordis:rebuild a)
        (cordis:settle)
        (let ((current (cordis:open-invocation id)))
          (cordis:end-invocation id decoded)
          (ok "H8 rebuilding makes the old token stale and ending it leaves the new call open"
              (and (equal '(:stale) (cordis:resolve-invocation id token))
                   (equal '(:resolved (:default)) (cordis:resolve-invocation id current))))
          (cordis:end-invocation id current))
        (cordis:end-invocation other-id other)))))

(deftest "H10"
  (with-runtime ()
    (cordis:define-hook "h" (lambda (x) (list :default x (cordis:config :tag))))
    (let* ((saved nil)
           (remote (cordis:make-component
                    :name "remote" :remote t
                    :wrap (list (cons "h"
                                      (lambda (token x)
                                        (setf saved token)
                                        (let ((one nil) (two nil))
                                          (let ((thread (sb-thread:make-thread
                                                         (lambda ()
                                                           (setf one (cordis:next-invocation "remote" token x)
                                                                 two (cordis:next-invocation "remote" token :again))))))
                                            (sb-thread:join-thread thread))
                                          (list one two)))))))
           )
      (cordis:use remote)
      (cordis:settle)
      (let ((got (cordis:chain "h" :input)))
        (ok "H10 a remote wrapper gets a token and next-invocation works across threads repeatedly with the original caller"
            (and (equal got '((:default :input nil) (:default :again nil)))
                 (equal '(:ended) (cordis:resolve-invocation "remote" saved)))
            (format nil "~s" got))
        (ok "H10 a remote token cannot be reused after its wrapper returns"
            (handler-case (progn (cordis:next-invocation "remote" saved :late) nil)
              (cordis:stale-inner (e) (eq :ended (cordis:stale-inner-reason e))))
)))))

(deftest "H11"
  (with-runtime ()
    (let ((saved nil))
      (cordis:define-hook "h" #'identity)
      (cordis:use (cordis:make-component
                   :name "remote" :remote t
                   :wrap (list (cons "h" (lambda (token input)
                                           (declare (ignore input))
                                           (setf saved token)
                                           (error "wrapper failed"))))))
      (let ((failure (handler-case (progn (cordis:chain "h" nil) nil)
                       (error (c) (princ-to-string c)))))
        (ok "H11 a failing remote wrapper closes its invocation and releases its snapshot"
            (and failure (search "wrapper failed" failure)
                 (equal '(:ended) (cordis:resolve-invocation "remote" saved))
                 (zerop (hash-table-count (cordis::runtime-invocations (cordis::runtime))))))))))

(deftest "H9"
  (let* ((max (1- (expt 2 48)))
         (fields (list :position max :call max :activation max)))
    (ok "H9 invocation token fields can be reordered and reach the full wire range"
        (equal (list :activation max :call max :position max)
               (cordis:encode-invocation-token (cordis:decode-invocation-token fields)))))
  (dolist (fields (list '(:activation 0 :call 1)
                        '(:activation 0 :call 1 :position 2 :extra 0)
                        '(:activation 0 :call 1 :call 2)
                        '(:activation -1 :call 1 :position 2)
                        '(:activation 0 :call "1" :position 2)
                        (list :activation 0 :call 1 :position (expt 2 48))))
    (ok (format nil "H9 rejects invalid invocation token fields ~s" fields)
        (handler-case (progn (cordis:decode-invocation-token fields) nil)
          (error () t)))))

(defun hooks-case-file ()
  (with-open-file (in (merge-pathnames "test/cases/cordis-hooks.sexp" (asdf:system-source-directory "cl-cordis")))
    (let ((*read-eval* nil)) (read in))))

(defun z2-link (l) (if (eq (first l) :default) "default" (second l)))
(defun z2-triple (tok)
  (and tok (list (cl-cordis.core.hooks:activation-of tok) (cl-cordis.core.hooks:call-of tok) (cl-cordis.core.hooks:position-of tok))))
(defun z2-answer (r)
  (and r (if (eq (first r) :resolved)
             (list "resolved" (z2-link (second r)))
             (list (string-downcase (symbol-name (first r)))))))

(defun z2-run (ops)
  "Replay OPS on new chains: the first operation whose answer differs from bendcord's, with what came, or nil."
  (let ((c (cordis::make-chains)) (snaps (make-array 0 :adjustable t :fill-pointer 0)) (tokens (make-hash-table)))
    (flet ((token (ref) (if (consp ref) (apply #'cl-cordis.core.hooks::make-token (rest ref)) (gethash ref tokens))))
      (dolist (op ops nil)
        (multiple-value-bind (got want)
            (ecase (first op)
              (:add (destructuring-bind (hook id want) (rest op) (values (and (cordis::chains-add c hook id) t) want)))
              (:remove (cordis::chains-remove c (second op)) (values t t))
              (:rejoin (cordis::chains-rejoin c (second op) (third op)) (values t t))
              (:admits (destructuring-bind (id hooks replacing want) (rest op)
                         (values (and (cordis::chains-admits c id hooks replacing) t) want)))
              (:activate (cordis::chains-activate c (second op)) (values t t))
              (:snapshot (destructuring-bind (k hook active want) (rest op)
                           (let ((snap (cordis::chains-snapshot c hook (lambda (id) (member id active :test #'equal)))))
                             (values (and (= k (vector-push-extend snap snaps))
                                          (loop for i below 6 collect (z2-link (cordis::chains-step c snap i))))
                                     want))))
              (:open (destructuring-bind (j id k position want) (rest op)
                       (let ((tok (cordis::chains-open c id (aref snaps k) position)))
                         (when j (setf (gethash j tokens) tok))
                         (values (z2-triple tok) want))))
              (:resolve (destructuring-bind (id ref want) (rest op)
                          (values (z2-answer (cordis::chains-resolve c id (token ref))) want)))
              (:end (cordis::chains-end c (second op) (token (third op))) (values t t)))
          (unless (equal got want) (return (list op got))))))))

(deftest "Z2"
  (let* ((sequences (hooks-case-file))
         (bad (loop for s in sequences for d = (z2-run s) when d collect d)))
    (ok (format nil "Z2 the hook chains answer as bendcord's TypeScript shell on its core: ~d sequences, ~d operations"
                (length sequences) (reduce #'+ sequences :key #'length))
        (null bad)
        (format nil "~d differ; first: ~s" (length bad) (first bad)))))

(deftest "Z1"
  (let ((n 0) (bad '()))
    (dolist (c (case-file))
      (incf n)
      (let ((got (ecase (first c)
                   (:check (cordis::core-check (second c) (third c)))
                   (:plan (multiple-value-list (cordis::core-plan (second c) (third c))))
                   (:cascade (cordis::core-cascade (second c) (third c)))
                   (:undo (cordis::core-undo (second c)))))
            (want (ecase (first c)
                    (:check (fourth c))
                    (:plan (list (fourth c) (fifth c)))
                    ((:cascade :undo) (car (last c))))))
        (unless (equal got want) (push (list c got) bad))))
    (ok (format nil "Z1 check, plan, cascade and undo answer as bendcord's TypeScript shell on its cores, ~d cases" n)
        (and (> n 600) (null bad))
        (format nil "~d differ; first ~s" (length bad) (first (last bad))))))

;;; ---- a new image ----

(defun fresh ()
  "In a new image: load the list the checks ended E5 with, and write what the image holds."
  (cordis:start)
  (unwind-protect
       (progn
         (cordis:apply-config (with-open-file (in (concatenate 'string *dir* "final.specs")) (read in)))
         (cordis:settle)
         (write-lines "fresh.image" (cordis:image-lines (cordis:image :packages *packages*))))
    (cordis:stop))
  t)

(defun run-all ()
  (let ((only (sb-ext:posix-getenv "ONLY"))
        (threads (length (sb-thread:list-all-threads))))
    (dolist (test (reverse *tests*))
      (when (or (null only) (string= only "") (eql 0 (search only (car test))))
        (let* ((done (list nil))
               (watchdog (watch (car test) done)))
          (handler-case (funcall (cdr test))
            (error (e)
              (when (cordis:running-p) (ignore-errors (cordis:stop)))
              (ok (format nil "~a ended with an error" (car test)) nil (princ-to-string e))))
          (setf (car done) t)
          (sb-thread:join-thread watchdog :default nil))))
    (wait-for (lambda () (<= (length (sb-thread:list-all-threads)) threads)) 3)
    (ok "no check left a thread behind" (<= (length (sb-thread:list-all-threads)) threads)
        (format nil "~s" (mapcar #'sb-thread:thread-name (sb-thread:list-all-threads))))
    (format t "~%~d passed, ~d failed~%" *pass* *fail*)
    (zerop *fail*)))
