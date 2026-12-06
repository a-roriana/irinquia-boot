;;; irinquia-ts-mode.el --- Tree-sitter major mode for Irinquia -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Irinquia
;; Keywords: languages, tree-sitter, lisp
;; Package-Requires: ((emacs "29.1"))

;;; Commentary:
;;
;; Major mode for `.irq' Irinquia source files, backed by the Tree-sitter
;; grammar in `tree-sitter-irinquia/' and Emacs 29+'s built-in `treesit'.
;;
;; Setup in `init.el' (that is all):
;;
;;   (add-to-list 'load-path "/path/to/irinquia/lang/tree-sitter-irinquia/editors/emacs")
;;   (require 'irinquia-ts-mode)
;;
;; `require' registers `.irq' in `auto-mode-alist' and teaches `treesit' where
;; the compiled grammar lives (`irinquia-ts-grammar-dir', by default the
;; `tree-sitter/' directory next to this file).  The first time the mode is
;; used and the grammar library is missing (or older than `src/parser.c'), it
;; is compiled automatically with the C compiler found on `exec-path'.  You can
;; also run `M-x irinquia-ts-build-grammar' or `./build-grammar.sh'.
;;
;; Buffers that were already open when you `require' the mode keep their old
;; major mode: run `M-x irinquia-ts-mode' (or `revert-buffer') in them.
;;
;; Without a usable grammar (no C compiler, Emacs built without tree-sitter)
;; the mode still works: it falls back to regexp font-lock and Lisp
;; indentation instead of failing.

;;; Code:

(require 'treesit)
(require 'scheme)

(defgroup irinquia nil
  "Major mode for editing Irinquia source files."
  :group 'languages
  :prefix "irinquia-ts-")

(defconst irinquia-ts--this-dir
  (file-name-directory
   (or load-file-name buffer-file-name (expand-file-name default-directory)))
  "Directory containing this file.")

(defconst irinquia-ts--grammar-root
  (expand-file-name "../../" irinquia-ts--this-dir)
  "Root directory of `tree-sitter-irinquia'.")

(defcustom irinquia-ts-grammar-dir
  (expand-file-name "tree-sitter" irinquia-ts--this-dir)
  "Directory holding `libtree-sitter-irinquia'.
It is added to `treesit-extra-load-path' when this library is loaded."
  :type 'directory
  :group 'irinquia)

(defcustom irinquia-ts-auto-build t
  "Non-nil means compile the grammar on first use when it is missing or stale."
  :type 'boolean
  :group 'irinquia)

(defcustom irinquia-ts-indent-offset 4
  "Number of spaces for each indentation step in `irinquia-ts-mode'."
  :type 'integer
  :safe #'integerp
  :group 'irinquia)

;; Make `treesit' find the grammar even when it was never put in
;; ~/.emacs.d/tree-sitter (or `user-emacs-directory' is ~/.config/emacs).
(add-to-list 'treesit-extra-load-path irinquia-ts-grammar-dir)

(defvar irinquia-ts-mode-syntax-table
  (let ((st (make-syntax-table lisp-mode-syntax-table)))
    (modify-syntax-entry ?\[ "(]" st)
    (modify-syntax-entry ?\] ")[" st)
    (modify-syntax-entry ?: "_" st)
    (modify-syntax-entry ?# "' 14b" st)
    (modify-syntax-entry ?| "_ 23b" st)
    st)
  "Syntax table for `irinquia-ts-mode'.")

(defconst irinquia-ts--special-heads
  '("module" "import" "export" "define" "define-type" "define-sig" "define-alg"
    "extern" "with-alg" "with-alg*" "alg" "call/alg" "continue" "let" "letrec"
    "elim" "if" "when" "unless" "cond" "and" "or" "begin" "lambda" "fn" "->"
    "doto" "manual-proof" "project" ":" "set!" "match" "do" "else")
  "Heads of the special forms known to the grammar.")

;;; --- tree-sitter font-lock -------------------------------------------------

(defvar irinquia-ts--font-lock-settings
  (treesit-font-lock-rules
   :language 'irinquia
   :feature 'comment
   '((line_comment) @font-lock-comment-face
     (block_comment) @font-lock-comment-face
     (datum_comment) @font-lock-comment-face)

   :language 'irinquia
   :feature 'string
   '((string) @font-lock-string-face
     (character) @font-lock-string-face)

   :language 'irinquia
   :feature 'constant
   '((number) @font-lock-number-face
     (boolean) @font-lock-constant-face)

   :language 'irinquia
   :feature 'keyword
   '((keyword) @font-lock-builtin-face
     (special_head) @font-lock-keyword-face
     (operator) @font-lock-operator-face)

   :language 'irinquia
   :feature 'type
   '(((identifier) @font-lock-type-face
      (:match "^[A-Z]" @font-lock-type-face)))

   :language 'irinquia
   :feature 'function
   '((list :anchor (identifier) @font-lock-function-call-face)
     (bracket_list :anchor (identifier) @font-lock-function-call-face))

   :language 'irinquia
   :feature 'bracket
   '((list ["(" ")"] @font-lock-bracket-face)
     (bracket_list ["[" "]"] @font-lock-bracket-face)
     (special_form ["(" ")"] @font-lock-bracket-face)
     (quote "'" @font-lock-misc-punctuation-face)))
  "Tree-sitter font-lock settings for `irinquia-ts-mode'.")

;;; --- regexp fallback (no grammar available) --------------------------------

(defvar irinquia-ts--fallback-font-lock-keywords
  `((,(concat "(\\(" (regexp-opt irinquia-ts--special-heads) "\\)\\_>")
     1 font-lock-keyword-face)
    ("#:[A-Za-z][-A-Za-z0-9?!*+<>=&%$^/]*" 0 font-lock-builtin-face)
    ("\\_<#[tf]\\_>" 0 font-lock-constant-face)
    ("\\_<-?[0-9]+\\(?:\\.[0-9]+\\)?\\_>" 0 font-lock-constant-face)
    ("\\_<[A-Z][A-Za-z0-9_]*\\_>" 0 font-lock-type-face)
    ("(\\([[:alpha:]_][^ \t\n()]*\\)" 1 font-lock-function-name-face))
  "Regexp font-lock used when the tree-sitter grammar is unavailable.")

;;; --- indentation -----------------------------------------------------------

(defvar irinquia-ts--indent-rules
  `((irinquia
     ((node-is ")") parent-bol 0)
     ((node-is "]") parent-bol 0)
     ((parent-is "source_file") column-0 0)
     ((parent-is "special_form") parent-bol irinquia-ts-indent-offset)
     ((parent-is "list") parent-bol irinquia-ts-indent-offset)
     ((parent-is "bracket_list") parent-bol irinquia-ts-indent-offset)
     (no-node parent-bol 0)))
  "Tree-sitter indentation rules for `irinquia-ts-mode'.")

;; Fallback Lisp indentation when the tree-sitter grammar is unavailable.
(dolist (spec '((module . 1) (define-type . 1) (define-sig . 1) (define-alg . 1)
                (extern . 1) (with-alg . 1) (with-alg\* . 1) (call/alg . 1)
                (alg . 1) (elim . 1) (fn . 1) (doto . 1) (manual-proof . 1)
                (project . 1) (match . 1)))
  (unless (get (car spec) 'scheme-indent-function)
    (put (car spec) 'scheme-indent-function (cdr spec))))

;;; --- grammar build ---------------------------------------------------------

(defun irinquia-ts--library-file (&optional dir)
  "Return the grammar library path inside DIR (default `irinquia-ts-grammar-dir')."
  (expand-file-name
   (concat "libtree-sitter-irinquia."
           (cond ((eq system-type 'darwin) "dylib")
                 ((memq system-type '(windows-nt cygwin ms-dos)) "dll")
                 (t "so")))
   (or dir irinquia-ts-grammar-dir)))

(defun irinquia-ts--parser-c ()
  "Return the path of the generated `parser.c'."
  (expand-file-name "src/parser.c" irinquia-ts--grammar-root))

;;;###autoload
(defun irinquia-ts-build-grammar (&optional out-dir)
  "Compile `libtree-sitter-irinquia' into OUT-DIR.
OUT-DIR defaults to `irinquia-ts-grammar-dir'."
  (interactive)
  (let* ((dir (expand-file-name (or out-dir irinquia-ts-grammar-dir)))
         (src-dir (expand-file-name "src" irinquia-ts--grammar-root))
         (sources (directory-files src-dir t "\\.c\\'"))
         (out-lib (irinquia-ts--library-file dir))
         (cc (or (executable-find "cc") (executable-find "gcc")
                 (executable-find "clang")
                 (user-error "No C compiler (cc/gcc/clang) found on `exec-path'")))
         (buf (get-buffer-create "*irinquia-ts-build*")))
    (unless (file-exists-p (irinquia-ts--parser-c))
      (user-error "Missing %s; run `tree-sitter generate' first"
                  (irinquia-ts--parser-c)))
    (make-directory dir t)
    (with-current-buffer buf (erase-buffer))
    (let ((status (apply #'call-process cc nil buf t
                         "-shared" "-fPIC" "-O2" (concat "-I" src-dir)
                         (append sources (list "-o" out-lib)))))
      (unless (eq status 0)
        (pop-to-buffer buf)
        (error "Failed to compile %s (exit %s)" out-lib status))
      (add-to-list 'treesit-extra-load-path dir)
      (message "Built %s" out-lib)
      out-lib)))

(defvar irinquia-ts--build-checked nil
  "Non-nil once the grammar's freshness was checked in this session.")

(defun irinquia-ts--grammar-stale-p ()
  "Non-nil when the grammar library is missing or older than `parser.c'."
  (let ((lib (irinquia-ts--library-file)))
    (or (not (file-exists-p lib))
        (and (file-exists-p (irinquia-ts--parser-c))
             (file-newer-than-file-p (irinquia-ts--parser-c) lib)))))

(defun irinquia-ts--ensure-grammar ()
  "Return non-nil when the `irinquia' grammar is usable.
Builds it on first use when `irinquia-ts-auto-build' allows."
  (when (and (fboundp 'treesit-available-p) (treesit-available-p))
    (add-to-list 'treesit-extra-load-path irinquia-ts-grammar-dir)
    (unless irinquia-ts--build-checked
      (setq irinquia-ts--build-checked t)
      (when (and irinquia-ts-auto-build
                 (irinquia-ts--grammar-stale-p))
        (condition-case err
            (irinquia-ts-build-grammar)
          (error (message "irinquia-ts-mode: cannot build grammar: %s"
                          (error-message-string err))))))
    (treesit-language-available-p 'irinquia)))

;;; --- the mode --------------------------------------------------------------

;;;###autoload
(define-derived-mode irinquia-ts-mode prog-mode "Irinquia"
  "Major mode for Irinquia source files using Tree-sitter."
  :syntax-table irinquia-ts-mode-syntax-table
  (setq-local comment-start "; ")
  (setq-local comment-end "")
  (setq-local comment-start-skip ";+[ \t]*")
  (setq-local comment-add 1)
  (setq-local parse-sexp-ignore-comments t)
  (setq-local indent-tabs-mode nil)
  (setq-local tab-width irinquia-ts-indent-offset)
  (setq-local lisp-body-indent irinquia-ts-indent-offset)
  (if (irinquia-ts--ensure-grammar)
      (progn
        (treesit-parser-create 'irinquia)
        (setq-local treesit-font-lock-settings irinquia-ts--font-lock-settings)
        (setq-local treesit-font-lock-feature-list
                    '((comment string)
                      (keyword type constant)
                      (function bracket)))
        (setq-local treesit-simple-indent-rules irinquia-ts--indent-rules)
        (treesit-major-mode-setup))
    (setq-local indent-line-function #'lisp-indent-line)
    (setq-local lisp-indent-function #'scheme-indent-function)
    (message "irinquia-ts-mode: tree-sitter grammar unavailable, using regexp \
font-lock (M-x irinquia-ts-build-grammar, then M-x irinquia-ts-mode)")
    (setq-local font-lock-defaults
                '(irinquia-ts--fallback-font-lock-keywords nil nil))))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.irq\\'" . irinquia-ts-mode))

(provide 'irinquia-ts-mode)
;;; irinquia-ts-mode.el ends here
