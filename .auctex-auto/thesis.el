;; -*- lexical-binding: t; -*-

(TeX-add-style-hook
 "thesis"
 (lambda ()
   (TeX-add-to-alist 'LaTeX-provided-class-options
                     '(("jlreq" "uplatex" "dvipdfmx") ("jsarticle" "uplatex" "dvipdfmx")))
   (TeX-add-to-alist 'LaTeX-provided-package-options
                     '(("textcomp" "") ("amsmath" "") ("amsthm" "") ("plautopatch" "") ("fontenc" "T1") ("style/thesis" "")))
   (TeX-run-style-hooks
    "latex2e"
    "sections/00_abstract"
    "sections/01_intro"
    "sections/02_prelim"
    "sections/03_algorithmic"
    "plautopatch"
    "jsarticle"
    "jsarticle10"
    "fontenc"
    "style/thesis")
   (LaTeX-add-bibliographies
    "references"))
 :latex)

