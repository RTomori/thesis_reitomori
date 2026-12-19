;; -*- lexical-binding: t; -*-

(TeX-add-style-hook
 "thesis"
 (lambda ()
   (TeX-add-to-alist 'LaTeX-provided-class-options
                     '(("jlreq" "uplatex" "dvipdfmx") ("jsarticle" "uplatex" "dvipdfmx" "twocolumn")))
   (TeX-add-to-alist 'LaTeX-provided-package-options
                     '(("textcomp" "") ("amsmath" "") ("amsthm" "") ("plautopatch" "") ("fontenc" "T1") ("style/thesis" "") ("array" "") ("etoolbox" "")))
   (TeX-run-style-hooks
    "latex2e"
    "sections/00_abstract"
    "sections/01_intro"
    "sections/03_declarative"
    "sections/04_algorithmic"
    "sections/05_conclusion"
    "sections/06_proofs"
    "plautopatch"
    "jsarticle"
    "jsarticle10"
    "fontenc"
    "style/thesis"
    "array"
    "etoolbox")
   (TeX-add-symbols
    '("ottprodline" 6)
    '("ottfirstprodline" 6)
    '("ottrulehead" 3))
   (LaTeX-add-bibliographies
    "references"))
 :latex)

