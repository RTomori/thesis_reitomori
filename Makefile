MAIN = thesis
OTTMAIN = syntax
BUILD_DIR = build
OTTDEF_DIR = ./defns
OTTMK = ott -i $(OTTDEF_DIR)/$(OTTMAIN).ott -o $(BUILD_DIR)/out.tex -tex_wrap false

.PHONY: all watch clean distclean

all: $(BUILD_DIR)/$(MAIN).pdf

$(BUILD_DIR)/$(MAIN).pdf: $(MAIN).tex
	@mkdir -p $(BUILD_DIR)
	$(OTTMK)
	latexmk $(MAIN).tex

watch:
	latexmk -pvc $(MAIN).tex

clean:
	latexmk -c -outdir=$(BUILD_DIR) $(MAIN).tex

distclean:
	rm -rf $(BUILD_DIR)
