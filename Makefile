MAIN = thesis
BUILD_DIR = build
OTTDEF_DIR = ./defns
LATEXMKRC_DIR = ./.latexmkrc
OTT_SRCS = $(sort $(wildcard $(OTTDEF_DIR)/*.ott))
OTTMK = ott $(addprefix -i ,$(OTT_SRCS)) -o $(BUILD_DIR)/out.tex -tex_wrap false

# the pdf is phony so make never skips it; latexmk -g then forces a full rebuild
.PHONY: all watch clean distclean $(BUILD_DIR)/$(MAIN).pdf

all: $(BUILD_DIR)/$(MAIN).pdf

$(BUILD_DIR)/$(MAIN).pdf:
	@mkdir -p $(BUILD_DIR)
	$(OTTMK)
	latexmk -g -r $(LATEXMKRC_DIR) $(MAIN).tex

watch:
	latexmk -pvc $(MAIN).tex

# shortcut: syntax.ott only (lngen takes one file; syntax_diadic.ott is WIP), concatenate the sources once it is fixed
COQ_OTT = $(OTTDEF_DIR)/syntax.ott

coq:
	@mkdir -p $(BUILD_DIR)
	ott -i $(COQ_OTT) -o $(BUILD_DIR)/out_pre.v -coq_lngen true
	lngen --coq $(BUILD_DIR)/out.v --coq-ott out_pre $(COQ_OTT)

clean:
	latexmk -c -outdir=$(BUILD_DIR) $(MAIN).tex

distclean:
	rm -rf $(BUILD_DIR)
