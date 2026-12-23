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
# shortcut: Ott lets the caller of Ev_beta pick a captured x, so require x fresh for the body; Ev_let and Ev_fix have the same gap and are left as generated
	perl -i -pe 'if (/^ \| (\w+)/) { $$r = $$1 } s/^(\s*\( forall (\w+) , \2 \\notin  L  -> )(eval .*open_t_wrt_t (\w+) \(t_var_f)/$$1$$2 \\notin fv_t $$4 -> $$3/ if $$r eq "Ev_beta"' $(BUILD_DIR)/out_pre.v
# LNgen 0.3.2 rejects `multiple` substitutions (Ott does not), so hide them from it
	grep -v '^ *multiple ' $(COQ_OTT) > $(BUILD_DIR)/syntax_lngen.ott
	lngen --coq $(BUILD_DIR)/out.v --coq-ott out_pre $(BUILD_DIR)/syntax_lngen.ott
# shortcut: LNgen 0.3.2 still emits close_* for {{ phantom }} subrules (v, vrcd); drop them until LNgen honours phantom
# close_{tau,tyrcd,TS}_wrt_tau are dropped too: syntax.ott defines them (generalise needs them in out_pre.v)
	perl -i -00 -ne 'print unless /^(Fixpoint|Definition|with) close_((v|vrcd)_|(tau|tyrcd|TS)_wrt_tau)/' $(BUILD_DIR)/out.v

clean:
	latexmk -c -outdir=$(BUILD_DIR) $(MAIN).tex

distclean:
	rm -rf $(BUILD_DIR)
