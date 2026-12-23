Require Import Coq.Arith.Wf_nat.
Require Import Coq.Logic.FunctionalExtensionality.
Require Import Coq.Program.Equality.

Require Export Metalib.Metatheory.
Require Export Metalib.LibLNgen.

Require Export out_pre.

Local Set Warnings "-non-recursive". 

(** NOTE: Auxiliary theorems are hidden in generated documentation.
    In general, there is a [_rec] version of every lemma involving
    [open] and [close]. *)

(* *********************************************************************** *)
(** * Induction principles for nonterminals *)

Scheme tau_ind' := Induction for tau Sort Prop
  with tyrcd_ind' := Induction for tyrcd Sort Prop.

Combined Scheme tau_tyrcd_mutind from tau_ind',tyrcd_ind'.

Scheme tau_rec' := Induction for tau Sort Set
  with tyrcd_rec' := Induction for tyrcd Sort Set.

Combined Scheme tau_tyrcd_mutrec from tau_rec',tyrcd_rec'.

Scheme D_ind' := Induction for D Sort Prop.

Combined Scheme D_mutind from D_ind'.

Scheme D_rec' := Induction for D Sort Set.

Combined Scheme D_mutrec from D_rec'.

Scheme TS_ind' := Induction for TS Sort Prop.

Combined Scheme TS_mutind from TS_ind'.

Scheme TS_rec' := Induction for TS Sort Set.

Combined Scheme TS_mutrec from TS_rec'.

Scheme G_ind' := Induction for G Sort Prop.

Combined Scheme G_mutind from G_ind'.

Scheme G_rec' := Induction for G Sort Set.

Combined Scheme G_mutrec from G_rec'.

Scheme H_ind' := Induction for H Sort Prop.

Combined Scheme H_mutind from H_ind'.

Scheme H_rec' := Induction for H Sort Set.

Combined Scheme H_mutrec from H_rec'.

Scheme P_ind' := Induction for P Sort Prop
  with N_ind' := Induction for N Sort Prop
  with prcd_ind' := Induction for prcd Sort Prop
  with nrcd_ind' := Induction for nrcd Sort Prop.

Combined Scheme P_N_prcd_nrcd_mutind from P_ind',N_ind',prcd_ind',nrcd_ind'.

Scheme P_rec' := Induction for P Sort Set
  with N_rec' := Induction for N Sort Set
  with prcd_rec' := Induction for prcd Sort Set
  with nrcd_rec' := Induction for nrcd Sort Set.

Combined Scheme P_N_prcd_nrcd_mutrec from P_rec',N_rec',prcd_rec',nrcd_rec'.

Scheme Hp_ind' := Induction for Hp Sort Prop.

Combined Scheme Hp_mutind from Hp_ind'.

Scheme Hp_rec' := Induction for Hp Sort Set.

Combined Scheme Hp_mutrec from Hp_rec'.

Scheme c_ind' := Induction for c Sort Prop.

Combined Scheme c_mutind from c_ind'.

Scheme c_rec' := Induction for c Sort Set.

Combined Scheme c_mutrec from c_rec'.

Scheme t_ind' := Induction for t Sort Prop
  with tmrcd_ind' := Induction for tmrcd Sort Prop.

Combined Scheme t_tmrcd_mutind from t_ind',tmrcd_ind'.

Scheme t_rec' := Induction for t Sort Set
  with tmrcd_rec' := Induction for tmrcd Sort Set.

Combined Scheme t_tmrcd_mutrec from t_rec',tmrcd_rec'.

Scheme K_ind' := Induction for K Sort Prop.

Combined Scheme K_mutind from K_ind'.

Scheme K_rec' := Induction for K Sort Set.

Combined Scheme K_mutrec from K_rec'.

Scheme Krcd_ind' := Induction for Krcd Sort Prop.

Combined Scheme Krcd_mutind from Krcd_ind'.

Scheme Krcd_rec' := Induction for Krcd Sort Set.

Combined Scheme Krcd_mutrec from Krcd_rec'.

Scheme Tau_ind' := Induction for Tau Sort Prop.

Combined Scheme Tau_mutind from Tau_ind'.

Scheme Tau_rec' := Induction for Tau Sort Set.

Combined Scheme Tau_mutrec from Tau_rec'.

Scheme PI_ind' := Induction for PI Sort Prop.

Combined Scheme PI_mutind from PI_ind'.

Scheme PI_rec' := Induction for PI Sort Set.

Combined Scheme PI_mutrec from PI_rec'.

Scheme field_name_ind' := Induction for field_name Sort Prop.

Combined Scheme field_name_mutind from field_name_ind'.

Scheme field_name_rec' := Induction for field_name Sort Set.

Combined Scheme field_name_mutrec from field_name_rec'.

Scheme s_ind' := Induction for s Sort Prop.

Combined Scheme s_mutind from s_ind'.

Scheme s_rec' := Induction for s Sort Set.

Combined Scheme s_mutrec from s_rec'.

(* *********************************************************************** *)
(** * Close *)

Fixpoint close_D_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (D1 : D) {struct D1} : D :=
  match D1 with
    | mctx_empty => mctx_empty
    | mctx_cons D2 x1 tau1 => mctx_cons (close_D_wrt_tau_rec n1 alpha1 D2) x1 (close_tau_wrt_tau_rec n1 alpha1 tau1)
  end.

Definition close_D_wrt_tau alpha1 D1 := close_D_wrt_tau_rec 0 alpha1 D1.

Fixpoint close_G_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (G1 : G) {struct G1} : G :=
  match G1 with
    | ctx_empty => ctx_empty
    | ctx_cons G2 x1 sigma1 => ctx_cons (close_G_wrt_tau_rec n1 alpha1 G2) x1 (close_TS_wrt_tau_rec n1 alpha1 sigma1)
  end.

Definition close_G_wrt_tau alpha1 G1 := close_G_wrt_tau_rec 0 alpha1 G1.

Fixpoint close_H_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (H1 : H) {struct H1} : H :=
  match H1 with
    | Hyp_empty => Hyp_empty
    | Hyp_cons H2 tau1 tau2 => Hyp_cons (close_H_wrt_tau_rec n1 alpha1 H2) (close_tau_wrt_tau_rec n1 alpha1 tau1) (close_tau_wrt_tau_rec n1 alpha1 tau2)
  end.

Definition close_H_wrt_tau alpha1 H1 := close_H_wrt_tau_rec 0 alpha1 H1.

Fixpoint close_t_wrt_t_rec (n1 : nat) (x1 : termvar) (t1 : t) {struct t1} : t :=
  match t1 with
    | t_const c1 => t_const c1
    | t_var_f x2 => if (x1 == x2) then (t_var_b n1) else (t_var_f x2)
    | t_var_b n2 => if (lt_ge_dec n2 n1) then (t_var_b n2) else (t_var_b (S n2))
    | t_prod t2 t3 => t_prod (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec n1 x1 t3)
    | t_rcd tmrcd1 => t_rcd (close_tmrcd_wrt_t_rec n1 x1 tmrcd1)
    | t_inl t2 => t_inl (close_t_wrt_t_rec n1 x1 t2)
    | t_inr t2 => t_inr (close_t_wrt_t_rec n1 x1 t2)
    | t_fst t2 => t_fst (close_t_wrt_t_rec n1 x1 t2)
    | t_snd t2 => t_snd (close_t_wrt_t_rec n1 x1 t2)
    | t_ann t2 tau1 => t_ann (close_t_wrt_t_rec n1 x1 t2) tau1
    | t_proj t2 l1 => t_proj (close_t_wrt_t_rec n1 x1 t2) l1
    | t_apply t2 t3 => t_apply (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec n1 x1 t3)
    | t_function t2 => t_function (close_t_wrt_t_rec (S n1) x1 t2)
    | t_genrec t2 => t_genrec (close_t_wrt_t_rec (S n1) x1 t2)
    | t_let t2 t3 => t_let (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec (S n1) x1 t3)
    | t_ifc t2 t3 t4 => t_ifc (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec n1 x1 t3) (close_t_wrt_t_rec n1 x1 t4)
    | t_fold t2 => t_fold (close_t_wrt_t_rec n1 x1 t2)
    | t_unfold t2 => t_unfold (close_t_wrt_t_rec n1 x1 t2)
    | t_case t2 t3 t4 => t_case (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec n1 x1 t3) (close_t_wrt_t_rec n1 x1 t4)
  end

with close_tmrcd_wrt_t_rec (n1 : nat) (x1 : termvar) (tmrcd1 : tmrcd) {struct tmrcd1} : tmrcd :=
  match tmrcd1 with
    | tmrcd_tmrcd_nil => tmrcd_tmrcd_nil
    | tmrcd_tmrcd_cons l1 t1 tmrcd2 => tmrcd_tmrcd_cons l1 (close_t_wrt_t_rec n1 x1 t1) (close_tmrcd_wrt_t_rec n1 x1 tmrcd2)
  end.

Fixpoint close_t_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (t1 : t) {struct t1} : t :=
  match t1 with
    | t_const c1 => t_const c1
    | t_var_f x1 => t_var_f x1
    | t_var_b n2 => t_var_b n2
    | t_prod t2 t3 => t_prod (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3)
    | t_rcd tmrcd1 => t_rcd (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1)
    | t_inl t2 => t_inl (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_inr t2 => t_inr (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_fst t2 => t_fst (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_snd t2 => t_snd (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_ann t2 tau1 => t_ann (close_t_wrt_tau_rec n1 alpha1 t2) (close_tau_wrt_tau_rec n1 alpha1 tau1)
    | t_proj t2 l1 => t_proj (close_t_wrt_tau_rec n1 alpha1 t2) l1
    | t_apply t2 t3 => t_apply (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3)
    | t_function t2 => t_function (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_genrec t2 => t_genrec (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_let t2 t3 => t_let (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3)
    | t_ifc t2 t3 t4 => t_ifc (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3) (close_t_wrt_tau_rec n1 alpha1 t4)
    | t_fold t2 => t_fold (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_unfold t2 => t_unfold (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_case t2 t3 t4 => t_case (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3) (close_t_wrt_tau_rec n1 alpha1 t4)
  end

with close_tmrcd_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (tmrcd1 : tmrcd) {struct tmrcd1} : tmrcd :=
  match tmrcd1 with
    | tmrcd_tmrcd_nil => tmrcd_tmrcd_nil
    | tmrcd_tmrcd_cons l1 t1 tmrcd2 => tmrcd_tmrcd_cons l1 (close_t_wrt_tau_rec n1 alpha1 t1) (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd2)
  end.

Definition close_t_wrt_t x1 t1 := close_t_wrt_t_rec 0 x1 t1.

Definition close_tmrcd_wrt_t x1 tmrcd1 := close_tmrcd_wrt_t_rec 0 x1 tmrcd1.

Definition close_t_wrt_tau alpha1 t1 := close_t_wrt_tau_rec 0 alpha1 t1.

Definition close_tmrcd_wrt_tau alpha1 tmrcd1 := close_tmrcd_wrt_tau_rec 0 alpha1 tmrcd1.

Fixpoint close_K_wrt_t_rec (n1 : nat) (x1 : termvar) (K1 : K) {struct K1} : K :=
  match K1 with
    | K_AppL t1 => K_AppL (close_t_wrt_t_rec n1 x1 t1)
    | K_AppR t1 => K_AppR (close_t_wrt_t_rec n1 x1 t1)
    | K_Cond t1 t2 => K_Cond (close_t_wrt_t_rec n1 x1 t1) (close_t_wrt_t_rec n1 x1 t2)
    | K_Pair1 t1 => K_Pair1 (close_t_wrt_t_rec n1 x1 t1)
    | K_Pair2 t1 => K_Pair2 (close_t_wrt_t_rec n1 x1 t1)
    | K_Fst => K_Fst
    | K_Snd => K_Snd
    | K_Inl => K_Inl
    | K_Inr => K_Inr
    | K_Proj l1 => K_Proj l1
    | K_Fold => K_Fold
    | K_Unfold => K_Unfold
    | K_Case t1 t2 => K_Case (close_t_wrt_t_rec n1 x1 t1) (close_t_wrt_t_rec n1 x1 t2)
  end.

Fixpoint close_K_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (K1 : K) {struct K1} : K :=
  match K1 with
    | K_AppL t1 => K_AppL (close_t_wrt_tau_rec n1 alpha1 t1)
    | K_AppR t1 => K_AppR (close_t_wrt_tau_rec n1 alpha1 t1)
    | K_Cond t1 t2 => K_Cond (close_t_wrt_tau_rec n1 alpha1 t1) (close_t_wrt_tau_rec n1 alpha1 t2)
    | K_Pair1 t1 => K_Pair1 (close_t_wrt_tau_rec n1 alpha1 t1)
    | K_Pair2 t1 => K_Pair2 (close_t_wrt_tau_rec n1 alpha1 t1)
    | K_Fst => K_Fst
    | K_Snd => K_Snd
    | K_Inl => K_Inl
    | K_Inr => K_Inr
    | K_Proj l1 => K_Proj l1
    | K_Fold => K_Fold
    | K_Unfold => K_Unfold
    | K_Case t1 t2 => K_Case (close_t_wrt_tau_rec n1 alpha1 t1) (close_t_wrt_tau_rec n1 alpha1 t2)
  end.

Definition close_K_wrt_t x1 K1 := close_K_wrt_t_rec 0 x1 K1.

Definition close_K_wrt_tau alpha1 K1 := close_K_wrt_tau_rec 0 alpha1 K1.

Fixpoint close_Krcd_wrt_t_rec (n1 : nat) (x1 : termvar) (Krcd1 : Krcd) {struct Krcd1} : Krcd :=
  match Krcd1 with
    | Krcd_Rcd1 l1 tmrcd1 => Krcd_Rcd1 l1 (close_tmrcd_wrt_t_rec n1 x1 tmrcd1)
    | Krcd_Rcd2 l1 t1 => Krcd_Rcd2 l1 (close_t_wrt_t_rec n1 x1 t1)
  end.

Fixpoint close_Krcd_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (Krcd1 : Krcd) {struct Krcd1} : Krcd :=
  match Krcd1 with
    | Krcd_Rcd1 l1 tmrcd1 => Krcd_Rcd1 l1 (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1)
    | Krcd_Rcd2 l1 t1 => Krcd_Rcd2 l1 (close_t_wrt_tau_rec n1 alpha1 t1)
  end.

Definition close_Krcd_wrt_t x1 Krcd1 := close_Krcd_wrt_t_rec 0 x1 Krcd1.

Definition close_Krcd_wrt_tau alpha1 Krcd1 := close_Krcd_wrt_tau_rec 0 alpha1 Krcd1.

Fixpoint close_Tau_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (Tau1 : Tau) {struct Tau1} : Tau :=
  match Tau1 with
    | typ_typ D1 tau1 => typ_typ (close_D_wrt_tau_rec n1 alpha1 D1) (close_tau_wrt_tau_rec n1 alpha1 tau1)
  end.

Definition close_Tau_wrt_tau alpha1 Tau1 := close_Tau_wrt_tau_rec 0 alpha1 Tau1.

Fixpoint close_PI_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (PI1 : PI) {struct PI1} : PI :=
  match PI1 with
    | pctx_empty => pctx_empty
    | pctx_cons PI2 x1 Tau1 => pctx_cons (close_PI_wrt_tau_rec n1 alpha1 PI2) x1 (close_Tau_wrt_tau_rec n1 alpha1 Tau1)
  end.

Definition close_PI_wrt_tau alpha1 PI1 := close_PI_wrt_tau_rec 0 alpha1 PI1.

(* *********************************************************************** *)
(** * Size *)

Fixpoint size_tau (tau1 : tau) {struct tau1} : nat :=
  match tau1 with
    | tau_arr tau2 tau3 => 1 + (size_tau tau2) + (size_tau tau3)
    | tau_bool => 1
    | tau_int => 1
    | tau_unit => 1
    | tau_var_f alpha1 => 1
    | tau_var_b n1 => 1
    | tau_pair tau2 tau3 => 1 + (size_tau tau2) + (size_tau tau3)
    | tau_meet tau2 tau3 => 1 + (size_tau tau2) + (size_tau tau3)
    | tau_join tau2 tau3 => 1 + (size_tau tau2) + (size_tau tau3)
    | tau_fix tau2 => 1 + (size_tau tau2)
    | tau_rcd tyrcd1 => 1 + (size_tyrcd tyrcd1)
    | tau_sum tau2 tau3 => 1 + (size_tau tau2) + (size_tau tau3)
  end

with size_tyrcd (tyrcd1 : tyrcd) {struct tyrcd1} : nat :=
  match tyrcd1 with
    | tyrcd_tyrcd_nil => 1
    | tyrcd_tyrcd_cons l1 tau1 tyrcd2 => 1 + (size_tau tau1) + (size_tyrcd tyrcd2)
  end.

Fixpoint size_D (D1 : D) {struct D1} : nat :=
  match D1 with
    | mctx_empty => 1
    | mctx_cons D2 x1 tau1 => 1 + (size_D D2) + (size_tau tau1)
  end.

Fixpoint size_TS (TS1 : TS) {struct TS1} : nat :=
  match TS1 with
    | TS_monotype tau1 => 1 + (size_tau tau1)
    | TS_polytype sigma1 => 1 + (size_TS sigma1)
  end.

Fixpoint size_G (G1 : G) {struct G1} : nat :=
  match G1 with
    | ctx_empty => 1
    | ctx_cons G2 x1 sigma1 => 1 + (size_G G2) + (size_TS sigma1)
  end.

Fixpoint size_H (H1 : H) {struct H1} : nat :=
  match H1 with
    | Hyp_empty => 1
    | Hyp_cons H2 tau1 tau2 => 1 + (size_H H2) + (size_tau tau1) + (size_tau tau2)
  end.

Fixpoint size_P (P1 : P) {struct P1} : nat :=
  match P1 with
    | P_var beta1 => 1
    | P_int => 1
    | P_bool => 1
    | P_unit => 1
    | P_union P2 P3 => 1 + (size_P P2) + (size_P P3)
    | P_pair P2 P3 => 1 + (size_P P2) + (size_P P3)
    | P_rcd prcd1 => 1 + (size_prcd prcd1)
    | P_sum P2 P3 => 1 + (size_P P2) + (size_P P3)
    | P_arr N1 P2 => 1 + (size_N N1) + (size_P P2)
    | P_fix beta1 P2 => 1 + (size_P P2)
    | P_upshift N1 => 1 + (size_N N1)
  end

with size_N (N1 : N) {struct N1} : nat :=
  match N1 with
    | N_var beta1 => 1
    | N_int => 1
    | N_bool => 1
    | N_unit => 1
    | N_inter N2 N3 => 1 + (size_N N2) + (size_N N3)
    | N_pair N2 N3 => 1 + (size_N N2) + (size_N N3)
    | N_rcd nrcd1 => 1 + (size_nrcd nrcd1)
    | N_sum N2 N3 => 1 + (size_N N2) + (size_N N3)
    | N_arr P1 N2 => 1 + (size_P P1) + (size_N N2)
    | N_fix beta1 N2 => 1 + (size_N N2)
    | N_downshift P1 => 1 + (size_P P1)
  end

with size_prcd (prcd1 : prcd) {struct prcd1} : nat :=
  match prcd1 with
    | prcd_prcd_nil => 1
    | prcd_prcd_cons l1 P1 prcd2 => 1 + (size_P P1) + (size_prcd prcd2)
  end

with size_nrcd (nrcd1 : nrcd) {struct nrcd1} : nat :=
  match nrcd1 with
    | nrcd_nrcd_nil => 1
    | nrcd_nrcd_cons l1 N1 nrcd2 => 1 + (size_N N1) + (size_nrcd nrcd2)
  end.

Fixpoint size_Hp (Hp1 : Hp) {struct Hp1} : nat :=
  match Hp1 with
    | Hp_empty => 1
    | Hp_cons_pos Hp2 N1 P1 => 1 + (size_Hp Hp2) + (size_N N1) + (size_P P1)
    | Hp_cons_neg Hp2 P1 N1 => 1 + (size_Hp Hp2) + (size_P P1) + (size_N N1)
  end.

Fixpoint size_c (c1 : c) {struct c1} : nat :=
  match c1 with
    | c_int n1 => 1
    | c_true => 1
    | c_false => 1
    | c_unit => 1
    | c_iszero => 1
    | c_succ => 1
    | c_pred => 1
    | c_not => 1
    | c_and => 1
    | c_or => 1
  end.

Fixpoint size_t (t1 : t) {struct t1} : nat :=
  match t1 with
    | t_const c1 => 1 + (size_c c1)
    | t_var_f x1 => 1
    | t_var_b n1 => 1
    | t_prod t2 t3 => 1 + (size_t t2) + (size_t t3)
    | t_rcd tmrcd1 => 1 + (size_tmrcd tmrcd1)
    | t_inl t2 => 1 + (size_t t2)
    | t_inr t2 => 1 + (size_t t2)
    | t_fst t2 => 1 + (size_t t2)
    | t_snd t2 => 1 + (size_t t2)
    | t_ann t2 tau1 => 1 + (size_t t2) + (size_tau tau1)
    | t_proj t2 l1 => 1 + (size_t t2)
    | t_apply t2 t3 => 1 + (size_t t2) + (size_t t3)
    | t_function t2 => 1 + (size_t t2)
    | t_genrec t2 => 1 + (size_t t2)
    | t_let t2 t3 => 1 + (size_t t2) + (size_t t3)
    | t_ifc t2 t3 t4 => 1 + (size_t t2) + (size_t t3) + (size_t t4)
    | t_fold t2 => 1 + (size_t t2)
    | t_unfold t2 => 1 + (size_t t2)
    | t_case t2 t3 t4 => 1 + (size_t t2) + (size_t t3) + (size_t t4)
  end

with size_tmrcd (tmrcd1 : tmrcd) {struct tmrcd1} : nat :=
  match tmrcd1 with
    | tmrcd_tmrcd_nil => 1
    | tmrcd_tmrcd_cons l1 t1 tmrcd2 => 1 + (size_t t1) + (size_tmrcd tmrcd2)
  end.

Fixpoint size_K (K1 : K) {struct K1} : nat :=
  match K1 with
    | K_AppL t1 => 1 + (size_t t1)
    | K_AppR t1 => 1 + (size_t t1)
    | K_Cond t1 t2 => 1 + (size_t t1) + (size_t t2)
    | K_Pair1 t1 => 1 + (size_t t1)
    | K_Pair2 t1 => 1 + (size_t t1)
    | K_Fst => 1
    | K_Snd => 1
    | K_Inl => 1
    | K_Inr => 1
    | K_Proj l1 => 1
    | K_Fold => 1
    | K_Unfold => 1
    | K_Case t1 t2 => 1 + (size_t t1) + (size_t t2)
  end.

Fixpoint size_Krcd (Krcd1 : Krcd) {struct Krcd1} : nat :=
  match Krcd1 with
    | Krcd_Rcd1 l1 tmrcd1 => 1 + (size_tmrcd tmrcd1)
    | Krcd_Rcd2 l1 t1 => 1 + (size_t t1)
  end.

Fixpoint size_Tau (Tau1 : Tau) {struct Tau1} : nat :=
  match Tau1 with
    | typ_typ D1 tau1 => 1 + (size_D D1) + (size_tau tau1)
  end.

Fixpoint size_PI (PI1 : PI) {struct PI1} : nat :=
  match PI1 with
    | pctx_empty => 1
    | pctx_cons PI2 x1 Tau1 => 1 + (size_PI PI2) + (size_Tau Tau1)
  end.

Fixpoint size_field_name (field_name1 : field_name) {struct field_name1} : nat :=
  match field_name1 with
    | l_label l1 => 1
  end.

Fixpoint size_s (s1 : s) {struct s1} : nat :=
  match s1 with
    | s_zero => 1
    | s_succ s2 => 1 + (size_s s2)
  end.

(* *********************************************************************** *)
(** * Degree *)

(** These define only an upper bound, not a strict upper bound. *)

Inductive degree_tau_wrt_tau : nat -> tau -> Prop :=
  | degree_wrt_tau_tau_arr : forall n1 tau1 tau2,
    degree_tau_wrt_tau n1 tau1 ->
    degree_tau_wrt_tau n1 tau2 ->
    degree_tau_wrt_tau n1 (tau_arr tau1 tau2)
  | degree_wrt_tau_tau_bool : forall n1,
    degree_tau_wrt_tau n1 (tau_bool)
  | degree_wrt_tau_tau_int : forall n1,
    degree_tau_wrt_tau n1 (tau_int)
  | degree_wrt_tau_tau_unit : forall n1,
    degree_tau_wrt_tau n1 (tau_unit)
  | degree_wrt_tau_tau_var_f : forall n1 alpha1,
    degree_tau_wrt_tau n1 (tau_var_f alpha1)
  | degree_wrt_tau_tau_var_b : forall n1 n2,
    lt n2 n1 ->
    degree_tau_wrt_tau n1 (tau_var_b n2)
  | degree_wrt_tau_tau_pair : forall n1 tau1 tau2,
    degree_tau_wrt_tau n1 tau1 ->
    degree_tau_wrt_tau n1 tau2 ->
    degree_tau_wrt_tau n1 (tau_pair tau1 tau2)
  | degree_wrt_tau_tau_meet : forall n1 tau1 tau2,
    degree_tau_wrt_tau n1 tau1 ->
    degree_tau_wrt_tau n1 tau2 ->
    degree_tau_wrt_tau n1 (tau_meet tau1 tau2)
  | degree_wrt_tau_tau_join : forall n1 tau1 tau2,
    degree_tau_wrt_tau n1 tau1 ->
    degree_tau_wrt_tau n1 tau2 ->
    degree_tau_wrt_tau n1 (tau_join tau1 tau2)
  | degree_wrt_tau_tau_fix : forall n1 tau1,
    degree_tau_wrt_tau (S n1) tau1 ->
    degree_tau_wrt_tau n1 (tau_fix tau1)
  | degree_wrt_tau_tau_rcd : forall n1 tyrcd1,
    degree_tyrcd_wrt_tau n1 tyrcd1 ->
    degree_tau_wrt_tau n1 (tau_rcd tyrcd1)
  | degree_wrt_tau_tau_sum : forall n1 tau1 tau2,
    degree_tau_wrt_tau n1 tau1 ->
    degree_tau_wrt_tau n1 tau2 ->
    degree_tau_wrt_tau n1 (tau_sum tau1 tau2)

with degree_tyrcd_wrt_tau : nat -> tyrcd -> Prop :=
  | degree_wrt_tau_tyrcd_tyrcd_nil : forall n1,
    degree_tyrcd_wrt_tau n1 (tyrcd_tyrcd_nil)
  | degree_wrt_tau_tyrcd_tyrcd_cons : forall n1 l1 tau1 tyrcd1,
    degree_tau_wrt_tau n1 tau1 ->
    degree_tyrcd_wrt_tau n1 tyrcd1 ->
    degree_tyrcd_wrt_tau n1 (tyrcd_tyrcd_cons l1 tau1 tyrcd1).

Scheme degree_tau_wrt_tau_ind' := Induction for degree_tau_wrt_tau Sort Prop
  with degree_tyrcd_wrt_tau_ind' := Induction for degree_tyrcd_wrt_tau Sort Prop.

Combined Scheme degree_tau_wrt_tau_degree_tyrcd_wrt_tau_mutind from degree_tau_wrt_tau_ind',degree_tyrcd_wrt_tau_ind'.

#[export] Hint Constructors degree_tau_wrt_tau : core lngen.

#[export] Hint Constructors degree_tyrcd_wrt_tau : core lngen.

Inductive degree_D_wrt_tau : nat -> D -> Prop :=
  | degree_wrt_tau_mctx_empty : forall n1,
    degree_D_wrt_tau n1 (mctx_empty)
  | degree_wrt_tau_mctx_cons : forall n1 D1 x1 tau1,
    degree_D_wrt_tau n1 D1 ->
    degree_tau_wrt_tau n1 tau1 ->
    degree_D_wrt_tau n1 (mctx_cons D1 x1 tau1).

Scheme degree_D_wrt_tau_ind' := Induction for degree_D_wrt_tau Sort Prop.

Combined Scheme degree_D_wrt_tau_mutind from degree_D_wrt_tau_ind'.

#[export] Hint Constructors degree_D_wrt_tau : core lngen.

Inductive degree_TS_wrt_tau : nat -> TS -> Prop :=
  | degree_wrt_tau_TS_monotype : forall n1 tau1,
    degree_tau_wrt_tau n1 tau1 ->
    degree_TS_wrt_tau n1 (TS_monotype tau1)
  | degree_wrt_tau_TS_polytype : forall n1 sigma1,
    degree_TS_wrt_tau (S n1) sigma1 ->
    degree_TS_wrt_tau n1 (TS_polytype sigma1).

Scheme degree_TS_wrt_tau_ind' := Induction for degree_TS_wrt_tau Sort Prop.

Combined Scheme degree_TS_wrt_tau_mutind from degree_TS_wrt_tau_ind'.

#[export] Hint Constructors degree_TS_wrt_tau : core lngen.

Inductive degree_G_wrt_tau : nat -> G -> Prop :=
  | degree_wrt_tau_ctx_empty : forall n1,
    degree_G_wrt_tau n1 (ctx_empty)
  | degree_wrt_tau_ctx_cons : forall n1 G1 x1 sigma1,
    degree_G_wrt_tau n1 G1 ->
    degree_TS_wrt_tau n1 sigma1 ->
    degree_G_wrt_tau n1 (ctx_cons G1 x1 sigma1).

Scheme degree_G_wrt_tau_ind' := Induction for degree_G_wrt_tau Sort Prop.

Combined Scheme degree_G_wrt_tau_mutind from degree_G_wrt_tau_ind'.

#[export] Hint Constructors degree_G_wrt_tau : core lngen.

Inductive degree_H_wrt_tau : nat -> H -> Prop :=
  | degree_wrt_tau_Hyp_empty : forall n1,
    degree_H_wrt_tau n1 (Hyp_empty)
  | degree_wrt_tau_Hyp_cons : forall n1 H1 tau1 tau2,
    degree_H_wrt_tau n1 H1 ->
    degree_tau_wrt_tau n1 tau1 ->
    degree_tau_wrt_tau n1 tau2 ->
    degree_H_wrt_tau n1 (Hyp_cons H1 tau1 tau2).

Scheme degree_H_wrt_tau_ind' := Induction for degree_H_wrt_tau Sort Prop.

Combined Scheme degree_H_wrt_tau_mutind from degree_H_wrt_tau_ind'.

#[export] Hint Constructors degree_H_wrt_tau : core lngen.

Inductive degree_t_wrt_t : nat -> t -> Prop :=
  | degree_wrt_t_t_const : forall n1 c1,
    degree_t_wrt_t n1 (t_const c1)
  | degree_wrt_t_t_var_f : forall n1 x1,
    degree_t_wrt_t n1 (t_var_f x1)
  | degree_wrt_t_t_var_b : forall n1 n2,
    lt n2 n1 ->
    degree_t_wrt_t n1 (t_var_b n2)
  | degree_wrt_t_t_prod : forall n1 t1 t2,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 t2 ->
    degree_t_wrt_t n1 (t_prod t1 t2)
  | degree_wrt_t_t_rcd : forall n1 tmrcd1,
    degree_tmrcd_wrt_t n1 tmrcd1 ->
    degree_t_wrt_t n1 (t_rcd tmrcd1)
  | degree_wrt_t_t_inl : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_inl t1)
  | degree_wrt_t_t_inr : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_inr t1)
  | degree_wrt_t_t_fst : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_fst t1)
  | degree_wrt_t_t_snd : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_snd t1)
  | degree_wrt_t_t_ann : forall n1 t1 tau1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_ann t1 tau1)
  | degree_wrt_t_t_proj : forall n1 t1 l1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_proj t1 l1)
  | degree_wrt_t_t_apply : forall n1 t1 t2,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 t2 ->
    degree_t_wrt_t n1 (t_apply t1 t2)
  | degree_wrt_t_t_function : forall n1 t1,
    degree_t_wrt_t (S n1) t1 ->
    degree_t_wrt_t n1 (t_function t1)
  | degree_wrt_t_t_genrec : forall n1 t1,
    degree_t_wrt_t (S n1) t1 ->
    degree_t_wrt_t n1 (t_genrec t1)
  | degree_wrt_t_t_let : forall n1 t1 t2,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t (S n1) t2 ->
    degree_t_wrt_t n1 (t_let t1 t2)
  | degree_wrt_t_t_ifc : forall n1 t1 t2 t3,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 t2 ->
    degree_t_wrt_t n1 t3 ->
    degree_t_wrt_t n1 (t_ifc t1 t2 t3)
  | degree_wrt_t_t_fold : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_fold t1)
  | degree_wrt_t_t_unfold : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_unfold t1)
  | degree_wrt_t_t_case : forall n1 t1 t2 t3,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 t2 ->
    degree_t_wrt_t n1 t3 ->
    degree_t_wrt_t n1 (t_case t1 t2 t3)

with degree_tmrcd_wrt_t : nat -> tmrcd -> Prop :=
  | degree_wrt_t_tmrcd_tmrcd_nil : forall n1,
    degree_tmrcd_wrt_t n1 (tmrcd_tmrcd_nil)
  | degree_wrt_t_tmrcd_tmrcd_cons : forall n1 l1 t1 tmrcd1,
    degree_t_wrt_t n1 t1 ->
    degree_tmrcd_wrt_t n1 tmrcd1 ->
    degree_tmrcd_wrt_t n1 (tmrcd_tmrcd_cons l1 t1 tmrcd1).

Inductive degree_t_wrt_tau : nat -> t -> Prop :=
  | degree_wrt_tau_t_const : forall n1 c1,
    degree_t_wrt_tau n1 (t_const c1)
  | degree_wrt_tau_t_var_f : forall n1 x1,
    degree_t_wrt_tau n1 (t_var_f x1)
  | degree_wrt_tau_t_var_b : forall n1 n2,
    degree_t_wrt_tau n1 (t_var_b n2)
  | degree_wrt_tau_t_prod : forall n1 t1 t2,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 t2 ->
    degree_t_wrt_tau n1 (t_prod t1 t2)
  | degree_wrt_tau_t_rcd : forall n1 tmrcd1,
    degree_tmrcd_wrt_tau n1 tmrcd1 ->
    degree_t_wrt_tau n1 (t_rcd tmrcd1)
  | degree_wrt_tau_t_inl : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_inl t1)
  | degree_wrt_tau_t_inr : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_inr t1)
  | degree_wrt_tau_t_fst : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_fst t1)
  | degree_wrt_tau_t_snd : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_snd t1)
  | degree_wrt_tau_t_ann : forall n1 t1 tau1,
    degree_t_wrt_tau n1 t1 ->
    degree_tau_wrt_tau n1 tau1 ->
    degree_t_wrt_tau n1 (t_ann t1 tau1)
  | degree_wrt_tau_t_proj : forall n1 t1 l1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_proj t1 l1)
  | degree_wrt_tau_t_apply : forall n1 t1 t2,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 t2 ->
    degree_t_wrt_tau n1 (t_apply t1 t2)
  | degree_wrt_tau_t_function : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_function t1)
  | degree_wrt_tau_t_genrec : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_genrec t1)
  | degree_wrt_tau_t_let : forall n1 t1 t2,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 t2 ->
    degree_t_wrt_tau n1 (t_let t1 t2)
  | degree_wrt_tau_t_ifc : forall n1 t1 t2 t3,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 t2 ->
    degree_t_wrt_tau n1 t3 ->
    degree_t_wrt_tau n1 (t_ifc t1 t2 t3)
  | degree_wrt_tau_t_fold : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_fold t1)
  | degree_wrt_tau_t_unfold : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_unfold t1)
  | degree_wrt_tau_t_case : forall n1 t1 t2 t3,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 t2 ->
    degree_t_wrt_tau n1 t3 ->
    degree_t_wrt_tau n1 (t_case t1 t2 t3)

with degree_tmrcd_wrt_tau : nat -> tmrcd -> Prop :=
  | degree_wrt_tau_tmrcd_tmrcd_nil : forall n1,
    degree_tmrcd_wrt_tau n1 (tmrcd_tmrcd_nil)
  | degree_wrt_tau_tmrcd_tmrcd_cons : forall n1 l1 t1 tmrcd1,
    degree_t_wrt_tau n1 t1 ->
    degree_tmrcd_wrt_tau n1 tmrcd1 ->
    degree_tmrcd_wrt_tau n1 (tmrcd_tmrcd_cons l1 t1 tmrcd1).

Scheme degree_t_wrt_t_ind' := Induction for degree_t_wrt_t Sort Prop
  with degree_tmrcd_wrt_t_ind' := Induction for degree_tmrcd_wrt_t Sort Prop.

Combined Scheme degree_t_wrt_t_degree_tmrcd_wrt_t_mutind from degree_t_wrt_t_ind',degree_tmrcd_wrt_t_ind'.

Scheme degree_t_wrt_tau_ind' := Induction for degree_t_wrt_tau Sort Prop
  with degree_tmrcd_wrt_tau_ind' := Induction for degree_tmrcd_wrt_tau Sort Prop.

Combined Scheme degree_t_wrt_tau_degree_tmrcd_wrt_tau_mutind from degree_t_wrt_tau_ind',degree_tmrcd_wrt_tau_ind'.

#[export] Hint Constructors degree_t_wrt_t : core lngen.

#[export] Hint Constructors degree_tmrcd_wrt_t : core lngen.

#[export] Hint Constructors degree_t_wrt_tau : core lngen.

#[export] Hint Constructors degree_tmrcd_wrt_tau : core lngen.

Inductive degree_K_wrt_t : nat -> K -> Prop :=
  | degree_wrt_t_K_AppL : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_K_wrt_t n1 (K_AppL t1)
  | degree_wrt_t_K_AppR : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_K_wrt_t n1 (K_AppR t1)
  | degree_wrt_t_K_Cond : forall n1 t1 t2,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 t2 ->
    degree_K_wrt_t n1 (K_Cond t1 t2)
  | degree_wrt_t_K_Pair1 : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_K_wrt_t n1 (K_Pair1 t1)
  | degree_wrt_t_K_Pair2 : forall n1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_K_wrt_t n1 (K_Pair2 t1)
  | degree_wrt_t_K_Fst : forall n1,
    degree_K_wrt_t n1 (K_Fst)
  | degree_wrt_t_K_Snd : forall n1,
    degree_K_wrt_t n1 (K_Snd)
  | degree_wrt_t_K_Inl : forall n1,
    degree_K_wrt_t n1 (K_Inl)
  | degree_wrt_t_K_Inr : forall n1,
    degree_K_wrt_t n1 (K_Inr)
  | degree_wrt_t_K_Proj : forall n1 l1,
    degree_K_wrt_t n1 (K_Proj l1)
  | degree_wrt_t_K_Fold : forall n1,
    degree_K_wrt_t n1 (K_Fold)
  | degree_wrt_t_K_Unfold : forall n1,
    degree_K_wrt_t n1 (K_Unfold)
  | degree_wrt_t_K_Case : forall n1 t1 t2,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 t2 ->
    degree_K_wrt_t n1 (K_Case t1 t2).

Inductive degree_K_wrt_tau : nat -> K -> Prop :=
  | degree_wrt_tau_K_AppL : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_K_wrt_tau n1 (K_AppL t1)
  | degree_wrt_tau_K_AppR : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_K_wrt_tau n1 (K_AppR t1)
  | degree_wrt_tau_K_Cond : forall n1 t1 t2,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 t2 ->
    degree_K_wrt_tau n1 (K_Cond t1 t2)
  | degree_wrt_tau_K_Pair1 : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_K_wrt_tau n1 (K_Pair1 t1)
  | degree_wrt_tau_K_Pair2 : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_K_wrt_tau n1 (K_Pair2 t1)
  | degree_wrt_tau_K_Fst : forall n1,
    degree_K_wrt_tau n1 (K_Fst)
  | degree_wrt_tau_K_Snd : forall n1,
    degree_K_wrt_tau n1 (K_Snd)
  | degree_wrt_tau_K_Inl : forall n1,
    degree_K_wrt_tau n1 (K_Inl)
  | degree_wrt_tau_K_Inr : forall n1,
    degree_K_wrt_tau n1 (K_Inr)
  | degree_wrt_tau_K_Proj : forall n1 l1,
    degree_K_wrt_tau n1 (K_Proj l1)
  | degree_wrt_tau_K_Fold : forall n1,
    degree_K_wrt_tau n1 (K_Fold)
  | degree_wrt_tau_K_Unfold : forall n1,
    degree_K_wrt_tau n1 (K_Unfold)
  | degree_wrt_tau_K_Case : forall n1 t1 t2,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 t2 ->
    degree_K_wrt_tau n1 (K_Case t1 t2).

Scheme degree_K_wrt_t_ind' := Induction for degree_K_wrt_t Sort Prop.

Combined Scheme degree_K_wrt_t_mutind from degree_K_wrt_t_ind'.

Scheme degree_K_wrt_tau_ind' := Induction for degree_K_wrt_tau Sort Prop.

Combined Scheme degree_K_wrt_tau_mutind from degree_K_wrt_tau_ind'.

#[export] Hint Constructors degree_K_wrt_t : core lngen.

#[export] Hint Constructors degree_K_wrt_tau : core lngen.

Inductive degree_Krcd_wrt_t : nat -> Krcd -> Prop :=
  | degree_wrt_t_Krcd_Rcd1 : forall n1 l1 tmrcd1,
    degree_tmrcd_wrt_t n1 tmrcd1 ->
    degree_Krcd_wrt_t n1 (Krcd_Rcd1 l1 tmrcd1)
  | degree_wrt_t_Krcd_Rcd2 : forall n1 l1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_Krcd_wrt_t n1 (Krcd_Rcd2 l1 t1).

Inductive degree_Krcd_wrt_tau : nat -> Krcd -> Prop :=
  | degree_wrt_tau_Krcd_Rcd1 : forall n1 l1 tmrcd1,
    degree_tmrcd_wrt_tau n1 tmrcd1 ->
    degree_Krcd_wrt_tau n1 (Krcd_Rcd1 l1 tmrcd1)
  | degree_wrt_tau_Krcd_Rcd2 : forall n1 l1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_Krcd_wrt_tau n1 (Krcd_Rcd2 l1 t1).

Scheme degree_Krcd_wrt_t_ind' := Induction for degree_Krcd_wrt_t Sort Prop.

Combined Scheme degree_Krcd_wrt_t_mutind from degree_Krcd_wrt_t_ind'.

Scheme degree_Krcd_wrt_tau_ind' := Induction for degree_Krcd_wrt_tau Sort Prop.

Combined Scheme degree_Krcd_wrt_tau_mutind from degree_Krcd_wrt_tau_ind'.

#[export] Hint Constructors degree_Krcd_wrt_t : core lngen.

#[export] Hint Constructors degree_Krcd_wrt_tau : core lngen.

Inductive degree_Tau_wrt_tau : nat -> Tau -> Prop :=
  | degree_wrt_tau_typ_typ : forall n1 D1 tau1,
    degree_D_wrt_tau n1 D1 ->
    degree_tau_wrt_tau n1 tau1 ->
    degree_Tau_wrt_tau n1 (typ_typ D1 tau1).

Scheme degree_Tau_wrt_tau_ind' := Induction for degree_Tau_wrt_tau Sort Prop.

Combined Scheme degree_Tau_wrt_tau_mutind from degree_Tau_wrt_tau_ind'.

#[export] Hint Constructors degree_Tau_wrt_tau : core lngen.

Inductive degree_PI_wrt_tau : nat -> PI -> Prop :=
  | degree_wrt_tau_pctx_empty : forall n1,
    degree_PI_wrt_tau n1 (pctx_empty)
  | degree_wrt_tau_pctx_cons : forall n1 PI1 x1 Tau1,
    degree_PI_wrt_tau n1 PI1 ->
    degree_Tau_wrt_tau n1 Tau1 ->
    degree_PI_wrt_tau n1 (pctx_cons PI1 x1 Tau1).

Scheme degree_PI_wrt_tau_ind' := Induction for degree_PI_wrt_tau Sort Prop.

Combined Scheme degree_PI_wrt_tau_mutind from degree_PI_wrt_tau_ind'.

#[export] Hint Constructors degree_PI_wrt_tau : core lngen.

(* *********************************************************************** *)
(** * Local closure (version in [Set], induction principles) *)

Inductive lc_set_tau : tau -> Set :=
  | lc_set_tau_arr : forall tau1 tau2,
    lc_set_tau tau1 ->
    lc_set_tau tau2 ->
    lc_set_tau (tau_arr tau1 tau2)
  | lc_set_tau_bool :
    lc_set_tau (tau_bool)
  | lc_set_tau_int :
    lc_set_tau (tau_int)
  | lc_set_tau_unit :
    lc_set_tau (tau_unit)
  | lc_set_tau_var_f : forall alpha1,
    lc_set_tau (tau_var_f alpha1)
  | lc_set_tau_pair : forall tau1 tau2,
    lc_set_tau tau1 ->
    lc_set_tau tau2 ->
    lc_set_tau (tau_pair tau1 tau2)
  | lc_set_tau_meet : forall tau1 tau2,
    lc_set_tau tau1 ->
    lc_set_tau tau2 ->
    lc_set_tau (tau_meet tau1 tau2)
  | lc_set_tau_join : forall tau1 tau2,
    lc_set_tau tau1 ->
    lc_set_tau tau2 ->
    lc_set_tau (tau_join tau1 tau2)
  | lc_set_tau_fix : forall tau1,
    (forall alpha1 : typevar, lc_set_tau (open_tau_wrt_tau tau1 (tau_var_f alpha1))) ->
    lc_set_tau (tau_fix tau1)
  | lc_set_tau_rcd : forall tyrcd1,
    lc_set_tyrcd tyrcd1 ->
    lc_set_tau (tau_rcd tyrcd1)
  | lc_set_tau_sum : forall tau1 tau2,
    lc_set_tau tau1 ->
    lc_set_tau tau2 ->
    lc_set_tau (tau_sum tau1 tau2)

with lc_set_tyrcd : tyrcd -> Set :=
  | lc_set_tyrcd_tyrcd_nil :
    lc_set_tyrcd (tyrcd_tyrcd_nil)
  | lc_set_tyrcd_tyrcd_cons : forall l1 tau1 tyrcd1,
    lc_set_tau tau1 ->
    lc_set_tyrcd tyrcd1 ->
    lc_set_tyrcd (tyrcd_tyrcd_cons l1 tau1 tyrcd1).
Scheme lc_tau_ind' := Induction for lc_tau Sort Prop
  with lc_tyrcd_ind' := Induction for lc_tyrcd Sort Prop.

Combined Scheme lc_tau_lc_tyrcd_mutind from lc_tau_ind',lc_tyrcd_ind'.

Scheme lc_set_tau_ind' := Induction for lc_set_tau Sort Prop
  with lc_set_tyrcd_ind' := Induction for lc_set_tyrcd Sort Prop.

Combined Scheme lc_set_tau_lc_set_tyrcd_mutind from lc_set_tau_ind',lc_set_tyrcd_ind'.

Scheme lc_set_tau_rec' := Induction for lc_set_tau Sort Set
  with lc_set_tyrcd_rec' := Induction for lc_set_tyrcd Sort Set.

Combined Scheme lc_set_tau_lc_set_tyrcd_mutrec from lc_set_tau_rec',lc_set_tyrcd_rec'.

#[export] Hint Constructors lc_tau : core lngen.

#[export] Hint Constructors lc_tyrcd : core lngen.

#[export] Hint Constructors lc_set_tau : core lngen.

#[export] Hint Constructors lc_set_tyrcd : core lngen.

Inductive lc_set_D : D -> Set :=
  | lc_set_mctx_empty :
    lc_set_D (mctx_empty)
  | lc_set_mctx_cons : forall D1 x1 tau1,
    lc_set_D D1 ->
    lc_set_tau tau1 ->
    lc_set_D (mctx_cons D1 x1 tau1).
Scheme lc_D_ind' := Induction for lc_D Sort Prop.

Combined Scheme lc_D_mutind from lc_D_ind'.

Scheme lc_set_D_ind' := Induction for lc_set_D Sort Prop.

Combined Scheme lc_set_D_mutind from lc_set_D_ind'.

Scheme lc_set_D_rec' := Induction for lc_set_D Sort Set.

Combined Scheme lc_set_D_mutrec from lc_set_D_rec'.

#[export] Hint Constructors lc_D : core lngen.

#[export] Hint Constructors lc_set_D : core lngen.

Inductive lc_set_TS : TS -> Set :=
  | lc_set_TS_monotype : forall tau1,
    lc_set_tau tau1 ->
    lc_set_TS (TS_monotype tau1)
  | lc_set_TS_polytype : forall sigma1,
    (forall alpha1 : typevar, lc_set_TS (open_TS_wrt_tau sigma1 (tau_var_f alpha1))) ->
    lc_set_TS (TS_polytype sigma1).
Scheme lc_TS_ind' := Induction for lc_TS Sort Prop.

Combined Scheme lc_TS_mutind from lc_TS_ind'.

Scheme lc_set_TS_ind' := Induction for lc_set_TS Sort Prop.

Combined Scheme lc_set_TS_mutind from lc_set_TS_ind'.

Scheme lc_set_TS_rec' := Induction for lc_set_TS Sort Set.

Combined Scheme lc_set_TS_mutrec from lc_set_TS_rec'.

#[export] Hint Constructors lc_TS : core lngen.

#[export] Hint Constructors lc_set_TS : core lngen.

Inductive lc_set_G : G -> Set :=
  | lc_set_ctx_empty :
    lc_set_G (ctx_empty)
  | lc_set_ctx_cons : forall G1 x1 sigma1,
    lc_set_G G1 ->
    lc_set_TS sigma1 ->
    lc_set_G (ctx_cons G1 x1 sigma1).
Scheme lc_G_ind' := Induction for lc_G Sort Prop.

Combined Scheme lc_G_mutind from lc_G_ind'.

Scheme lc_set_G_ind' := Induction for lc_set_G Sort Prop.

Combined Scheme lc_set_G_mutind from lc_set_G_ind'.

Scheme lc_set_G_rec' := Induction for lc_set_G Sort Set.

Combined Scheme lc_set_G_mutrec from lc_set_G_rec'.

#[export] Hint Constructors lc_G : core lngen.

#[export] Hint Constructors lc_set_G : core lngen.

Inductive lc_set_H : H -> Set :=
  | lc_set_Hyp_empty :
    lc_set_H (Hyp_empty)
  | lc_set_Hyp_cons : forall H1 tau1 tau2,
    lc_set_H H1 ->
    lc_set_tau tau1 ->
    lc_set_tau tau2 ->
    lc_set_H (Hyp_cons H1 tau1 tau2).
Scheme lc_H_ind' := Induction for lc_H Sort Prop.

Combined Scheme lc_H_mutind from lc_H_ind'.

Scheme lc_set_H_ind' := Induction for lc_set_H Sort Prop.

Combined Scheme lc_set_H_mutind from lc_set_H_ind'.

Scheme lc_set_H_rec' := Induction for lc_set_H Sort Set.

Combined Scheme lc_set_H_mutrec from lc_set_H_rec'.

#[export] Hint Constructors lc_H : core lngen.

#[export] Hint Constructors lc_set_H : core lngen.

Inductive lc_set_t : t -> Set :=
  | lc_set_t_const : forall c1,
    lc_set_t (t_const c1)
  | lc_set_t_var_f : forall x1,
    lc_set_t (t_var_f x1)
  | lc_set_t_prod : forall t1 t2,
    lc_set_t t1 ->
    lc_set_t t2 ->
    lc_set_t (t_prod t1 t2)
  | lc_set_t_rcd : forall tmrcd1,
    lc_set_tmrcd tmrcd1 ->
    lc_set_t (t_rcd tmrcd1)
  | lc_set_t_inl : forall t1,
    lc_set_t t1 ->
    lc_set_t (t_inl t1)
  | lc_set_t_inr : forall t1,
    lc_set_t t1 ->
    lc_set_t (t_inr t1)
  | lc_set_t_fst : forall t1,
    lc_set_t t1 ->
    lc_set_t (t_fst t1)
  | lc_set_t_snd : forall t1,
    lc_set_t t1 ->
    lc_set_t (t_snd t1)
  | lc_set_t_ann : forall t1 tau1,
    lc_set_t t1 ->
    lc_set_tau tau1 ->
    lc_set_t (t_ann t1 tau1)
  | lc_set_t_proj : forall t1 l1,
    lc_set_t t1 ->
    lc_set_t (t_proj t1 l1)
  | lc_set_t_apply : forall t1 t2,
    lc_set_t t1 ->
    lc_set_t t2 ->
    lc_set_t (t_apply t1 t2)
  | lc_set_t_function : forall t1,
    (forall x1 : termvar, lc_set_t (open_t_wrt_t t1 (t_var_f x1))) ->
    lc_set_t (t_function t1)
  | lc_set_t_genrec : forall t1,
    (forall f1 : termvar, lc_set_t (open_t_wrt_t t1 (t_var_f f1))) ->
    lc_set_t (t_genrec t1)
  | lc_set_t_let : forall t1 t2,
    lc_set_t t1 ->
    (forall x1 : termvar, lc_set_t (open_t_wrt_t t2 (t_var_f x1))) ->
    lc_set_t (t_let t1 t2)
  | lc_set_t_ifc : forall t1 t2 t3,
    lc_set_t t1 ->
    lc_set_t t2 ->
    lc_set_t t3 ->
    lc_set_t (t_ifc t1 t2 t3)
  | lc_set_t_fold : forall t1,
    lc_set_t t1 ->
    lc_set_t (t_fold t1)
  | lc_set_t_unfold : forall t1,
    lc_set_t t1 ->
    lc_set_t (t_unfold t1)
  | lc_set_t_case : forall t1 t2 t3,
    lc_set_t t1 ->
    lc_set_t t2 ->
    lc_set_t t3 ->
    lc_set_t (t_case t1 t2 t3)

with lc_set_tmrcd : tmrcd -> Set :=
  | lc_set_tmrcd_tmrcd_nil :
    lc_set_tmrcd (tmrcd_tmrcd_nil)
  | lc_set_tmrcd_tmrcd_cons : forall l1 t1 tmrcd1,
    lc_set_t t1 ->
    lc_set_tmrcd tmrcd1 ->
    lc_set_tmrcd (tmrcd_tmrcd_cons l1 t1 tmrcd1).
Scheme lc_t_ind' := Induction for lc_t Sort Prop
  with lc_tmrcd_ind' := Induction for lc_tmrcd Sort Prop.

Combined Scheme lc_t_lc_tmrcd_mutind from lc_t_ind',lc_tmrcd_ind'.

Scheme lc_set_t_ind' := Induction for lc_set_t Sort Prop
  with lc_set_tmrcd_ind' := Induction for lc_set_tmrcd Sort Prop.

Combined Scheme lc_set_t_lc_set_tmrcd_mutind from lc_set_t_ind',lc_set_tmrcd_ind'.

Scheme lc_set_t_rec' := Induction for lc_set_t Sort Set
  with lc_set_tmrcd_rec' := Induction for lc_set_tmrcd Sort Set.

Combined Scheme lc_set_t_lc_set_tmrcd_mutrec from lc_set_t_rec',lc_set_tmrcd_rec'.

#[export] Hint Constructors lc_t : core lngen.

#[export] Hint Constructors lc_tmrcd : core lngen.

#[export] Hint Constructors lc_set_t : core lngen.

#[export] Hint Constructors lc_set_tmrcd : core lngen.

Inductive lc_set_K : K -> Set :=
  | lc_set_K_AppL : forall t1,
    lc_set_t t1 ->
    lc_set_K (K_AppL t1)
  | lc_set_K_AppR : forall t1,
    lc_set_t t1 ->
    lc_set_K (K_AppR t1)
  | lc_set_K_Cond : forall t1 t2,
    lc_set_t t1 ->
    lc_set_t t2 ->
    lc_set_K (K_Cond t1 t2)
  | lc_set_K_Pair1 : forall t1,
    lc_set_t t1 ->
    lc_set_K (K_Pair1 t1)
  | lc_set_K_Pair2 : forall t1,
    lc_set_t t1 ->
    lc_set_K (K_Pair2 t1)
  | lc_set_K_Fst :
    lc_set_K (K_Fst)
  | lc_set_K_Snd :
    lc_set_K (K_Snd)
  | lc_set_K_Inl :
    lc_set_K (K_Inl)
  | lc_set_K_Inr :
    lc_set_K (K_Inr)
  | lc_set_K_Proj : forall l1,
    lc_set_K (K_Proj l1)
  | lc_set_K_Fold :
    lc_set_K (K_Fold)
  | lc_set_K_Unfold :
    lc_set_K (K_Unfold)
  | lc_set_K_Case : forall t1 t2,
    lc_set_t t1 ->
    lc_set_t t2 ->
    lc_set_K (K_Case t1 t2).
Scheme lc_K_ind' := Induction for lc_K Sort Prop.

Combined Scheme lc_K_mutind from lc_K_ind'.

Scheme lc_set_K_ind' := Induction for lc_set_K Sort Prop.

Combined Scheme lc_set_K_mutind from lc_set_K_ind'.

Scheme lc_set_K_rec' := Induction for lc_set_K Sort Set.

Combined Scheme lc_set_K_mutrec from lc_set_K_rec'.

#[export] Hint Constructors lc_K : core lngen.

#[export] Hint Constructors lc_set_K : core lngen.

Inductive lc_set_Krcd : Krcd -> Set :=
  | lc_set_Krcd_Rcd1 : forall l1 tmrcd1,
    lc_set_tmrcd tmrcd1 ->
    lc_set_Krcd (Krcd_Rcd1 l1 tmrcd1)
  | lc_set_Krcd_Rcd2 : forall l1 t1,
    lc_set_t t1 ->
    lc_set_Krcd (Krcd_Rcd2 l1 t1).
Scheme lc_Krcd_ind' := Induction for lc_Krcd Sort Prop.

Combined Scheme lc_Krcd_mutind from lc_Krcd_ind'.

Scheme lc_set_Krcd_ind' := Induction for lc_set_Krcd Sort Prop.

Combined Scheme lc_set_Krcd_mutind from lc_set_Krcd_ind'.

Scheme lc_set_Krcd_rec' := Induction for lc_set_Krcd Sort Set.

Combined Scheme lc_set_Krcd_mutrec from lc_set_Krcd_rec'.

#[export] Hint Constructors lc_Krcd : core lngen.

#[export] Hint Constructors lc_set_Krcd : core lngen.

Inductive lc_set_Tau : Tau -> Set :=
  | lc_set_typ_typ : forall D1 tau1,
    lc_set_D D1 ->
    lc_set_tau tau1 ->
    lc_set_Tau (typ_typ D1 tau1).
Scheme lc_Tau_ind' := Induction for lc_Tau Sort Prop.

Combined Scheme lc_Tau_mutind from lc_Tau_ind'.

Scheme lc_set_Tau_ind' := Induction for lc_set_Tau Sort Prop.

Combined Scheme lc_set_Tau_mutind from lc_set_Tau_ind'.

Scheme lc_set_Tau_rec' := Induction for lc_set_Tau Sort Set.

Combined Scheme lc_set_Tau_mutrec from lc_set_Tau_rec'.

#[export] Hint Constructors lc_Tau : core lngen.

#[export] Hint Constructors lc_set_Tau : core lngen.

Inductive lc_set_PI : PI -> Set :=
  | lc_set_pctx_empty :
    lc_set_PI (pctx_empty)
  | lc_set_pctx_cons : forall PI1 x1 Tau1,
    lc_set_PI PI1 ->
    lc_set_Tau Tau1 ->
    lc_set_PI (pctx_cons PI1 x1 Tau1).
Scheme lc_PI_ind' := Induction for lc_PI Sort Prop.

Combined Scheme lc_PI_mutind from lc_PI_ind'.

Scheme lc_set_PI_ind' := Induction for lc_set_PI Sort Prop.

Combined Scheme lc_set_PI_mutind from lc_set_PI_ind'.

Scheme lc_set_PI_rec' := Induction for lc_set_PI Sort Set.

Combined Scheme lc_set_PI_mutrec from lc_set_PI_rec'.

#[export] Hint Constructors lc_PI : core lngen.

#[export] Hint Constructors lc_set_PI : core lngen.

(* *********************************************************************** *)
(** * Body *)

Definition body_tau_wrt_tau tau1 := forall alpha1, lc_tau (open_tau_wrt_tau tau1 (tau_var_f alpha1)).

Definition body_tyrcd_wrt_tau tyrcd1 := forall alpha1, lc_tyrcd (open_tyrcd_wrt_tau tyrcd1 (tau_var_f alpha1)).

#[export] Hint Unfold body_tau_wrt_tau : core.

#[export] Hint Unfold body_tyrcd_wrt_tau : core.

Definition body_D_wrt_tau D1 := forall alpha1, lc_D (open_D_wrt_tau D1 (tau_var_f alpha1)).

#[export] Hint Unfold body_D_wrt_tau : core.

Definition body_TS_wrt_tau TS1 := forall alpha1, lc_TS (open_TS_wrt_tau TS1 (tau_var_f alpha1)).

#[export] Hint Unfold body_TS_wrt_tau : core.

Definition body_G_wrt_tau G1 := forall alpha1, lc_G (open_G_wrt_tau G1 (tau_var_f alpha1)).

#[export] Hint Unfold body_G_wrt_tau : core.

Definition body_H_wrt_tau H1 := forall alpha1, lc_H (open_H_wrt_tau H1 (tau_var_f alpha1)).

#[export] Hint Unfold body_H_wrt_tau : core.

Definition body_t_wrt_t t1 := forall x1, lc_t (open_t_wrt_t t1 (t_var_f x1)).

Definition body_tmrcd_wrt_t tmrcd1 := forall x1, lc_tmrcd (open_tmrcd_wrt_t tmrcd1 (t_var_f x1)).

Definition body_t_wrt_tau t1 := forall alpha1, lc_t (open_t_wrt_tau t1 (tau_var_f alpha1)).

Definition body_tmrcd_wrt_tau tmrcd1 := forall alpha1, lc_tmrcd (open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha1)).

#[export] Hint Unfold body_t_wrt_t : core.

#[export] Hint Unfold body_tmrcd_wrt_t : core.

#[export] Hint Unfold body_t_wrt_tau : core.

#[export] Hint Unfold body_tmrcd_wrt_tau : core.

Definition body_K_wrt_t K1 := forall x1, lc_K (open_K_wrt_t K1 (t_var_f x1)).

Definition body_K_wrt_tau K1 := forall alpha1, lc_K (open_K_wrt_tau K1 (tau_var_f alpha1)).

#[export] Hint Unfold body_K_wrt_t : core.

#[export] Hint Unfold body_K_wrt_tau : core.

Definition body_Krcd_wrt_t Krcd1 := forall x1, lc_Krcd (open_Krcd_wrt_t Krcd1 (t_var_f x1)).

Definition body_Krcd_wrt_tau Krcd1 := forall alpha1, lc_Krcd (open_Krcd_wrt_tau Krcd1 (tau_var_f alpha1)).

#[export] Hint Unfold body_Krcd_wrt_t : core.

#[export] Hint Unfold body_Krcd_wrt_tau : core.

Definition body_Tau_wrt_tau Tau1 := forall alpha1, lc_Tau (open_Tau_wrt_tau Tau1 (tau_var_f alpha1)).

#[export] Hint Unfold body_Tau_wrt_tau : core.

Definition body_PI_wrt_tau PI1 := forall alpha1, lc_PI (open_PI_wrt_tau PI1 (tau_var_f alpha1)).

#[export] Hint Unfold body_PI_wrt_tau : core.

(* *********************************************************************** *)
(** * Tactic support *)

(** Additional hint declarations. *)

#[export] Hint Resolve Nat.add_le_mono : lngen.

(** Redefine some tactics. *)

Ltac default_case_split ::=
  first
    [ progress destruct_notin
    | progress destruct_sum
    | progress safe_f_equal
    ].

(* *********************************************************************** *)
(** * Theorems about [size] *)

Ltac default_auto ::= auto with arith lngen; tauto.
Ltac default_autorewrite ::= fail.

(* begin hide *)

Lemma size_tau_min_size_tyrcd_min_mutual :
(forall tau1, 1 <= size_tau tau1) /\
(forall tyrcd1, 1 <= size_tyrcd tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_tau_min :
forall tau1, 1 <= size_tau tau1.
Proof.
pose proof size_tau_min_size_tyrcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tau_min : lngen.

Lemma size_tyrcd_min :
forall tyrcd1, 1 <= size_tyrcd tyrcd1.
Proof.
pose proof size_tau_min_size_tyrcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tyrcd_min : lngen.

(* begin hide *)

Lemma size_D_min_mutual :
(forall D1, 1 <= size_D D1).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_D_min :
forall D1, 1 <= size_D D1.
Proof.
pose proof size_D_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_D_min : lngen.

(* begin hide *)

Lemma size_TS_min_mutual :
(forall TS1, 1 <= size_TS TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_TS_min :
forall TS1, 1 <= size_TS TS1.
Proof.
pose proof size_TS_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_TS_min : lngen.

(* begin hide *)

Lemma size_G_min_mutual :
(forall G1, 1 <= size_G G1).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_G_min :
forall G1, 1 <= size_G G1.
Proof.
pose proof size_G_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_G_min : lngen.

(* begin hide *)

Lemma size_H_min_mutual :
(forall H1, 1 <= size_H H1).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_H_min :
forall H1, 1 <= size_H H1.
Proof.
pose proof size_H_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_H_min : lngen.

(* begin hide *)

Lemma size_P_min_size_N_min_size_prcd_min_size_nrcd_min_mutual :
(forall P1, 1 <= size_P P1) /\
(forall N1, 1 <= size_N N1) /\
(forall prcd1, 1 <= size_prcd prcd1) /\
(forall nrcd1, 1 <= size_nrcd nrcd1).
Proof.
apply_mutual_ind P_N_prcd_nrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_P_min :
forall P1, 1 <= size_P P1.
Proof.
pose proof size_P_min_size_N_min_size_prcd_min_size_nrcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_P_min : lngen.

Lemma size_N_min :
forall N1, 1 <= size_N N1.
Proof.
pose proof size_P_min_size_N_min_size_prcd_min_size_nrcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_N_min : lngen.

Lemma size_prcd_min :
forall prcd1, 1 <= size_prcd prcd1.
Proof.
pose proof size_P_min_size_N_min_size_prcd_min_size_nrcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_prcd_min : lngen.

Lemma size_nrcd_min :
forall nrcd1, 1 <= size_nrcd nrcd1.
Proof.
pose proof size_P_min_size_N_min_size_prcd_min_size_nrcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_nrcd_min : lngen.

(* begin hide *)

Lemma size_Hp_min_mutual :
(forall Hp1, 1 <= size_Hp Hp1).
Proof.
apply_mutual_ind Hp_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_Hp_min :
forall Hp1, 1 <= size_Hp Hp1.
Proof.
pose proof size_Hp_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Hp_min : lngen.

(* begin hide *)

Lemma size_c_min_mutual :
(forall c1, 1 <= size_c c1).
Proof.
apply_mutual_ind c_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_c_min :
forall c1, 1 <= size_c c1.
Proof.
pose proof size_c_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_c_min : lngen.

(* begin hide *)

Lemma size_t_min_size_tmrcd_min_mutual :
(forall t1, 1 <= size_t t1) /\
(forall tmrcd1, 1 <= size_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_t_min :
forall t1, 1 <= size_t t1.
Proof.
pose proof size_t_min_size_tmrcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_min : lngen.

Lemma size_tmrcd_min :
forall tmrcd1, 1 <= size_tmrcd tmrcd1.
Proof.
pose proof size_t_min_size_tmrcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tmrcd_min : lngen.

(* begin hide *)

Lemma size_K_min_mutual :
(forall K1, 1 <= size_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_K_min :
forall K1, 1 <= size_K K1.
Proof.
pose proof size_K_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_K_min : lngen.

(* begin hide *)

Lemma size_Krcd_min_mutual :
(forall Krcd1, 1 <= size_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_Krcd_min :
forall Krcd1, 1 <= size_Krcd Krcd1.
Proof.
pose proof size_Krcd_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Krcd_min : lngen.

(* begin hide *)

Lemma size_Tau_min_mutual :
(forall Tau1, 1 <= size_Tau Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_Tau_min :
forall Tau1, 1 <= size_Tau Tau1.
Proof.
pose proof size_Tau_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Tau_min : lngen.

(* begin hide *)

Lemma size_PI_min_mutual :
(forall PI1, 1 <= size_PI PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_PI_min :
forall PI1, 1 <= size_PI PI1.
Proof.
pose proof size_PI_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_PI_min : lngen.

(* begin hide *)

Lemma size_field_name_min_mutual :
(forall field_name1, 1 <= size_field_name field_name1).
Proof.
apply_mutual_ind field_name_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_field_name_min :
forall field_name1, 1 <= size_field_name field_name1.
Proof.
pose proof size_field_name_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_field_name_min : lngen.

(* begin hide *)

Lemma size_s_min_mutual :
(forall s1, 1 <= size_s s1).
Proof.
apply_mutual_ind s_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_s_min :
forall s1, 1 <= size_s s1.
Proof.
pose proof size_s_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_s_min : lngen.

(* begin hide *)

Lemma size_tau_close_tau_wrt_tau_rec_size_tyrcd_close_tyrcd_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  size_tau (close_tau_wrt_tau_rec n1 alpha1 tau1) = size_tau tau1) /\
(forall tyrcd1 alpha1 n1,
  size_tyrcd (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1) = size_tyrcd tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_tau_close_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  size_tau (close_tau_wrt_tau_rec n1 alpha1 tau1) = size_tau tau1.
Proof.
pose proof size_tau_close_tau_wrt_tau_rec_size_tyrcd_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tau_close_tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_tau_close_tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tyrcd_close_tyrcd_wrt_tau_rec :
forall tyrcd1 alpha1 n1,
  size_tyrcd (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1) = size_tyrcd tyrcd1.
Proof.
pose proof size_tau_close_tau_wrt_tau_rec_size_tyrcd_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tyrcd_close_tyrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_tyrcd_close_tyrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_D_close_D_wrt_tau_rec_mutual :
(forall D1 alpha1 n1,
  size_D (close_D_wrt_tau_rec n1 alpha1 D1) = size_D D1).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_D_close_D_wrt_tau_rec :
forall D1 alpha1 n1,
  size_D (close_D_wrt_tau_rec n1 alpha1 D1) = size_D D1.
Proof.
pose proof size_D_close_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_D_close_D_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_D_close_D_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_TS_close_TS_wrt_tau_rec_mutual :
(forall TS1 alpha1 n1,
  size_TS (close_TS_wrt_tau_rec n1 alpha1 TS1) = size_TS TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_TS_close_TS_wrt_tau_rec :
forall TS1 alpha1 n1,
  size_TS (close_TS_wrt_tau_rec n1 alpha1 TS1) = size_TS TS1.
Proof.
pose proof size_TS_close_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_TS_close_TS_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_TS_close_TS_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_G_close_G_wrt_tau_rec_mutual :
(forall G1 alpha1 n1,
  size_G (close_G_wrt_tau_rec n1 alpha1 G1) = size_G G1).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_G_close_G_wrt_tau_rec :
forall G1 alpha1 n1,
  size_G (close_G_wrt_tau_rec n1 alpha1 G1) = size_G G1.
Proof.
pose proof size_G_close_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_G_close_G_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_G_close_G_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_H_close_H_wrt_tau_rec_mutual :
(forall H1 alpha1 n1,
  size_H (close_H_wrt_tau_rec n1 alpha1 H1) = size_H H1).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_H_close_H_wrt_tau_rec :
forall H1 alpha1 n1,
  size_H (close_H_wrt_tau_rec n1 alpha1 H1) = size_H H1.
Proof.
pose proof size_H_close_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_H_close_H_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_H_close_H_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_close_t_wrt_t_rec_size_tmrcd_close_tmrcd_wrt_t_rec_mutual :
(forall t1 x1 n1,
  size_t (close_t_wrt_t_rec n1 x1 t1) = size_t t1) /\
(forall tmrcd1 x1 n1,
  size_tmrcd (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) = size_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_t_close_t_wrt_t_rec :
forall t1 x1 n1,
  size_t (close_t_wrt_t_rec n1 x1 t1) = size_t t1.
Proof.
pose proof size_t_close_t_wrt_t_rec_size_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_close_t_wrt_t_rec : lngen.
#[export] Hint Rewrite size_t_close_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tmrcd_close_tmrcd_wrt_t_rec :
forall tmrcd1 x1 n1,
  size_tmrcd (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) = size_tmrcd tmrcd1.
Proof.
pose proof size_t_close_t_wrt_t_rec_size_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tmrcd_close_tmrcd_wrt_t_rec : lngen.
#[export] Hint Rewrite size_tmrcd_close_tmrcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_close_t_wrt_tau_rec_size_tmrcd_close_tmrcd_wrt_tau_rec_mutual :
(forall t1 alpha1 n1,
  size_t (close_t_wrt_tau_rec n1 alpha1 t1) = size_t t1) /\
(forall tmrcd1 alpha1 n1,
  size_tmrcd (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) = size_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_t_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  size_t (close_t_wrt_tau_rec n1 alpha1 t1) = size_t t1.
Proof.
pose proof size_t_close_t_wrt_tau_rec_size_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_close_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_t_close_t_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tmrcd_close_tmrcd_wrt_tau_rec :
forall tmrcd1 alpha1 n1,
  size_tmrcd (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) = size_tmrcd tmrcd1.
Proof.
pose proof size_t_close_t_wrt_tau_rec_size_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tmrcd_close_tmrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_tmrcd_close_tmrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_K_close_K_wrt_t_rec_mutual :
(forall K1 x1 n1,
  size_K (close_K_wrt_t_rec n1 x1 K1) = size_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_K_close_K_wrt_t_rec :
forall K1 x1 n1,
  size_K (close_K_wrt_t_rec n1 x1 K1) = size_K K1.
Proof.
pose proof size_K_close_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_K_close_K_wrt_t_rec : lngen.
#[export] Hint Rewrite size_K_close_K_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_K_close_K_wrt_tau_rec_mutual :
(forall K1 alpha1 n1,
  size_K (close_K_wrt_tau_rec n1 alpha1 K1) = size_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_K_close_K_wrt_tau_rec :
forall K1 alpha1 n1,
  size_K (close_K_wrt_tau_rec n1 alpha1 K1) = size_K K1.
Proof.
pose proof size_K_close_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_K_close_K_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_K_close_K_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_close_Krcd_wrt_t_rec_mutual :
(forall Krcd1 x1 n1,
  size_Krcd (close_Krcd_wrt_t_rec n1 x1 Krcd1) = size_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_close_Krcd_wrt_t_rec :
forall Krcd1 x1 n1,
  size_Krcd (close_Krcd_wrt_t_rec n1 x1 Krcd1) = size_Krcd Krcd1.
Proof.
pose proof size_Krcd_close_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Krcd_close_Krcd_wrt_t_rec : lngen.
#[export] Hint Rewrite size_Krcd_close_Krcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_close_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 alpha1 n1,
  size_Krcd (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) = size_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_close_Krcd_wrt_tau_rec :
forall Krcd1 alpha1 n1,
  size_Krcd (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) = size_Krcd Krcd1.
Proof.
pose proof size_Krcd_close_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Krcd_close_Krcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_Krcd_close_Krcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Tau_close_Tau_wrt_tau_rec_mutual :
(forall Tau1 alpha1 n1,
  size_Tau (close_Tau_wrt_tau_rec n1 alpha1 Tau1) = size_Tau Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Tau_close_Tau_wrt_tau_rec :
forall Tau1 alpha1 n1,
  size_Tau (close_Tau_wrt_tau_rec n1 alpha1 Tau1) = size_Tau Tau1.
Proof.
pose proof size_Tau_close_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Tau_close_Tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_Tau_close_Tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_PI_close_PI_wrt_tau_rec_mutual :
(forall PI1 alpha1 n1,
  size_PI (close_PI_wrt_tau_rec n1 alpha1 PI1) = size_PI PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_PI_close_PI_wrt_tau_rec :
forall PI1 alpha1 n1,
  size_PI (close_PI_wrt_tau_rec n1 alpha1 PI1) = size_PI PI1.
Proof.
pose proof size_PI_close_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_PI_close_PI_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_PI_close_PI_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

Lemma size_tau_close_tau_wrt_tau :
forall tau1 alpha1,
  size_tau (close_tau_wrt_tau alpha1 tau1) = size_tau tau1.
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tau_close_tau_wrt_tau : lngen.
#[export] Hint Rewrite size_tau_close_tau_wrt_tau using solve [auto] : lngen.

Lemma size_tyrcd_close_tyrcd_wrt_tau :
forall tyrcd1 alpha1,
  size_tyrcd (close_tyrcd_wrt_tau alpha1 tyrcd1) = size_tyrcd tyrcd1.
Proof.
unfold close_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tyrcd_close_tyrcd_wrt_tau : lngen.
#[export] Hint Rewrite size_tyrcd_close_tyrcd_wrt_tau using solve [auto] : lngen.

Lemma size_D_close_D_wrt_tau :
forall D1 alpha1,
  size_D (close_D_wrt_tau alpha1 D1) = size_D D1.
Proof.
unfold close_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_D_close_D_wrt_tau : lngen.
#[export] Hint Rewrite size_D_close_D_wrt_tau using solve [auto] : lngen.

Lemma size_TS_close_TS_wrt_tau :
forall TS1 alpha1,
  size_TS (close_TS_wrt_tau alpha1 TS1) = size_TS TS1.
Proof.
unfold close_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_TS_close_TS_wrt_tau : lngen.
#[export] Hint Rewrite size_TS_close_TS_wrt_tau using solve [auto] : lngen.

Lemma size_G_close_G_wrt_tau :
forall G1 alpha1,
  size_G (close_G_wrt_tau alpha1 G1) = size_G G1.
Proof.
unfold close_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_G_close_G_wrt_tau : lngen.
#[export] Hint Rewrite size_G_close_G_wrt_tau using solve [auto] : lngen.

Lemma size_H_close_H_wrt_tau :
forall H1 alpha1,
  size_H (close_H_wrt_tau alpha1 H1) = size_H H1.
Proof.
unfold close_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_H_close_H_wrt_tau : lngen.
#[export] Hint Rewrite size_H_close_H_wrt_tau using solve [auto] : lngen.

Lemma size_t_close_t_wrt_t :
forall t1 x1,
  size_t (close_t_wrt_t x1 t1) = size_t t1.
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_t_close_t_wrt_t : lngen.
#[export] Hint Rewrite size_t_close_t_wrt_t using solve [auto] : lngen.

Lemma size_tmrcd_close_tmrcd_wrt_t :
forall tmrcd1 x1,
  size_tmrcd (close_tmrcd_wrt_t x1 tmrcd1) = size_tmrcd tmrcd1.
Proof.
unfold close_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_tmrcd_close_tmrcd_wrt_t : lngen.
#[export] Hint Rewrite size_tmrcd_close_tmrcd_wrt_t using solve [auto] : lngen.

Lemma size_t_close_t_wrt_tau :
forall t1 alpha1,
  size_t (close_t_wrt_tau alpha1 t1) = size_t t1.
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_t_close_t_wrt_tau : lngen.
#[export] Hint Rewrite size_t_close_t_wrt_tau using solve [auto] : lngen.

Lemma size_tmrcd_close_tmrcd_wrt_tau :
forall tmrcd1 alpha1,
  size_tmrcd (close_tmrcd_wrt_tau alpha1 tmrcd1) = size_tmrcd tmrcd1.
Proof.
unfold close_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tmrcd_close_tmrcd_wrt_tau : lngen.
#[export] Hint Rewrite size_tmrcd_close_tmrcd_wrt_tau using solve [auto] : lngen.

Lemma size_K_close_K_wrt_t :
forall K1 x1,
  size_K (close_K_wrt_t x1 K1) = size_K K1.
Proof.
unfold close_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_K_close_K_wrt_t : lngen.
#[export] Hint Rewrite size_K_close_K_wrt_t using solve [auto] : lngen.

Lemma size_K_close_K_wrt_tau :
forall K1 alpha1,
  size_K (close_K_wrt_tau alpha1 K1) = size_K K1.
Proof.
unfold close_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_K_close_K_wrt_tau : lngen.
#[export] Hint Rewrite size_K_close_K_wrt_tau using solve [auto] : lngen.

Lemma size_Krcd_close_Krcd_wrt_t :
forall Krcd1 x1,
  size_Krcd (close_Krcd_wrt_t x1 Krcd1) = size_Krcd Krcd1.
Proof.
unfold close_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_Krcd_close_Krcd_wrt_t : lngen.
#[export] Hint Rewrite size_Krcd_close_Krcd_wrt_t using solve [auto] : lngen.

Lemma size_Krcd_close_Krcd_wrt_tau :
forall Krcd1 alpha1,
  size_Krcd (close_Krcd_wrt_tau alpha1 Krcd1) = size_Krcd Krcd1.
Proof.
unfold close_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_Krcd_close_Krcd_wrt_tau : lngen.
#[export] Hint Rewrite size_Krcd_close_Krcd_wrt_tau using solve [auto] : lngen.

Lemma size_Tau_close_Tau_wrt_tau :
forall Tau1 alpha1,
  size_Tau (close_Tau_wrt_tau alpha1 Tau1) = size_Tau Tau1.
Proof.
unfold close_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_Tau_close_Tau_wrt_tau : lngen.
#[export] Hint Rewrite size_Tau_close_Tau_wrt_tau using solve [auto] : lngen.

Lemma size_PI_close_PI_wrt_tau :
forall PI1 alpha1,
  size_PI (close_PI_wrt_tau alpha1 PI1) = size_PI PI1.
Proof.
unfold close_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_PI_close_PI_wrt_tau : lngen.
#[export] Hint Rewrite size_PI_close_PI_wrt_tau using solve [auto] : lngen.

(* begin hide *)

Lemma size_tau_open_tau_wrt_tau_rec_size_tyrcd_open_tyrcd_wrt_tau_rec_mutual :
(forall tau1 tau2 n1,
  size_tau tau1 <= size_tau (open_tau_wrt_tau_rec n1 tau2 tau1)) /\
(forall tyrcd1 tau1 n1,
  size_tyrcd tyrcd1 <= size_tyrcd (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_tau_open_tau_wrt_tau_rec :
forall tau1 tau2 n1,
  size_tau tau1 <= size_tau (open_tau_wrt_tau_rec n1 tau2 tau1).
Proof.
pose proof size_tau_open_tau_wrt_tau_rec_size_tyrcd_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tau_open_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tyrcd_open_tyrcd_wrt_tau_rec :
forall tyrcd1 tau1 n1,
  size_tyrcd tyrcd1 <= size_tyrcd (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1).
Proof.
pose proof size_tau_open_tau_wrt_tau_rec_size_tyrcd_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tyrcd_open_tyrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_D_open_D_wrt_tau_rec_mutual :
(forall D1 tau1 n1,
  size_D D1 <= size_D (open_D_wrt_tau_rec n1 tau1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_D_open_D_wrt_tau_rec :
forall D1 tau1 n1,
  size_D D1 <= size_D (open_D_wrt_tau_rec n1 tau1 D1).
Proof.
pose proof size_D_open_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_D_open_D_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_TS_open_TS_wrt_tau_rec_mutual :
(forall TS1 tau1 n1,
  size_TS TS1 <= size_TS (open_TS_wrt_tau_rec n1 tau1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_TS_open_TS_wrt_tau_rec :
forall TS1 tau1 n1,
  size_TS TS1 <= size_TS (open_TS_wrt_tau_rec n1 tau1 TS1).
Proof.
pose proof size_TS_open_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_TS_open_TS_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_G_open_G_wrt_tau_rec_mutual :
(forall G1 tau1 n1,
  size_G G1 <= size_G (open_G_wrt_tau_rec n1 tau1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_G_open_G_wrt_tau_rec :
forall G1 tau1 n1,
  size_G G1 <= size_G (open_G_wrt_tau_rec n1 tau1 G1).
Proof.
pose proof size_G_open_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_G_open_G_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_H_open_H_wrt_tau_rec_mutual :
(forall H1 tau1 n1,
  size_H H1 <= size_H (open_H_wrt_tau_rec n1 tau1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_H_open_H_wrt_tau_rec :
forall H1 tau1 n1,
  size_H H1 <= size_H (open_H_wrt_tau_rec n1 tau1 H1).
Proof.
pose proof size_H_open_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_H_open_H_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_t_rec_size_tmrcd_open_tmrcd_wrt_t_rec_mutual :
(forall t1 t2 n1,
  size_t t1 <= size_t (open_t_wrt_t_rec n1 t2 t1)) /\
(forall tmrcd1 t1 n1,
  size_tmrcd tmrcd1 <= size_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_t_rec :
forall t1 t2 n1,
  size_t t1 <= size_t (open_t_wrt_t_rec n1 t2 t1).
Proof.
pose proof size_t_open_t_wrt_t_rec_size_tmrcd_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tmrcd_open_tmrcd_wrt_t_rec :
forall tmrcd1 t1 n1,
  size_tmrcd tmrcd1 <= size_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1).
Proof.
pose proof size_t_open_t_wrt_t_rec_size_tmrcd_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tmrcd_open_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_tau_rec_size_tmrcd_open_tmrcd_wrt_tau_rec_mutual :
(forall t1 tau1 n1,
  size_t t1 <= size_t (open_t_wrt_tau_rec n1 tau1 t1)) /\
(forall tmrcd1 tau1 n1,
  size_tmrcd tmrcd1 <= size_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_tau_rec :
forall t1 tau1 n1,
  size_t t1 <= size_t (open_t_wrt_tau_rec n1 tau1 t1).
Proof.
pose proof size_t_open_t_wrt_tau_rec_size_tmrcd_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tmrcd_open_tmrcd_wrt_tau_rec :
forall tmrcd1 tau1 n1,
  size_tmrcd tmrcd1 <= size_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1).
Proof.
pose proof size_t_open_t_wrt_tau_rec_size_tmrcd_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tmrcd_open_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_K_open_K_wrt_t_rec_mutual :
(forall K1 t1 n1,
  size_K K1 <= size_K (open_K_wrt_t_rec n1 t1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_K_open_K_wrt_t_rec :
forall K1 t1 n1,
  size_K K1 <= size_K (open_K_wrt_t_rec n1 t1 K1).
Proof.
pose proof size_K_open_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_K_open_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_K_open_K_wrt_tau_rec_mutual :
(forall K1 tau1 n1,
  size_K K1 <= size_K (open_K_wrt_tau_rec n1 tau1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_K_open_K_wrt_tau_rec :
forall K1 tau1 n1,
  size_K K1 <= size_K (open_K_wrt_tau_rec n1 tau1 K1).
Proof.
pose proof size_K_open_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_K_open_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_open_Krcd_wrt_t_rec_mutual :
(forall Krcd1 t1 n1,
  size_Krcd Krcd1 <= size_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_open_Krcd_wrt_t_rec :
forall Krcd1 t1 n1,
  size_Krcd Krcd1 <= size_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1).
Proof.
pose proof size_Krcd_open_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Krcd_open_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_open_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 tau1 n1,
  size_Krcd Krcd1 <= size_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_open_Krcd_wrt_tau_rec :
forall Krcd1 tau1 n1,
  size_Krcd Krcd1 <= size_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1).
Proof.
pose proof size_Krcd_open_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Krcd_open_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Tau_open_Tau_wrt_tau_rec_mutual :
(forall Tau1 tau1 n1,
  size_Tau Tau1 <= size_Tau (open_Tau_wrt_tau_rec n1 tau1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Tau_open_Tau_wrt_tau_rec :
forall Tau1 tau1 n1,
  size_Tau Tau1 <= size_Tau (open_Tau_wrt_tau_rec n1 tau1 Tau1).
Proof.
pose proof size_Tau_open_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Tau_open_Tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_PI_open_PI_wrt_tau_rec_mutual :
(forall PI1 tau1 n1,
  size_PI PI1 <= size_PI (open_PI_wrt_tau_rec n1 tau1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_PI_open_PI_wrt_tau_rec :
forall PI1 tau1 n1,
  size_PI PI1 <= size_PI (open_PI_wrt_tau_rec n1 tau1 PI1).
Proof.
pose proof size_PI_open_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_PI_open_PI_wrt_tau_rec : lngen.

(* end hide *)

Lemma size_tau_open_tau_wrt_tau :
forall tau1 tau2,
  size_tau tau1 <= size_tau (open_tau_wrt_tau tau1 tau2).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tau_open_tau_wrt_tau : lngen.

Lemma size_tyrcd_open_tyrcd_wrt_tau :
forall tyrcd1 tau1,
  size_tyrcd tyrcd1 <= size_tyrcd (open_tyrcd_wrt_tau tyrcd1 tau1).
Proof.
unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tyrcd_open_tyrcd_wrt_tau : lngen.

Lemma size_D_open_D_wrt_tau :
forall D1 tau1,
  size_D D1 <= size_D (open_D_wrt_tau D1 tau1).
Proof.
unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_D_open_D_wrt_tau : lngen.

Lemma size_TS_open_TS_wrt_tau :
forall TS1 tau1,
  size_TS TS1 <= size_TS (open_TS_wrt_tau TS1 tau1).
Proof.
unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_TS_open_TS_wrt_tau : lngen.

Lemma size_G_open_G_wrt_tau :
forall G1 tau1,
  size_G G1 <= size_G (open_G_wrt_tau G1 tau1).
Proof.
unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_G_open_G_wrt_tau : lngen.

Lemma size_H_open_H_wrt_tau :
forall H1 tau1,
  size_H H1 <= size_H (open_H_wrt_tau H1 tau1).
Proof.
unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_H_open_H_wrt_tau : lngen.

Lemma size_t_open_t_wrt_t :
forall t1 t2,
  size_t t1 <= size_t (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_t : lngen.

Lemma size_tmrcd_open_tmrcd_wrt_t :
forall tmrcd1 t1,
  size_tmrcd tmrcd1 <= size_tmrcd (open_tmrcd_wrt_t tmrcd1 t1).
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_tmrcd_open_tmrcd_wrt_t : lngen.

Lemma size_t_open_t_wrt_tau :
forall t1 tau1,
  size_t t1 <= size_t (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_tau : lngen.

Lemma size_tmrcd_open_tmrcd_wrt_tau :
forall tmrcd1 tau1,
  size_tmrcd tmrcd1 <= size_tmrcd (open_tmrcd_wrt_tau tmrcd1 tau1).
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tmrcd_open_tmrcd_wrt_tau : lngen.

Lemma size_K_open_K_wrt_t :
forall K1 t1,
  size_K K1 <= size_K (open_K_wrt_t K1 t1).
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_K_open_K_wrt_t : lngen.

Lemma size_K_open_K_wrt_tau :
forall K1 tau1,
  size_K K1 <= size_K (open_K_wrt_tau K1 tau1).
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_K_open_K_wrt_tau : lngen.

Lemma size_Krcd_open_Krcd_wrt_t :
forall Krcd1 t1,
  size_Krcd Krcd1 <= size_Krcd (open_Krcd_wrt_t Krcd1 t1).
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_Krcd_open_Krcd_wrt_t : lngen.

Lemma size_Krcd_open_Krcd_wrt_tau :
forall Krcd1 tau1,
  size_Krcd Krcd1 <= size_Krcd (open_Krcd_wrt_tau Krcd1 tau1).
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_Krcd_open_Krcd_wrt_tau : lngen.

Lemma size_Tau_open_Tau_wrt_tau :
forall Tau1 tau1,
  size_Tau Tau1 <= size_Tau (open_Tau_wrt_tau Tau1 tau1).
Proof.
unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_Tau_open_Tau_wrt_tau : lngen.

Lemma size_PI_open_PI_wrt_tau :
forall PI1 tau1,
  size_PI PI1 <= size_PI (open_PI_wrt_tau PI1 tau1).
Proof.
unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_PI_open_PI_wrt_tau : lngen.

(* begin hide *)

Lemma size_tau_open_tau_wrt_tau_rec_var_size_tyrcd_open_tyrcd_wrt_tau_rec_var_mutual :
(forall tau1 alpha1 n1,
  size_tau (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1) = size_tau tau1) /\
(forall tyrcd1 alpha1 n1,
  size_tyrcd (open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd1) = size_tyrcd tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_tau_open_tau_wrt_tau_rec_var :
forall tau1 alpha1 n1,
  size_tau (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1) = size_tau tau1.
Proof.
pose proof size_tau_open_tau_wrt_tau_rec_var_size_tyrcd_open_tyrcd_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tau_open_tau_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_tau_open_tau_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tyrcd_open_tyrcd_wrt_tau_rec_var :
forall tyrcd1 alpha1 n1,
  size_tyrcd (open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd1) = size_tyrcd tyrcd1.
Proof.
pose proof size_tau_open_tau_wrt_tau_rec_var_size_tyrcd_open_tyrcd_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tyrcd_open_tyrcd_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_tyrcd_open_tyrcd_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_D_open_D_wrt_tau_rec_var_mutual :
(forall D1 alpha1 n1,
  size_D (open_D_wrt_tau_rec n1 (tau_var_f alpha1) D1) = size_D D1).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_D_open_D_wrt_tau_rec_var :
forall D1 alpha1 n1,
  size_D (open_D_wrt_tau_rec n1 (tau_var_f alpha1) D1) = size_D D1.
Proof.
pose proof size_D_open_D_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_D_open_D_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_D_open_D_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_TS_open_TS_wrt_tau_rec_var_mutual :
(forall TS1 alpha1 n1,
  size_TS (open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS1) = size_TS TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_TS_open_TS_wrt_tau_rec_var :
forall TS1 alpha1 n1,
  size_TS (open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS1) = size_TS TS1.
Proof.
pose proof size_TS_open_TS_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_TS_open_TS_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_TS_open_TS_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_G_open_G_wrt_tau_rec_var_mutual :
(forall G1 alpha1 n1,
  size_G (open_G_wrt_tau_rec n1 (tau_var_f alpha1) G1) = size_G G1).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_G_open_G_wrt_tau_rec_var :
forall G1 alpha1 n1,
  size_G (open_G_wrt_tau_rec n1 (tau_var_f alpha1) G1) = size_G G1.
Proof.
pose proof size_G_open_G_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_G_open_G_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_G_open_G_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_H_open_H_wrt_tau_rec_var_mutual :
(forall H1 alpha1 n1,
  size_H (open_H_wrt_tau_rec n1 (tau_var_f alpha1) H1) = size_H H1).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_H_open_H_wrt_tau_rec_var :
forall H1 alpha1 n1,
  size_H (open_H_wrt_tau_rec n1 (tau_var_f alpha1) H1) = size_H H1.
Proof.
pose proof size_H_open_H_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_H_open_H_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_H_open_H_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_t_rec_var_size_tmrcd_open_tmrcd_wrt_t_rec_var_mutual :
(forall t1 x1 n1,
  size_t (open_t_wrt_t_rec n1 (t_var_f x1) t1) = size_t t1) /\
(forall tmrcd1 x1 n1,
  size_tmrcd (open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1) = size_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_t_rec_var :
forall t1 x1 n1,
  size_t (open_t_wrt_t_rec n1 (t_var_f x1) t1) = size_t t1.
Proof.
pose proof size_t_open_t_wrt_t_rec_var_size_tmrcd_open_tmrcd_wrt_t_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_t_rec_var : lngen.
#[export] Hint Rewrite size_t_open_t_wrt_t_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tmrcd_open_tmrcd_wrt_t_rec_var :
forall tmrcd1 x1 n1,
  size_tmrcd (open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1) = size_tmrcd tmrcd1.
Proof.
pose proof size_t_open_t_wrt_t_rec_var_size_tmrcd_open_tmrcd_wrt_t_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tmrcd_open_tmrcd_wrt_t_rec_var : lngen.
#[export] Hint Rewrite size_tmrcd_open_tmrcd_wrt_t_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_tau_rec_var_size_tmrcd_open_tmrcd_wrt_tau_rec_var_mutual :
(forall t1 alpha1 n1,
  size_t (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1) = size_t t1) /\
(forall tmrcd1 alpha1 n1,
  size_tmrcd (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1) = size_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_tau_rec_var :
forall t1 alpha1 n1,
  size_t (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1) = size_t t1.
Proof.
pose proof size_t_open_t_wrt_tau_rec_var_size_tmrcd_open_tmrcd_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_t_open_t_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_tmrcd_open_tmrcd_wrt_tau_rec_var :
forall tmrcd1 alpha1 n1,
  size_tmrcd (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1) = size_tmrcd tmrcd1.
Proof.
pose proof size_t_open_t_wrt_tau_rec_var_size_tmrcd_open_tmrcd_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tmrcd_open_tmrcd_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_tmrcd_open_tmrcd_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_K_open_K_wrt_t_rec_var_mutual :
(forall K1 x1 n1,
  size_K (open_K_wrt_t_rec n1 (t_var_f x1) K1) = size_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_K_open_K_wrt_t_rec_var :
forall K1 x1 n1,
  size_K (open_K_wrt_t_rec n1 (t_var_f x1) K1) = size_K K1.
Proof.
pose proof size_K_open_K_wrt_t_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_K_open_K_wrt_t_rec_var : lngen.
#[export] Hint Rewrite size_K_open_K_wrt_t_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_K_open_K_wrt_tau_rec_var_mutual :
(forall K1 alpha1 n1,
  size_K (open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1) = size_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_K_open_K_wrt_tau_rec_var :
forall K1 alpha1 n1,
  size_K (open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1) = size_K K1.
Proof.
pose proof size_K_open_K_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_K_open_K_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_K_open_K_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_open_Krcd_wrt_t_rec_var_mutual :
(forall Krcd1 x1 n1,
  size_Krcd (open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1) = size_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_open_Krcd_wrt_t_rec_var :
forall Krcd1 x1 n1,
  size_Krcd (open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1) = size_Krcd Krcd1.
Proof.
pose proof size_Krcd_open_Krcd_wrt_t_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Krcd_open_Krcd_wrt_t_rec_var : lngen.
#[export] Hint Rewrite size_Krcd_open_Krcd_wrt_t_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_open_Krcd_wrt_tau_rec_var_mutual :
(forall Krcd1 alpha1 n1,
  size_Krcd (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1) = size_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Krcd_open_Krcd_wrt_tau_rec_var :
forall Krcd1 alpha1 n1,
  size_Krcd (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1) = size_Krcd Krcd1.
Proof.
pose proof size_Krcd_open_Krcd_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Krcd_open_Krcd_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_Krcd_open_Krcd_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_Tau_open_Tau_wrt_tau_rec_var_mutual :
(forall Tau1 alpha1 n1,
  size_Tau (open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau1) = size_Tau Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_Tau_open_Tau_wrt_tau_rec_var :
forall Tau1 alpha1 n1,
  size_Tau (open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau1) = size_Tau Tau1.
Proof.
pose proof size_Tau_open_Tau_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_Tau_open_Tau_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_Tau_open_Tau_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_PI_open_PI_wrt_tau_rec_var_mutual :
(forall PI1 alpha1 n1,
  size_PI (open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI1) = size_PI PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_PI_open_PI_wrt_tau_rec_var :
forall PI1 alpha1 n1,
  size_PI (open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI1) = size_PI PI1.
Proof.
pose proof size_PI_open_PI_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_PI_open_PI_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_PI_open_PI_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

Lemma size_tau_open_tau_wrt_tau_var :
forall tau1 alpha1,
  size_tau (open_tau_wrt_tau tau1 (tau_var_f alpha1)) = size_tau tau1.
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tau_open_tau_wrt_tau_var : lngen.
#[export] Hint Rewrite size_tau_open_tau_wrt_tau_var using solve [auto] : lngen.

Lemma size_tyrcd_open_tyrcd_wrt_tau_var :
forall tyrcd1 alpha1,
  size_tyrcd (open_tyrcd_wrt_tau tyrcd1 (tau_var_f alpha1)) = size_tyrcd tyrcd1.
Proof.
unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tyrcd_open_tyrcd_wrt_tau_var : lngen.
#[export] Hint Rewrite size_tyrcd_open_tyrcd_wrt_tau_var using solve [auto] : lngen.

Lemma size_D_open_D_wrt_tau_var :
forall D1 alpha1,
  size_D (open_D_wrt_tau D1 (tau_var_f alpha1)) = size_D D1.
Proof.
unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_D_open_D_wrt_tau_var : lngen.
#[export] Hint Rewrite size_D_open_D_wrt_tau_var using solve [auto] : lngen.

Lemma size_TS_open_TS_wrt_tau_var :
forall TS1 alpha1,
  size_TS (open_TS_wrt_tau TS1 (tau_var_f alpha1)) = size_TS TS1.
Proof.
unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_TS_open_TS_wrt_tau_var : lngen.
#[export] Hint Rewrite size_TS_open_TS_wrt_tau_var using solve [auto] : lngen.

Lemma size_G_open_G_wrt_tau_var :
forall G1 alpha1,
  size_G (open_G_wrt_tau G1 (tau_var_f alpha1)) = size_G G1.
Proof.
unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_G_open_G_wrt_tau_var : lngen.
#[export] Hint Rewrite size_G_open_G_wrt_tau_var using solve [auto] : lngen.

Lemma size_H_open_H_wrt_tau_var :
forall H1 alpha1,
  size_H (open_H_wrt_tau H1 (tau_var_f alpha1)) = size_H H1.
Proof.
unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_H_open_H_wrt_tau_var : lngen.
#[export] Hint Rewrite size_H_open_H_wrt_tau_var using solve [auto] : lngen.

Lemma size_t_open_t_wrt_t_var :
forall t1 x1,
  size_t (open_t_wrt_t t1 (t_var_f x1)) = size_t t1.
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_t_var : lngen.
#[export] Hint Rewrite size_t_open_t_wrt_t_var using solve [auto] : lngen.

Lemma size_tmrcd_open_tmrcd_wrt_t_var :
forall tmrcd1 x1,
  size_tmrcd (open_tmrcd_wrt_t tmrcd1 (t_var_f x1)) = size_tmrcd tmrcd1.
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_tmrcd_open_tmrcd_wrt_t_var : lngen.
#[export] Hint Rewrite size_tmrcd_open_tmrcd_wrt_t_var using solve [auto] : lngen.

Lemma size_t_open_t_wrt_tau_var :
forall t1 alpha1,
  size_t (open_t_wrt_tau t1 (tau_var_f alpha1)) = size_t t1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_tau_var : lngen.
#[export] Hint Rewrite size_t_open_t_wrt_tau_var using solve [auto] : lngen.

Lemma size_tmrcd_open_tmrcd_wrt_tau_var :
forall tmrcd1 alpha1,
  size_tmrcd (open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha1)) = size_tmrcd tmrcd1.
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tmrcd_open_tmrcd_wrt_tau_var : lngen.
#[export] Hint Rewrite size_tmrcd_open_tmrcd_wrt_tau_var using solve [auto] : lngen.

Lemma size_K_open_K_wrt_t_var :
forall K1 x1,
  size_K (open_K_wrt_t K1 (t_var_f x1)) = size_K K1.
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_K_open_K_wrt_t_var : lngen.
#[export] Hint Rewrite size_K_open_K_wrt_t_var using solve [auto] : lngen.

Lemma size_K_open_K_wrt_tau_var :
forall K1 alpha1,
  size_K (open_K_wrt_tau K1 (tau_var_f alpha1)) = size_K K1.
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_K_open_K_wrt_tau_var : lngen.
#[export] Hint Rewrite size_K_open_K_wrt_tau_var using solve [auto] : lngen.

Lemma size_Krcd_open_Krcd_wrt_t_var :
forall Krcd1 x1,
  size_Krcd (open_Krcd_wrt_t Krcd1 (t_var_f x1)) = size_Krcd Krcd1.
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_Krcd_open_Krcd_wrt_t_var : lngen.
#[export] Hint Rewrite size_Krcd_open_Krcd_wrt_t_var using solve [auto] : lngen.

Lemma size_Krcd_open_Krcd_wrt_tau_var :
forall Krcd1 alpha1,
  size_Krcd (open_Krcd_wrt_tau Krcd1 (tau_var_f alpha1)) = size_Krcd Krcd1.
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_Krcd_open_Krcd_wrt_tau_var : lngen.
#[export] Hint Rewrite size_Krcd_open_Krcd_wrt_tau_var using solve [auto] : lngen.

Lemma size_Tau_open_Tau_wrt_tau_var :
forall Tau1 alpha1,
  size_Tau (open_Tau_wrt_tau Tau1 (tau_var_f alpha1)) = size_Tau Tau1.
Proof.
unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_Tau_open_Tau_wrt_tau_var : lngen.
#[export] Hint Rewrite size_Tau_open_Tau_wrt_tau_var using solve [auto] : lngen.

Lemma size_PI_open_PI_wrt_tau_var :
forall PI1 alpha1,
  size_PI (open_PI_wrt_tau PI1 (tau_var_f alpha1)) = size_PI PI1.
Proof.
unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_PI_open_PI_wrt_tau_var : lngen.
#[export] Hint Rewrite size_PI_open_PI_wrt_tau_var using solve [auto] : lngen.

(* *********************************************************************** *)
(** * Theorems about [degree] *)

Ltac default_auto ::= auto with lngen; tauto.
Ltac default_autorewrite ::= fail.

(* begin hide *)

Lemma degree_tau_wrt_tau_S_degree_tyrcd_wrt_tau_S_mutual :
(forall n1 tau1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau (S n1) tau1) /\
(forall n1 tyrcd1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  degree_tyrcd_wrt_tau (S n1) tyrcd1).
Proof.
apply_mutual_ind degree_tau_wrt_tau_degree_tyrcd_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_tau_wrt_tau_S :
forall n1 tau1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau (S n1) tau1.
Proof.
pose proof degree_tau_wrt_tau_S_degree_tyrcd_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_S : lngen.

Lemma degree_tyrcd_wrt_tau_S :
forall n1 tyrcd1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  degree_tyrcd_wrt_tau (S n1) tyrcd1.
Proof.
pose proof degree_tau_wrt_tau_S_degree_tyrcd_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tyrcd_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_D_wrt_tau_S_mutual :
(forall n1 D1,
  degree_D_wrt_tau n1 D1 ->
  degree_D_wrt_tau (S n1) D1).
Proof.
apply_mutual_ind degree_D_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_D_wrt_tau_S :
forall n1 D1,
  degree_D_wrt_tau n1 D1 ->
  degree_D_wrt_tau (S n1) D1.
Proof.
pose proof degree_D_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_D_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_TS_wrt_tau_S_mutual :
(forall n1 TS1,
  degree_TS_wrt_tau n1 TS1 ->
  degree_TS_wrt_tau (S n1) TS1).
Proof.
apply_mutual_ind degree_TS_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_TS_wrt_tau_S :
forall n1 TS1,
  degree_TS_wrt_tau n1 TS1 ->
  degree_TS_wrt_tau (S n1) TS1.
Proof.
pose proof degree_TS_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_TS_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_G_wrt_tau_S_mutual :
(forall n1 G1,
  degree_G_wrt_tau n1 G1 ->
  degree_G_wrt_tau (S n1) G1).
Proof.
apply_mutual_ind degree_G_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_G_wrt_tau_S :
forall n1 G1,
  degree_G_wrt_tau n1 G1 ->
  degree_G_wrt_tau (S n1) G1.
Proof.
pose proof degree_G_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_G_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_H_wrt_tau_S_mutual :
(forall n1 H1,
  degree_H_wrt_tau n1 H1 ->
  degree_H_wrt_tau (S n1) H1).
Proof.
apply_mutual_ind degree_H_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_H_wrt_tau_S :
forall n1 H1,
  degree_H_wrt_tau n1 H1 ->
  degree_H_wrt_tau (S n1) H1.
Proof.
pose proof degree_H_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_H_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_t_wrt_t_S_degree_tmrcd_wrt_t_S_mutual :
(forall n1 t1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t (S n1) t1) /\
(forall n1 tmrcd1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t (S n1) tmrcd1).
Proof.
apply_mutual_ind degree_t_wrt_t_degree_tmrcd_wrt_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_t_wrt_t_S :
forall n1 t1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t (S n1) t1.
Proof.
pose proof degree_t_wrt_t_S_degree_tmrcd_wrt_t_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_S : lngen.

Lemma degree_tmrcd_wrt_t_S :
forall n1 tmrcd1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t (S n1) tmrcd1.
Proof.
pose proof degree_t_wrt_t_S_degree_tmrcd_wrt_t_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_S : lngen.

(* begin hide *)

Lemma degree_t_wrt_tau_S_degree_tmrcd_wrt_tau_S_mutual :
(forall n1 t1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau (S n1) t1) /\
(forall n1 tmrcd1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_tmrcd_wrt_tau (S n1) tmrcd1).
Proof.
apply_mutual_ind degree_t_wrt_tau_degree_tmrcd_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_t_wrt_tau_S :
forall n1 t1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau (S n1) t1.
Proof.
pose proof degree_t_wrt_tau_S_degree_tmrcd_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_S : lngen.

Lemma degree_tmrcd_wrt_tau_S :
forall n1 tmrcd1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_tmrcd_wrt_tau (S n1) tmrcd1.
Proof.
pose proof degree_t_wrt_tau_S_degree_tmrcd_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_K_wrt_t_S_mutual :
(forall n1 K1,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t (S n1) K1).
Proof.
apply_mutual_ind degree_K_wrt_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_K_wrt_t_S :
forall n1 K1,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t (S n1) K1.
Proof.
pose proof degree_K_wrt_t_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_t_S : lngen.

(* begin hide *)

Lemma degree_K_wrt_tau_S_mutual :
(forall n1 K1,
  degree_K_wrt_tau n1 K1 ->
  degree_K_wrt_tau (S n1) K1).
Proof.
apply_mutual_ind degree_K_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_K_wrt_tau_S :
forall n1 K1,
  degree_K_wrt_tau n1 K1 ->
  degree_K_wrt_tau (S n1) K1.
Proof.
pose proof degree_K_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_Krcd_wrt_t_S_mutual :
(forall n1 Krcd1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t (S n1) Krcd1).
Proof.
apply_mutual_ind degree_Krcd_wrt_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_Krcd_wrt_t_S :
forall n1 Krcd1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t (S n1) Krcd1.
Proof.
pose proof degree_Krcd_wrt_t_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_S : lngen.

(* begin hide *)

Lemma degree_Krcd_wrt_tau_S_mutual :
(forall n1 Krcd1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_Krcd_wrt_tau (S n1) Krcd1).
Proof.
apply_mutual_ind degree_Krcd_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_Krcd_wrt_tau_S :
forall n1 Krcd1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_Krcd_wrt_tau (S n1) Krcd1.
Proof.
pose proof degree_Krcd_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_Tau_wrt_tau_S_mutual :
(forall n1 Tau1,
  degree_Tau_wrt_tau n1 Tau1 ->
  degree_Tau_wrt_tau (S n1) Tau1).
Proof.
apply_mutual_ind degree_Tau_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_Tau_wrt_tau_S :
forall n1 Tau1,
  degree_Tau_wrt_tau n1 Tau1 ->
  degree_Tau_wrt_tau (S n1) Tau1.
Proof.
pose proof degree_Tau_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Tau_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_PI_wrt_tau_S_mutual :
(forall n1 PI1,
  degree_PI_wrt_tau n1 PI1 ->
  degree_PI_wrt_tau (S n1) PI1).
Proof.
apply_mutual_ind degree_PI_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_PI_wrt_tau_S :
forall n1 PI1,
  degree_PI_wrt_tau n1 PI1 ->
  degree_PI_wrt_tau (S n1) PI1.
Proof.
pose proof degree_PI_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_PI_wrt_tau_S : lngen.

Lemma degree_tau_wrt_tau_O :
forall n1 tau1,
  degree_tau_wrt_tau O tau1 ->
  degree_tau_wrt_tau n1 tau1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_O : lngen.

Lemma degree_tyrcd_wrt_tau_O :
forall n1 tyrcd1,
  degree_tyrcd_wrt_tau O tyrcd1 ->
  degree_tyrcd_wrt_tau n1 tyrcd1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_tyrcd_wrt_tau_O : lngen.

Lemma degree_D_wrt_tau_O :
forall n1 D1,
  degree_D_wrt_tau O D1 ->
  degree_D_wrt_tau n1 D1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_D_wrt_tau_O : lngen.

Lemma degree_TS_wrt_tau_O :
forall n1 TS1,
  degree_TS_wrt_tau O TS1 ->
  degree_TS_wrt_tau n1 TS1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_TS_wrt_tau_O : lngen.

Lemma degree_G_wrt_tau_O :
forall n1 G1,
  degree_G_wrt_tau O G1 ->
  degree_G_wrt_tau n1 G1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_G_wrt_tau_O : lngen.

Lemma degree_H_wrt_tau_O :
forall n1 H1,
  degree_H_wrt_tau O H1 ->
  degree_H_wrt_tau n1 H1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_H_wrt_tau_O : lngen.

Lemma degree_t_wrt_t_O :
forall n1 t1,
  degree_t_wrt_t O t1 ->
  degree_t_wrt_t n1 t1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_O : lngen.

Lemma degree_tmrcd_wrt_t_O :
forall n1 tmrcd1,
  degree_tmrcd_wrt_t O tmrcd1 ->
  degree_tmrcd_wrt_t n1 tmrcd1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_O : lngen.

Lemma degree_t_wrt_tau_O :
forall n1 t1,
  degree_t_wrt_tau O t1 ->
  degree_t_wrt_tau n1 t1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_O : lngen.

Lemma degree_tmrcd_wrt_tau_O :
forall n1 tmrcd1,
  degree_tmrcd_wrt_tau O tmrcd1 ->
  degree_tmrcd_wrt_tau n1 tmrcd1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_O : lngen.

Lemma degree_K_wrt_t_O :
forall n1 K1,
  degree_K_wrt_t O K1 ->
  degree_K_wrt_t n1 K1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_t_O : lngen.

Lemma degree_K_wrt_tau_O :
forall n1 K1,
  degree_K_wrt_tau O K1 ->
  degree_K_wrt_tau n1 K1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_O : lngen.

Lemma degree_Krcd_wrt_t_O :
forall n1 Krcd1,
  degree_Krcd_wrt_t O Krcd1 ->
  degree_Krcd_wrt_t n1 Krcd1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_O : lngen.

Lemma degree_Krcd_wrt_tau_O :
forall n1 Krcd1,
  degree_Krcd_wrt_tau O Krcd1 ->
  degree_Krcd_wrt_tau n1 Krcd1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_O : lngen.

Lemma degree_Tau_wrt_tau_O :
forall n1 Tau1,
  degree_Tau_wrt_tau O Tau1 ->
  degree_Tau_wrt_tau n1 Tau1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_Tau_wrt_tau_O : lngen.

Lemma degree_PI_wrt_tau_O :
forall n1 PI1,
  degree_PI_wrt_tau O PI1 ->
  degree_PI_wrt_tau n1 PI1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_PI_wrt_tau_O : lngen.

(* begin hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_rec_degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau (S n1) (close_tau_wrt_tau_rec n1 alpha1 tau1)) /\
(forall tyrcd1 alpha1 n1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  degree_tyrcd_wrt_tau (S n1) (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau (S n1) (close_tau_wrt_tau_rec n1 alpha1 tau1).
Proof.
pose proof degree_tau_wrt_tau_close_tau_wrt_tau_rec_degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_close_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec :
forall tyrcd1 alpha1 n1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  degree_tyrcd_wrt_tau (S n1) (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1).
Proof.
pose proof degree_tau_wrt_tau_close_tau_wrt_tau_rec_degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_D_wrt_tau_close_D_wrt_tau_rec_mutual :
(forall D1 alpha1 n1,
  degree_D_wrt_tau n1 D1 ->
  degree_D_wrt_tau (S n1) (close_D_wrt_tau_rec n1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_D_wrt_tau_close_D_wrt_tau_rec :
forall D1 alpha1 n1,
  degree_D_wrt_tau n1 D1 ->
  degree_D_wrt_tau (S n1) (close_D_wrt_tau_rec n1 alpha1 D1).
Proof.
pose proof degree_D_wrt_tau_close_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_D_wrt_tau_close_D_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_TS_wrt_tau_close_TS_wrt_tau_rec_mutual :
(forall TS1 alpha1 n1,
  degree_TS_wrt_tau n1 TS1 ->
  degree_TS_wrt_tau (S n1) (close_TS_wrt_tau_rec n1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_TS_wrt_tau_close_TS_wrt_tau_rec :
forall TS1 alpha1 n1,
  degree_TS_wrt_tau n1 TS1 ->
  degree_TS_wrt_tau (S n1) (close_TS_wrt_tau_rec n1 alpha1 TS1).
Proof.
pose proof degree_TS_wrt_tau_close_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_TS_wrt_tau_close_TS_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_G_wrt_tau_close_G_wrt_tau_rec_mutual :
(forall G1 alpha1 n1,
  degree_G_wrt_tau n1 G1 ->
  degree_G_wrt_tau (S n1) (close_G_wrt_tau_rec n1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_G_wrt_tau_close_G_wrt_tau_rec :
forall G1 alpha1 n1,
  degree_G_wrt_tau n1 G1 ->
  degree_G_wrt_tau (S n1) (close_G_wrt_tau_rec n1 alpha1 G1).
Proof.
pose proof degree_G_wrt_tau_close_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_G_wrt_tau_close_G_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_H_wrt_tau_close_H_wrt_tau_rec_mutual :
(forall H1 alpha1 n1,
  degree_H_wrt_tau n1 H1 ->
  degree_H_wrt_tau (S n1) (close_H_wrt_tau_rec n1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_H_wrt_tau_close_H_wrt_tau_rec :
forall H1 alpha1 n1,
  degree_H_wrt_tau n1 H1 ->
  degree_H_wrt_tau (S n1) (close_H_wrt_tau_rec n1 alpha1 H1).
Proof.
pose proof degree_H_wrt_tau_close_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_H_wrt_tau_close_H_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_t_rec_degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec_mutual :
(forall t1 x1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t (S n1) (close_t_wrt_t_rec n1 x1 t1)) /\
(forall tmrcd1 x1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t (S n1) (close_tmrcd_wrt_t_rec n1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_t_rec :
forall t1 x1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t (S n1) (close_t_wrt_t_rec n1 x1 t1).
Proof.
pose proof degree_t_wrt_t_close_t_wrt_t_rec_degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_close_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec :
forall tmrcd1 x1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t (S n1) (close_tmrcd_wrt_t_rec n1 x1 tmrcd1).
Proof.
pose proof degree_t_wrt_t_close_t_wrt_t_rec_degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_tau_rec_degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec_mutual :
(forall t1 alpha1 n1 n2,
  degree_t_wrt_t n2 t1 ->
  degree_t_wrt_t n2 (close_t_wrt_tau_rec n1 alpha1 t1)) /\
(forall tmrcd1 alpha1 n1 n2,
  degree_tmrcd_wrt_t n2 tmrcd1 ->
  degree_tmrcd_wrt_t n2 (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_tau_rec :
forall t1 alpha1 n1 n2,
  degree_t_wrt_t n2 t1 ->
  degree_t_wrt_t n2 (close_t_wrt_tau_rec n1 alpha1 t1).
Proof.
pose proof degree_t_wrt_t_close_t_wrt_tau_rec_degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_close_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec :
forall tmrcd1 alpha1 n1 n2,
  degree_tmrcd_wrt_t n2 tmrcd1 ->
  degree_tmrcd_wrt_t n2 (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1).
Proof.
pose proof degree_t_wrt_t_close_t_wrt_tau_rec_degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_t_rec_degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec_mutual :
(forall t1 x1 n1 n2,
  degree_t_wrt_tau n2 t1 ->
  degree_t_wrt_tau n2 (close_t_wrt_t_rec n1 x1 t1)) /\
(forall tmrcd1 x1 n1 n2,
  degree_tmrcd_wrt_tau n2 tmrcd1 ->
  degree_tmrcd_wrt_tau n2 (close_tmrcd_wrt_t_rec n1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_t_rec :
forall t1 x1 n1 n2,
  degree_t_wrt_tau n2 t1 ->
  degree_t_wrt_tau n2 (close_t_wrt_t_rec n1 x1 t1).
Proof.
pose proof degree_t_wrt_tau_close_t_wrt_t_rec_degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_close_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec :
forall tmrcd1 x1 n1 n2,
  degree_tmrcd_wrt_tau n2 tmrcd1 ->
  degree_tmrcd_wrt_tau n2 (close_tmrcd_wrt_t_rec n1 x1 tmrcd1).
Proof.
pose proof degree_t_wrt_tau_close_t_wrt_t_rec_degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_tau_rec_degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec_mutual :
(forall t1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau (S n1) (close_t_wrt_tau_rec n1 alpha1 t1)) /\
(forall tmrcd1 alpha1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_tmrcd_wrt_tau (S n1) (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau (S n1) (close_t_wrt_tau_rec n1 alpha1 t1).
Proof.
pose proof degree_t_wrt_tau_close_t_wrt_tau_rec_degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_close_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec :
forall tmrcd1 alpha1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_tmrcd_wrt_tau (S n1) (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1).
Proof.
pose proof degree_t_wrt_tau_close_t_wrt_tau_rec_degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_close_K_wrt_t_rec_mutual :
(forall K1 x1 n1,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t (S n1) (close_K_wrt_t_rec n1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_close_K_wrt_t_rec :
forall K1 x1 n1,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t (S n1) (close_K_wrt_t_rec n1 x1 K1).
Proof.
pose proof degree_K_wrt_t_close_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_t_close_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_close_K_wrt_tau_rec_mutual :
(forall K1 alpha1 n1 n2,
  degree_K_wrt_t n2 K1 ->
  degree_K_wrt_t n2 (close_K_wrt_tau_rec n1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_close_K_wrt_tau_rec :
forall K1 alpha1 n1 n2,
  degree_K_wrt_t n2 K1 ->
  degree_K_wrt_t n2 (close_K_wrt_tau_rec n1 alpha1 K1).
Proof.
pose proof degree_K_wrt_t_close_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_t_close_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_close_K_wrt_t_rec_mutual :
(forall K1 x1 n1 n2,
  degree_K_wrt_tau n2 K1 ->
  degree_K_wrt_tau n2 (close_K_wrt_t_rec n1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_close_K_wrt_t_rec :
forall K1 x1 n1 n2,
  degree_K_wrt_tau n2 K1 ->
  degree_K_wrt_tau n2 (close_K_wrt_t_rec n1 x1 K1).
Proof.
pose proof degree_K_wrt_tau_close_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_close_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_close_K_wrt_tau_rec_mutual :
(forall K1 alpha1 n1,
  degree_K_wrt_tau n1 K1 ->
  degree_K_wrt_tau (S n1) (close_K_wrt_tau_rec n1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_close_K_wrt_tau_rec :
forall K1 alpha1 n1,
  degree_K_wrt_tau n1 K1 ->
  degree_K_wrt_tau (S n1) (close_K_wrt_tau_rec n1 alpha1 K1).
Proof.
pose proof degree_K_wrt_tau_close_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_close_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_t_rec_mutual :
(forall Krcd1 x1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t (S n1) (close_Krcd_wrt_t_rec n1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_t_rec :
forall Krcd1 x1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t (S n1) (close_Krcd_wrt_t_rec n1 x1 Krcd1).
Proof.
pose proof degree_Krcd_wrt_t_close_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_close_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 alpha1 n1 n2,
  degree_Krcd_wrt_t n2 Krcd1 ->
  degree_Krcd_wrt_t n2 (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_tau_rec :
forall Krcd1 alpha1 n1 n2,
  degree_Krcd_wrt_t n2 Krcd1 ->
  degree_Krcd_wrt_t n2 (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1).
Proof.
pose proof degree_Krcd_wrt_t_close_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_close_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_t_rec_mutual :
(forall Krcd1 x1 n1 n2,
  degree_Krcd_wrt_tau n2 Krcd1 ->
  degree_Krcd_wrt_tau n2 (close_Krcd_wrt_t_rec n1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_t_rec :
forall Krcd1 x1 n1 n2,
  degree_Krcd_wrt_tau n2 Krcd1 ->
  degree_Krcd_wrt_tau n2 (close_Krcd_wrt_t_rec n1 x1 Krcd1).
Proof.
pose proof degree_Krcd_wrt_tau_close_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_close_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 alpha1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_Krcd_wrt_tau (S n1) (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_tau_rec :
forall Krcd1 alpha1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_Krcd_wrt_tau (S n1) (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1).
Proof.
pose proof degree_Krcd_wrt_tau_close_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_close_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Tau_wrt_tau_close_Tau_wrt_tau_rec_mutual :
(forall Tau1 alpha1 n1,
  degree_Tau_wrt_tau n1 Tau1 ->
  degree_Tau_wrt_tau (S n1) (close_Tau_wrt_tau_rec n1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Tau_wrt_tau_close_Tau_wrt_tau_rec :
forall Tau1 alpha1 n1,
  degree_Tau_wrt_tau n1 Tau1 ->
  degree_Tau_wrt_tau (S n1) (close_Tau_wrt_tau_rec n1 alpha1 Tau1).
Proof.
pose proof degree_Tau_wrt_tau_close_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Tau_wrt_tau_close_Tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_PI_wrt_tau_close_PI_wrt_tau_rec_mutual :
(forall PI1 alpha1 n1,
  degree_PI_wrt_tau n1 PI1 ->
  degree_PI_wrt_tau (S n1) (close_PI_wrt_tau_rec n1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_PI_wrt_tau_close_PI_wrt_tau_rec :
forall PI1 alpha1 n1,
  degree_PI_wrt_tau n1 PI1 ->
  degree_PI_wrt_tau (S n1) (close_PI_wrt_tau_rec n1 alpha1 PI1).
Proof.
pose proof degree_PI_wrt_tau_close_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_PI_wrt_tau_close_PI_wrt_tau_rec : lngen.

(* end hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau :
forall tau1 alpha1,
  degree_tau_wrt_tau 0 tau1 ->
  degree_tau_wrt_tau 1 (close_tau_wrt_tau alpha1 tau1).
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_close_tau_wrt_tau : lngen.

Lemma degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau :
forall tyrcd1 alpha1,
  degree_tyrcd_wrt_tau 0 tyrcd1 ->
  degree_tyrcd_wrt_tau 1 (close_tyrcd_wrt_tau alpha1 tyrcd1).
Proof.
unfold close_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau : lngen.

Lemma degree_D_wrt_tau_close_D_wrt_tau :
forall D1 alpha1,
  degree_D_wrt_tau 0 D1 ->
  degree_D_wrt_tau 1 (close_D_wrt_tau alpha1 D1).
Proof.
unfold close_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_D_wrt_tau_close_D_wrt_tau : lngen.

Lemma degree_TS_wrt_tau_close_TS_wrt_tau :
forall TS1 alpha1,
  degree_TS_wrt_tau 0 TS1 ->
  degree_TS_wrt_tau 1 (close_TS_wrt_tau alpha1 TS1).
Proof.
unfold close_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_TS_wrt_tau_close_TS_wrt_tau : lngen.

Lemma degree_G_wrt_tau_close_G_wrt_tau :
forall G1 alpha1,
  degree_G_wrt_tau 0 G1 ->
  degree_G_wrt_tau 1 (close_G_wrt_tau alpha1 G1).
Proof.
unfold close_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_G_wrt_tau_close_G_wrt_tau : lngen.

Lemma degree_H_wrt_tau_close_H_wrt_tau :
forall H1 alpha1,
  degree_H_wrt_tau 0 H1 ->
  degree_H_wrt_tau 1 (close_H_wrt_tau alpha1 H1).
Proof.
unfold close_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_H_wrt_tau_close_H_wrt_tau : lngen.

Lemma degree_t_wrt_t_close_t_wrt_t :
forall t1 x1,
  degree_t_wrt_t 0 t1 ->
  degree_t_wrt_t 1 (close_t_wrt_t x1 t1).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_close_t_wrt_t : lngen.

Lemma degree_tmrcd_wrt_t_close_tmrcd_wrt_t :
forall tmrcd1 x1,
  degree_tmrcd_wrt_t 0 tmrcd1 ->
  degree_tmrcd_wrt_t 1 (close_tmrcd_wrt_t x1 tmrcd1).
Proof.
unfold close_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_close_tmrcd_wrt_t : lngen.

Lemma degree_t_wrt_t_close_t_wrt_tau :
forall t1 alpha1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (close_t_wrt_tau alpha1 t1).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_close_t_wrt_tau : lngen.

Lemma degree_tmrcd_wrt_t_close_tmrcd_wrt_tau :
forall tmrcd1 alpha1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t n1 (close_tmrcd_wrt_tau alpha1 tmrcd1).
Proof.
unfold close_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_close_tmrcd_wrt_tau : lngen.

Lemma degree_t_wrt_tau_close_t_wrt_t :
forall t1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 (close_t_wrt_t x1 t1).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_close_t_wrt_t : lngen.

Lemma degree_tmrcd_wrt_tau_close_tmrcd_wrt_t :
forall tmrcd1 x1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_tmrcd_wrt_tau n1 (close_tmrcd_wrt_t x1 tmrcd1).
Proof.
unfold close_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_close_tmrcd_wrt_t : lngen.

Lemma degree_t_wrt_tau_close_t_wrt_tau :
forall t1 alpha1,
  degree_t_wrt_tau 0 t1 ->
  degree_t_wrt_tau 1 (close_t_wrt_tau alpha1 t1).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_close_t_wrt_tau : lngen.

Lemma degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau :
forall tmrcd1 alpha1,
  degree_tmrcd_wrt_tau 0 tmrcd1 ->
  degree_tmrcd_wrt_tau 1 (close_tmrcd_wrt_tau alpha1 tmrcd1).
Proof.
unfold close_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau : lngen.

Lemma degree_K_wrt_t_close_K_wrt_t :
forall K1 x1,
  degree_K_wrt_t 0 K1 ->
  degree_K_wrt_t 1 (close_K_wrt_t x1 K1).
Proof.
unfold close_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_t_close_K_wrt_t : lngen.

Lemma degree_K_wrt_t_close_K_wrt_tau :
forall K1 alpha1 n1,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t n1 (close_K_wrt_tau alpha1 K1).
Proof.
unfold close_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_t_close_K_wrt_tau : lngen.

Lemma degree_K_wrt_tau_close_K_wrt_t :
forall K1 x1 n1,
  degree_K_wrt_tau n1 K1 ->
  degree_K_wrt_tau n1 (close_K_wrt_t x1 K1).
Proof.
unfold close_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_close_K_wrt_t : lngen.

Lemma degree_K_wrt_tau_close_K_wrt_tau :
forall K1 alpha1,
  degree_K_wrt_tau 0 K1 ->
  degree_K_wrt_tau 1 (close_K_wrt_tau alpha1 K1).
Proof.
unfold close_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_close_K_wrt_tau : lngen.

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_t :
forall Krcd1 x1,
  degree_Krcd_wrt_t 0 Krcd1 ->
  degree_Krcd_wrt_t 1 (close_Krcd_wrt_t x1 Krcd1).
Proof.
unfold close_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_close_Krcd_wrt_t : lngen.

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_tau :
forall Krcd1 alpha1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t n1 (close_Krcd_wrt_tau alpha1 Krcd1).
Proof.
unfold close_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_close_Krcd_wrt_tau : lngen.

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_t :
forall Krcd1 x1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_Krcd_wrt_tau n1 (close_Krcd_wrt_t x1 Krcd1).
Proof.
unfold close_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_close_Krcd_wrt_t : lngen.

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_tau :
forall Krcd1 alpha1,
  degree_Krcd_wrt_tau 0 Krcd1 ->
  degree_Krcd_wrt_tau 1 (close_Krcd_wrt_tau alpha1 Krcd1).
Proof.
unfold close_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_close_Krcd_wrt_tau : lngen.

Lemma degree_Tau_wrt_tau_close_Tau_wrt_tau :
forall Tau1 alpha1,
  degree_Tau_wrt_tau 0 Tau1 ->
  degree_Tau_wrt_tau 1 (close_Tau_wrt_tau alpha1 Tau1).
Proof.
unfold close_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_Tau_wrt_tau_close_Tau_wrt_tau : lngen.

Lemma degree_PI_wrt_tau_close_PI_wrt_tau :
forall PI1 alpha1,
  degree_PI_wrt_tau 0 PI1 ->
  degree_PI_wrt_tau 1 (close_PI_wrt_tau alpha1 PI1).
Proof.
unfold close_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_PI_wrt_tau_close_PI_wrt_tau : lngen.

(* begin hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv_degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec_inv_mutual :
(forall tau1 alpha1 n1,
  degree_tau_wrt_tau (S n1) (close_tau_wrt_tau_rec n1 alpha1 tau1) ->
  degree_tau_wrt_tau n1 tau1) /\
(forall tyrcd1 alpha1 n1,
  degree_tyrcd_wrt_tau (S n1) (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1) ->
  degree_tyrcd_wrt_tau n1 tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv :
forall tau1 alpha1 n1,
  degree_tau_wrt_tau (S n1) (close_tau_wrt_tau_rec n1 alpha1 tau1) ->
  degree_tau_wrt_tau n1 tau1.
Proof.
pose proof degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv_degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec_inv :
forall tyrcd1 alpha1 n1,
  degree_tyrcd_wrt_tau (S n1) (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1) ->
  degree_tyrcd_wrt_tau n1 tyrcd1.
Proof.
pose proof degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv_degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_D_wrt_tau_close_D_wrt_tau_rec_inv_mutual :
(forall D1 alpha1 n1,
  degree_D_wrt_tau (S n1) (close_D_wrt_tau_rec n1 alpha1 D1) ->
  degree_D_wrt_tau n1 D1).
Proof.
apply_mutual_ind D_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_D_wrt_tau_close_D_wrt_tau_rec_inv :
forall D1 alpha1 n1,
  degree_D_wrt_tau (S n1) (close_D_wrt_tau_rec n1 alpha1 D1) ->
  degree_D_wrt_tau n1 D1.
Proof.
pose proof degree_D_wrt_tau_close_D_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_D_wrt_tau_close_D_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_TS_wrt_tau_close_TS_wrt_tau_rec_inv_mutual :
(forall TS1 alpha1 n1,
  degree_TS_wrt_tau (S n1) (close_TS_wrt_tau_rec n1 alpha1 TS1) ->
  degree_TS_wrt_tau n1 TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_TS_wrt_tau_close_TS_wrt_tau_rec_inv :
forall TS1 alpha1 n1,
  degree_TS_wrt_tau (S n1) (close_TS_wrt_tau_rec n1 alpha1 TS1) ->
  degree_TS_wrt_tau n1 TS1.
Proof.
pose proof degree_TS_wrt_tau_close_TS_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_TS_wrt_tau_close_TS_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_G_wrt_tau_close_G_wrt_tau_rec_inv_mutual :
(forall G1 alpha1 n1,
  degree_G_wrt_tau (S n1) (close_G_wrt_tau_rec n1 alpha1 G1) ->
  degree_G_wrt_tau n1 G1).
Proof.
apply_mutual_ind G_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_G_wrt_tau_close_G_wrt_tau_rec_inv :
forall G1 alpha1 n1,
  degree_G_wrt_tau (S n1) (close_G_wrt_tau_rec n1 alpha1 G1) ->
  degree_G_wrt_tau n1 G1.
Proof.
pose proof degree_G_wrt_tau_close_G_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_G_wrt_tau_close_G_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_H_wrt_tau_close_H_wrt_tau_rec_inv_mutual :
(forall H1 alpha1 n1,
  degree_H_wrt_tau (S n1) (close_H_wrt_tau_rec n1 alpha1 H1) ->
  degree_H_wrt_tau n1 H1).
Proof.
apply_mutual_ind H_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_H_wrt_tau_close_H_wrt_tau_rec_inv :
forall H1 alpha1 n1,
  degree_H_wrt_tau (S n1) (close_H_wrt_tau_rec n1 alpha1 H1) ->
  degree_H_wrt_tau n1 H1.
Proof.
pose proof degree_H_wrt_tau_close_H_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_H_wrt_tau_close_H_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_t_rec_inv_degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec_inv_mutual :
(forall t1 x1 n1,
  degree_t_wrt_t (S n1) (close_t_wrt_t_rec n1 x1 t1) ->
  degree_t_wrt_t n1 t1) /\
(forall tmrcd1 x1 n1,
  degree_tmrcd_wrt_t (S n1) (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) ->
  degree_tmrcd_wrt_t n1 tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_t_rec_inv :
forall t1 x1 n1,
  degree_t_wrt_t (S n1) (close_t_wrt_t_rec n1 x1 t1) ->
  degree_t_wrt_t n1 t1.
Proof.
pose proof degree_t_wrt_t_close_t_wrt_t_rec_inv_degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_t_close_t_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec_inv :
forall tmrcd1 x1 n1,
  degree_tmrcd_wrt_t (S n1) (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) ->
  degree_tmrcd_wrt_t n1 tmrcd1.
Proof.
pose proof degree_t_wrt_t_close_t_wrt_t_rec_inv_degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_t_close_tmrcd_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_tau_rec_inv_degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec_inv_mutual :
(forall t1 alpha1 n1 n2,
  degree_t_wrt_t n2 (close_t_wrt_tau_rec n1 alpha1 t1) ->
  degree_t_wrt_t n2 t1) /\
(forall tmrcd1 alpha1 n1 n2,
  degree_tmrcd_wrt_t n2 (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) ->
  degree_tmrcd_wrt_t n2 tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_tau_rec_inv :
forall t1 alpha1 n1 n2,
  degree_t_wrt_t n2 (close_t_wrt_tau_rec n1 alpha1 t1) ->
  degree_t_wrt_t n2 t1.
Proof.
pose proof degree_t_wrt_t_close_t_wrt_tau_rec_inv_degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_t_close_t_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec_inv :
forall tmrcd1 alpha1 n1 n2,
  degree_tmrcd_wrt_t n2 (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) ->
  degree_tmrcd_wrt_t n2 tmrcd1.
Proof.
pose proof degree_t_wrt_t_close_t_wrt_tau_rec_inv_degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_t_rec_inv_degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec_inv_mutual :
(forall t1 x1 n1 n2,
  degree_t_wrt_tau n2 (close_t_wrt_t_rec n1 x1 t1) ->
  degree_t_wrt_tau n2 t1) /\
(forall tmrcd1 x1 n1 n2,
  degree_tmrcd_wrt_tau n2 (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) ->
  degree_tmrcd_wrt_tau n2 tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_t_rec_inv :
forall t1 x1 n1 n2,
  degree_t_wrt_tau n2 (close_t_wrt_t_rec n1 x1 t1) ->
  degree_t_wrt_tau n2 t1.
Proof.
pose proof degree_t_wrt_tau_close_t_wrt_t_rec_inv_degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_close_t_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec_inv :
forall tmrcd1 x1 n1 n2,
  degree_tmrcd_wrt_tau n2 (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) ->
  degree_tmrcd_wrt_tau n2 tmrcd1.
Proof.
pose proof degree_t_wrt_tau_close_t_wrt_t_rec_inv_degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_tau_rec_inv_degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec_inv_mutual :
(forall t1 alpha1 n1,
  degree_t_wrt_tau (S n1) (close_t_wrt_tau_rec n1 alpha1 t1) ->
  degree_t_wrt_tau n1 t1) /\
(forall tmrcd1 alpha1 n1,
  degree_tmrcd_wrt_tau (S n1) (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) ->
  degree_tmrcd_wrt_tau n1 tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_tau_rec_inv :
forall t1 alpha1 n1,
  degree_t_wrt_tau (S n1) (close_t_wrt_tau_rec n1 alpha1 t1) ->
  degree_t_wrt_tau n1 t1.
Proof.
pose proof degree_t_wrt_tau_close_t_wrt_tau_rec_inv_degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_close_t_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec_inv :
forall tmrcd1 alpha1 n1,
  degree_tmrcd_wrt_tau (S n1) (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) ->
  degree_tmrcd_wrt_tau n1 tmrcd1.
Proof.
pose proof degree_t_wrt_tau_close_t_wrt_tau_rec_inv_degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_close_K_wrt_t_rec_inv_mutual :
(forall K1 x1 n1,
  degree_K_wrt_t (S n1) (close_K_wrt_t_rec n1 x1 K1) ->
  degree_K_wrt_t n1 K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_close_K_wrt_t_rec_inv :
forall K1 x1 n1,
  degree_K_wrt_t (S n1) (close_K_wrt_t_rec n1 x1 K1) ->
  degree_K_wrt_t n1 K1.
Proof.
pose proof degree_K_wrt_t_close_K_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_K_wrt_t_close_K_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_close_K_wrt_tau_rec_inv_mutual :
(forall K1 alpha1 n1 n2,
  degree_K_wrt_t n2 (close_K_wrt_tau_rec n1 alpha1 K1) ->
  degree_K_wrt_t n2 K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_close_K_wrt_tau_rec_inv :
forall K1 alpha1 n1 n2,
  degree_K_wrt_t n2 (close_K_wrt_tau_rec n1 alpha1 K1) ->
  degree_K_wrt_t n2 K1.
Proof.
pose proof degree_K_wrt_t_close_K_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_K_wrt_t_close_K_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_close_K_wrt_t_rec_inv_mutual :
(forall K1 x1 n1 n2,
  degree_K_wrt_tau n2 (close_K_wrt_t_rec n1 x1 K1) ->
  degree_K_wrt_tau n2 K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_close_K_wrt_t_rec_inv :
forall K1 x1 n1 n2,
  degree_K_wrt_tau n2 (close_K_wrt_t_rec n1 x1 K1) ->
  degree_K_wrt_tau n2 K1.
Proof.
pose proof degree_K_wrt_tau_close_K_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_K_wrt_tau_close_K_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_close_K_wrt_tau_rec_inv_mutual :
(forall K1 alpha1 n1,
  degree_K_wrt_tau (S n1) (close_K_wrt_tau_rec n1 alpha1 K1) ->
  degree_K_wrt_tau n1 K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_close_K_wrt_tau_rec_inv :
forall K1 alpha1 n1,
  degree_K_wrt_tau (S n1) (close_K_wrt_tau_rec n1 alpha1 K1) ->
  degree_K_wrt_tau n1 K1.
Proof.
pose proof degree_K_wrt_tau_close_K_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_K_wrt_tau_close_K_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_t_rec_inv_mutual :
(forall Krcd1 x1 n1,
  degree_Krcd_wrt_t (S n1) (close_Krcd_wrt_t_rec n1 x1 Krcd1) ->
  degree_Krcd_wrt_t n1 Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_t_rec_inv :
forall Krcd1 x1 n1,
  degree_Krcd_wrt_t (S n1) (close_Krcd_wrt_t_rec n1 x1 Krcd1) ->
  degree_Krcd_wrt_t n1 Krcd1.
Proof.
pose proof degree_Krcd_wrt_t_close_Krcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_t_close_Krcd_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_tau_rec_inv_mutual :
(forall Krcd1 alpha1 n1 n2,
  degree_Krcd_wrt_t n2 (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) ->
  degree_Krcd_wrt_t n2 Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_tau_rec_inv :
forall Krcd1 alpha1 n1 n2,
  degree_Krcd_wrt_t n2 (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) ->
  degree_Krcd_wrt_t n2 Krcd1.
Proof.
pose proof degree_Krcd_wrt_t_close_Krcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_t_close_Krcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_t_rec_inv_mutual :
(forall Krcd1 x1 n1 n2,
  degree_Krcd_wrt_tau n2 (close_Krcd_wrt_t_rec n1 x1 Krcd1) ->
  degree_Krcd_wrt_tau n2 Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_t_rec_inv :
forall Krcd1 x1 n1 n2,
  degree_Krcd_wrt_tau n2 (close_Krcd_wrt_t_rec n1 x1 Krcd1) ->
  degree_Krcd_wrt_tau n2 Krcd1.
Proof.
pose proof degree_Krcd_wrt_tau_close_Krcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_tau_close_Krcd_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_tau_rec_inv_mutual :
(forall Krcd1 alpha1 n1,
  degree_Krcd_wrt_tau (S n1) (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) ->
  degree_Krcd_wrt_tau n1 Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_tau_rec_inv :
forall Krcd1 alpha1 n1,
  degree_Krcd_wrt_tau (S n1) (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) ->
  degree_Krcd_wrt_tau n1 Krcd1.
Proof.
pose proof degree_Krcd_wrt_tau_close_Krcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_tau_close_Krcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Tau_wrt_tau_close_Tau_wrt_tau_rec_inv_mutual :
(forall Tau1 alpha1 n1,
  degree_Tau_wrt_tau (S n1) (close_Tau_wrt_tau_rec n1 alpha1 Tau1) ->
  degree_Tau_wrt_tau n1 Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Tau_wrt_tau_close_Tau_wrt_tau_rec_inv :
forall Tau1 alpha1 n1,
  degree_Tau_wrt_tau (S n1) (close_Tau_wrt_tau_rec n1 alpha1 Tau1) ->
  degree_Tau_wrt_tau n1 Tau1.
Proof.
pose proof degree_Tau_wrt_tau_close_Tau_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Tau_wrt_tau_close_Tau_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_PI_wrt_tau_close_PI_wrt_tau_rec_inv_mutual :
(forall PI1 alpha1 n1,
  degree_PI_wrt_tau (S n1) (close_PI_wrt_tau_rec n1 alpha1 PI1) ->
  degree_PI_wrt_tau n1 PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_PI_wrt_tau_close_PI_wrt_tau_rec_inv :
forall PI1 alpha1 n1,
  degree_PI_wrt_tau (S n1) (close_PI_wrt_tau_rec n1 alpha1 PI1) ->
  degree_PI_wrt_tau n1 PI1.
Proof.
pose proof degree_PI_wrt_tau_close_PI_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_PI_wrt_tau_close_PI_wrt_tau_rec_inv : lngen.

(* end hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_inv :
forall tau1 alpha1,
  degree_tau_wrt_tau 1 (close_tau_wrt_tau alpha1 tau1) ->
  degree_tau_wrt_tau 0 tau1.
Proof.
unfold close_tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tau_wrt_tau_close_tau_wrt_tau_inv : lngen.

Lemma degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_inv :
forall tyrcd1 alpha1,
  degree_tyrcd_wrt_tau 1 (close_tyrcd_wrt_tau alpha1 tyrcd1) ->
  degree_tyrcd_wrt_tau 0 tyrcd1.
Proof.
unfold close_tyrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tyrcd_wrt_tau_close_tyrcd_wrt_tau_inv : lngen.

Lemma degree_D_wrt_tau_close_D_wrt_tau_inv :
forall D1 alpha1,
  degree_D_wrt_tau 1 (close_D_wrt_tau alpha1 D1) ->
  degree_D_wrt_tau 0 D1.
Proof.
unfold close_D_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_D_wrt_tau_close_D_wrt_tau_inv : lngen.

Lemma degree_TS_wrt_tau_close_TS_wrt_tau_inv :
forall TS1 alpha1,
  degree_TS_wrt_tau 1 (close_TS_wrt_tau alpha1 TS1) ->
  degree_TS_wrt_tau 0 TS1.
Proof.
unfold close_TS_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_TS_wrt_tau_close_TS_wrt_tau_inv : lngen.

Lemma degree_G_wrt_tau_close_G_wrt_tau_inv :
forall G1 alpha1,
  degree_G_wrt_tau 1 (close_G_wrt_tau alpha1 G1) ->
  degree_G_wrt_tau 0 G1.
Proof.
unfold close_G_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_G_wrt_tau_close_G_wrt_tau_inv : lngen.

Lemma degree_H_wrt_tau_close_H_wrt_tau_inv :
forall H1 alpha1,
  degree_H_wrt_tau 1 (close_H_wrt_tau alpha1 H1) ->
  degree_H_wrt_tau 0 H1.
Proof.
unfold close_H_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_H_wrt_tau_close_H_wrt_tau_inv : lngen.

Lemma degree_t_wrt_t_close_t_wrt_t_inv :
forall t1 x1,
  degree_t_wrt_t 1 (close_t_wrt_t x1 t1) ->
  degree_t_wrt_t 0 t1.
Proof.
unfold close_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_t_close_t_wrt_t_inv : lngen.

Lemma degree_tmrcd_wrt_t_close_tmrcd_wrt_t_inv :
forall tmrcd1 x1,
  degree_tmrcd_wrt_t 1 (close_tmrcd_wrt_t x1 tmrcd1) ->
  degree_tmrcd_wrt_t 0 tmrcd1.
Proof.
unfold close_tmrcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_t_close_tmrcd_wrt_t_inv : lngen.

Lemma degree_t_wrt_t_close_t_wrt_tau_inv :
forall t1 alpha1 n1,
  degree_t_wrt_t n1 (close_t_wrt_tau alpha1 t1) ->
  degree_t_wrt_t n1 t1.
Proof.
unfold close_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_t_close_t_wrt_tau_inv : lngen.

Lemma degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_inv :
forall tmrcd1 alpha1 n1,
  degree_tmrcd_wrt_t n1 (close_tmrcd_wrt_tau alpha1 tmrcd1) ->
  degree_tmrcd_wrt_t n1 tmrcd1.
Proof.
unfold close_tmrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_t_close_tmrcd_wrt_tau_inv : lngen.

Lemma degree_t_wrt_tau_close_t_wrt_t_inv :
forall t1 x1 n1,
  degree_t_wrt_tau n1 (close_t_wrt_t x1 t1) ->
  degree_t_wrt_tau n1 t1.
Proof.
unfold close_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_close_t_wrt_t_inv : lngen.

Lemma degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_inv :
forall tmrcd1 x1 n1,
  degree_tmrcd_wrt_tau n1 (close_tmrcd_wrt_t x1 tmrcd1) ->
  degree_tmrcd_wrt_tau n1 tmrcd1.
Proof.
unfold close_tmrcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_tau_close_tmrcd_wrt_t_inv : lngen.

Lemma degree_t_wrt_tau_close_t_wrt_tau_inv :
forall t1 alpha1,
  degree_t_wrt_tau 1 (close_t_wrt_tau alpha1 t1) ->
  degree_t_wrt_tau 0 t1.
Proof.
unfold close_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_close_t_wrt_tau_inv : lngen.

Lemma degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_inv :
forall tmrcd1 alpha1,
  degree_tmrcd_wrt_tau 1 (close_tmrcd_wrt_tau alpha1 tmrcd1) ->
  degree_tmrcd_wrt_tau 0 tmrcd1.
Proof.
unfold close_tmrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_tau_close_tmrcd_wrt_tau_inv : lngen.

Lemma degree_K_wrt_t_close_K_wrt_t_inv :
forall K1 x1,
  degree_K_wrt_t 1 (close_K_wrt_t x1 K1) ->
  degree_K_wrt_t 0 K1.
Proof.
unfold close_K_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_K_wrt_t_close_K_wrt_t_inv : lngen.

Lemma degree_K_wrt_t_close_K_wrt_tau_inv :
forall K1 alpha1 n1,
  degree_K_wrt_t n1 (close_K_wrt_tau alpha1 K1) ->
  degree_K_wrt_t n1 K1.
Proof.
unfold close_K_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_K_wrt_t_close_K_wrt_tau_inv : lngen.

Lemma degree_K_wrt_tau_close_K_wrt_t_inv :
forall K1 x1 n1,
  degree_K_wrt_tau n1 (close_K_wrt_t x1 K1) ->
  degree_K_wrt_tau n1 K1.
Proof.
unfold close_K_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_K_wrt_tau_close_K_wrt_t_inv : lngen.

Lemma degree_K_wrt_tau_close_K_wrt_tau_inv :
forall K1 alpha1,
  degree_K_wrt_tau 1 (close_K_wrt_tau alpha1 K1) ->
  degree_K_wrt_tau 0 K1.
Proof.
unfold close_K_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_K_wrt_tau_close_K_wrt_tau_inv : lngen.

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_t_inv :
forall Krcd1 x1,
  degree_Krcd_wrt_t 1 (close_Krcd_wrt_t x1 Krcd1) ->
  degree_Krcd_wrt_t 0 Krcd1.
Proof.
unfold close_Krcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_t_close_Krcd_wrt_t_inv : lngen.

Lemma degree_Krcd_wrt_t_close_Krcd_wrt_tau_inv :
forall Krcd1 alpha1 n1,
  degree_Krcd_wrt_t n1 (close_Krcd_wrt_tau alpha1 Krcd1) ->
  degree_Krcd_wrt_t n1 Krcd1.
Proof.
unfold close_Krcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_t_close_Krcd_wrt_tau_inv : lngen.

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_t_inv :
forall Krcd1 x1 n1,
  degree_Krcd_wrt_tau n1 (close_Krcd_wrt_t x1 Krcd1) ->
  degree_Krcd_wrt_tau n1 Krcd1.
Proof.
unfold close_Krcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_tau_close_Krcd_wrt_t_inv : lngen.

Lemma degree_Krcd_wrt_tau_close_Krcd_wrt_tau_inv :
forall Krcd1 alpha1,
  degree_Krcd_wrt_tau 1 (close_Krcd_wrt_tau alpha1 Krcd1) ->
  degree_Krcd_wrt_tau 0 Krcd1.
Proof.
unfold close_Krcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_tau_close_Krcd_wrt_tau_inv : lngen.

Lemma degree_Tau_wrt_tau_close_Tau_wrt_tau_inv :
forall Tau1 alpha1,
  degree_Tau_wrt_tau 1 (close_Tau_wrt_tau alpha1 Tau1) ->
  degree_Tau_wrt_tau 0 Tau1.
Proof.
unfold close_Tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Tau_wrt_tau_close_Tau_wrt_tau_inv : lngen.

Lemma degree_PI_wrt_tau_close_PI_wrt_tau_inv :
forall PI1 alpha1,
  degree_PI_wrt_tau 1 (close_PI_wrt_tau alpha1 PI1) ->
  degree_PI_wrt_tau 0 PI1.
Proof.
unfold close_PI_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_PI_wrt_tau_close_PI_wrt_tau_inv : lngen.

(* begin hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_rec_degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec_mutual :
(forall tau1 tau2 n1,
  degree_tau_wrt_tau (S n1) tau1 ->
  degree_tau_wrt_tau n1 tau2 ->
  degree_tau_wrt_tau n1 (open_tau_wrt_tau_rec n1 tau2 tau1)) /\
(forall tyrcd1 tau1 n1,
  degree_tyrcd_wrt_tau (S n1) tyrcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_tyrcd_wrt_tau n1 (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_rec :
forall tau1 tau2 n1,
  degree_tau_wrt_tau (S n1) tau1 ->
  degree_tau_wrt_tau n1 tau2 ->
  degree_tau_wrt_tau n1 (open_tau_wrt_tau_rec n1 tau2 tau1).
Proof.
pose proof degree_tau_wrt_tau_open_tau_wrt_tau_rec_degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_open_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec :
forall tyrcd1 tau1 n1,
  degree_tyrcd_wrt_tau (S n1) tyrcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_tyrcd_wrt_tau n1 (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1).
Proof.
pose proof degree_tau_wrt_tau_open_tau_wrt_tau_rec_degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_D_wrt_tau_open_D_wrt_tau_rec_mutual :
(forall D1 tau1 n1,
  degree_D_wrt_tau (S n1) D1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_D_wrt_tau n1 (open_D_wrt_tau_rec n1 tau1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_D_wrt_tau_open_D_wrt_tau_rec :
forall D1 tau1 n1,
  degree_D_wrt_tau (S n1) D1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_D_wrt_tau n1 (open_D_wrt_tau_rec n1 tau1 D1).
Proof.
pose proof degree_D_wrt_tau_open_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_D_wrt_tau_open_D_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_TS_wrt_tau_open_TS_wrt_tau_rec_mutual :
(forall TS1 tau1 n1,
  degree_TS_wrt_tau (S n1) TS1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_TS_wrt_tau n1 (open_TS_wrt_tau_rec n1 tau1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_TS_wrt_tau_open_TS_wrt_tau_rec :
forall TS1 tau1 n1,
  degree_TS_wrt_tau (S n1) TS1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_TS_wrt_tau n1 (open_TS_wrt_tau_rec n1 tau1 TS1).
Proof.
pose proof degree_TS_wrt_tau_open_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_TS_wrt_tau_open_TS_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_G_wrt_tau_open_G_wrt_tau_rec_mutual :
(forall G1 tau1 n1,
  degree_G_wrt_tau (S n1) G1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_G_wrt_tau n1 (open_G_wrt_tau_rec n1 tau1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_G_wrt_tau_open_G_wrt_tau_rec :
forall G1 tau1 n1,
  degree_G_wrt_tau (S n1) G1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_G_wrt_tau n1 (open_G_wrt_tau_rec n1 tau1 G1).
Proof.
pose proof degree_G_wrt_tau_open_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_G_wrt_tau_open_G_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_H_wrt_tau_open_H_wrt_tau_rec_mutual :
(forall H1 tau1 n1,
  degree_H_wrt_tau (S n1) H1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_H_wrt_tau n1 (open_H_wrt_tau_rec n1 tau1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_H_wrt_tau_open_H_wrt_tau_rec :
forall H1 tau1 n1,
  degree_H_wrt_tau (S n1) H1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_H_wrt_tau n1 (open_H_wrt_tau_rec n1 tau1 H1).
Proof.
pose proof degree_H_wrt_tau_open_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_H_wrt_tau_open_H_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_t_rec_degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec_mutual :
(forall t1 t2 n1,
  degree_t_wrt_t (S n1) t1 ->
  degree_t_wrt_t n1 t2 ->
  degree_t_wrt_t n1 (open_t_wrt_t_rec n1 t2 t1)) /\
(forall tmrcd1 t1 n1,
  degree_tmrcd_wrt_t (S n1) tmrcd1 ->
  degree_t_wrt_t n1 t1 ->
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_t_rec n1 t1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_t_rec :
forall t1 t2 n1,
  degree_t_wrt_t (S n1) t1 ->
  degree_t_wrt_t n1 t2 ->
  degree_t_wrt_t n1 (open_t_wrt_t_rec n1 t2 t1).
Proof.
pose proof degree_t_wrt_t_open_t_wrt_t_rec_degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec :
forall tmrcd1 t1 n1,
  degree_tmrcd_wrt_t (S n1) tmrcd1 ->
  degree_t_wrt_t n1 t1 ->
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_t_rec n1 t1 tmrcd1).
Proof.
pose proof degree_t_wrt_t_open_t_wrt_t_rec_degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_tau_rec_degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec_mutual :
(forall t1 tau1 n1 n2,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (open_t_wrt_tau_rec n2 tau1 t1)) /\
(forall tmrcd1 tau1 n1 n2,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_tau_rec n2 tau1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_tau_rec :
forall t1 tau1 n1 n2,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (open_t_wrt_tau_rec n2 tau1 t1).
Proof.
pose proof degree_t_wrt_t_open_t_wrt_tau_rec_degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec :
forall tmrcd1 tau1 n1 n2,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_tau_rec n2 tau1 tmrcd1).
Proof.
pose proof degree_t_wrt_t_open_t_wrt_tau_rec_degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_t_rec_degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec_mutual :
(forall t1 t2 n1 n2,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (open_t_wrt_t_rec n2 t2 t1)) /\
(forall tmrcd1 t1 n1 n2,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_t_rec n2 t1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_t_rec :
forall t1 t2 n1 n2,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (open_t_wrt_t_rec n2 t2 t1).
Proof.
pose proof degree_t_wrt_tau_open_t_wrt_t_rec_degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec :
forall tmrcd1 t1 n1 n2,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_t_rec n2 t1 tmrcd1).
Proof.
pose proof degree_t_wrt_tau_open_t_wrt_t_rec_degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_tau_rec_degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec_mutual :
(forall t1 tau1 n1,
  degree_t_wrt_tau (S n1) t1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_t_wrt_tau n1 (open_t_wrt_tau_rec n1 tau1 t1)) /\
(forall tmrcd1 tau1 n1,
  degree_tmrcd_wrt_tau (S n1) tmrcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_tau_rec :
forall t1 tau1 n1,
  degree_t_wrt_tau (S n1) t1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_t_wrt_tau n1 (open_t_wrt_tau_rec n1 tau1 t1).
Proof.
pose proof degree_t_wrt_tau_open_t_wrt_tau_rec_degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec :
forall tmrcd1 tau1 n1,
  degree_tmrcd_wrt_tau (S n1) tmrcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1).
Proof.
pose proof degree_t_wrt_tau_open_t_wrt_tau_rec_degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_open_K_wrt_t_rec_mutual :
(forall K1 t1 n1,
  degree_K_wrt_t (S n1) K1 ->
  degree_t_wrt_t n1 t1 ->
  degree_K_wrt_t n1 (open_K_wrt_t_rec n1 t1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_open_K_wrt_t_rec :
forall K1 t1 n1,
  degree_K_wrt_t (S n1) K1 ->
  degree_t_wrt_t n1 t1 ->
  degree_K_wrt_t n1 (open_K_wrt_t_rec n1 t1 K1).
Proof.
pose proof degree_K_wrt_t_open_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_t_open_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_open_K_wrt_tau_rec_mutual :
(forall K1 tau1 n1 n2,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t n1 (open_K_wrt_tau_rec n2 tau1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_open_K_wrt_tau_rec :
forall K1 tau1 n1 n2,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t n1 (open_K_wrt_tau_rec n2 tau1 K1).
Proof.
pose proof degree_K_wrt_t_open_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_t_open_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_open_K_wrt_t_rec_mutual :
(forall K1 t1 n1 n2,
  degree_K_wrt_tau n1 K1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_K_wrt_tau n1 (open_K_wrt_t_rec n2 t1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_open_K_wrt_t_rec :
forall K1 t1 n1 n2,
  degree_K_wrt_tau n1 K1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_K_wrt_tau n1 (open_K_wrt_t_rec n2 t1 K1).
Proof.
pose proof degree_K_wrt_tau_open_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_open_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_open_K_wrt_tau_rec_mutual :
(forall K1 tau1 n1,
  degree_K_wrt_tau (S n1) K1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_K_wrt_tau n1 (open_K_wrt_tau_rec n1 tau1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_open_K_wrt_tau_rec :
forall K1 tau1 n1,
  degree_K_wrt_tau (S n1) K1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_K_wrt_tau n1 (open_K_wrt_tau_rec n1 tau1 K1).
Proof.
pose proof degree_K_wrt_tau_open_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_open_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_t_rec_mutual :
(forall Krcd1 t1 n1,
  degree_Krcd_wrt_t (S n1) Krcd1 ->
  degree_t_wrt_t n1 t1 ->
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_t_rec n1 t1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_t_rec :
forall Krcd1 t1 n1,
  degree_Krcd_wrt_t (S n1) Krcd1 ->
  degree_t_wrt_t n1 t1 ->
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_t_rec n1 t1 Krcd1).
Proof.
pose proof degree_Krcd_wrt_t_open_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_open_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 tau1 n1 n2,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_tau_rec n2 tau1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_tau_rec :
forall Krcd1 tau1 n1 n2,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_tau_rec n2 tau1 Krcd1).
Proof.
pose proof degree_Krcd_wrt_t_open_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_open_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_t_rec_mutual :
(forall Krcd1 t1 n1 n2,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_t_rec n2 t1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_t_rec :
forall Krcd1 t1 n1 n2,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_t_rec n2 t1 Krcd1).
Proof.
pose proof degree_Krcd_wrt_tau_open_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_open_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 tau1 n1,
  degree_Krcd_wrt_tau (S n1) Krcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_tau_rec n1 tau1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_tau_rec :
forall Krcd1 tau1 n1,
  degree_Krcd_wrt_tau (S n1) Krcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_tau_rec n1 tau1 Krcd1).
Proof.
pose proof degree_Krcd_wrt_tau_open_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_open_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Tau_wrt_tau_open_Tau_wrt_tau_rec_mutual :
(forall Tau1 tau1 n1,
  degree_Tau_wrt_tau (S n1) Tau1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_Tau_wrt_tau n1 (open_Tau_wrt_tau_rec n1 tau1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Tau_wrt_tau_open_Tau_wrt_tau_rec :
forall Tau1 tau1 n1,
  degree_Tau_wrt_tau (S n1) Tau1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_Tau_wrt_tau n1 (open_Tau_wrt_tau_rec n1 tau1 Tau1).
Proof.
pose proof degree_Tau_wrt_tau_open_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Tau_wrt_tau_open_Tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_PI_wrt_tau_open_PI_wrt_tau_rec_mutual :
(forall PI1 tau1 n1,
  degree_PI_wrt_tau (S n1) PI1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_PI_wrt_tau n1 (open_PI_wrt_tau_rec n1 tau1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_PI_wrt_tau_open_PI_wrt_tau_rec :
forall PI1 tau1 n1,
  degree_PI_wrt_tau (S n1) PI1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_PI_wrt_tau n1 (open_PI_wrt_tau_rec n1 tau1 PI1).
Proof.
pose proof degree_PI_wrt_tau_open_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_PI_wrt_tau_open_PI_wrt_tau_rec : lngen.

(* end hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau :
forall tau1 tau2,
  degree_tau_wrt_tau 1 tau1 ->
  degree_tau_wrt_tau 0 tau2 ->
  degree_tau_wrt_tau 0 (open_tau_wrt_tau tau1 tau2).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_open_tau_wrt_tau : lngen.

Lemma degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau :
forall tyrcd1 tau1,
  degree_tyrcd_wrt_tau 1 tyrcd1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_tyrcd_wrt_tau 0 (open_tyrcd_wrt_tau tyrcd1 tau1).
Proof.
unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau : lngen.

Lemma degree_D_wrt_tau_open_D_wrt_tau :
forall D1 tau1,
  degree_D_wrt_tau 1 D1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_D_wrt_tau 0 (open_D_wrt_tau D1 tau1).
Proof.
unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_D_wrt_tau_open_D_wrt_tau : lngen.

Lemma degree_TS_wrt_tau_open_TS_wrt_tau :
forall TS1 tau1,
  degree_TS_wrt_tau 1 TS1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_TS_wrt_tau 0 (open_TS_wrt_tau TS1 tau1).
Proof.
unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_TS_wrt_tau_open_TS_wrt_tau : lngen.

Lemma degree_G_wrt_tau_open_G_wrt_tau :
forall G1 tau1,
  degree_G_wrt_tau 1 G1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_G_wrt_tau 0 (open_G_wrt_tau G1 tau1).
Proof.
unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_G_wrt_tau_open_G_wrt_tau : lngen.

Lemma degree_H_wrt_tau_open_H_wrt_tau :
forall H1 tau1,
  degree_H_wrt_tau 1 H1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_H_wrt_tau 0 (open_H_wrt_tau H1 tau1).
Proof.
unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_H_wrt_tau_open_H_wrt_tau : lngen.

Lemma degree_t_wrt_t_open_t_wrt_t :
forall t1 t2,
  degree_t_wrt_t 1 t1 ->
  degree_t_wrt_t 0 t2 ->
  degree_t_wrt_t 0 (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_open_t_wrt_t : lngen.

Lemma degree_tmrcd_wrt_t_open_tmrcd_wrt_t :
forall tmrcd1 t1,
  degree_tmrcd_wrt_t 1 tmrcd1 ->
  degree_t_wrt_t 0 t1 ->
  degree_tmrcd_wrt_t 0 (open_tmrcd_wrt_t tmrcd1 t1).
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_open_tmrcd_wrt_t : lngen.

Lemma degree_t_wrt_t_open_t_wrt_tau :
forall t1 tau1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_open_t_wrt_tau : lngen.

Lemma degree_tmrcd_wrt_t_open_tmrcd_wrt_tau :
forall tmrcd1 tau1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_tau tmrcd1 tau1).
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_open_tmrcd_wrt_tau : lngen.

Lemma degree_t_wrt_tau_open_t_wrt_t :
forall t1 t2 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_open_t_wrt_t : lngen.

Lemma degree_tmrcd_wrt_tau_open_tmrcd_wrt_t :
forall tmrcd1 t1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_t tmrcd1 t1).
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_open_tmrcd_wrt_t : lngen.

Lemma degree_t_wrt_tau_open_t_wrt_tau :
forall t1 tau1,
  degree_t_wrt_tau 1 t1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_t_wrt_tau 0 (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_open_t_wrt_tau : lngen.

Lemma degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau :
forall tmrcd1 tau1,
  degree_tmrcd_wrt_tau 1 tmrcd1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_tmrcd_wrt_tau 0 (open_tmrcd_wrt_tau tmrcd1 tau1).
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau : lngen.

Lemma degree_K_wrt_t_open_K_wrt_t :
forall K1 t1,
  degree_K_wrt_t 1 K1 ->
  degree_t_wrt_t 0 t1 ->
  degree_K_wrt_t 0 (open_K_wrt_t K1 t1).
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_t_open_K_wrt_t : lngen.

Lemma degree_K_wrt_t_open_K_wrt_tau :
forall K1 tau1 n1,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t n1 (open_K_wrt_tau K1 tau1).
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_t_open_K_wrt_tau : lngen.

Lemma degree_K_wrt_tau_open_K_wrt_t :
forall K1 t1 n1,
  degree_K_wrt_tau n1 K1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_K_wrt_tau n1 (open_K_wrt_t K1 t1).
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_open_K_wrt_t : lngen.

Lemma degree_K_wrt_tau_open_K_wrt_tau :
forall K1 tau1,
  degree_K_wrt_tau 1 K1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_K_wrt_tau 0 (open_K_wrt_tau K1 tau1).
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_open_K_wrt_tau : lngen.

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_t :
forall Krcd1 t1,
  degree_Krcd_wrt_t 1 Krcd1 ->
  degree_t_wrt_t 0 t1 ->
  degree_Krcd_wrt_t 0 (open_Krcd_wrt_t Krcd1 t1).
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_open_Krcd_wrt_t : lngen.

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_tau :
forall Krcd1 tau1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_tau Krcd1 tau1).
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_open_Krcd_wrt_tau : lngen.

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_t :
forall Krcd1 t1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_t Krcd1 t1).
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_open_Krcd_wrt_t : lngen.

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_tau :
forall Krcd1 tau1,
  degree_Krcd_wrt_tau 1 Krcd1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_Krcd_wrt_tau 0 (open_Krcd_wrt_tau Krcd1 tau1).
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_open_Krcd_wrt_tau : lngen.

Lemma degree_Tau_wrt_tau_open_Tau_wrt_tau :
forall Tau1 tau1,
  degree_Tau_wrt_tau 1 Tau1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_Tau_wrt_tau 0 (open_Tau_wrt_tau Tau1 tau1).
Proof.
unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_Tau_wrt_tau_open_Tau_wrt_tau : lngen.

Lemma degree_PI_wrt_tau_open_PI_wrt_tau :
forall PI1 tau1,
  degree_PI_wrt_tau 1 PI1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_PI_wrt_tau 0 (open_PI_wrt_tau PI1 tau1).
Proof.
unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_PI_wrt_tau_open_PI_wrt_tau : lngen.

(* begin hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv_degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec_inv_mutual :
(forall tau1 tau2 n1,
  degree_tau_wrt_tau n1 (open_tau_wrt_tau_rec n1 tau2 tau1) ->
  degree_tau_wrt_tau (S n1) tau1) /\
(forall tyrcd1 tau1 n1,
  degree_tyrcd_wrt_tau n1 (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1) ->
  degree_tyrcd_wrt_tau (S n1) tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv :
forall tau1 tau2 n1,
  degree_tau_wrt_tau n1 (open_tau_wrt_tau_rec n1 tau2 tau1) ->
  degree_tau_wrt_tau (S n1) tau1.
Proof.
pose proof degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv_degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec_inv :
forall tyrcd1 tau1 n1,
  degree_tyrcd_wrt_tau n1 (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1) ->
  degree_tyrcd_wrt_tau (S n1) tyrcd1.
Proof.
pose proof degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv_degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_D_wrt_tau_open_D_wrt_tau_rec_inv_mutual :
(forall D1 tau1 n1,
  degree_D_wrt_tau n1 (open_D_wrt_tau_rec n1 tau1 D1) ->
  degree_D_wrt_tau (S n1) D1).
Proof.
apply_mutual_ind D_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_D_wrt_tau_open_D_wrt_tau_rec_inv :
forall D1 tau1 n1,
  degree_D_wrt_tau n1 (open_D_wrt_tau_rec n1 tau1 D1) ->
  degree_D_wrt_tau (S n1) D1.
Proof.
pose proof degree_D_wrt_tau_open_D_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_D_wrt_tau_open_D_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_TS_wrt_tau_open_TS_wrt_tau_rec_inv_mutual :
(forall TS1 tau1 n1,
  degree_TS_wrt_tau n1 (open_TS_wrt_tau_rec n1 tau1 TS1) ->
  degree_TS_wrt_tau (S n1) TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_TS_wrt_tau_open_TS_wrt_tau_rec_inv :
forall TS1 tau1 n1,
  degree_TS_wrt_tau n1 (open_TS_wrt_tau_rec n1 tau1 TS1) ->
  degree_TS_wrt_tau (S n1) TS1.
Proof.
pose proof degree_TS_wrt_tau_open_TS_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_TS_wrt_tau_open_TS_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_G_wrt_tau_open_G_wrt_tau_rec_inv_mutual :
(forall G1 tau1 n1,
  degree_G_wrt_tau n1 (open_G_wrt_tau_rec n1 tau1 G1) ->
  degree_G_wrt_tau (S n1) G1).
Proof.
apply_mutual_ind G_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_G_wrt_tau_open_G_wrt_tau_rec_inv :
forall G1 tau1 n1,
  degree_G_wrt_tau n1 (open_G_wrt_tau_rec n1 tau1 G1) ->
  degree_G_wrt_tau (S n1) G1.
Proof.
pose proof degree_G_wrt_tau_open_G_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_G_wrt_tau_open_G_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_H_wrt_tau_open_H_wrt_tau_rec_inv_mutual :
(forall H1 tau1 n1,
  degree_H_wrt_tau n1 (open_H_wrt_tau_rec n1 tau1 H1) ->
  degree_H_wrt_tau (S n1) H1).
Proof.
apply_mutual_ind H_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_H_wrt_tau_open_H_wrt_tau_rec_inv :
forall H1 tau1 n1,
  degree_H_wrt_tau n1 (open_H_wrt_tau_rec n1 tau1 H1) ->
  degree_H_wrt_tau (S n1) H1.
Proof.
pose proof degree_H_wrt_tau_open_H_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_H_wrt_tau_open_H_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_t_rec_inv_degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec_inv_mutual :
(forall t1 t2 n1,
  degree_t_wrt_t n1 (open_t_wrt_t_rec n1 t2 t1) ->
  degree_t_wrt_t (S n1) t1) /\
(forall tmrcd1 t1 n1,
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_t_rec n1 t1 tmrcd1) ->
  degree_tmrcd_wrt_t (S n1) tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_t_rec_inv :
forall t1 t2 n1,
  degree_t_wrt_t n1 (open_t_wrt_t_rec n1 t2 t1) ->
  degree_t_wrt_t (S n1) t1.
Proof.
pose proof degree_t_wrt_t_open_t_wrt_t_rec_inv_degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_t_open_t_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec_inv :
forall tmrcd1 t1 n1,
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_t_rec n1 t1 tmrcd1) ->
  degree_tmrcd_wrt_t (S n1) tmrcd1.
Proof.
pose proof degree_t_wrt_t_open_t_wrt_t_rec_inv_degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_t_open_tmrcd_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_tau_rec_inv_degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec_inv_mutual :
(forall t1 tau1 n1 n2,
  degree_t_wrt_t n1 (open_t_wrt_tau_rec n2 tau1 t1) ->
  degree_t_wrt_t n1 t1) /\
(forall tmrcd1 tau1 n1 n2,
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_tau_rec n2 tau1 tmrcd1) ->
  degree_tmrcd_wrt_t n1 tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_tau_rec_inv :
forall t1 tau1 n1 n2,
  degree_t_wrt_t n1 (open_t_wrt_tau_rec n2 tau1 t1) ->
  degree_t_wrt_t n1 t1.
Proof.
pose proof degree_t_wrt_t_open_t_wrt_tau_rec_inv_degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_t_open_t_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec_inv :
forall tmrcd1 tau1 n1 n2,
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_tau_rec n2 tau1 tmrcd1) ->
  degree_tmrcd_wrt_t n1 tmrcd1.
Proof.
pose proof degree_t_wrt_t_open_t_wrt_tau_rec_inv_degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_t_rec_inv_degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec_inv_mutual :
(forall t1 t2 n1 n2,
  degree_t_wrt_tau n1 (open_t_wrt_t_rec n2 t2 t1) ->
  degree_t_wrt_tau n1 t1) /\
(forall tmrcd1 t1 n1 n2,
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_t_rec n2 t1 tmrcd1) ->
  degree_tmrcd_wrt_tau n1 tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_t_rec_inv :
forall t1 t2 n1 n2,
  degree_t_wrt_tau n1 (open_t_wrt_t_rec n2 t2 t1) ->
  degree_t_wrt_tau n1 t1.
Proof.
pose proof degree_t_wrt_tau_open_t_wrt_t_rec_inv_degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_open_t_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec_inv :
forall tmrcd1 t1 n1 n2,
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_t_rec n2 t1 tmrcd1) ->
  degree_tmrcd_wrt_tau n1 tmrcd1.
Proof.
pose proof degree_t_wrt_tau_open_t_wrt_t_rec_inv_degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_tau_rec_inv_degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec_inv_mutual :
(forall t1 tau1 n1,
  degree_t_wrt_tau n1 (open_t_wrt_tau_rec n1 tau1 t1) ->
  degree_t_wrt_tau (S n1) t1) /\
(forall tmrcd1 tau1 n1,
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1) ->
  degree_tmrcd_wrt_tau (S n1) tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_tau_rec_inv :
forall t1 tau1 n1,
  degree_t_wrt_tau n1 (open_t_wrt_tau_rec n1 tau1 t1) ->
  degree_t_wrt_tau (S n1) t1.
Proof.
pose proof degree_t_wrt_tau_open_t_wrt_tau_rec_inv_degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_open_t_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec_inv :
forall tmrcd1 tau1 n1,
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1) ->
  degree_tmrcd_wrt_tau (S n1) tmrcd1.
Proof.
pose proof degree_t_wrt_tau_open_t_wrt_tau_rec_inv_degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_open_K_wrt_t_rec_inv_mutual :
(forall K1 t1 n1,
  degree_K_wrt_t n1 (open_K_wrt_t_rec n1 t1 K1) ->
  degree_K_wrt_t (S n1) K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_open_K_wrt_t_rec_inv :
forall K1 t1 n1,
  degree_K_wrt_t n1 (open_K_wrt_t_rec n1 t1 K1) ->
  degree_K_wrt_t (S n1) K1.
Proof.
pose proof degree_K_wrt_t_open_K_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_K_wrt_t_open_K_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_open_K_wrt_tau_rec_inv_mutual :
(forall K1 tau1 n1 n2,
  degree_K_wrt_t n1 (open_K_wrt_tau_rec n2 tau1 K1) ->
  degree_K_wrt_t n1 K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_t_open_K_wrt_tau_rec_inv :
forall K1 tau1 n1 n2,
  degree_K_wrt_t n1 (open_K_wrt_tau_rec n2 tau1 K1) ->
  degree_K_wrt_t n1 K1.
Proof.
pose proof degree_K_wrt_t_open_K_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_K_wrt_t_open_K_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_open_K_wrt_t_rec_inv_mutual :
(forall K1 t1 n1 n2,
  degree_K_wrt_tau n1 (open_K_wrt_t_rec n2 t1 K1) ->
  degree_K_wrt_tau n1 K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_open_K_wrt_t_rec_inv :
forall K1 t1 n1 n2,
  degree_K_wrt_tau n1 (open_K_wrt_t_rec n2 t1 K1) ->
  degree_K_wrt_tau n1 K1.
Proof.
pose proof degree_K_wrt_tau_open_K_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_K_wrt_tau_open_K_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_open_K_wrt_tau_rec_inv_mutual :
(forall K1 tau1 n1,
  degree_K_wrt_tau n1 (open_K_wrt_tau_rec n1 tau1 K1) ->
  degree_K_wrt_tau (S n1) K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_K_wrt_tau_open_K_wrt_tau_rec_inv :
forall K1 tau1 n1,
  degree_K_wrt_tau n1 (open_K_wrt_tau_rec n1 tau1 K1) ->
  degree_K_wrt_tau (S n1) K1.
Proof.
pose proof degree_K_wrt_tau_open_K_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_K_wrt_tau_open_K_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_t_rec_inv_mutual :
(forall Krcd1 t1 n1,
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_t_rec n1 t1 Krcd1) ->
  degree_Krcd_wrt_t (S n1) Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_t_rec_inv :
forall Krcd1 t1 n1,
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_t_rec n1 t1 Krcd1) ->
  degree_Krcd_wrt_t (S n1) Krcd1.
Proof.
pose proof degree_Krcd_wrt_t_open_Krcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_t_open_Krcd_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_tau_rec_inv_mutual :
(forall Krcd1 tau1 n1 n2,
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_tau_rec n2 tau1 Krcd1) ->
  degree_Krcd_wrt_t n1 Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_tau_rec_inv :
forall Krcd1 tau1 n1 n2,
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_tau_rec n2 tau1 Krcd1) ->
  degree_Krcd_wrt_t n1 Krcd1.
Proof.
pose proof degree_Krcd_wrt_t_open_Krcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_t_open_Krcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_t_rec_inv_mutual :
(forall Krcd1 t1 n1 n2,
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_t_rec n2 t1 Krcd1) ->
  degree_Krcd_wrt_tau n1 Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_t_rec_inv :
forall Krcd1 t1 n1 n2,
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_t_rec n2 t1 Krcd1) ->
  degree_Krcd_wrt_tau n1 Krcd1.
Proof.
pose proof degree_Krcd_wrt_tau_open_Krcd_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_tau_open_Krcd_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_tau_rec_inv_mutual :
(forall Krcd1 tau1 n1,
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_tau_rec n1 tau1 Krcd1) ->
  degree_Krcd_wrt_tau (S n1) Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_tau_rec_inv :
forall Krcd1 tau1 n1,
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_tau_rec n1 tau1 Krcd1) ->
  degree_Krcd_wrt_tau (S n1) Krcd1.
Proof.
pose proof degree_Krcd_wrt_tau_open_Krcd_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_tau_open_Krcd_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_Tau_wrt_tau_open_Tau_wrt_tau_rec_inv_mutual :
(forall Tau1 tau1 n1,
  degree_Tau_wrt_tau n1 (open_Tau_wrt_tau_rec n1 tau1 Tau1) ->
  degree_Tau_wrt_tau (S n1) Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_Tau_wrt_tau_open_Tau_wrt_tau_rec_inv :
forall Tau1 tau1 n1,
  degree_Tau_wrt_tau n1 (open_Tau_wrt_tau_rec n1 tau1 Tau1) ->
  degree_Tau_wrt_tau (S n1) Tau1.
Proof.
pose proof degree_Tau_wrt_tau_open_Tau_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_Tau_wrt_tau_open_Tau_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_PI_wrt_tau_open_PI_wrt_tau_rec_inv_mutual :
(forall PI1 tau1 n1,
  degree_PI_wrt_tau n1 (open_PI_wrt_tau_rec n1 tau1 PI1) ->
  degree_PI_wrt_tau (S n1) PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_PI_wrt_tau_open_PI_wrt_tau_rec_inv :
forall PI1 tau1 n1,
  degree_PI_wrt_tau n1 (open_PI_wrt_tau_rec n1 tau1 PI1) ->
  degree_PI_wrt_tau (S n1) PI1.
Proof.
pose proof degree_PI_wrt_tau_open_PI_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_PI_wrt_tau_open_PI_wrt_tau_rec_inv : lngen.

(* end hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_inv :
forall tau1 tau2,
  degree_tau_wrt_tau 0 (open_tau_wrt_tau tau1 tau2) ->
  degree_tau_wrt_tau 1 tau1.
Proof.
unfold open_tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tau_wrt_tau_open_tau_wrt_tau_inv : lngen.

Lemma degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_inv :
forall tyrcd1 tau1,
  degree_tyrcd_wrt_tau 0 (open_tyrcd_wrt_tau tyrcd1 tau1) ->
  degree_tyrcd_wrt_tau 1 tyrcd1.
Proof.
unfold open_tyrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tyrcd_wrt_tau_open_tyrcd_wrt_tau_inv : lngen.

Lemma degree_D_wrt_tau_open_D_wrt_tau_inv :
forall D1 tau1,
  degree_D_wrt_tau 0 (open_D_wrt_tau D1 tau1) ->
  degree_D_wrt_tau 1 D1.
Proof.
unfold open_D_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_D_wrt_tau_open_D_wrt_tau_inv : lngen.

Lemma degree_TS_wrt_tau_open_TS_wrt_tau_inv :
forall TS1 tau1,
  degree_TS_wrt_tau 0 (open_TS_wrt_tau TS1 tau1) ->
  degree_TS_wrt_tau 1 TS1.
Proof.
unfold open_TS_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_TS_wrt_tau_open_TS_wrt_tau_inv : lngen.

Lemma degree_G_wrt_tau_open_G_wrt_tau_inv :
forall G1 tau1,
  degree_G_wrt_tau 0 (open_G_wrt_tau G1 tau1) ->
  degree_G_wrt_tau 1 G1.
Proof.
unfold open_G_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_G_wrt_tau_open_G_wrt_tau_inv : lngen.

Lemma degree_H_wrt_tau_open_H_wrt_tau_inv :
forall H1 tau1,
  degree_H_wrt_tau 0 (open_H_wrt_tau H1 tau1) ->
  degree_H_wrt_tau 1 H1.
Proof.
unfold open_H_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_H_wrt_tau_open_H_wrt_tau_inv : lngen.

Lemma degree_t_wrt_t_open_t_wrt_t_inv :
forall t1 t2,
  degree_t_wrt_t 0 (open_t_wrt_t t1 t2) ->
  degree_t_wrt_t 1 t1.
Proof.
unfold open_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_t_open_t_wrt_t_inv : lngen.

Lemma degree_tmrcd_wrt_t_open_tmrcd_wrt_t_inv :
forall tmrcd1 t1,
  degree_tmrcd_wrt_t 0 (open_tmrcd_wrt_t tmrcd1 t1) ->
  degree_tmrcd_wrt_t 1 tmrcd1.
Proof.
unfold open_tmrcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_t_open_tmrcd_wrt_t_inv : lngen.

Lemma degree_t_wrt_t_open_t_wrt_tau_inv :
forall t1 tau1 n1,
  degree_t_wrt_t n1 (open_t_wrt_tau t1 tau1) ->
  degree_t_wrt_t n1 t1.
Proof.
unfold open_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_t_open_t_wrt_tau_inv : lngen.

Lemma degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_inv :
forall tmrcd1 tau1 n1,
  degree_tmrcd_wrt_t n1 (open_tmrcd_wrt_tau tmrcd1 tau1) ->
  degree_tmrcd_wrt_t n1 tmrcd1.
Proof.
unfold open_tmrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_t_open_tmrcd_wrt_tau_inv : lngen.

Lemma degree_t_wrt_tau_open_t_wrt_t_inv :
forall t1 t2 n1,
  degree_t_wrt_tau n1 (open_t_wrt_t t1 t2) ->
  degree_t_wrt_tau n1 t1.
Proof.
unfold open_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_open_t_wrt_t_inv : lngen.

Lemma degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_inv :
forall tmrcd1 t1 n1,
  degree_tmrcd_wrt_tau n1 (open_tmrcd_wrt_t tmrcd1 t1) ->
  degree_tmrcd_wrt_tau n1 tmrcd1.
Proof.
unfold open_tmrcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_tau_open_tmrcd_wrt_t_inv : lngen.

Lemma degree_t_wrt_tau_open_t_wrt_tau_inv :
forall t1 tau1,
  degree_t_wrt_tau 0 (open_t_wrt_tau t1 tau1) ->
  degree_t_wrt_tau 1 t1.
Proof.
unfold open_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_open_t_wrt_tau_inv : lngen.

Lemma degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_inv :
forall tmrcd1 tau1,
  degree_tmrcd_wrt_tau 0 (open_tmrcd_wrt_tau tmrcd1 tau1) ->
  degree_tmrcd_wrt_tau 1 tmrcd1.
Proof.
unfold open_tmrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tmrcd_wrt_tau_open_tmrcd_wrt_tau_inv : lngen.

Lemma degree_K_wrt_t_open_K_wrt_t_inv :
forall K1 t1,
  degree_K_wrt_t 0 (open_K_wrt_t K1 t1) ->
  degree_K_wrt_t 1 K1.
Proof.
unfold open_K_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_K_wrt_t_open_K_wrt_t_inv : lngen.

Lemma degree_K_wrt_t_open_K_wrt_tau_inv :
forall K1 tau1 n1,
  degree_K_wrt_t n1 (open_K_wrt_tau K1 tau1) ->
  degree_K_wrt_t n1 K1.
Proof.
unfold open_K_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_K_wrt_t_open_K_wrt_tau_inv : lngen.

Lemma degree_K_wrt_tau_open_K_wrt_t_inv :
forall K1 t1 n1,
  degree_K_wrt_tau n1 (open_K_wrt_t K1 t1) ->
  degree_K_wrt_tau n1 K1.
Proof.
unfold open_K_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_K_wrt_tau_open_K_wrt_t_inv : lngen.

Lemma degree_K_wrt_tau_open_K_wrt_tau_inv :
forall K1 tau1,
  degree_K_wrt_tau 0 (open_K_wrt_tau K1 tau1) ->
  degree_K_wrt_tau 1 K1.
Proof.
unfold open_K_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_K_wrt_tau_open_K_wrt_tau_inv : lngen.

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_t_inv :
forall Krcd1 t1,
  degree_Krcd_wrt_t 0 (open_Krcd_wrt_t Krcd1 t1) ->
  degree_Krcd_wrt_t 1 Krcd1.
Proof.
unfold open_Krcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_t_open_Krcd_wrt_t_inv : lngen.

Lemma degree_Krcd_wrt_t_open_Krcd_wrt_tau_inv :
forall Krcd1 tau1 n1,
  degree_Krcd_wrt_t n1 (open_Krcd_wrt_tau Krcd1 tau1) ->
  degree_Krcd_wrt_t n1 Krcd1.
Proof.
unfold open_Krcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_t_open_Krcd_wrt_tau_inv : lngen.

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_t_inv :
forall Krcd1 t1 n1,
  degree_Krcd_wrt_tau n1 (open_Krcd_wrt_t Krcd1 t1) ->
  degree_Krcd_wrt_tau n1 Krcd1.
Proof.
unfold open_Krcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_tau_open_Krcd_wrt_t_inv : lngen.

Lemma degree_Krcd_wrt_tau_open_Krcd_wrt_tau_inv :
forall Krcd1 tau1,
  degree_Krcd_wrt_tau 0 (open_Krcd_wrt_tau Krcd1 tau1) ->
  degree_Krcd_wrt_tau 1 Krcd1.
Proof.
unfold open_Krcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Krcd_wrt_tau_open_Krcd_wrt_tau_inv : lngen.

Lemma degree_Tau_wrt_tau_open_Tau_wrt_tau_inv :
forall Tau1 tau1,
  degree_Tau_wrt_tau 0 (open_Tau_wrt_tau Tau1 tau1) ->
  degree_Tau_wrt_tau 1 Tau1.
Proof.
unfold open_Tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_Tau_wrt_tau_open_Tau_wrt_tau_inv : lngen.

Lemma degree_PI_wrt_tau_open_PI_wrt_tau_inv :
forall PI1 tau1,
  degree_PI_wrt_tau 0 (open_PI_wrt_tau PI1 tau1) ->
  degree_PI_wrt_tau 1 PI1.
Proof.
unfold open_PI_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_PI_wrt_tau_open_PI_wrt_tau_inv : lngen.

(* *********************************************************************** *)
(** * Theorems about [open] and [close] *)

Ltac default_auto ::= auto with lngen brute_force; tauto.
Ltac default_autorewrite ::= fail.

(* begin hide *)

Lemma close_tau_wrt_tau_rec_inj_close_tyrcd_wrt_tau_rec_inj_mutual :
(forall tau1 tau2 alpha1 n1,
  close_tau_wrt_tau_rec n1 alpha1 tau1 = close_tau_wrt_tau_rec n1 alpha1 tau2 ->
  tau1 = tau2) /\
(forall tyrcd1 tyrcd2 alpha1 n1,
  close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1 = close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd2 ->
  tyrcd1 = tyrcd2).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_tau_wrt_tau_rec_inj :
forall tau1 tau2 alpha1 n1,
  close_tau_wrt_tau_rec n1 alpha1 tau1 = close_tau_wrt_tau_rec n1 alpha1 tau2 ->
  tau1 = tau2.
Proof.
pose proof close_tau_wrt_tau_rec_inj_close_tyrcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_tau_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tyrcd_wrt_tau_rec_inj :
forall tyrcd1 tyrcd2 alpha1 n1,
  close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1 = close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd2 ->
  tyrcd1 = tyrcd2.
Proof.
pose proof close_tau_wrt_tau_rec_inj_close_tyrcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_tyrcd_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_D_wrt_tau_rec_inj_mutual :
(forall D1 D2 alpha1 n1,
  close_D_wrt_tau_rec n1 alpha1 D1 = close_D_wrt_tau_rec n1 alpha1 D2 ->
  D1 = D2).
Proof.
apply_mutual_ind D_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_D_wrt_tau_rec_inj :
forall D1 D2 alpha1 n1,
  close_D_wrt_tau_rec n1 alpha1 D1 = close_D_wrt_tau_rec n1 alpha1 D2 ->
  D1 = D2.
Proof.
pose proof close_D_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_D_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_TS_wrt_tau_rec_inj_mutual :
(forall TS1 TS2 alpha1 n1,
  close_TS_wrt_tau_rec n1 alpha1 TS1 = close_TS_wrt_tau_rec n1 alpha1 TS2 ->
  TS1 = TS2).
Proof.
apply_mutual_ind TS_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_TS_wrt_tau_rec_inj :
forall TS1 TS2 alpha1 n1,
  close_TS_wrt_tau_rec n1 alpha1 TS1 = close_TS_wrt_tau_rec n1 alpha1 TS2 ->
  TS1 = TS2.
Proof.
pose proof close_TS_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_TS_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_G_wrt_tau_rec_inj_mutual :
(forall G1 G2 alpha1 n1,
  close_G_wrt_tau_rec n1 alpha1 G1 = close_G_wrt_tau_rec n1 alpha1 G2 ->
  G1 = G2).
Proof.
apply_mutual_ind G_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_G_wrt_tau_rec_inj :
forall G1 G2 alpha1 n1,
  close_G_wrt_tau_rec n1 alpha1 G1 = close_G_wrt_tau_rec n1 alpha1 G2 ->
  G1 = G2.
Proof.
pose proof close_G_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_G_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_H_wrt_tau_rec_inj_mutual :
(forall H1 H2 alpha1 n1,
  close_H_wrt_tau_rec n1 alpha1 H1 = close_H_wrt_tau_rec n1 alpha1 H2 ->
  H1 = H2).
Proof.
apply_mutual_ind H_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_H_wrt_tau_rec_inj :
forall H1 H2 alpha1 n1,
  close_H_wrt_tau_rec n1 alpha1 H1 = close_H_wrt_tau_rec n1 alpha1 H2 ->
  H1 = H2.
Proof.
pose proof close_H_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_H_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_inj_close_tmrcd_wrt_t_rec_inj_mutual :
(forall t1 t2 x1 n1,
  close_t_wrt_t_rec n1 x1 t1 = close_t_wrt_t_rec n1 x1 t2 ->
  t1 = t2) /\
(forall tmrcd1 tmrcd2 x1 n1,
  close_tmrcd_wrt_t_rec n1 x1 tmrcd1 = close_tmrcd_wrt_t_rec n1 x1 tmrcd2 ->
  tmrcd1 = tmrcd2).
Proof.
apply_mutual_ind t_tmrcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_inj :
forall t1 t2 x1 n1,
  close_t_wrt_t_rec n1 x1 t1 = close_t_wrt_t_rec n1 x1 t2 ->
  t1 = t2.
Proof.
pose proof close_t_wrt_t_rec_inj_close_tmrcd_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_t_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tmrcd_wrt_t_rec_inj :
forall tmrcd1 tmrcd2 x1 n1,
  close_tmrcd_wrt_t_rec n1 x1 tmrcd1 = close_tmrcd_wrt_t_rec n1 x1 tmrcd2 ->
  tmrcd1 = tmrcd2.
Proof.
pose proof close_t_wrt_t_rec_inj_close_tmrcd_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_tmrcd_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_inj_close_tmrcd_wrt_tau_rec_inj_mutual :
(forall t1 t2 alpha1 n1,
  close_t_wrt_tau_rec n1 alpha1 t1 = close_t_wrt_tau_rec n1 alpha1 t2 ->
  t1 = t2) /\
(forall tmrcd1 tmrcd2 alpha1 n1,
  close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1 = close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd2 ->
  tmrcd1 = tmrcd2).
Proof.
apply_mutual_ind t_tmrcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_inj :
forall t1 t2 alpha1 n1,
  close_t_wrt_tau_rec n1 alpha1 t1 = close_t_wrt_tau_rec n1 alpha1 t2 ->
  t1 = t2.
Proof.
pose proof close_t_wrt_tau_rec_inj_close_tmrcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_t_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tmrcd_wrt_tau_rec_inj :
forall tmrcd1 tmrcd2 alpha1 n1,
  close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1 = close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd2 ->
  tmrcd1 = tmrcd2.
Proof.
pose proof close_t_wrt_tau_rec_inj_close_tmrcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_tmrcd_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_t_rec_inj_mutual :
(forall K1 K2 x1 n1,
  close_K_wrt_t_rec n1 x1 K1 = close_K_wrt_t_rec n1 x1 K2 ->
  K1 = K2).
Proof.
apply_mutual_ind K_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_t_rec_inj :
forall K1 K2 x1 n1,
  close_K_wrt_t_rec n1 x1 K1 = close_K_wrt_t_rec n1 x1 K2 ->
  K1 = K2.
Proof.
pose proof close_K_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_K_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_tau_rec_inj_mutual :
(forall K1 K2 alpha1 n1,
  close_K_wrt_tau_rec n1 alpha1 K1 = close_K_wrt_tau_rec n1 alpha1 K2 ->
  K1 = K2).
Proof.
apply_mutual_ind K_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_tau_rec_inj :
forall K1 K2 alpha1 n1,
  close_K_wrt_tau_rec n1 alpha1 K1 = close_K_wrt_tau_rec n1 alpha1 K2 ->
  K1 = K2.
Proof.
pose proof close_K_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_K_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_t_rec_inj_mutual :
(forall Krcd1 Krcd2 x1 n1,
  close_Krcd_wrt_t_rec n1 x1 Krcd1 = close_Krcd_wrt_t_rec n1 x1 Krcd2 ->
  Krcd1 = Krcd2).
Proof.
apply_mutual_ind Krcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_t_rec_inj :
forall Krcd1 Krcd2 x1 n1,
  close_Krcd_wrt_t_rec n1 x1 Krcd1 = close_Krcd_wrt_t_rec n1 x1 Krcd2 ->
  Krcd1 = Krcd2.
Proof.
pose proof close_Krcd_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_Krcd_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_tau_rec_inj_mutual :
(forall Krcd1 Krcd2 alpha1 n1,
  close_Krcd_wrt_tau_rec n1 alpha1 Krcd1 = close_Krcd_wrt_tau_rec n1 alpha1 Krcd2 ->
  Krcd1 = Krcd2).
Proof.
apply_mutual_ind Krcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_tau_rec_inj :
forall Krcd1 Krcd2 alpha1 n1,
  close_Krcd_wrt_tau_rec n1 alpha1 Krcd1 = close_Krcd_wrt_tau_rec n1 alpha1 Krcd2 ->
  Krcd1 = Krcd2.
Proof.
pose proof close_Krcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_Krcd_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Tau_wrt_tau_rec_inj_mutual :
(forall Tau1 Tau2 alpha1 n1,
  close_Tau_wrt_tau_rec n1 alpha1 Tau1 = close_Tau_wrt_tau_rec n1 alpha1 Tau2 ->
  Tau1 = Tau2).
Proof.
apply_mutual_ind Tau_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Tau_wrt_tau_rec_inj :
forall Tau1 Tau2 alpha1 n1,
  close_Tau_wrt_tau_rec n1 alpha1 Tau1 = close_Tau_wrt_tau_rec n1 alpha1 Tau2 ->
  Tau1 = Tau2.
Proof.
pose proof close_Tau_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_Tau_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_PI_wrt_tau_rec_inj_mutual :
(forall PI1 PI2 alpha1 n1,
  close_PI_wrt_tau_rec n1 alpha1 PI1 = close_PI_wrt_tau_rec n1 alpha1 PI2 ->
  PI1 = PI2).
Proof.
apply_mutual_ind PI_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_PI_wrt_tau_rec_inj :
forall PI1 PI2 alpha1 n1,
  close_PI_wrt_tau_rec n1 alpha1 PI1 = close_PI_wrt_tau_rec n1 alpha1 PI2 ->
  PI1 = PI2.
Proof.
pose proof close_PI_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_PI_wrt_tau_rec_inj : lngen.

(* end hide *)

Lemma close_tau_wrt_tau_inj :
forall tau1 tau2 alpha1,
  close_tau_wrt_tau alpha1 tau1 = close_tau_wrt_tau alpha1 tau2 ->
  tau1 = tau2.
Proof.
unfold close_tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_tau_wrt_tau_inj : lngen.

Lemma close_tyrcd_wrt_tau_inj :
forall tyrcd1 tyrcd2 alpha1,
  close_tyrcd_wrt_tau alpha1 tyrcd1 = close_tyrcd_wrt_tau alpha1 tyrcd2 ->
  tyrcd1 = tyrcd2.
Proof.
unfold close_tyrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_tyrcd_wrt_tau_inj : lngen.

Lemma close_D_wrt_tau_inj :
forall D1 D2 alpha1,
  close_D_wrt_tau alpha1 D1 = close_D_wrt_tau alpha1 D2 ->
  D1 = D2.
Proof.
unfold close_D_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_D_wrt_tau_inj : lngen.

Lemma close_TS_wrt_tau_inj :
forall TS1 TS2 alpha1,
  close_TS_wrt_tau alpha1 TS1 = close_TS_wrt_tau alpha1 TS2 ->
  TS1 = TS2.
Proof.
unfold close_TS_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_TS_wrt_tau_inj : lngen.

Lemma close_G_wrt_tau_inj :
forall G1 G2 alpha1,
  close_G_wrt_tau alpha1 G1 = close_G_wrt_tau alpha1 G2 ->
  G1 = G2.
Proof.
unfold close_G_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_G_wrt_tau_inj : lngen.

Lemma close_H_wrt_tau_inj :
forall H1 H2 alpha1,
  close_H_wrt_tau alpha1 H1 = close_H_wrt_tau alpha1 H2 ->
  H1 = H2.
Proof.
unfold close_H_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_H_wrt_tau_inj : lngen.

Lemma close_t_wrt_t_inj :
forall t1 t2 x1,
  close_t_wrt_t x1 t1 = close_t_wrt_t x1 t2 ->
  t1 = t2.
Proof.
unfold close_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate close_t_wrt_t_inj : lngen.

Lemma close_tmrcd_wrt_t_inj :
forall tmrcd1 tmrcd2 x1,
  close_tmrcd_wrt_t x1 tmrcd1 = close_tmrcd_wrt_t x1 tmrcd2 ->
  tmrcd1 = tmrcd2.
Proof.
unfold close_tmrcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate close_tmrcd_wrt_t_inj : lngen.

Lemma close_t_wrt_tau_inj :
forall t1 t2 alpha1,
  close_t_wrt_tau alpha1 t1 = close_t_wrt_tau alpha1 t2 ->
  t1 = t2.
Proof.
unfold close_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_t_wrt_tau_inj : lngen.

Lemma close_tmrcd_wrt_tau_inj :
forall tmrcd1 tmrcd2 alpha1,
  close_tmrcd_wrt_tau alpha1 tmrcd1 = close_tmrcd_wrt_tau alpha1 tmrcd2 ->
  tmrcd1 = tmrcd2.
Proof.
unfold close_tmrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_tmrcd_wrt_tau_inj : lngen.

Lemma close_K_wrt_t_inj :
forall K1 K2 x1,
  close_K_wrt_t x1 K1 = close_K_wrt_t x1 K2 ->
  K1 = K2.
Proof.
unfold close_K_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate close_K_wrt_t_inj : lngen.

Lemma close_K_wrt_tau_inj :
forall K1 K2 alpha1,
  close_K_wrt_tau alpha1 K1 = close_K_wrt_tau alpha1 K2 ->
  K1 = K2.
Proof.
unfold close_K_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_K_wrt_tau_inj : lngen.

Lemma close_Krcd_wrt_t_inj :
forall Krcd1 Krcd2 x1,
  close_Krcd_wrt_t x1 Krcd1 = close_Krcd_wrt_t x1 Krcd2 ->
  Krcd1 = Krcd2.
Proof.
unfold close_Krcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate close_Krcd_wrt_t_inj : lngen.

Lemma close_Krcd_wrt_tau_inj :
forall Krcd1 Krcd2 alpha1,
  close_Krcd_wrt_tau alpha1 Krcd1 = close_Krcd_wrt_tau alpha1 Krcd2 ->
  Krcd1 = Krcd2.
Proof.
unfold close_Krcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_Krcd_wrt_tau_inj : lngen.

Lemma close_Tau_wrt_tau_inj :
forall Tau1 Tau2 alpha1,
  close_Tau_wrt_tau alpha1 Tau1 = close_Tau_wrt_tau alpha1 Tau2 ->
  Tau1 = Tau2.
Proof.
unfold close_Tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_Tau_wrt_tau_inj : lngen.

Lemma close_PI_wrt_tau_inj :
forall PI1 PI2 alpha1,
  close_PI_wrt_tau alpha1 PI1 = close_PI_wrt_tau alpha1 PI2 ->
  PI1 = PI2.
Proof.
unfold close_PI_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_PI_wrt_tau_inj : lngen.

(* begin hide *)

Lemma close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau_rec n1 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1) = tau1) /\
(forall tyrcd1 alpha1 n1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  close_tyrcd_wrt_tau_rec n1 alpha1 (open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd1) = tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_tau_wrt_tau_rec_open_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau_rec n1 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1) = tau1.
Proof.
pose proof close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tau_wrt_tau_rec_open_tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_tau_wrt_tau_rec_open_tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec :
forall tyrcd1 alpha1 n1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  close_tyrcd_wrt_tau_rec n1 alpha1 (open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd1) = tyrcd1.
Proof.
pose proof close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_D_wrt_tau_rec_open_D_wrt_tau_rec_mutual :
(forall D1 alpha1 n1,
  alpha1 `notin` ftv_D D1 ->
  close_D_wrt_tau_rec n1 alpha1 (open_D_wrt_tau_rec n1 (tau_var_f alpha1) D1) = D1).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_D_wrt_tau_rec_open_D_wrt_tau_rec :
forall D1 alpha1 n1,
  alpha1 `notin` ftv_D D1 ->
  close_D_wrt_tau_rec n1 alpha1 (open_D_wrt_tau_rec n1 (tau_var_f alpha1) D1) = D1.
Proof.
pose proof close_D_wrt_tau_rec_open_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_D_wrt_tau_rec_open_D_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_D_wrt_tau_rec_open_D_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_TS_wrt_tau_rec_open_TS_wrt_tau_rec_mutual :
(forall TS1 alpha1 n1,
  alpha1 `notin` ftv_TS TS1 ->
  close_TS_wrt_tau_rec n1 alpha1 (open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS1) = TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_TS_wrt_tau_rec_open_TS_wrt_tau_rec :
forall TS1 alpha1 n1,
  alpha1 `notin` ftv_TS TS1 ->
  close_TS_wrt_tau_rec n1 alpha1 (open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS1) = TS1.
Proof.
pose proof close_TS_wrt_tau_rec_open_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_TS_wrt_tau_rec_open_TS_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_TS_wrt_tau_rec_open_TS_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_G_wrt_tau_rec_open_G_wrt_tau_rec_mutual :
(forall G1 alpha1 n1,
  alpha1 `notin` ftv_G G1 ->
  close_G_wrt_tau_rec n1 alpha1 (open_G_wrt_tau_rec n1 (tau_var_f alpha1) G1) = G1).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_G_wrt_tau_rec_open_G_wrt_tau_rec :
forall G1 alpha1 n1,
  alpha1 `notin` ftv_G G1 ->
  close_G_wrt_tau_rec n1 alpha1 (open_G_wrt_tau_rec n1 (tau_var_f alpha1) G1) = G1.
Proof.
pose proof close_G_wrt_tau_rec_open_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_G_wrt_tau_rec_open_G_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_G_wrt_tau_rec_open_G_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_H_wrt_tau_rec_open_H_wrt_tau_rec_mutual :
(forall H1 alpha1 n1,
  alpha1 `notin` ftv_H H1 ->
  close_H_wrt_tau_rec n1 alpha1 (open_H_wrt_tau_rec n1 (tau_var_f alpha1) H1) = H1).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_H_wrt_tau_rec_open_H_wrt_tau_rec :
forall H1 alpha1 n1,
  alpha1 `notin` ftv_H H1 ->
  close_H_wrt_tau_rec n1 alpha1 (open_H_wrt_tau_rec n1 (tau_var_f alpha1) H1) = H1.
Proof.
pose proof close_H_wrt_tau_rec_open_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_H_wrt_tau_rec_open_H_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_H_wrt_tau_rec_open_H_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_open_t_wrt_t_rec_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual :
(forall t1 x1 n1,
  x1 `notin` fv_t t1 ->
  close_t_wrt_t_rec n1 x1 (open_t_wrt_t_rec n1 (t_var_f x1) t1) = t1) /\
(forall tmrcd1 x1 n1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_t_rec n1 x1 (open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1) = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_open_t_wrt_t_rec :
forall t1 x1 n1,
  x1 `notin` fv_t t1 ->
  close_t_wrt_t_rec n1 x1 (open_t_wrt_t_rec n1 (t_var_f x1) t1) = t1.
Proof.
pose proof close_t_wrt_t_rec_open_t_wrt_t_rec_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_t_wrt_t_rec_open_t_wrt_t_rec : lngen.
#[export] Hint Rewrite close_t_wrt_t_rec_open_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec :
forall tmrcd1 x1 n1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_t_rec n1 x1 (open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1) = tmrcd1.
Proof.
pose proof close_t_wrt_t_rec_open_t_wrt_t_rec_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec : lngen.
#[export] Hint Rewrite close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_open_t_wrt_tau_rec_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual :
(forall t1 alpha1 n1,
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau_rec n1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1) = t1) /\
(forall tmrcd1 alpha1 n1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_tau_rec n1 alpha1 (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1) = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_open_t_wrt_tau_rec :
forall t1 alpha1 n1,
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau_rec n1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1) = t1.
Proof.
pose proof close_t_wrt_tau_rec_open_t_wrt_tau_rec_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_t_wrt_tau_rec_open_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_t_wrt_tau_rec_open_t_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec :
forall tmrcd1 alpha1 n1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_tau_rec n1 alpha1 (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1) = tmrcd1.
Proof.
pose proof close_t_wrt_tau_rec_open_t_wrt_tau_rec_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_t_rec_open_K_wrt_t_rec_mutual :
(forall K1 x1 n1,
  x1 `notin` fv_K K1 ->
  close_K_wrt_t_rec n1 x1 (open_K_wrt_t_rec n1 (t_var_f x1) K1) = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_t_rec_open_K_wrt_t_rec :
forall K1 x1 n1,
  x1 `notin` fv_K K1 ->
  close_K_wrt_t_rec n1 x1 (open_K_wrt_t_rec n1 (t_var_f x1) K1) = K1.
Proof.
pose proof close_K_wrt_t_rec_open_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_K_wrt_t_rec_open_K_wrt_t_rec : lngen.
#[export] Hint Rewrite close_K_wrt_t_rec_open_K_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_tau_rec_open_K_wrt_tau_rec_mutual :
(forall K1 alpha1 n1,
  alpha1 `notin` ftv_K K1 ->
  close_K_wrt_tau_rec n1 alpha1 (open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1) = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_tau_rec_open_K_wrt_tau_rec :
forall K1 alpha1 n1,
  alpha1 `notin` ftv_K K1 ->
  close_K_wrt_tau_rec n1 alpha1 (open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1) = K1.
Proof.
pose proof close_K_wrt_tau_rec_open_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_K_wrt_tau_rec_open_K_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_K_wrt_tau_rec_open_K_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec_mutual :
(forall Krcd1 x1 n1,
  x1 `notin` fv_Krcd Krcd1 ->
  close_Krcd_wrt_t_rec n1 x1 (open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1) = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec :
forall Krcd1 x1 n1,
  x1 `notin` fv_Krcd Krcd1 ->
  close_Krcd_wrt_t_rec n1 x1 (open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1) = Krcd1.
Proof.
pose proof close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec : lngen.
#[export] Hint Rewrite close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 alpha1 n1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  close_Krcd_wrt_tau_rec n1 alpha1 (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1) = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec :
forall Krcd1 alpha1 n1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  close_Krcd_wrt_tau_rec n1 alpha1 (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1) = Krcd1.
Proof.
pose proof close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec_mutual :
(forall Tau1 alpha1 n1,
  alpha1 `notin` ftv_Tau Tau1 ->
  close_Tau_wrt_tau_rec n1 alpha1 (open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau1) = Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec :
forall Tau1 alpha1 n1,
  alpha1 `notin` ftv_Tau Tau1 ->
  close_Tau_wrt_tau_rec n1 alpha1 (open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau1) = Tau1.
Proof.
pose proof close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_PI_wrt_tau_rec_open_PI_wrt_tau_rec_mutual :
(forall PI1 alpha1 n1,
  alpha1 `notin` ftv_PI PI1 ->
  close_PI_wrt_tau_rec n1 alpha1 (open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI1) = PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_PI_wrt_tau_rec_open_PI_wrt_tau_rec :
forall PI1 alpha1 n1,
  alpha1 `notin` ftv_PI PI1 ->
  close_PI_wrt_tau_rec n1 alpha1 (open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI1) = PI1.
Proof.
pose proof close_PI_wrt_tau_rec_open_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_PI_wrt_tau_rec_open_PI_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_PI_wrt_tau_rec_open_PI_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

Lemma close_tau_wrt_tau_open_tau_wrt_tau :
forall tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau alpha1 (open_tau_wrt_tau tau1 (tau_var_f alpha1)) = tau1.
Proof.
unfold close_tau_wrt_tau; unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_tau_wrt_tau_open_tau_wrt_tau : lngen.
#[export] Hint Rewrite close_tau_wrt_tau_open_tau_wrt_tau using solve [auto] : lngen.

Lemma close_tyrcd_wrt_tau_open_tyrcd_wrt_tau :
forall tyrcd1 alpha1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  close_tyrcd_wrt_tau alpha1 (open_tyrcd_wrt_tau tyrcd1 (tau_var_f alpha1)) = tyrcd1.
Proof.
unfold close_tyrcd_wrt_tau; unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_tyrcd_wrt_tau_open_tyrcd_wrt_tau : lngen.
#[export] Hint Rewrite close_tyrcd_wrt_tau_open_tyrcd_wrt_tau using solve [auto] : lngen.

Lemma close_D_wrt_tau_open_D_wrt_tau :
forall D1 alpha1,
  alpha1 `notin` ftv_D D1 ->
  close_D_wrt_tau alpha1 (open_D_wrt_tau D1 (tau_var_f alpha1)) = D1.
Proof.
unfold close_D_wrt_tau; unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_D_wrt_tau_open_D_wrt_tau : lngen.
#[export] Hint Rewrite close_D_wrt_tau_open_D_wrt_tau using solve [auto] : lngen.

Lemma close_TS_wrt_tau_open_TS_wrt_tau :
forall TS1 alpha1,
  alpha1 `notin` ftv_TS TS1 ->
  close_TS_wrt_tau alpha1 (open_TS_wrt_tau TS1 (tau_var_f alpha1)) = TS1.
Proof.
unfold close_TS_wrt_tau; unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_TS_wrt_tau_open_TS_wrt_tau : lngen.
#[export] Hint Rewrite close_TS_wrt_tau_open_TS_wrt_tau using solve [auto] : lngen.

Lemma close_G_wrt_tau_open_G_wrt_tau :
forall G1 alpha1,
  alpha1 `notin` ftv_G G1 ->
  close_G_wrt_tau alpha1 (open_G_wrt_tau G1 (tau_var_f alpha1)) = G1.
Proof.
unfold close_G_wrt_tau; unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_G_wrt_tau_open_G_wrt_tau : lngen.
#[export] Hint Rewrite close_G_wrt_tau_open_G_wrt_tau using solve [auto] : lngen.

Lemma close_H_wrt_tau_open_H_wrt_tau :
forall H1 alpha1,
  alpha1 `notin` ftv_H H1 ->
  close_H_wrt_tau alpha1 (open_H_wrt_tau H1 (tau_var_f alpha1)) = H1.
Proof.
unfold close_H_wrt_tau; unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_H_wrt_tau_open_H_wrt_tau : lngen.
#[export] Hint Rewrite close_H_wrt_tau_open_H_wrt_tau using solve [auto] : lngen.

Lemma close_t_wrt_t_open_t_wrt_t :
forall t1 x1,
  x1 `notin` fv_t t1 ->
  close_t_wrt_t x1 (open_t_wrt_t t1 (t_var_f x1)) = t1.
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_t_wrt_t_open_t_wrt_t : lngen.
#[export] Hint Rewrite close_t_wrt_t_open_t_wrt_t using solve [auto] : lngen.

Lemma close_tmrcd_wrt_t_open_tmrcd_wrt_t :
forall tmrcd1 x1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_t x1 (open_tmrcd_wrt_t tmrcd1 (t_var_f x1)) = tmrcd1.
Proof.
unfold close_tmrcd_wrt_t; unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_tmrcd_wrt_t_open_tmrcd_wrt_t : lngen.
#[export] Hint Rewrite close_tmrcd_wrt_t_open_tmrcd_wrt_t using solve [auto] : lngen.

Lemma close_t_wrt_tau_open_t_wrt_tau :
forall t1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau alpha1 (open_t_wrt_tau t1 (tau_var_f alpha1)) = t1.
Proof.
unfold close_t_wrt_tau; unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_t_wrt_tau_open_t_wrt_tau : lngen.
#[export] Hint Rewrite close_t_wrt_tau_open_t_wrt_tau using solve [auto] : lngen.

Lemma close_tmrcd_wrt_tau_open_tmrcd_wrt_tau :
forall tmrcd1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_tau alpha1 (open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha1)) = tmrcd1.
Proof.
unfold close_tmrcd_wrt_tau; unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_tmrcd_wrt_tau_open_tmrcd_wrt_tau : lngen.
#[export] Hint Rewrite close_tmrcd_wrt_tau_open_tmrcd_wrt_tau using solve [auto] : lngen.

Lemma close_K_wrt_t_open_K_wrt_t :
forall K1 x1,
  x1 `notin` fv_K K1 ->
  close_K_wrt_t x1 (open_K_wrt_t K1 (t_var_f x1)) = K1.
Proof.
unfold close_K_wrt_t; unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_K_wrt_t_open_K_wrt_t : lngen.
#[export] Hint Rewrite close_K_wrt_t_open_K_wrt_t using solve [auto] : lngen.

Lemma close_K_wrt_tau_open_K_wrt_tau :
forall K1 alpha1,
  alpha1 `notin` ftv_K K1 ->
  close_K_wrt_tau alpha1 (open_K_wrt_tau K1 (tau_var_f alpha1)) = K1.
Proof.
unfold close_K_wrt_tau; unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_K_wrt_tau_open_K_wrt_tau : lngen.
#[export] Hint Rewrite close_K_wrt_tau_open_K_wrt_tau using solve [auto] : lngen.

Lemma close_Krcd_wrt_t_open_Krcd_wrt_t :
forall Krcd1 x1,
  x1 `notin` fv_Krcd Krcd1 ->
  close_Krcd_wrt_t x1 (open_Krcd_wrt_t Krcd1 (t_var_f x1)) = Krcd1.
Proof.
unfold close_Krcd_wrt_t; unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_Krcd_wrt_t_open_Krcd_wrt_t : lngen.
#[export] Hint Rewrite close_Krcd_wrt_t_open_Krcd_wrt_t using solve [auto] : lngen.

Lemma close_Krcd_wrt_tau_open_Krcd_wrt_tau :
forall Krcd1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  close_Krcd_wrt_tau alpha1 (open_Krcd_wrt_tau Krcd1 (tau_var_f alpha1)) = Krcd1.
Proof.
unfold close_Krcd_wrt_tau; unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_Krcd_wrt_tau_open_Krcd_wrt_tau : lngen.
#[export] Hint Rewrite close_Krcd_wrt_tau_open_Krcd_wrt_tau using solve [auto] : lngen.

Lemma close_Tau_wrt_tau_open_Tau_wrt_tau :
forall Tau1 alpha1,
  alpha1 `notin` ftv_Tau Tau1 ->
  close_Tau_wrt_tau alpha1 (open_Tau_wrt_tau Tau1 (tau_var_f alpha1)) = Tau1.
Proof.
unfold close_Tau_wrt_tau; unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_Tau_wrt_tau_open_Tau_wrt_tau : lngen.
#[export] Hint Rewrite close_Tau_wrt_tau_open_Tau_wrt_tau using solve [auto] : lngen.

Lemma close_PI_wrt_tau_open_PI_wrt_tau :
forall PI1 alpha1,
  alpha1 `notin` ftv_PI PI1 ->
  close_PI_wrt_tau alpha1 (open_PI_wrt_tau PI1 (tau_var_f alpha1)) = PI1.
Proof.
unfold close_PI_wrt_tau; unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_PI_wrt_tau_open_PI_wrt_tau : lngen.
#[export] Hint Rewrite close_PI_wrt_tau_open_PI_wrt_tau using solve [auto] : lngen.

(* begin hide *)

Lemma open_tau_wrt_tau_rec_close_tau_wrt_tau_rec_open_tyrcd_wrt_tau_rec_close_tyrcd_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  open_tau_wrt_tau_rec n1 (tau_var_f alpha1) (close_tau_wrt_tau_rec n1 alpha1 tau1) = tau1) /\
(forall tyrcd1 alpha1 n1,
  open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1) = tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_tau_wrt_tau_rec_close_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  open_tau_wrt_tau_rec n1 (tau_var_f alpha1) (close_tau_wrt_tau_rec n1 alpha1 tau1) = tau1.
Proof.
pose proof open_tau_wrt_tau_rec_close_tau_wrt_tau_rec_open_tyrcd_wrt_tau_rec_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tau_wrt_tau_rec_close_tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_tau_wrt_tau_rec_close_tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tyrcd_wrt_tau_rec_close_tyrcd_wrt_tau_rec :
forall tyrcd1 alpha1 n1,
  open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1) = tyrcd1.
Proof.
pose proof open_tau_wrt_tau_rec_close_tau_wrt_tau_rec_open_tyrcd_wrt_tau_rec_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tyrcd_wrt_tau_rec_close_tyrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_tyrcd_wrt_tau_rec_close_tyrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_D_wrt_tau_rec_close_D_wrt_tau_rec_mutual :
(forall D1 alpha1 n1,
  open_D_wrt_tau_rec n1 (tau_var_f alpha1) (close_D_wrt_tau_rec n1 alpha1 D1) = D1).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_D_wrt_tau_rec_close_D_wrt_tau_rec :
forall D1 alpha1 n1,
  open_D_wrt_tau_rec n1 (tau_var_f alpha1) (close_D_wrt_tau_rec n1 alpha1 D1) = D1.
Proof.
pose proof open_D_wrt_tau_rec_close_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_D_wrt_tau_rec_close_D_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_D_wrt_tau_rec_close_D_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_TS_wrt_tau_rec_close_TS_wrt_tau_rec_mutual :
(forall TS1 alpha1 n1,
  open_TS_wrt_tau_rec n1 (tau_var_f alpha1) (close_TS_wrt_tau_rec n1 alpha1 TS1) = TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_TS_wrt_tau_rec_close_TS_wrt_tau_rec :
forall TS1 alpha1 n1,
  open_TS_wrt_tau_rec n1 (tau_var_f alpha1) (close_TS_wrt_tau_rec n1 alpha1 TS1) = TS1.
Proof.
pose proof open_TS_wrt_tau_rec_close_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_TS_wrt_tau_rec_close_TS_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_TS_wrt_tau_rec_close_TS_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_G_wrt_tau_rec_close_G_wrt_tau_rec_mutual :
(forall G1 alpha1 n1,
  open_G_wrt_tau_rec n1 (tau_var_f alpha1) (close_G_wrt_tau_rec n1 alpha1 G1) = G1).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_G_wrt_tau_rec_close_G_wrt_tau_rec :
forall G1 alpha1 n1,
  open_G_wrt_tau_rec n1 (tau_var_f alpha1) (close_G_wrt_tau_rec n1 alpha1 G1) = G1.
Proof.
pose proof open_G_wrt_tau_rec_close_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_G_wrt_tau_rec_close_G_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_G_wrt_tau_rec_close_G_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_H_wrt_tau_rec_close_H_wrt_tau_rec_mutual :
(forall H1 alpha1 n1,
  open_H_wrt_tau_rec n1 (tau_var_f alpha1) (close_H_wrt_tau_rec n1 alpha1 H1) = H1).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_H_wrt_tau_rec_close_H_wrt_tau_rec :
forall H1 alpha1 n1,
  open_H_wrt_tau_rec n1 (tau_var_f alpha1) (close_H_wrt_tau_rec n1 alpha1 H1) = H1.
Proof.
pose proof open_H_wrt_tau_rec_close_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_H_wrt_tau_rec_close_H_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_H_wrt_tau_rec_close_H_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_close_t_wrt_t_rec_open_tmrcd_wrt_t_rec_close_tmrcd_wrt_t_rec_mutual :
(forall t1 x1 n1,
  open_t_wrt_t_rec n1 (t_var_f x1) (close_t_wrt_t_rec n1 x1 t1) = t1) /\
(forall tmrcd1 x1 n1,
  open_tmrcd_wrt_t_rec n1 (t_var_f x1) (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_close_t_wrt_t_rec :
forall t1 x1 n1,
  open_t_wrt_t_rec n1 (t_var_f x1) (close_t_wrt_t_rec n1 x1 t1) = t1.
Proof.
pose proof open_t_wrt_t_rec_close_t_wrt_t_rec_open_tmrcd_wrt_t_rec_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_t_wrt_t_rec_close_t_wrt_t_rec : lngen.
#[export] Hint Rewrite open_t_wrt_t_rec_close_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tmrcd_wrt_t_rec_close_tmrcd_wrt_t_rec :
forall tmrcd1 x1 n1,
  open_tmrcd_wrt_t_rec n1 (t_var_f x1) (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) = tmrcd1.
Proof.
pose proof open_t_wrt_t_rec_close_t_wrt_t_rec_open_tmrcd_wrt_t_rec_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tmrcd_wrt_t_rec_close_tmrcd_wrt_t_rec : lngen.
#[export] Hint Rewrite open_tmrcd_wrt_t_rec_close_tmrcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_close_t_wrt_tau_rec_open_tmrcd_wrt_tau_rec_close_tmrcd_wrt_tau_rec_mutual :
(forall t1 alpha1 n1,
  open_t_wrt_tau_rec n1 (tau_var_f alpha1) (close_t_wrt_tau_rec n1 alpha1 t1) = t1) /\
(forall tmrcd1 alpha1 n1,
  open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  open_t_wrt_tau_rec n1 (tau_var_f alpha1) (close_t_wrt_tau_rec n1 alpha1 t1) = t1.
Proof.
pose proof open_t_wrt_tau_rec_close_t_wrt_tau_rec_open_tmrcd_wrt_tau_rec_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_t_wrt_tau_rec_close_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_t_wrt_tau_rec_close_t_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tmrcd_wrt_tau_rec_close_tmrcd_wrt_tau_rec :
forall tmrcd1 alpha1 n1,
  open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) = tmrcd1.
Proof.
pose proof open_t_wrt_tau_rec_close_t_wrt_tau_rec_open_tmrcd_wrt_tau_rec_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tmrcd_wrt_tau_rec_close_tmrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_tmrcd_wrt_tau_rec_close_tmrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_t_rec_close_K_wrt_t_rec_mutual :
(forall K1 x1 n1,
  open_K_wrt_t_rec n1 (t_var_f x1) (close_K_wrt_t_rec n1 x1 K1) = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_t_rec_close_K_wrt_t_rec :
forall K1 x1 n1,
  open_K_wrt_t_rec n1 (t_var_f x1) (close_K_wrt_t_rec n1 x1 K1) = K1.
Proof.
pose proof open_K_wrt_t_rec_close_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_K_wrt_t_rec_close_K_wrt_t_rec : lngen.
#[export] Hint Rewrite open_K_wrt_t_rec_close_K_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_tau_rec_close_K_wrt_tau_rec_mutual :
(forall K1 alpha1 n1,
  open_K_wrt_tau_rec n1 (tau_var_f alpha1) (close_K_wrt_tau_rec n1 alpha1 K1) = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_tau_rec_close_K_wrt_tau_rec :
forall K1 alpha1 n1,
  open_K_wrt_tau_rec n1 (tau_var_f alpha1) (close_K_wrt_tau_rec n1 alpha1 K1) = K1.
Proof.
pose proof open_K_wrt_tau_rec_close_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_K_wrt_tau_rec_close_K_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_K_wrt_tau_rec_close_K_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_t_rec_close_Krcd_wrt_t_rec_mutual :
(forall Krcd1 x1 n1,
  open_Krcd_wrt_t_rec n1 (t_var_f x1) (close_Krcd_wrt_t_rec n1 x1 Krcd1) = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_t_rec_close_Krcd_wrt_t_rec :
forall Krcd1 x1 n1,
  open_Krcd_wrt_t_rec n1 (t_var_f x1) (close_Krcd_wrt_t_rec n1 x1 Krcd1) = Krcd1.
Proof.
pose proof open_Krcd_wrt_t_rec_close_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_Krcd_wrt_t_rec_close_Krcd_wrt_t_rec : lngen.
#[export] Hint Rewrite open_Krcd_wrt_t_rec_close_Krcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_tau_rec_close_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 alpha1 n1,
  open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_tau_rec_close_Krcd_wrt_tau_rec :
forall Krcd1 alpha1 n1,
  open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) = Krcd1.
Proof.
pose proof open_Krcd_wrt_tau_rec_close_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_Krcd_wrt_tau_rec_close_Krcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_Krcd_wrt_tau_rec_close_Krcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Tau_wrt_tau_rec_close_Tau_wrt_tau_rec_mutual :
(forall Tau1 alpha1 n1,
  open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) (close_Tau_wrt_tau_rec n1 alpha1 Tau1) = Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Tau_wrt_tau_rec_close_Tau_wrt_tau_rec :
forall Tau1 alpha1 n1,
  open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) (close_Tau_wrt_tau_rec n1 alpha1 Tau1) = Tau1.
Proof.
pose proof open_Tau_wrt_tau_rec_close_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_Tau_wrt_tau_rec_close_Tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_Tau_wrt_tau_rec_close_Tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_PI_wrt_tau_rec_close_PI_wrt_tau_rec_mutual :
(forall PI1 alpha1 n1,
  open_PI_wrt_tau_rec n1 (tau_var_f alpha1) (close_PI_wrt_tau_rec n1 alpha1 PI1) = PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_PI_wrt_tau_rec_close_PI_wrt_tau_rec :
forall PI1 alpha1 n1,
  open_PI_wrt_tau_rec n1 (tau_var_f alpha1) (close_PI_wrt_tau_rec n1 alpha1 PI1) = PI1.
Proof.
pose proof open_PI_wrt_tau_rec_close_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_PI_wrt_tau_rec_close_PI_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_PI_wrt_tau_rec_close_PI_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

Lemma open_tau_wrt_tau_close_tau_wrt_tau :
forall tau1 alpha1,
  open_tau_wrt_tau (close_tau_wrt_tau alpha1 tau1) (tau_var_f alpha1) = tau1.
Proof.
unfold close_tau_wrt_tau; unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_tau_wrt_tau_close_tau_wrt_tau : lngen.
#[export] Hint Rewrite open_tau_wrt_tau_close_tau_wrt_tau using solve [auto] : lngen.

Lemma open_tyrcd_wrt_tau_close_tyrcd_wrt_tau :
forall tyrcd1 alpha1,
  open_tyrcd_wrt_tau (close_tyrcd_wrt_tau alpha1 tyrcd1) (tau_var_f alpha1) = tyrcd1.
Proof.
unfold close_tyrcd_wrt_tau; unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_tyrcd_wrt_tau_close_tyrcd_wrt_tau : lngen.
#[export] Hint Rewrite open_tyrcd_wrt_tau_close_tyrcd_wrt_tau using solve [auto] : lngen.

Lemma open_D_wrt_tau_close_D_wrt_tau :
forall D1 alpha1,
  open_D_wrt_tau (close_D_wrt_tau alpha1 D1) (tau_var_f alpha1) = D1.
Proof.
unfold close_D_wrt_tau; unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_D_wrt_tau_close_D_wrt_tau : lngen.
#[export] Hint Rewrite open_D_wrt_tau_close_D_wrt_tau using solve [auto] : lngen.

Lemma open_TS_wrt_tau_close_TS_wrt_tau :
forall TS1 alpha1,
  open_TS_wrt_tau (close_TS_wrt_tau alpha1 TS1) (tau_var_f alpha1) = TS1.
Proof.
unfold close_TS_wrt_tau; unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_TS_wrt_tau_close_TS_wrt_tau : lngen.
#[export] Hint Rewrite open_TS_wrt_tau_close_TS_wrt_tau using solve [auto] : lngen.

Lemma open_G_wrt_tau_close_G_wrt_tau :
forall G1 alpha1,
  open_G_wrt_tau (close_G_wrt_tau alpha1 G1) (tau_var_f alpha1) = G1.
Proof.
unfold close_G_wrt_tau; unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_G_wrt_tau_close_G_wrt_tau : lngen.
#[export] Hint Rewrite open_G_wrt_tau_close_G_wrt_tau using solve [auto] : lngen.

Lemma open_H_wrt_tau_close_H_wrt_tau :
forall H1 alpha1,
  open_H_wrt_tau (close_H_wrt_tau alpha1 H1) (tau_var_f alpha1) = H1.
Proof.
unfold close_H_wrt_tau; unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_H_wrt_tau_close_H_wrt_tau : lngen.
#[export] Hint Rewrite open_H_wrt_tau_close_H_wrt_tau using solve [auto] : lngen.

Lemma open_t_wrt_t_close_t_wrt_t :
forall t1 x1,
  open_t_wrt_t (close_t_wrt_t x1 t1) (t_var_f x1) = t1.
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_t_wrt_t_close_t_wrt_t : lngen.
#[export] Hint Rewrite open_t_wrt_t_close_t_wrt_t using solve [auto] : lngen.

Lemma open_tmrcd_wrt_t_close_tmrcd_wrt_t :
forall tmrcd1 x1,
  open_tmrcd_wrt_t (close_tmrcd_wrt_t x1 tmrcd1) (t_var_f x1) = tmrcd1.
Proof.
unfold close_tmrcd_wrt_t; unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_tmrcd_wrt_t_close_tmrcd_wrt_t : lngen.
#[export] Hint Rewrite open_tmrcd_wrt_t_close_tmrcd_wrt_t using solve [auto] : lngen.

Lemma open_t_wrt_tau_close_t_wrt_tau :
forall t1 alpha1,
  open_t_wrt_tau (close_t_wrt_tau alpha1 t1) (tau_var_f alpha1) = t1.
Proof.
unfold close_t_wrt_tau; unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_t_wrt_tau_close_t_wrt_tau : lngen.
#[export] Hint Rewrite open_t_wrt_tau_close_t_wrt_tau using solve [auto] : lngen.

Lemma open_tmrcd_wrt_tau_close_tmrcd_wrt_tau :
forall tmrcd1 alpha1,
  open_tmrcd_wrt_tau (close_tmrcd_wrt_tau alpha1 tmrcd1) (tau_var_f alpha1) = tmrcd1.
Proof.
unfold close_tmrcd_wrt_tau; unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_tmrcd_wrt_tau_close_tmrcd_wrt_tau : lngen.
#[export] Hint Rewrite open_tmrcd_wrt_tau_close_tmrcd_wrt_tau using solve [auto] : lngen.

Lemma open_K_wrt_t_close_K_wrt_t :
forall K1 x1,
  open_K_wrt_t (close_K_wrt_t x1 K1) (t_var_f x1) = K1.
Proof.
unfold close_K_wrt_t; unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_K_wrt_t_close_K_wrt_t : lngen.
#[export] Hint Rewrite open_K_wrt_t_close_K_wrt_t using solve [auto] : lngen.

Lemma open_K_wrt_tau_close_K_wrt_tau :
forall K1 alpha1,
  open_K_wrt_tau (close_K_wrt_tau alpha1 K1) (tau_var_f alpha1) = K1.
Proof.
unfold close_K_wrt_tau; unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_K_wrt_tau_close_K_wrt_tau : lngen.
#[export] Hint Rewrite open_K_wrt_tau_close_K_wrt_tau using solve [auto] : lngen.

Lemma open_Krcd_wrt_t_close_Krcd_wrt_t :
forall Krcd1 x1,
  open_Krcd_wrt_t (close_Krcd_wrt_t x1 Krcd1) (t_var_f x1) = Krcd1.
Proof.
unfold close_Krcd_wrt_t; unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_Krcd_wrt_t_close_Krcd_wrt_t : lngen.
#[export] Hint Rewrite open_Krcd_wrt_t_close_Krcd_wrt_t using solve [auto] : lngen.

Lemma open_Krcd_wrt_tau_close_Krcd_wrt_tau :
forall Krcd1 alpha1,
  open_Krcd_wrt_tau (close_Krcd_wrt_tau alpha1 Krcd1) (tau_var_f alpha1) = Krcd1.
Proof.
unfold close_Krcd_wrt_tau; unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_Krcd_wrt_tau_close_Krcd_wrt_tau : lngen.
#[export] Hint Rewrite open_Krcd_wrt_tau_close_Krcd_wrt_tau using solve [auto] : lngen.

Lemma open_Tau_wrt_tau_close_Tau_wrt_tau :
forall Tau1 alpha1,
  open_Tau_wrt_tau (close_Tau_wrt_tau alpha1 Tau1) (tau_var_f alpha1) = Tau1.
Proof.
unfold close_Tau_wrt_tau; unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_Tau_wrt_tau_close_Tau_wrt_tau : lngen.
#[export] Hint Rewrite open_Tau_wrt_tau_close_Tau_wrt_tau using solve [auto] : lngen.

Lemma open_PI_wrt_tau_close_PI_wrt_tau :
forall PI1 alpha1,
  open_PI_wrt_tau (close_PI_wrt_tau alpha1 PI1) (tau_var_f alpha1) = PI1.
Proof.
unfold close_PI_wrt_tau; unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_PI_wrt_tau_close_PI_wrt_tau : lngen.
#[export] Hint Rewrite open_PI_wrt_tau_close_PI_wrt_tau using solve [auto] : lngen.

(* begin hide *)

Lemma open_tau_wrt_tau_rec_inj_open_tyrcd_wrt_tau_rec_inj_mutual :
(forall tau2 tau1 alpha1 n1,
  alpha1 `notin` ftv_tau tau2 ->
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau2 = open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1 ->
  tau2 = tau1) /\
(forall tyrcd2 tyrcd1 alpha1 n1,
  alpha1 `notin` ftv_tyrcd tyrcd2 ->
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd2 = open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd1 ->
  tyrcd2 = tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_tau_wrt_tau_rec_inj :
forall tau2 tau1 alpha1 n1,
  alpha1 `notin` ftv_tau tau2 ->
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau2 = open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1 ->
  tau2 = tau1.
Proof.
pose proof open_tau_wrt_tau_rec_inj_open_tyrcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_tau_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tyrcd_wrt_tau_rec_inj :
forall tyrcd2 tyrcd1 alpha1 n1,
  alpha1 `notin` ftv_tyrcd tyrcd2 ->
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd2 = open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd1 ->
  tyrcd2 = tyrcd1.
Proof.
pose proof open_tau_wrt_tau_rec_inj_open_tyrcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_tyrcd_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_D_wrt_tau_rec_inj_mutual :
(forall D2 D1 alpha1 n1,
  alpha1 `notin` ftv_D D2 ->
  alpha1 `notin` ftv_D D1 ->
  open_D_wrt_tau_rec n1 (tau_var_f alpha1) D2 = open_D_wrt_tau_rec n1 (tau_var_f alpha1) D1 ->
  D2 = D1).
Proof.
apply_mutual_ind D_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_D_wrt_tau_rec_inj :
forall D2 D1 alpha1 n1,
  alpha1 `notin` ftv_D D2 ->
  alpha1 `notin` ftv_D D1 ->
  open_D_wrt_tau_rec n1 (tau_var_f alpha1) D2 = open_D_wrt_tau_rec n1 (tau_var_f alpha1) D1 ->
  D2 = D1.
Proof.
pose proof open_D_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_D_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_TS_wrt_tau_rec_inj_mutual :
(forall TS2 TS1 alpha1 n1,
  alpha1 `notin` ftv_TS TS2 ->
  alpha1 `notin` ftv_TS TS1 ->
  open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS2 = open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS1 ->
  TS2 = TS1).
Proof.
apply_mutual_ind TS_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_TS_wrt_tau_rec_inj :
forall TS2 TS1 alpha1 n1,
  alpha1 `notin` ftv_TS TS2 ->
  alpha1 `notin` ftv_TS TS1 ->
  open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS2 = open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS1 ->
  TS2 = TS1.
Proof.
pose proof open_TS_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_TS_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_G_wrt_tau_rec_inj_mutual :
(forall G2 G1 alpha1 n1,
  alpha1 `notin` ftv_G G2 ->
  alpha1 `notin` ftv_G G1 ->
  open_G_wrt_tau_rec n1 (tau_var_f alpha1) G2 = open_G_wrt_tau_rec n1 (tau_var_f alpha1) G1 ->
  G2 = G1).
Proof.
apply_mutual_ind G_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_G_wrt_tau_rec_inj :
forall G2 G1 alpha1 n1,
  alpha1 `notin` ftv_G G2 ->
  alpha1 `notin` ftv_G G1 ->
  open_G_wrt_tau_rec n1 (tau_var_f alpha1) G2 = open_G_wrt_tau_rec n1 (tau_var_f alpha1) G1 ->
  G2 = G1.
Proof.
pose proof open_G_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_G_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_H_wrt_tau_rec_inj_mutual :
(forall H2 H1 alpha1 n1,
  alpha1 `notin` ftv_H H2 ->
  alpha1 `notin` ftv_H H1 ->
  open_H_wrt_tau_rec n1 (tau_var_f alpha1) H2 = open_H_wrt_tau_rec n1 (tau_var_f alpha1) H1 ->
  H2 = H1).
Proof.
apply_mutual_ind H_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_H_wrt_tau_rec_inj :
forall H2 H1 alpha1 n1,
  alpha1 `notin` ftv_H H2 ->
  alpha1 `notin` ftv_H H1 ->
  open_H_wrt_tau_rec n1 (tau_var_f alpha1) H2 = open_H_wrt_tau_rec n1 (tau_var_f alpha1) H1 ->
  H2 = H1.
Proof.
pose proof open_H_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_H_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_inj_open_tmrcd_wrt_t_rec_inj_mutual :
(forall t2 t1 x1 n1,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  open_t_wrt_t_rec n1 (t_var_f x1) t2 = open_t_wrt_t_rec n1 (t_var_f x1) t1 ->
  t2 = t1) /\
(forall tmrcd2 tmrcd1 x1 n1,
  x1 `notin` fv_tmrcd tmrcd2 ->
  x1 `notin` fv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd2 = open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1 ->
  tmrcd2 = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_inj :
forall t2 t1 x1 n1,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  open_t_wrt_t_rec n1 (t_var_f x1) t2 = open_t_wrt_t_rec n1 (t_var_f x1) t1 ->
  t2 = t1.
Proof.
pose proof open_t_wrt_t_rec_inj_open_tmrcd_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_t_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tmrcd_wrt_t_rec_inj :
forall tmrcd2 tmrcd1 x1 n1,
  x1 `notin` fv_tmrcd tmrcd2 ->
  x1 `notin` fv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd2 = open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1 ->
  tmrcd2 = tmrcd1.
Proof.
pose proof open_t_wrt_t_rec_inj_open_tmrcd_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_tmrcd_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_inj_open_tmrcd_wrt_tau_rec_inj_mutual :
(forall t2 t1 alpha1 n1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau_rec n1 (tau_var_f alpha1) t2 = open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1 ->
  t2 = t1) /\
(forall tmrcd2 tmrcd1 alpha1 n1,
  alpha1 `notin` ftv_tmrcd tmrcd2 ->
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd2 = open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1 ->
  tmrcd2 = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_inj :
forall t2 t1 alpha1 n1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau_rec n1 (tau_var_f alpha1) t2 = open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1 ->
  t2 = t1.
Proof.
pose proof open_t_wrt_tau_rec_inj_open_tmrcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_t_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tmrcd_wrt_tau_rec_inj :
forall tmrcd2 tmrcd1 alpha1 n1,
  alpha1 `notin` ftv_tmrcd tmrcd2 ->
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd2 = open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1 ->
  tmrcd2 = tmrcd1.
Proof.
pose proof open_t_wrt_tau_rec_inj_open_tmrcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_tmrcd_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_t_rec_inj_mutual :
(forall K2 K1 x1 n1,
  x1 `notin` fv_K K2 ->
  x1 `notin` fv_K K1 ->
  open_K_wrt_t_rec n1 (t_var_f x1) K2 = open_K_wrt_t_rec n1 (t_var_f x1) K1 ->
  K2 = K1).
Proof.
apply_mutual_ind K_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_t_rec_inj :
forall K2 K1 x1 n1,
  x1 `notin` fv_K K2 ->
  x1 `notin` fv_K K1 ->
  open_K_wrt_t_rec n1 (t_var_f x1) K2 = open_K_wrt_t_rec n1 (t_var_f x1) K1 ->
  K2 = K1.
Proof.
pose proof open_K_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_K_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_tau_rec_inj_mutual :
(forall K2 K1 alpha1 n1,
  alpha1 `notin` ftv_K K2 ->
  alpha1 `notin` ftv_K K1 ->
  open_K_wrt_tau_rec n1 (tau_var_f alpha1) K2 = open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1 ->
  K2 = K1).
Proof.
apply_mutual_ind K_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_tau_rec_inj :
forall K2 K1 alpha1 n1,
  alpha1 `notin` ftv_K K2 ->
  alpha1 `notin` ftv_K K1 ->
  open_K_wrt_tau_rec n1 (tau_var_f alpha1) K2 = open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1 ->
  K2 = K1.
Proof.
pose proof open_K_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_K_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_t_rec_inj_mutual :
(forall Krcd2 Krcd1 x1 n1,
  x1 `notin` fv_Krcd Krcd2 ->
  x1 `notin` fv_Krcd Krcd1 ->
  open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd2 = open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1 ->
  Krcd2 = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_t_rec_inj :
forall Krcd2 Krcd1 x1 n1,
  x1 `notin` fv_Krcd Krcd2 ->
  x1 `notin` fv_Krcd Krcd1 ->
  open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd2 = open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1 ->
  Krcd2 = Krcd1.
Proof.
pose proof open_Krcd_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_Krcd_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_tau_rec_inj_mutual :
(forall Krcd2 Krcd1 alpha1 n1,
  alpha1 `notin` ftv_Krcd Krcd2 ->
  alpha1 `notin` ftv_Krcd Krcd1 ->
  open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd2 = open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1 ->
  Krcd2 = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_tau_rec_inj :
forall Krcd2 Krcd1 alpha1 n1,
  alpha1 `notin` ftv_Krcd Krcd2 ->
  alpha1 `notin` ftv_Krcd Krcd1 ->
  open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd2 = open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1 ->
  Krcd2 = Krcd1.
Proof.
pose proof open_Krcd_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_Krcd_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Tau_wrt_tau_rec_inj_mutual :
(forall Tau2 Tau1 alpha1 n1,
  alpha1 `notin` ftv_Tau Tau2 ->
  alpha1 `notin` ftv_Tau Tau1 ->
  open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau2 = open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau1 ->
  Tau2 = Tau1).
Proof.
apply_mutual_ind Tau_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Tau_wrt_tau_rec_inj :
forall Tau2 Tau1 alpha1 n1,
  alpha1 `notin` ftv_Tau Tau2 ->
  alpha1 `notin` ftv_Tau Tau1 ->
  open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau2 = open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau1 ->
  Tau2 = Tau1.
Proof.
pose proof open_Tau_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_Tau_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_PI_wrt_tau_rec_inj_mutual :
(forall PI2 PI1 alpha1 n1,
  alpha1 `notin` ftv_PI PI2 ->
  alpha1 `notin` ftv_PI PI1 ->
  open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI2 = open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI1 ->
  PI2 = PI1).
Proof.
apply_mutual_ind PI_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_PI_wrt_tau_rec_inj :
forall PI2 PI1 alpha1 n1,
  alpha1 `notin` ftv_PI PI2 ->
  alpha1 `notin` ftv_PI PI1 ->
  open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI2 = open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI1 ->
  PI2 = PI1.
Proof.
pose proof open_PI_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_PI_wrt_tau_rec_inj : lngen.

(* end hide *)

Lemma open_tau_wrt_tau_inj :
forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau2 ->
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau tau2 (tau_var_f alpha1) = open_tau_wrt_tau tau1 (tau_var_f alpha1) ->
  tau2 = tau1.
Proof.
unfold open_tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_tau_wrt_tau_inj : lngen.

Lemma open_tyrcd_wrt_tau_inj :
forall tyrcd2 tyrcd1 alpha1,
  alpha1 `notin` ftv_tyrcd tyrcd2 ->
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  open_tyrcd_wrt_tau tyrcd2 (tau_var_f alpha1) = open_tyrcd_wrt_tau tyrcd1 (tau_var_f alpha1) ->
  tyrcd2 = tyrcd1.
Proof.
unfold open_tyrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_tyrcd_wrt_tau_inj : lngen.

Lemma open_D_wrt_tau_inj :
forall D2 D1 alpha1,
  alpha1 `notin` ftv_D D2 ->
  alpha1 `notin` ftv_D D1 ->
  open_D_wrt_tau D2 (tau_var_f alpha1) = open_D_wrt_tau D1 (tau_var_f alpha1) ->
  D2 = D1.
Proof.
unfold open_D_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_D_wrt_tau_inj : lngen.

Lemma open_TS_wrt_tau_inj :
forall TS2 TS1 alpha1,
  alpha1 `notin` ftv_TS TS2 ->
  alpha1 `notin` ftv_TS TS1 ->
  open_TS_wrt_tau TS2 (tau_var_f alpha1) = open_TS_wrt_tau TS1 (tau_var_f alpha1) ->
  TS2 = TS1.
Proof.
unfold open_TS_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_TS_wrt_tau_inj : lngen.

Lemma open_G_wrt_tau_inj :
forall G2 G1 alpha1,
  alpha1 `notin` ftv_G G2 ->
  alpha1 `notin` ftv_G G1 ->
  open_G_wrt_tau G2 (tau_var_f alpha1) = open_G_wrt_tau G1 (tau_var_f alpha1) ->
  G2 = G1.
Proof.
unfold open_G_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_G_wrt_tau_inj : lngen.

Lemma open_H_wrt_tau_inj :
forall H2 H1 alpha1,
  alpha1 `notin` ftv_H H2 ->
  alpha1 `notin` ftv_H H1 ->
  open_H_wrt_tau H2 (tau_var_f alpha1) = open_H_wrt_tau H1 (tau_var_f alpha1) ->
  H2 = H1.
Proof.
unfold open_H_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_H_wrt_tau_inj : lngen.

Lemma open_t_wrt_t_inj :
forall t2 t1 x1,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  open_t_wrt_t t2 (t_var_f x1) = open_t_wrt_t t1 (t_var_f x1) ->
  t2 = t1.
Proof.
unfold open_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate open_t_wrt_t_inj : lngen.

Lemma open_tmrcd_wrt_t_inj :
forall tmrcd2 tmrcd1 x1,
  x1 `notin` fv_tmrcd tmrcd2 ->
  x1 `notin` fv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_t tmrcd2 (t_var_f x1) = open_tmrcd_wrt_t tmrcd1 (t_var_f x1) ->
  tmrcd2 = tmrcd1.
Proof.
unfold open_tmrcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate open_tmrcd_wrt_t_inj : lngen.

Lemma open_t_wrt_tau_inj :
forall t2 t1 alpha1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau t2 (tau_var_f alpha1) = open_t_wrt_tau t1 (tau_var_f alpha1) ->
  t2 = t1.
Proof.
unfold open_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_t_wrt_tau_inj : lngen.

Lemma open_tmrcd_wrt_tau_inj :
forall tmrcd2 tmrcd1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd2 ->
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_tau tmrcd2 (tau_var_f alpha1) = open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha1) ->
  tmrcd2 = tmrcd1.
Proof.
unfold open_tmrcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_tmrcd_wrt_tau_inj : lngen.

Lemma open_K_wrt_t_inj :
forall K2 K1 x1,
  x1 `notin` fv_K K2 ->
  x1 `notin` fv_K K1 ->
  open_K_wrt_t K2 (t_var_f x1) = open_K_wrt_t K1 (t_var_f x1) ->
  K2 = K1.
Proof.
unfold open_K_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate open_K_wrt_t_inj : lngen.

Lemma open_K_wrt_tau_inj :
forall K2 K1 alpha1,
  alpha1 `notin` ftv_K K2 ->
  alpha1 `notin` ftv_K K1 ->
  open_K_wrt_tau K2 (tau_var_f alpha1) = open_K_wrt_tau K1 (tau_var_f alpha1) ->
  K2 = K1.
Proof.
unfold open_K_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_K_wrt_tau_inj : lngen.

Lemma open_Krcd_wrt_t_inj :
forall Krcd2 Krcd1 x1,
  x1 `notin` fv_Krcd Krcd2 ->
  x1 `notin` fv_Krcd Krcd1 ->
  open_Krcd_wrt_t Krcd2 (t_var_f x1) = open_Krcd_wrt_t Krcd1 (t_var_f x1) ->
  Krcd2 = Krcd1.
Proof.
unfold open_Krcd_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate open_Krcd_wrt_t_inj : lngen.

Lemma open_Krcd_wrt_tau_inj :
forall Krcd2 Krcd1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd2 ->
  alpha1 `notin` ftv_Krcd Krcd1 ->
  open_Krcd_wrt_tau Krcd2 (tau_var_f alpha1) = open_Krcd_wrt_tau Krcd1 (tau_var_f alpha1) ->
  Krcd2 = Krcd1.
Proof.
unfold open_Krcd_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_Krcd_wrt_tau_inj : lngen.

Lemma open_Tau_wrt_tau_inj :
forall Tau2 Tau1 alpha1,
  alpha1 `notin` ftv_Tau Tau2 ->
  alpha1 `notin` ftv_Tau Tau1 ->
  open_Tau_wrt_tau Tau2 (tau_var_f alpha1) = open_Tau_wrt_tau Tau1 (tau_var_f alpha1) ->
  Tau2 = Tau1.
Proof.
unfold open_Tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_Tau_wrt_tau_inj : lngen.

Lemma open_PI_wrt_tau_inj :
forall PI2 PI1 alpha1,
  alpha1 `notin` ftv_PI PI2 ->
  alpha1 `notin` ftv_PI PI1 ->
  open_PI_wrt_tau PI2 (tau_var_f alpha1) = open_PI_wrt_tau PI1 (tau_var_f alpha1) ->
  PI2 = PI1.
Proof.
unfold open_PI_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_PI_wrt_tau_inj : lngen.

(* *********************************************************************** *)
(** * Theorems about [lc] *)

Ltac default_auto ::= auto with lngen brute_force; tauto.
Ltac default_autorewrite ::= autorewrite with lngen.

(* begin hide *)

Lemma degree_tau_wrt_tau_of_lc_tau_degree_tyrcd_wrt_tau_of_lc_tyrcd_mutual :
(forall tau1,
  lc_tau tau1 ->
  degree_tau_wrt_tau 0 tau1) /\
(forall tyrcd1,
  lc_tyrcd tyrcd1 ->
  degree_tyrcd_wrt_tau 0 tyrcd1).
Proof.
apply_mutual_ind lc_tau_lc_tyrcd_mutind;
intros;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_tau_wrt_tau_of_lc_tau :
forall tau1,
  lc_tau tau1 ->
  degree_tau_wrt_tau 0 tau1.
Proof.
pose proof degree_tau_wrt_tau_of_lc_tau_degree_tyrcd_wrt_tau_of_lc_tyrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_of_lc_tau : lngen.

Lemma degree_tyrcd_wrt_tau_of_lc_tyrcd :
forall tyrcd1,
  lc_tyrcd tyrcd1 ->
  degree_tyrcd_wrt_tau 0 tyrcd1.
Proof.
pose proof degree_tau_wrt_tau_of_lc_tau_degree_tyrcd_wrt_tau_of_lc_tyrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tyrcd_wrt_tau_of_lc_tyrcd : lngen.

(* begin hide *)

Lemma degree_D_wrt_tau_of_lc_D_mutual :
(forall D1,
  lc_D D1 ->
  degree_D_wrt_tau 0 D1).
Proof.
apply_mutual_ind lc_D_mutind;
intros;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_D_wrt_tau_of_lc_D :
forall D1,
  lc_D D1 ->
  degree_D_wrt_tau 0 D1.
Proof.
pose proof degree_D_wrt_tau_of_lc_D_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_D_wrt_tau_of_lc_D : lngen.

(* begin hide *)

Lemma degree_TS_wrt_tau_of_lc_TS_mutual :
(forall TS1,
  lc_TS TS1 ->
  degree_TS_wrt_tau 0 TS1).
Proof.
apply_mutual_ind lc_TS_mutind;
intros;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_TS_wrt_tau_of_lc_TS :
forall TS1,
  lc_TS TS1 ->
  degree_TS_wrt_tau 0 TS1.
Proof.
pose proof degree_TS_wrt_tau_of_lc_TS_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_TS_wrt_tau_of_lc_TS : lngen.

(* begin hide *)

Lemma degree_G_wrt_tau_of_lc_G_mutual :
(forall G1,
  lc_G G1 ->
  degree_G_wrt_tau 0 G1).
Proof.
apply_mutual_ind lc_G_mutind;
intros;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_G_wrt_tau_of_lc_G :
forall G1,
  lc_G G1 ->
  degree_G_wrt_tau 0 G1.
Proof.
pose proof degree_G_wrt_tau_of_lc_G_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_G_wrt_tau_of_lc_G : lngen.

(* begin hide *)

Lemma degree_H_wrt_tau_of_lc_H_mutual :
(forall H1,
  lc_H H1 ->
  degree_H_wrt_tau 0 H1).
Proof.
apply_mutual_ind lc_H_mutind;
intros;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_H_wrt_tau_of_lc_H :
forall H1,
  lc_H H1 ->
  degree_H_wrt_tau 0 H1.
Proof.
pose proof degree_H_wrt_tau_of_lc_H_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_H_wrt_tau_of_lc_H : lngen.

(* begin hide *)

Lemma degree_t_wrt_t_of_lc_t_degree_tmrcd_wrt_t_of_lc_tmrcd_mutual :
(forall t1,
  lc_t t1 ->
  degree_t_wrt_t 0 t1) /\
(forall tmrcd1,
  lc_tmrcd tmrcd1 ->
  degree_tmrcd_wrt_t 0 tmrcd1).
Proof.
apply_mutual_ind lc_t_lc_tmrcd_mutind;
intros;
let x1 := fresh "x1" in pick_fresh x1;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_t_wrt_t_of_lc_t :
forall t1,
  lc_t t1 ->
  degree_t_wrt_t 0 t1.
Proof.
pose proof degree_t_wrt_t_of_lc_t_degree_tmrcd_wrt_t_of_lc_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_of_lc_t : lngen.

Lemma degree_tmrcd_wrt_t_of_lc_tmrcd :
forall tmrcd1,
  lc_tmrcd tmrcd1 ->
  degree_tmrcd_wrt_t 0 tmrcd1.
Proof.
pose proof degree_t_wrt_t_of_lc_t_degree_tmrcd_wrt_t_of_lc_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_t_of_lc_tmrcd : lngen.

(* begin hide *)

Lemma degree_t_wrt_tau_of_lc_t_degree_tmrcd_wrt_tau_of_lc_tmrcd_mutual :
(forall t1,
  lc_t t1 ->
  degree_t_wrt_tau 0 t1) /\
(forall tmrcd1,
  lc_tmrcd tmrcd1 ->
  degree_tmrcd_wrt_tau 0 tmrcd1).
Proof.
apply_mutual_ind lc_t_lc_tmrcd_mutind;
intros;
let x1 := fresh "x1" in pick_fresh x1;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_t_wrt_tau_of_lc_t :
forall t1,
  lc_t t1 ->
  degree_t_wrt_tau 0 t1.
Proof.
pose proof degree_t_wrt_tau_of_lc_t_degree_tmrcd_wrt_tau_of_lc_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_of_lc_t : lngen.

Lemma degree_tmrcd_wrt_tau_of_lc_tmrcd :
forall tmrcd1,
  lc_tmrcd tmrcd1 ->
  degree_tmrcd_wrt_tau 0 tmrcd1.
Proof.
pose proof degree_t_wrt_tau_of_lc_t_degree_tmrcd_wrt_tau_of_lc_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tmrcd_wrt_tau_of_lc_tmrcd : lngen.

(* begin hide *)

Lemma degree_K_wrt_t_of_lc_K_mutual :
(forall K1,
  lc_K K1 ->
  degree_K_wrt_t 0 K1).
Proof.
apply_mutual_ind lc_K_mutind;
intros;
let x1 := fresh "x1" in pick_fresh x1;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_K_wrt_t_of_lc_K :
forall K1,
  lc_K K1 ->
  degree_K_wrt_t 0 K1.
Proof.
pose proof degree_K_wrt_t_of_lc_K_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_t_of_lc_K : lngen.

(* begin hide *)

Lemma degree_K_wrt_tau_of_lc_K_mutual :
(forall K1,
  lc_K K1 ->
  degree_K_wrt_tau 0 K1).
Proof.
apply_mutual_ind lc_K_mutind;
intros;
let x1 := fresh "x1" in pick_fresh x1;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_K_wrt_tau_of_lc_K :
forall K1,
  lc_K K1 ->
  degree_K_wrt_tau 0 K1.
Proof.
pose proof degree_K_wrt_tau_of_lc_K_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_K_wrt_tau_of_lc_K : lngen.

(* begin hide *)

Lemma degree_Krcd_wrt_t_of_lc_Krcd_mutual :
(forall Krcd1,
  lc_Krcd Krcd1 ->
  degree_Krcd_wrt_t 0 Krcd1).
Proof.
apply_mutual_ind lc_Krcd_mutind;
intros;
let x1 := fresh "x1" in pick_fresh x1;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_Krcd_wrt_t_of_lc_Krcd :
forall Krcd1,
  lc_Krcd Krcd1 ->
  degree_Krcd_wrt_t 0 Krcd1.
Proof.
pose proof degree_Krcd_wrt_t_of_lc_Krcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_t_of_lc_Krcd : lngen.

(* begin hide *)

Lemma degree_Krcd_wrt_tau_of_lc_Krcd_mutual :
(forall Krcd1,
  lc_Krcd Krcd1 ->
  degree_Krcd_wrt_tau 0 Krcd1).
Proof.
apply_mutual_ind lc_Krcd_mutind;
intros;
let x1 := fresh "x1" in pick_fresh x1;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_Krcd_wrt_tau_of_lc_Krcd :
forall Krcd1,
  lc_Krcd Krcd1 ->
  degree_Krcd_wrt_tau 0 Krcd1.
Proof.
pose proof degree_Krcd_wrt_tau_of_lc_Krcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Krcd_wrt_tau_of_lc_Krcd : lngen.

(* begin hide *)

Lemma degree_Tau_wrt_tau_of_lc_Tau_mutual :
(forall Tau1,
  lc_Tau Tau1 ->
  degree_Tau_wrt_tau 0 Tau1).
Proof.
apply_mutual_ind lc_Tau_mutind;
intros;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_Tau_wrt_tau_of_lc_Tau :
forall Tau1,
  lc_Tau Tau1 ->
  degree_Tau_wrt_tau 0 Tau1.
Proof.
pose proof degree_Tau_wrt_tau_of_lc_Tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_Tau_wrt_tau_of_lc_Tau : lngen.

(* begin hide *)

Lemma degree_PI_wrt_tau_of_lc_PI_mutual :
(forall PI1,
  lc_PI PI1 ->
  degree_PI_wrt_tau 0 PI1).
Proof.
apply_mutual_ind lc_PI_mutind;
intros;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_PI_wrt_tau_of_lc_PI :
forall PI1,
  lc_PI PI1 ->
  degree_PI_wrt_tau 0 PI1.
Proof.
pose proof degree_PI_wrt_tau_of_lc_PI_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_PI_wrt_tau_of_lc_PI : lngen.

(* begin hide *)

Lemma lc_tau_of_degree_lc_tyrcd_of_degree_size_mutual :
forall i1,
(forall tau1,
  size_tau tau1 = i1 ->
  degree_tau_wrt_tau 0 tau1 ->
  lc_tau tau1) /\
(forall tyrcd1,
  size_tyrcd tyrcd1 = i1 ->
  degree_tyrcd_wrt_tau 0 tyrcd1 ->
  lc_tyrcd tyrcd1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind tau_tyrcd_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_tau_of_degree :
forall tau1,
  degree_tau_wrt_tau 0 tau1 ->
  lc_tau tau1.
Proof.
intros tau1; intros;
pose proof (lc_tau_of_degree_lc_tyrcd_of_degree_size_mutual (size_tau tau1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_tau_of_degree : lngen.

Lemma lc_tyrcd_of_degree :
forall tyrcd1,
  degree_tyrcd_wrt_tau 0 tyrcd1 ->
  lc_tyrcd tyrcd1.
Proof.
intros tyrcd1; intros;
pose proof (lc_tau_of_degree_lc_tyrcd_of_degree_size_mutual (size_tyrcd tyrcd1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_tyrcd_of_degree : lngen.

(* begin hide *)

Lemma lc_D_of_degree_size_mutual :
forall i1,
(forall D1,
  size_D D1 = i1 ->
  degree_D_wrt_tau 0 D1 ->
  lc_D D1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind D_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_D_of_degree :
forall D1,
  degree_D_wrt_tau 0 D1 ->
  lc_D D1.
Proof.
intros D1; intros;
pose proof (lc_D_of_degree_size_mutual (size_D D1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_D_of_degree : lngen.

(* begin hide *)

Lemma lc_TS_of_degree_size_mutual :
forall i1,
(forall TS1,
  size_TS TS1 = i1 ->
  degree_TS_wrt_tau 0 TS1 ->
  lc_TS TS1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind TS_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_TS_of_degree :
forall TS1,
  degree_TS_wrt_tau 0 TS1 ->
  lc_TS TS1.
Proof.
intros TS1; intros;
pose proof (lc_TS_of_degree_size_mutual (size_TS TS1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_TS_of_degree : lngen.

(* begin hide *)

Lemma lc_G_of_degree_size_mutual :
forall i1,
(forall G1,
  size_G G1 = i1 ->
  degree_G_wrt_tau 0 G1 ->
  lc_G G1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind G_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_G_of_degree :
forall G1,
  degree_G_wrt_tau 0 G1 ->
  lc_G G1.
Proof.
intros G1; intros;
pose proof (lc_G_of_degree_size_mutual (size_G G1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_G_of_degree : lngen.

(* begin hide *)

Lemma lc_H_of_degree_size_mutual :
forall i1,
(forall H2,
  size_H H2 = i1 ->
  degree_H_wrt_tau 0 H2 ->
  lc_H H2).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind H_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_H_of_degree :
forall H2,
  degree_H_wrt_tau 0 H2 ->
  lc_H H2.
Proof.
intros H2; intros;
pose proof (lc_H_of_degree_size_mutual (size_H H2));
intuition eauto.
Qed.

#[export] Hint Resolve lc_H_of_degree : lngen.

(* begin hide *)

Lemma lc_t_of_degree_lc_tmrcd_of_degree_size_mutual :
forall i1,
(forall t1,
  size_t t1 = i1 ->
  degree_t_wrt_t 0 t1 ->
  degree_t_wrt_tau 0 t1 ->
  lc_t t1) /\
(forall tmrcd1,
  size_tmrcd tmrcd1 = i1 ->
  degree_tmrcd_wrt_t 0 tmrcd1 ->
  degree_tmrcd_wrt_tau 0 tmrcd1 ->
  lc_tmrcd tmrcd1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind t_tmrcd_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_t_of_degree :
forall t1,
  degree_t_wrt_t 0 t1 ->
  degree_t_wrt_tau 0 t1 ->
  lc_t t1.
Proof.
intros t1; intros;
pose proof (lc_t_of_degree_lc_tmrcd_of_degree_size_mutual (size_t t1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_t_of_degree : lngen.

Lemma lc_tmrcd_of_degree :
forall tmrcd1,
  degree_tmrcd_wrt_t 0 tmrcd1 ->
  degree_tmrcd_wrt_tau 0 tmrcd1 ->
  lc_tmrcd tmrcd1.
Proof.
intros tmrcd1; intros;
pose proof (lc_t_of_degree_lc_tmrcd_of_degree_size_mutual (size_tmrcd tmrcd1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_tmrcd_of_degree : lngen.

(* begin hide *)

Lemma lc_K_of_degree_size_mutual :
forall i1,
(forall K1,
  size_K K1 = i1 ->
  degree_K_wrt_t 0 K1 ->
  degree_K_wrt_tau 0 K1 ->
  lc_K K1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind K_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_K_of_degree :
forall K1,
  degree_K_wrt_t 0 K1 ->
  degree_K_wrt_tau 0 K1 ->
  lc_K K1.
Proof.
intros K1; intros;
pose proof (lc_K_of_degree_size_mutual (size_K K1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_K_of_degree : lngen.

(* begin hide *)

Lemma lc_Krcd_of_degree_size_mutual :
forall i1,
(forall Krcd1,
  size_Krcd Krcd1 = i1 ->
  degree_Krcd_wrt_t 0 Krcd1 ->
  degree_Krcd_wrt_tau 0 Krcd1 ->
  lc_Krcd Krcd1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind Krcd_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_Krcd_of_degree :
forall Krcd1,
  degree_Krcd_wrt_t 0 Krcd1 ->
  degree_Krcd_wrt_tau 0 Krcd1 ->
  lc_Krcd Krcd1.
Proof.
intros Krcd1; intros;
pose proof (lc_Krcd_of_degree_size_mutual (size_Krcd Krcd1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_Krcd_of_degree : lngen.

(* begin hide *)

Lemma lc_Tau_of_degree_size_mutual :
forall i1,
(forall Tau1,
  size_Tau Tau1 = i1 ->
  degree_Tau_wrt_tau 0 Tau1 ->
  lc_Tau Tau1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind Tau_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_Tau_of_degree :
forall Tau1,
  degree_Tau_wrt_tau 0 Tau1 ->
  lc_Tau Tau1.
Proof.
intros Tau1; intros;
pose proof (lc_Tau_of_degree_size_mutual (size_Tau Tau1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_Tau_of_degree : lngen.

(* begin hide *)

Lemma lc_PI_of_degree_size_mutual :
forall i1,
(forall PI1,
  size_PI PI1 = i1 ->
  degree_PI_wrt_tau 0 PI1 ->
  lc_PI PI1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind PI_mutind;
default_simp;
(* non-trivial cases *)
constructor; default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_PI_of_degree :
forall PI1,
  degree_PI_wrt_tau 0 PI1 ->
  lc_PI PI1.
Proof.
intros PI1; intros;
pose proof (lc_PI_of_degree_size_mutual (size_PI PI1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_PI_of_degree : lngen.

Ltac tau_tyrcd_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_tau_wrt_tau_of_lc_tau in J1; clear H
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_tyrcd_wrt_tau_of_lc_tyrcd in J1; clear H
          end).

Ltac D_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_D_wrt_tau_of_lc_D in J1; clear H
          end).

Ltac TS_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_TS_wrt_tau_of_lc_TS in J1; clear H
          end).

Ltac G_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_G_wrt_tau_of_lc_G in J1; clear H
          end).

Ltac H_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_H_wrt_tau_of_lc_H in J1; clear H
          end).

Ltac P_N_prcd_nrcd_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              fail 1
            | H : _ |- _ =>
              fail 1
            | H : _ |- _ =>
              fail 1
            | H : _ |- _ =>
              fail 1
          end).

Ltac Hp_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              fail 1
          end).

Ltac c_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              fail 1
          end).

Ltac t_tmrcd_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_t_wrt_t_of_lc_t in J1;
              let J2 := fresh in pose proof H as J2; apply degree_t_wrt_tau_of_lc_t in J2; clear H
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_tmrcd_wrt_t_of_lc_tmrcd in J1;
              let J2 := fresh in pose proof H as J2; apply degree_tmrcd_wrt_tau_of_lc_tmrcd in J2; clear H
          end).

Ltac K_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_K_wrt_t_of_lc_K in J1;
              let J2 := fresh in pose proof H as J2; apply degree_K_wrt_tau_of_lc_K in J2; clear H
          end).

Ltac Krcd_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_Krcd_wrt_t_of_lc_Krcd in J1;
              let J2 := fresh in pose proof H as J2; apply degree_Krcd_wrt_tau_of_lc_Krcd in J2; clear H
          end).

Ltac Tau_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_Tau_wrt_tau_of_lc_Tau in J1; clear H
          end).

Ltac PI_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_PI_wrt_tau_of_lc_PI in J1; clear H
          end).

Ltac field_name_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              fail 1
          end).

Ltac s_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              fail 1
          end).

Lemma lc_tau_fix_exists :
forall alpha1 tau1,
  lc_tau (open_tau_wrt_tau tau1 (tau_var_f alpha1)) ->
  lc_tau (tau_fix tau1).
Proof.
intros; tau_tyrcd_lc_exists_tac; eauto 6 with lngen.
Qed.

Lemma lc_TS_polytype_exists :
forall alpha1 sigma1,
  lc_TS (open_TS_wrt_tau sigma1 (tau_var_f alpha1)) ->
  lc_TS (TS_polytype sigma1).
Proof.
intros; TS_lc_exists_tac; eauto 6 with lngen.
Qed.

Lemma lc_t_function_exists :
forall x1 t1,
  lc_t (open_t_wrt_t t1 (t_var_f x1)) ->
  lc_t (t_function t1).
Proof.
intros; t_tmrcd_lc_exists_tac; eauto 6 with lngen.
Qed.

Lemma lc_t_genrec_exists :
forall f1 t1,
  lc_t (open_t_wrt_t t1 (t_var_f f1)) ->
  lc_t (t_genrec t1).
Proof.
intros; t_tmrcd_lc_exists_tac; eauto 6 with lngen.
Qed.

Lemma lc_t_let_exists :
forall x1 t1 t2,
  lc_t t1 ->
  lc_t (open_t_wrt_t t2 (t_var_f x1)) ->
  lc_t (t_let t1 t2).
Proof.
intros; t_tmrcd_lc_exists_tac; eauto 6 with lngen.
Qed.

#[export] Hint Extern 1 (lc_tau (tau_fix _)) =>
  let alpha1 := fresh in
  pick_fresh alpha1;
  apply (lc_tau_fix_exists alpha1) : core.

#[export] Hint Extern 1 (lc_TS (TS_polytype _)) =>
  let alpha1 := fresh in
  pick_fresh alpha1;
  apply (lc_TS_polytype_exists alpha1) : core.

#[export] Hint Extern 1 (lc_t (t_function _)) =>
  let x1 := fresh in
  pick_fresh x1;
  apply (lc_t_function_exists x1) : core.

#[export] Hint Extern 1 (lc_t (t_genrec _)) =>
  let f1 := fresh in
  pick_fresh f1;
  apply (lc_t_genrec_exists f1) : core.

#[export] Hint Extern 1 (lc_t (t_let _ _)) =>
  let x1 := fresh in
  pick_fresh x1;
  apply (lc_t_let_exists x1) : core.

Lemma lc_body_tau_wrt_tau :
forall tau1 tau2,
  body_tau_wrt_tau tau1 ->
  lc_tau tau2 ->
  lc_tau (open_tau_wrt_tau tau1 tau2).
Proof.
unfold body_tau_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
tau_tyrcd_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_tau_wrt_tau : lngen.

Lemma lc_body_tyrcd_wrt_tau :
forall tyrcd1 tau1,
  body_tyrcd_wrt_tau tyrcd1 ->
  lc_tau tau1 ->
  lc_tyrcd (open_tyrcd_wrt_tau tyrcd1 tau1).
Proof.
unfold body_tyrcd_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
tau_tyrcd_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_tyrcd_wrt_tau : lngen.

Lemma lc_body_D_wrt_tau :
forall D1 tau1,
  body_D_wrt_tau D1 ->
  lc_tau tau1 ->
  lc_D (open_D_wrt_tau D1 tau1).
Proof.
unfold body_D_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
D_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_D_wrt_tau : lngen.

Lemma lc_body_TS_wrt_tau :
forall TS1 tau1,
  body_TS_wrt_tau TS1 ->
  lc_tau tau1 ->
  lc_TS (open_TS_wrt_tau TS1 tau1).
Proof.
unfold body_TS_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
TS_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_TS_wrt_tau : lngen.

Lemma lc_body_G_wrt_tau :
forall G1 tau1,
  body_G_wrt_tau G1 ->
  lc_tau tau1 ->
  lc_G (open_G_wrt_tau G1 tau1).
Proof.
unfold body_G_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
G_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_G_wrt_tau : lngen.

Lemma lc_body_H_wrt_tau :
forall H1 tau1,
  body_H_wrt_tau H1 ->
  lc_tau tau1 ->
  lc_H (open_H_wrt_tau H1 tau1).
Proof.
unfold body_H_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
H_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_H_wrt_tau : lngen.

Lemma lc_body_t_wrt_t :
forall t1 t2,
  body_t_wrt_t t1 ->
  lc_t t2 ->
  lc_t (open_t_wrt_t t1 t2).
Proof.
unfold body_t_wrt_t;
default_simp;
let x1 := fresh "x" in
pick_fresh x1;
specialize_all x1;
t_tmrcd_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_t_wrt_t : lngen.

Lemma lc_body_tmrcd_wrt_t :
forall tmrcd1 t1,
  body_tmrcd_wrt_t tmrcd1 ->
  lc_t t1 ->
  lc_tmrcd (open_tmrcd_wrt_t tmrcd1 t1).
Proof.
unfold body_tmrcd_wrt_t;
default_simp;
let x1 := fresh "x" in
pick_fresh x1;
specialize_all x1;
t_tmrcd_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_tmrcd_wrt_t : lngen.

Lemma lc_body_t_wrt_tau :
forall t1 tau1,
  body_t_wrt_tau t1 ->
  lc_tau tau1 ->
  lc_t (open_t_wrt_tau t1 tau1).
Proof.
unfold body_t_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
t_tmrcd_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_t_wrt_tau : lngen.

Lemma lc_body_tmrcd_wrt_tau :
forall tmrcd1 tau1,
  body_tmrcd_wrt_tau tmrcd1 ->
  lc_tau tau1 ->
  lc_tmrcd (open_tmrcd_wrt_tau tmrcd1 tau1).
Proof.
unfold body_tmrcd_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
t_tmrcd_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_tmrcd_wrt_tau : lngen.

Lemma lc_body_K_wrt_t :
forall K1 t1,
  body_K_wrt_t K1 ->
  lc_t t1 ->
  lc_K (open_K_wrt_t K1 t1).
Proof.
unfold body_K_wrt_t;
default_simp;
let x1 := fresh "x" in
pick_fresh x1;
specialize_all x1;
K_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_K_wrt_t : lngen.

Lemma lc_body_K_wrt_tau :
forall K1 tau1,
  body_K_wrt_tau K1 ->
  lc_tau tau1 ->
  lc_K (open_K_wrt_tau K1 tau1).
Proof.
unfold body_K_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
K_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_K_wrt_tau : lngen.

Lemma lc_body_Krcd_wrt_t :
forall Krcd1 t1,
  body_Krcd_wrt_t Krcd1 ->
  lc_t t1 ->
  lc_Krcd (open_Krcd_wrt_t Krcd1 t1).
Proof.
unfold body_Krcd_wrt_t;
default_simp;
let x1 := fresh "x" in
pick_fresh x1;
specialize_all x1;
Krcd_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_Krcd_wrt_t : lngen.

Lemma lc_body_Krcd_wrt_tau :
forall Krcd1 tau1,
  body_Krcd_wrt_tau Krcd1 ->
  lc_tau tau1 ->
  lc_Krcd (open_Krcd_wrt_tau Krcd1 tau1).
Proof.
unfold body_Krcd_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
Krcd_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_Krcd_wrt_tau : lngen.

Lemma lc_body_Tau_wrt_tau :
forall Tau1 tau1,
  body_Tau_wrt_tau Tau1 ->
  lc_tau tau1 ->
  lc_Tau (open_Tau_wrt_tau Tau1 tau1).
Proof.
unfold body_Tau_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
Tau_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_Tau_wrt_tau : lngen.

Lemma lc_body_PI_wrt_tau :
forall PI1 tau1,
  body_PI_wrt_tau PI1 ->
  lc_tau tau1 ->
  lc_PI (open_PI_wrt_tau PI1 tau1).
Proof.
unfold body_PI_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
PI_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_PI_wrt_tau : lngen.

Lemma lc_body_tau_fix_1 :
forall tau1,
  lc_tau (tau_fix tau1) ->
  body_tau_wrt_tau tau1.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_tau_fix_1 : lngen.

Lemma lc_body_TS_polytype_1 :
forall sigma1,
  lc_TS (TS_polytype sigma1) ->
  body_TS_wrt_tau sigma1.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_TS_polytype_1 : lngen.

Lemma lc_body_t_function_1 :
forall t1,
  lc_t (t_function t1) ->
  body_t_wrt_t t1.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_t_function_1 : lngen.

Lemma lc_body_t_genrec_1 :
forall t1,
  lc_t (t_genrec t1) ->
  body_t_wrt_t t1.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_t_genrec_1 : lngen.

Lemma lc_body_t_let_2 :
forall t1 t2,
  lc_t (t_let t1 t2) ->
  body_t_wrt_t t2.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_t_let_2 : lngen.

(* begin hide *)

Lemma lc_tau_unique_lc_tyrcd_unique_mutual :
(forall tau1 (proof2 proof3 : lc_tau tau1), proof2 = proof3) /\
(forall tyrcd1 (proof2 proof3 : lc_tyrcd tyrcd1), proof2 = proof3).
Proof.
apply_mutual_ind lc_tau_lc_tyrcd_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_tau_unique :
forall tau1 (proof2 proof3 : lc_tau tau1), proof2 = proof3.
Proof.
pose proof lc_tau_unique_lc_tyrcd_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_tau_unique : lngen.

Lemma lc_tyrcd_unique :
forall tyrcd1 (proof2 proof3 : lc_tyrcd tyrcd1), proof2 = proof3.
Proof.
pose proof lc_tau_unique_lc_tyrcd_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_tyrcd_unique : lngen.

(* begin hide *)

Lemma lc_D_unique_mutual :
(forall D1 (proof2 proof3 : lc_D D1), proof2 = proof3).
Proof.
apply_mutual_ind lc_D_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_D_unique :
forall D1 (proof2 proof3 : lc_D D1), proof2 = proof3.
Proof.
pose proof lc_D_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_D_unique : lngen.

(* begin hide *)

Lemma lc_TS_unique_mutual :
(forall TS1 (proof2 proof3 : lc_TS TS1), proof2 = proof3).
Proof.
apply_mutual_ind lc_TS_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_TS_unique :
forall TS1 (proof2 proof3 : lc_TS TS1), proof2 = proof3.
Proof.
pose proof lc_TS_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_TS_unique : lngen.

(* begin hide *)

Lemma lc_G_unique_mutual :
(forall G1 (proof2 proof3 : lc_G G1), proof2 = proof3).
Proof.
apply_mutual_ind lc_G_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_G_unique :
forall G1 (proof2 proof3 : lc_G G1), proof2 = proof3.
Proof.
pose proof lc_G_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_G_unique : lngen.

(* begin hide *)

Lemma lc_H_unique_mutual :
(forall H1 (proof2 proof3 : lc_H H1), proof2 = proof3).
Proof.
apply_mutual_ind lc_H_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_H_unique :
forall H1 (proof2 proof3 : lc_H H1), proof2 = proof3.
Proof.
pose proof lc_H_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_H_unique : lngen.

(* begin hide *)

Lemma lc_t_unique_lc_tmrcd_unique_mutual :
(forall t1 (proof2 proof3 : lc_t t1), proof2 = proof3) /\
(forall tmrcd1 (proof2 proof3 : lc_tmrcd tmrcd1), proof2 = proof3).
Proof.
apply_mutual_ind lc_t_lc_tmrcd_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_t_unique :
forall t1 (proof2 proof3 : lc_t t1), proof2 = proof3.
Proof.
pose proof lc_t_unique_lc_tmrcd_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_t_unique : lngen.

Lemma lc_tmrcd_unique :
forall tmrcd1 (proof2 proof3 : lc_tmrcd tmrcd1), proof2 = proof3.
Proof.
pose proof lc_t_unique_lc_tmrcd_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_tmrcd_unique : lngen.

(* begin hide *)

Lemma lc_K_unique_mutual :
(forall K1 (proof2 proof3 : lc_K K1), proof2 = proof3).
Proof.
apply_mutual_ind lc_K_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_K_unique :
forall K1 (proof2 proof3 : lc_K K1), proof2 = proof3.
Proof.
pose proof lc_K_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_K_unique : lngen.

(* begin hide *)

Lemma lc_Krcd_unique_mutual :
(forall Krcd1 (proof2 proof3 : lc_Krcd Krcd1), proof2 = proof3).
Proof.
apply_mutual_ind lc_Krcd_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_Krcd_unique :
forall Krcd1 (proof2 proof3 : lc_Krcd Krcd1), proof2 = proof3.
Proof.
pose proof lc_Krcd_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_Krcd_unique : lngen.

(* begin hide *)

Lemma lc_Tau_unique_mutual :
(forall Tau1 (proof2 proof3 : lc_Tau Tau1), proof2 = proof3).
Proof.
apply_mutual_ind lc_Tau_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_Tau_unique :
forall Tau1 (proof2 proof3 : lc_Tau Tau1), proof2 = proof3.
Proof.
pose proof lc_Tau_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_Tau_unique : lngen.

(* begin hide *)

Lemma lc_PI_unique_mutual :
(forall PI1 (proof2 proof3 : lc_PI PI1), proof2 = proof3).
Proof.
apply_mutual_ind lc_PI_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_PI_unique :
forall PI1 (proof2 proof3 : lc_PI PI1), proof2 = proof3.
Proof.
pose proof lc_PI_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_PI_unique : lngen.

(* begin hide *)

Lemma lc_tau_of_lc_set_tau_lc_tyrcd_of_lc_set_tyrcd_mutual :
(forall tau1, lc_set_tau tau1 -> lc_tau tau1) /\
(forall tyrcd1, lc_set_tyrcd tyrcd1 -> lc_tyrcd tyrcd1).
Proof.
apply_mutual_ind lc_set_tau_lc_set_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_tau_of_lc_set_tau :
forall tau1, lc_set_tau tau1 -> lc_tau tau1.
Proof.
pose proof lc_tau_of_lc_set_tau_lc_tyrcd_of_lc_set_tyrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_tau_of_lc_set_tau : lngen.

Lemma lc_tyrcd_of_lc_set_tyrcd :
forall tyrcd1, lc_set_tyrcd tyrcd1 -> lc_tyrcd tyrcd1.
Proof.
pose proof lc_tau_of_lc_set_tau_lc_tyrcd_of_lc_set_tyrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_tyrcd_of_lc_set_tyrcd : lngen.

(* begin hide *)

Lemma lc_D_of_lc_set_D_mutual :
(forall D1, lc_set_D D1 -> lc_D D1).
Proof.
apply_mutual_ind lc_set_D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_D_of_lc_set_D :
forall D1, lc_set_D D1 -> lc_D D1.
Proof.
pose proof lc_D_of_lc_set_D_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_D_of_lc_set_D : lngen.

(* begin hide *)

Lemma lc_TS_of_lc_set_TS_mutual :
(forall TS1, lc_set_TS TS1 -> lc_TS TS1).
Proof.
apply_mutual_ind lc_set_TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_TS_of_lc_set_TS :
forall TS1, lc_set_TS TS1 -> lc_TS TS1.
Proof.
pose proof lc_TS_of_lc_set_TS_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_TS_of_lc_set_TS : lngen.

(* begin hide *)

Lemma lc_G_of_lc_set_G_mutual :
(forall G1, lc_set_G G1 -> lc_G G1).
Proof.
apply_mutual_ind lc_set_G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_G_of_lc_set_G :
forall G1, lc_set_G G1 -> lc_G G1.
Proof.
pose proof lc_G_of_lc_set_G_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_G_of_lc_set_G : lngen.

(* begin hide *)

Lemma lc_H_of_lc_set_H_mutual :
(forall H1, lc_set_H H1 -> lc_H H1).
Proof.
apply_mutual_ind lc_set_H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_H_of_lc_set_H :
forall H1, lc_set_H H1 -> lc_H H1.
Proof.
pose proof lc_H_of_lc_set_H_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_H_of_lc_set_H : lngen.

(* begin hide *)

Lemma lc_t_of_lc_set_t_lc_tmrcd_of_lc_set_tmrcd_mutual :
(forall t1, lc_set_t t1 -> lc_t t1) /\
(forall tmrcd1, lc_set_tmrcd tmrcd1 -> lc_tmrcd tmrcd1).
Proof.
apply_mutual_ind lc_set_t_lc_set_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_t_of_lc_set_t :
forall t1, lc_set_t t1 -> lc_t t1.
Proof.
pose proof lc_t_of_lc_set_t_lc_tmrcd_of_lc_set_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_t_of_lc_set_t : lngen.

Lemma lc_tmrcd_of_lc_set_tmrcd :
forall tmrcd1, lc_set_tmrcd tmrcd1 -> lc_tmrcd tmrcd1.
Proof.
pose proof lc_t_of_lc_set_t_lc_tmrcd_of_lc_set_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_tmrcd_of_lc_set_tmrcd : lngen.

(* begin hide *)

Lemma lc_K_of_lc_set_K_mutual :
(forall K1, lc_set_K K1 -> lc_K K1).
Proof.
apply_mutual_ind lc_set_K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_K_of_lc_set_K :
forall K1, lc_set_K K1 -> lc_K K1.
Proof.
pose proof lc_K_of_lc_set_K_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_K_of_lc_set_K : lngen.

(* begin hide *)

Lemma lc_Krcd_of_lc_set_Krcd_mutual :
(forall Krcd1, lc_set_Krcd Krcd1 -> lc_Krcd Krcd1).
Proof.
apply_mutual_ind lc_set_Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_Krcd_of_lc_set_Krcd :
forall Krcd1, lc_set_Krcd Krcd1 -> lc_Krcd Krcd1.
Proof.
pose proof lc_Krcd_of_lc_set_Krcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_Krcd_of_lc_set_Krcd : lngen.

(* begin hide *)

Lemma lc_Tau_of_lc_set_Tau_mutual :
(forall Tau1, lc_set_Tau Tau1 -> lc_Tau Tau1).
Proof.
apply_mutual_ind lc_set_Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_Tau_of_lc_set_Tau :
forall Tau1, lc_set_Tau Tau1 -> lc_Tau Tau1.
Proof.
pose proof lc_Tau_of_lc_set_Tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_Tau_of_lc_set_Tau : lngen.

(* begin hide *)

Lemma lc_PI_of_lc_set_PI_mutual :
(forall PI1, lc_set_PI PI1 -> lc_PI PI1).
Proof.
apply_mutual_ind lc_set_PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_PI_of_lc_set_PI :
forall PI1, lc_set_PI PI1 -> lc_PI PI1.
Proof.
pose proof lc_PI_of_lc_set_PI_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_PI_of_lc_set_PI : lngen.

(* begin hide *)

Lemma lc_set_tau_of_lc_tau_lc_set_tyrcd_of_lc_tyrcd_size_mutual :
forall i1,
(forall tau1,
  size_tau tau1 = i1 ->
  lc_tau tau1 ->
  lc_set_tau tau1) *
(forall tyrcd1,
  size_tyrcd tyrcd1 = i1 ->
  lc_tyrcd tyrcd1 ->
  lc_set_tyrcd tyrcd1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind tau_tyrcd_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_tau_of_lc_tau
 | apply lc_set_tyrcd_of_lc_tyrcd
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_tau_of_lc_tau :
forall tau1,
  lc_tau tau1 ->
  lc_set_tau tau1.
Proof.
intros tau1; intros;
pose proof (lc_set_tau_of_lc_tau_lc_set_tyrcd_of_lc_tyrcd_size_mutual (size_tau tau1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_tau_of_lc_tau : lngen.

Lemma lc_set_tyrcd_of_lc_tyrcd :
forall tyrcd1,
  lc_tyrcd tyrcd1 ->
  lc_set_tyrcd tyrcd1.
Proof.
intros tyrcd1; intros;
pose proof (lc_set_tau_of_lc_tau_lc_set_tyrcd_of_lc_tyrcd_size_mutual (size_tyrcd tyrcd1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_tyrcd_of_lc_tyrcd : lngen.

(* begin hide *)

Lemma lc_set_D_of_lc_D_size_mutual :
forall i1,
(forall D1,
  size_D D1 = i1 ->
  lc_D D1 ->
  lc_set_D D1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind D_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_D_of_lc_D
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_D_of_lc_D :
forall D1,
  lc_D D1 ->
  lc_set_D D1.
Proof.
intros D1; intros;
pose proof (lc_set_D_of_lc_D_size_mutual (size_D D1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_D_of_lc_D : lngen.

(* begin hide *)

Lemma lc_set_TS_of_lc_TS_size_mutual :
forall i1,
(forall TS1,
  size_TS TS1 = i1 ->
  lc_TS TS1 ->
  lc_set_TS TS1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind TS_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_TS_of_lc_TS
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_TS_of_lc_TS :
forall TS1,
  lc_TS TS1 ->
  lc_set_TS TS1.
Proof.
intros TS1; intros;
pose proof (lc_set_TS_of_lc_TS_size_mutual (size_TS TS1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_TS_of_lc_TS : lngen.

(* begin hide *)

Lemma lc_set_G_of_lc_G_size_mutual :
forall i1,
(forall G1,
  size_G G1 = i1 ->
  lc_G G1 ->
  lc_set_G G1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind G_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_G_of_lc_G
 | apply lc_set_TS_of_lc_TS
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_G_of_lc_G :
forall G1,
  lc_G G1 ->
  lc_set_G G1.
Proof.
intros G1; intros;
pose proof (lc_set_G_of_lc_G_size_mutual (size_G G1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_G_of_lc_G : lngen.

(* begin hide *)

Lemma lc_set_H_of_lc_H_size_mutual :
forall i1,
(forall H2,
  size_H H2 = i1 ->
  lc_H H2 ->
  lc_set_H H2).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind H_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_H_of_lc_H
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_H_of_lc_H :
forall H2,
  lc_H H2 ->
  lc_set_H H2.
Proof.
intros H2; intros;
pose proof (lc_set_H_of_lc_H_size_mutual (size_H H2));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_H_of_lc_H : lngen.

(* begin hide *)

Lemma lc_set_t_of_lc_t_lc_set_tmrcd_of_lc_tmrcd_size_mutual :
forall i1,
(forall t1,
  size_t t1 = i1 ->
  lc_t t1 ->
  lc_set_t t1) *
(forall tmrcd1,
  size_tmrcd tmrcd1 = i1 ->
  lc_tmrcd tmrcd1 ->
  lc_set_tmrcd tmrcd1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind t_tmrcd_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_c_of_lc_c
 | apply lc_set_t_of_lc_t
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tmrcd_of_lc_tmrcd
 | apply lc_set_tyrcd_of_lc_tyrcd
 | apply lc_set_c_of_lc_c
 | apply lc_set_t_of_lc_t
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tmrcd_of_lc_tmrcd
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_t_of_lc_t :
forall t1,
  lc_t t1 ->
  lc_set_t t1.
Proof.
intros t1; intros;
pose proof (lc_set_t_of_lc_t_lc_set_tmrcd_of_lc_tmrcd_size_mutual (size_t t1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_t_of_lc_t : lngen.

Lemma lc_set_tmrcd_of_lc_tmrcd :
forall tmrcd1,
  lc_tmrcd tmrcd1 ->
  lc_set_tmrcd tmrcd1.
Proof.
intros tmrcd1; intros;
pose proof (lc_set_t_of_lc_t_lc_set_tmrcd_of_lc_tmrcd_size_mutual (size_tmrcd tmrcd1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_tmrcd_of_lc_tmrcd : lngen.

(* begin hide *)

Lemma lc_set_K_of_lc_K_size_mutual :
forall i1,
(forall K1,
  size_K K1 = i1 ->
  lc_K K1 ->
  lc_set_K K1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind K_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_K_of_lc_K
 | apply lc_set_c_of_lc_c
 | apply lc_set_t_of_lc_t
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tmrcd_of_lc_tmrcd
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_K_of_lc_K :
forall K1,
  lc_K K1 ->
  lc_set_K K1.
Proof.
intros K1; intros;
pose proof (lc_set_K_of_lc_K_size_mutual (size_K K1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_K_of_lc_K : lngen.

(* begin hide *)

Lemma lc_set_Krcd_of_lc_Krcd_size_mutual :
forall i1,
(forall Krcd1,
  size_Krcd Krcd1 = i1 ->
  lc_Krcd Krcd1 ->
  lc_set_Krcd Krcd1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind Krcd_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_Krcd_of_lc_Krcd
 | apply lc_set_c_of_lc_c
 | apply lc_set_t_of_lc_t
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tmrcd_of_lc_tmrcd
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_Krcd_of_lc_Krcd :
forall Krcd1,
  lc_Krcd Krcd1 ->
  lc_set_Krcd Krcd1.
Proof.
intros Krcd1; intros;
pose proof (lc_set_Krcd_of_lc_Krcd_size_mutual (size_Krcd Krcd1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_Krcd_of_lc_Krcd : lngen.

(* begin hide *)

Lemma lc_set_Tau_of_lc_Tau_size_mutual :
forall i1,
(forall Tau1,
  size_Tau Tau1 = i1 ->
  lc_Tau Tau1 ->
  lc_set_Tau Tau1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind Tau_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_D_of_lc_D
 | apply lc_set_Tau_of_lc_Tau
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_Tau_of_lc_Tau :
forall Tau1,
  lc_Tau Tau1 ->
  lc_set_Tau Tau1.
Proof.
intros Tau1; intros;
pose proof (lc_set_Tau_of_lc_Tau_size_mutual (size_Tau Tau1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_Tau_of_lc_Tau : lngen.

(* begin hide *)

Lemma lc_set_PI_of_lc_PI_size_mutual :
forall i1,
(forall PI1,
  size_PI PI1 = i1 ->
  lc_PI PI1 ->
  lc_set_PI PI1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind PI_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_D_of_lc_D
 | apply lc_set_PI_of_lc_PI
 | apply lc_set_Tau_of_lc_Tau
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_tyrcd_of_lc_tyrcd];
default_simp; eapply_first_lt_hyp;
(* instantiate the size *)
match goal with
  | |- _ = _ => reflexivity
  | _ => idtac
end;
(* everything should be easy now *)
default_simp.
Qed.

(* end hide *)

Lemma lc_set_PI_of_lc_PI :
forall PI1,
  lc_PI PI1 ->
  lc_set_PI PI1.
Proof.
intros PI1; intros;
pose proof (lc_set_PI_of_lc_PI_size_mutual (size_PI PI1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_PI_of_lc_PI : lngen.

(* *********************************************************************** *)
(** * More theorems about [open] and [close] *)

Ltac default_auto ::= auto with lngen; tauto.
Ltac default_autorewrite ::= fail.

(* begin hide *)

Lemma close_tau_wrt_tau_rec_degree_tau_wrt_tau_close_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau_mutual :
(forall tau1 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau_rec n1 alpha1 tau1 = tau1) /\
(forall tyrcd1 alpha1 n1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1 = tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_tau_wrt_tau_rec_degree_tau_wrt_tau :
forall tau1 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau_rec n1 alpha1 tau1 = tau1.
Proof.
pose proof close_tau_wrt_tau_rec_degree_tau_wrt_tau_close_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tau_wrt_tau_rec_degree_tau_wrt_tau : lngen.
#[export] Hint Rewrite close_tau_wrt_tau_rec_degree_tau_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau :
forall tyrcd1 alpha1 n1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1 = tyrcd1.
Proof.
pose proof close_tau_wrt_tau_rec_degree_tau_wrt_tau_close_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau : lngen.
#[export] Hint Rewrite close_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_D_wrt_tau_rec_degree_D_wrt_tau_mutual :
(forall D1 alpha1 n1,
  degree_D_wrt_tau n1 D1 ->
  alpha1 `notin` ftv_D D1 ->
  close_D_wrt_tau_rec n1 alpha1 D1 = D1).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_D_wrt_tau_rec_degree_D_wrt_tau :
forall D1 alpha1 n1,
  degree_D_wrt_tau n1 D1 ->
  alpha1 `notin` ftv_D D1 ->
  close_D_wrt_tau_rec n1 alpha1 D1 = D1.
Proof.
pose proof close_D_wrt_tau_rec_degree_D_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_D_wrt_tau_rec_degree_D_wrt_tau : lngen.
#[export] Hint Rewrite close_D_wrt_tau_rec_degree_D_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_TS_wrt_tau_rec_degree_TS_wrt_tau_mutual :
(forall TS1 alpha1 n1,
  degree_TS_wrt_tau n1 TS1 ->
  alpha1 `notin` ftv_TS TS1 ->
  close_TS_wrt_tau_rec n1 alpha1 TS1 = TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_TS_wrt_tau_rec_degree_TS_wrt_tau :
forall TS1 alpha1 n1,
  degree_TS_wrt_tau n1 TS1 ->
  alpha1 `notin` ftv_TS TS1 ->
  close_TS_wrt_tau_rec n1 alpha1 TS1 = TS1.
Proof.
pose proof close_TS_wrt_tau_rec_degree_TS_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_TS_wrt_tau_rec_degree_TS_wrt_tau : lngen.
#[export] Hint Rewrite close_TS_wrt_tau_rec_degree_TS_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_G_wrt_tau_rec_degree_G_wrt_tau_mutual :
(forall G1 alpha1 n1,
  degree_G_wrt_tau n1 G1 ->
  alpha1 `notin` ftv_G G1 ->
  close_G_wrt_tau_rec n1 alpha1 G1 = G1).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_G_wrt_tau_rec_degree_G_wrt_tau :
forall G1 alpha1 n1,
  degree_G_wrt_tau n1 G1 ->
  alpha1 `notin` ftv_G G1 ->
  close_G_wrt_tau_rec n1 alpha1 G1 = G1.
Proof.
pose proof close_G_wrt_tau_rec_degree_G_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_G_wrt_tau_rec_degree_G_wrt_tau : lngen.
#[export] Hint Rewrite close_G_wrt_tau_rec_degree_G_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_H_wrt_tau_rec_degree_H_wrt_tau_mutual :
(forall H1 alpha1 n1,
  degree_H_wrt_tau n1 H1 ->
  alpha1 `notin` ftv_H H1 ->
  close_H_wrt_tau_rec n1 alpha1 H1 = H1).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_H_wrt_tau_rec_degree_H_wrt_tau :
forall H1 alpha1 n1,
  degree_H_wrt_tau n1 H1 ->
  alpha1 `notin` ftv_H H1 ->
  close_H_wrt_tau_rec n1 alpha1 H1 = H1.
Proof.
pose proof close_H_wrt_tau_rec_degree_H_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_H_wrt_tau_rec_degree_H_wrt_tau : lngen.
#[export] Hint Rewrite close_H_wrt_tau_rec_degree_H_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_degree_t_wrt_t_close_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t_mutual :
(forall t1 x1 n1,
  degree_t_wrt_t n1 t1 ->
  x1 `notin` fv_t t1 ->
  close_t_wrt_t_rec n1 x1 t1 = t1) /\
(forall tmrcd1 x1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  x1 `notin` fv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_t_rec n1 x1 tmrcd1 = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_degree_t_wrt_t :
forall t1 x1 n1,
  degree_t_wrt_t n1 t1 ->
  x1 `notin` fv_t t1 ->
  close_t_wrt_t_rec n1 x1 t1 = t1.
Proof.
pose proof close_t_wrt_t_rec_degree_t_wrt_t_close_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_t_wrt_t_rec_degree_t_wrt_t : lngen.
#[export] Hint Rewrite close_t_wrt_t_rec_degree_t_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t :
forall tmrcd1 x1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  x1 `notin` fv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_t_rec n1 x1 tmrcd1 = tmrcd1.
Proof.
pose proof close_t_wrt_t_rec_degree_t_wrt_t_close_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t : lngen.
#[export] Hint Rewrite close_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_degree_t_wrt_tau_close_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau_mutual :
(forall t1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau_rec n1 alpha1 t1 = t1) /\
(forall tmrcd1 alpha1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1 = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_degree_t_wrt_tau :
forall t1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau_rec n1 alpha1 t1 = t1.
Proof.
pose proof close_t_wrt_tau_rec_degree_t_wrt_tau_close_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_t_wrt_tau_rec_degree_t_wrt_tau : lngen.
#[export] Hint Rewrite close_t_wrt_tau_rec_degree_t_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau :
forall tmrcd1 alpha1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1 = tmrcd1.
Proof.
pose proof close_t_wrt_tau_rec_degree_t_wrt_tau_close_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau : lngen.
#[export] Hint Rewrite close_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_t_rec_degree_K_wrt_t_mutual :
(forall K1 x1 n1,
  degree_K_wrt_t n1 K1 ->
  x1 `notin` fv_K K1 ->
  close_K_wrt_t_rec n1 x1 K1 = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_t_rec_degree_K_wrt_t :
forall K1 x1 n1,
  degree_K_wrt_t n1 K1 ->
  x1 `notin` fv_K K1 ->
  close_K_wrt_t_rec n1 x1 K1 = K1.
Proof.
pose proof close_K_wrt_t_rec_degree_K_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_K_wrt_t_rec_degree_K_wrt_t : lngen.
#[export] Hint Rewrite close_K_wrt_t_rec_degree_K_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_tau_rec_degree_K_wrt_tau_mutual :
(forall K1 alpha1 n1,
  degree_K_wrt_tau n1 K1 ->
  alpha1 `notin` ftv_K K1 ->
  close_K_wrt_tau_rec n1 alpha1 K1 = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_K_wrt_tau_rec_degree_K_wrt_tau :
forall K1 alpha1 n1,
  degree_K_wrt_tau n1 K1 ->
  alpha1 `notin` ftv_K K1 ->
  close_K_wrt_tau_rec n1 alpha1 K1 = K1.
Proof.
pose proof close_K_wrt_tau_rec_degree_K_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_K_wrt_tau_rec_degree_K_wrt_tau : lngen.
#[export] Hint Rewrite close_K_wrt_tau_rec_degree_K_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_t_rec_degree_Krcd_wrt_t_mutual :
(forall Krcd1 x1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  x1 `notin` fv_Krcd Krcd1 ->
  close_Krcd_wrt_t_rec n1 x1 Krcd1 = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_t_rec_degree_Krcd_wrt_t :
forall Krcd1 x1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  x1 `notin` fv_Krcd Krcd1 ->
  close_Krcd_wrt_t_rec n1 x1 Krcd1 = Krcd1.
Proof.
pose proof close_Krcd_wrt_t_rec_degree_Krcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_Krcd_wrt_t_rec_degree_Krcd_wrt_t : lngen.
#[export] Hint Rewrite close_Krcd_wrt_t_rec_degree_Krcd_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau_mutual :
(forall Krcd1 alpha1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  alpha1 `notin` ftv_Krcd Krcd1 ->
  close_Krcd_wrt_tau_rec n1 alpha1 Krcd1 = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau :
forall Krcd1 alpha1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  alpha1 `notin` ftv_Krcd Krcd1 ->
  close_Krcd_wrt_tau_rec n1 alpha1 Krcd1 = Krcd1.
Proof.
pose proof close_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau : lngen.
#[export] Hint Rewrite close_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_Tau_wrt_tau_rec_degree_Tau_wrt_tau_mutual :
(forall Tau1 alpha1 n1,
  degree_Tau_wrt_tau n1 Tau1 ->
  alpha1 `notin` ftv_Tau Tau1 ->
  close_Tau_wrt_tau_rec n1 alpha1 Tau1 = Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_Tau_wrt_tau_rec_degree_Tau_wrt_tau :
forall Tau1 alpha1 n1,
  degree_Tau_wrt_tau n1 Tau1 ->
  alpha1 `notin` ftv_Tau Tau1 ->
  close_Tau_wrt_tau_rec n1 alpha1 Tau1 = Tau1.
Proof.
pose proof close_Tau_wrt_tau_rec_degree_Tau_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_Tau_wrt_tau_rec_degree_Tau_wrt_tau : lngen.
#[export] Hint Rewrite close_Tau_wrt_tau_rec_degree_Tau_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_PI_wrt_tau_rec_degree_PI_wrt_tau_mutual :
(forall PI1 alpha1 n1,
  degree_PI_wrt_tau n1 PI1 ->
  alpha1 `notin` ftv_PI PI1 ->
  close_PI_wrt_tau_rec n1 alpha1 PI1 = PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_PI_wrt_tau_rec_degree_PI_wrt_tau :
forall PI1 alpha1 n1,
  degree_PI_wrt_tau n1 PI1 ->
  alpha1 `notin` ftv_PI PI1 ->
  close_PI_wrt_tau_rec n1 alpha1 PI1 = PI1.
Proof.
pose proof close_PI_wrt_tau_rec_degree_PI_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_PI_wrt_tau_rec_degree_PI_wrt_tau : lngen.
#[export] Hint Rewrite close_PI_wrt_tau_rec_degree_PI_wrt_tau using solve [auto] : lngen.

(* end hide *)

Lemma close_tau_wrt_tau_lc_tau :
forall tau1 alpha1,
  lc_tau tau1 ->
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau alpha1 tau1 = tau1.
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_tau_wrt_tau_lc_tau : lngen.
#[export] Hint Rewrite close_tau_wrt_tau_lc_tau using solve [auto] : lngen.

Lemma close_tyrcd_wrt_tau_lc_tyrcd :
forall tyrcd1 alpha1,
  lc_tyrcd tyrcd1 ->
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  close_tyrcd_wrt_tau alpha1 tyrcd1 = tyrcd1.
Proof.
unfold close_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_tyrcd_wrt_tau_lc_tyrcd : lngen.
#[export] Hint Rewrite close_tyrcd_wrt_tau_lc_tyrcd using solve [auto] : lngen.

Lemma close_D_wrt_tau_lc_D :
forall D1 alpha1,
  lc_D D1 ->
  alpha1 `notin` ftv_D D1 ->
  close_D_wrt_tau alpha1 D1 = D1.
Proof.
unfold close_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_D_wrt_tau_lc_D : lngen.
#[export] Hint Rewrite close_D_wrt_tau_lc_D using solve [auto] : lngen.

Lemma close_TS_wrt_tau_lc_TS :
forall TS1 alpha1,
  lc_TS TS1 ->
  alpha1 `notin` ftv_TS TS1 ->
  close_TS_wrt_tau alpha1 TS1 = TS1.
Proof.
unfold close_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_TS_wrt_tau_lc_TS : lngen.
#[export] Hint Rewrite close_TS_wrt_tau_lc_TS using solve [auto] : lngen.

Lemma close_G_wrt_tau_lc_G :
forall G1 alpha1,
  lc_G G1 ->
  alpha1 `notin` ftv_G G1 ->
  close_G_wrt_tau alpha1 G1 = G1.
Proof.
unfold close_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_G_wrt_tau_lc_G : lngen.
#[export] Hint Rewrite close_G_wrt_tau_lc_G using solve [auto] : lngen.

Lemma close_H_wrt_tau_lc_H :
forall H1 alpha1,
  lc_H H1 ->
  alpha1 `notin` ftv_H H1 ->
  close_H_wrt_tau alpha1 H1 = H1.
Proof.
unfold close_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_H_wrt_tau_lc_H : lngen.
#[export] Hint Rewrite close_H_wrt_tau_lc_H using solve [auto] : lngen.

Lemma close_t_wrt_t_lc_t :
forall t1 x1,
  lc_t t1 ->
  x1 `notin` fv_t t1 ->
  close_t_wrt_t x1 t1 = t1.
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_t_wrt_t_lc_t : lngen.
#[export] Hint Rewrite close_t_wrt_t_lc_t using solve [auto] : lngen.

Lemma close_tmrcd_wrt_t_lc_tmrcd :
forall tmrcd1 x1,
  lc_tmrcd tmrcd1 ->
  x1 `notin` fv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_t x1 tmrcd1 = tmrcd1.
Proof.
unfold close_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_tmrcd_wrt_t_lc_tmrcd : lngen.
#[export] Hint Rewrite close_tmrcd_wrt_t_lc_tmrcd using solve [auto] : lngen.

Lemma close_t_wrt_tau_lc_t :
forall t1 alpha1,
  lc_t t1 ->
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau alpha1 t1 = t1.
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_t_wrt_tau_lc_t : lngen.
#[export] Hint Rewrite close_t_wrt_tau_lc_t using solve [auto] : lngen.

Lemma close_tmrcd_wrt_tau_lc_tmrcd :
forall tmrcd1 alpha1,
  lc_tmrcd tmrcd1 ->
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  close_tmrcd_wrt_tau alpha1 tmrcd1 = tmrcd1.
Proof.
unfold close_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_tmrcd_wrt_tau_lc_tmrcd : lngen.
#[export] Hint Rewrite close_tmrcd_wrt_tau_lc_tmrcd using solve [auto] : lngen.

Lemma close_K_wrt_t_lc_K :
forall K1 x1,
  lc_K K1 ->
  x1 `notin` fv_K K1 ->
  close_K_wrt_t x1 K1 = K1.
Proof.
unfold close_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_K_wrt_t_lc_K : lngen.
#[export] Hint Rewrite close_K_wrt_t_lc_K using solve [auto] : lngen.

Lemma close_K_wrt_tau_lc_K :
forall K1 alpha1,
  lc_K K1 ->
  alpha1 `notin` ftv_K K1 ->
  close_K_wrt_tau alpha1 K1 = K1.
Proof.
unfold close_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_K_wrt_tau_lc_K : lngen.
#[export] Hint Rewrite close_K_wrt_tau_lc_K using solve [auto] : lngen.

Lemma close_Krcd_wrt_t_lc_Krcd :
forall Krcd1 x1,
  lc_Krcd Krcd1 ->
  x1 `notin` fv_Krcd Krcd1 ->
  close_Krcd_wrt_t x1 Krcd1 = Krcd1.
Proof.
unfold close_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_Krcd_wrt_t_lc_Krcd : lngen.
#[export] Hint Rewrite close_Krcd_wrt_t_lc_Krcd using solve [auto] : lngen.

Lemma close_Krcd_wrt_tau_lc_Krcd :
forall Krcd1 alpha1,
  lc_Krcd Krcd1 ->
  alpha1 `notin` ftv_Krcd Krcd1 ->
  close_Krcd_wrt_tau alpha1 Krcd1 = Krcd1.
Proof.
unfold close_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_Krcd_wrt_tau_lc_Krcd : lngen.
#[export] Hint Rewrite close_Krcd_wrt_tau_lc_Krcd using solve [auto] : lngen.

Lemma close_Tau_wrt_tau_lc_Tau :
forall Tau1 alpha1,
  lc_Tau Tau1 ->
  alpha1 `notin` ftv_Tau Tau1 ->
  close_Tau_wrt_tau alpha1 Tau1 = Tau1.
Proof.
unfold close_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_Tau_wrt_tau_lc_Tau : lngen.
#[export] Hint Rewrite close_Tau_wrt_tau_lc_Tau using solve [auto] : lngen.

Lemma close_PI_wrt_tau_lc_PI :
forall PI1 alpha1,
  lc_PI PI1 ->
  alpha1 `notin` ftv_PI PI1 ->
  close_PI_wrt_tau alpha1 PI1 = PI1.
Proof.
unfold close_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_PI_wrt_tau_lc_PI : lngen.
#[export] Hint Rewrite close_PI_wrt_tau_lc_PI using solve [auto] : lngen.

(* begin hide *)

Lemma open_tau_wrt_tau_rec_degree_tau_wrt_tau_open_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau_mutual :
(forall tau2 tau1 n1,
  degree_tau_wrt_tau n1 tau2 ->
  open_tau_wrt_tau_rec n1 tau1 tau2 = tau2) /\
(forall tyrcd1 tau1 n1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1 = tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_tau_wrt_tau_rec_degree_tau_wrt_tau :
forall tau2 tau1 n1,
  degree_tau_wrt_tau n1 tau2 ->
  open_tau_wrt_tau_rec n1 tau1 tau2 = tau2.
Proof.
pose proof open_tau_wrt_tau_rec_degree_tau_wrt_tau_open_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tau_wrt_tau_rec_degree_tau_wrt_tau : lngen.
#[export] Hint Rewrite open_tau_wrt_tau_rec_degree_tau_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau :
forall tyrcd1 tau1 n1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1 = tyrcd1.
Proof.
pose proof open_tau_wrt_tau_rec_degree_tau_wrt_tau_open_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau : lngen.
#[export] Hint Rewrite open_tyrcd_wrt_tau_rec_degree_tyrcd_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_D_wrt_tau_rec_degree_D_wrt_tau_mutual :
(forall D1 tau1 n1,
  degree_D_wrt_tau n1 D1 ->
  open_D_wrt_tau_rec n1 tau1 D1 = D1).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_D_wrt_tau_rec_degree_D_wrt_tau :
forall D1 tau1 n1,
  degree_D_wrt_tau n1 D1 ->
  open_D_wrt_tau_rec n1 tau1 D1 = D1.
Proof.
pose proof open_D_wrt_tau_rec_degree_D_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_D_wrt_tau_rec_degree_D_wrt_tau : lngen.
#[export] Hint Rewrite open_D_wrt_tau_rec_degree_D_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_TS_wrt_tau_rec_degree_TS_wrt_tau_mutual :
(forall TS1 tau1 n1,
  degree_TS_wrt_tau n1 TS1 ->
  open_TS_wrt_tau_rec n1 tau1 TS1 = TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_TS_wrt_tau_rec_degree_TS_wrt_tau :
forall TS1 tau1 n1,
  degree_TS_wrt_tau n1 TS1 ->
  open_TS_wrt_tau_rec n1 tau1 TS1 = TS1.
Proof.
pose proof open_TS_wrt_tau_rec_degree_TS_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_TS_wrt_tau_rec_degree_TS_wrt_tau : lngen.
#[export] Hint Rewrite open_TS_wrt_tau_rec_degree_TS_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_G_wrt_tau_rec_degree_G_wrt_tau_mutual :
(forall G1 tau1 n1,
  degree_G_wrt_tau n1 G1 ->
  open_G_wrt_tau_rec n1 tau1 G1 = G1).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_G_wrt_tau_rec_degree_G_wrt_tau :
forall G1 tau1 n1,
  degree_G_wrt_tau n1 G1 ->
  open_G_wrt_tau_rec n1 tau1 G1 = G1.
Proof.
pose proof open_G_wrt_tau_rec_degree_G_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_G_wrt_tau_rec_degree_G_wrt_tau : lngen.
#[export] Hint Rewrite open_G_wrt_tau_rec_degree_G_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_H_wrt_tau_rec_degree_H_wrt_tau_mutual :
(forall H1 tau1 n1,
  degree_H_wrt_tau n1 H1 ->
  open_H_wrt_tau_rec n1 tau1 H1 = H1).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_H_wrt_tau_rec_degree_H_wrt_tau :
forall H1 tau1 n1,
  degree_H_wrt_tau n1 H1 ->
  open_H_wrt_tau_rec n1 tau1 H1 = H1.
Proof.
pose proof open_H_wrt_tau_rec_degree_H_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_H_wrt_tau_rec_degree_H_wrt_tau : lngen.
#[export] Hint Rewrite open_H_wrt_tau_rec_degree_H_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_degree_t_wrt_t_open_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t_mutual :
(forall t2 t1 n1,
  degree_t_wrt_t n1 t2 ->
  open_t_wrt_t_rec n1 t1 t2 = t2) /\
(forall tmrcd1 t1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  open_tmrcd_wrt_t_rec n1 t1 tmrcd1 = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_degree_t_wrt_t :
forall t2 t1 n1,
  degree_t_wrt_t n1 t2 ->
  open_t_wrt_t_rec n1 t1 t2 = t2.
Proof.
pose proof open_t_wrt_t_rec_degree_t_wrt_t_open_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_t_wrt_t_rec_degree_t_wrt_t : lngen.
#[export] Hint Rewrite open_t_wrt_t_rec_degree_t_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t :
forall tmrcd1 t1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  open_tmrcd_wrt_t_rec n1 t1 tmrcd1 = tmrcd1.
Proof.
pose proof open_t_wrt_t_rec_degree_t_wrt_t_open_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t : lngen.
#[export] Hint Rewrite open_tmrcd_wrt_t_rec_degree_tmrcd_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_degree_t_wrt_tau_open_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau_mutual :
(forall t1 tau1 n1,
  degree_t_wrt_tau n1 t1 ->
  open_t_wrt_tau_rec n1 tau1 t1 = t1) /\
(forall tmrcd1 tau1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1 = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_degree_t_wrt_tau :
forall t1 tau1 n1,
  degree_t_wrt_tau n1 t1 ->
  open_t_wrt_tau_rec n1 tau1 t1 = t1.
Proof.
pose proof open_t_wrt_tau_rec_degree_t_wrt_tau_open_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_t_wrt_tau_rec_degree_t_wrt_tau : lngen.
#[export] Hint Rewrite open_t_wrt_tau_rec_degree_t_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau :
forall tmrcd1 tau1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1 = tmrcd1.
Proof.
pose proof open_t_wrt_tau_rec_degree_t_wrt_tau_open_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau : lngen.
#[export] Hint Rewrite open_tmrcd_wrt_tau_rec_degree_tmrcd_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_t_rec_degree_K_wrt_t_mutual :
(forall K1 t1 n1,
  degree_K_wrt_t n1 K1 ->
  open_K_wrt_t_rec n1 t1 K1 = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_t_rec_degree_K_wrt_t :
forall K1 t1 n1,
  degree_K_wrt_t n1 K1 ->
  open_K_wrt_t_rec n1 t1 K1 = K1.
Proof.
pose proof open_K_wrt_t_rec_degree_K_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_K_wrt_t_rec_degree_K_wrt_t : lngen.
#[export] Hint Rewrite open_K_wrt_t_rec_degree_K_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_tau_rec_degree_K_wrt_tau_mutual :
(forall K1 tau1 n1,
  degree_K_wrt_tau n1 K1 ->
  open_K_wrt_tau_rec n1 tau1 K1 = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_K_wrt_tau_rec_degree_K_wrt_tau :
forall K1 tau1 n1,
  degree_K_wrt_tau n1 K1 ->
  open_K_wrt_tau_rec n1 tau1 K1 = K1.
Proof.
pose proof open_K_wrt_tau_rec_degree_K_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_K_wrt_tau_rec_degree_K_wrt_tau : lngen.
#[export] Hint Rewrite open_K_wrt_tau_rec_degree_K_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_t_rec_degree_Krcd_wrt_t_mutual :
(forall Krcd1 t1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  open_Krcd_wrt_t_rec n1 t1 Krcd1 = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_t_rec_degree_Krcd_wrt_t :
forall Krcd1 t1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  open_Krcd_wrt_t_rec n1 t1 Krcd1 = Krcd1.
Proof.
pose proof open_Krcd_wrt_t_rec_degree_Krcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_Krcd_wrt_t_rec_degree_Krcd_wrt_t : lngen.
#[export] Hint Rewrite open_Krcd_wrt_t_rec_degree_Krcd_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau_mutual :
(forall Krcd1 tau1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  open_Krcd_wrt_tau_rec n1 tau1 Krcd1 = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau :
forall Krcd1 tau1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  open_Krcd_wrt_tau_rec n1 tau1 Krcd1 = Krcd1.
Proof.
pose proof open_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau : lngen.
#[export] Hint Rewrite open_Krcd_wrt_tau_rec_degree_Krcd_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_Tau_wrt_tau_rec_degree_Tau_wrt_tau_mutual :
(forall Tau1 tau1 n1,
  degree_Tau_wrt_tau n1 Tau1 ->
  open_Tau_wrt_tau_rec n1 tau1 Tau1 = Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_Tau_wrt_tau_rec_degree_Tau_wrt_tau :
forall Tau1 tau1 n1,
  degree_Tau_wrt_tau n1 Tau1 ->
  open_Tau_wrt_tau_rec n1 tau1 Tau1 = Tau1.
Proof.
pose proof open_Tau_wrt_tau_rec_degree_Tau_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_Tau_wrt_tau_rec_degree_Tau_wrt_tau : lngen.
#[export] Hint Rewrite open_Tau_wrt_tau_rec_degree_Tau_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_PI_wrt_tau_rec_degree_PI_wrt_tau_mutual :
(forall PI1 tau1 n1,
  degree_PI_wrt_tau n1 PI1 ->
  open_PI_wrt_tau_rec n1 tau1 PI1 = PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_PI_wrt_tau_rec_degree_PI_wrt_tau :
forall PI1 tau1 n1,
  degree_PI_wrt_tau n1 PI1 ->
  open_PI_wrt_tau_rec n1 tau1 PI1 = PI1.
Proof.
pose proof open_PI_wrt_tau_rec_degree_PI_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_PI_wrt_tau_rec_degree_PI_wrt_tau : lngen.
#[export] Hint Rewrite open_PI_wrt_tau_rec_degree_PI_wrt_tau using solve [auto] : lngen.

(* end hide *)

Lemma open_tau_wrt_tau_lc_tau :
forall tau2 tau1,
  lc_tau tau2 ->
  open_tau_wrt_tau tau2 tau1 = tau2.
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_tau_wrt_tau_lc_tau : lngen.
#[export] Hint Rewrite open_tau_wrt_tau_lc_tau using solve [auto] : lngen.

Lemma open_tyrcd_wrt_tau_lc_tyrcd :
forall tyrcd1 tau1,
  lc_tyrcd tyrcd1 ->
  open_tyrcd_wrt_tau tyrcd1 tau1 = tyrcd1.
Proof.
unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_tyrcd_wrt_tau_lc_tyrcd : lngen.
#[export] Hint Rewrite open_tyrcd_wrt_tau_lc_tyrcd using solve [auto] : lngen.

Lemma open_D_wrt_tau_lc_D :
forall D1 tau1,
  lc_D D1 ->
  open_D_wrt_tau D1 tau1 = D1.
Proof.
unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_D_wrt_tau_lc_D : lngen.
#[export] Hint Rewrite open_D_wrt_tau_lc_D using solve [auto] : lngen.

Lemma open_TS_wrt_tau_lc_TS :
forall TS1 tau1,
  lc_TS TS1 ->
  open_TS_wrt_tau TS1 tau1 = TS1.
Proof.
unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_TS_wrt_tau_lc_TS : lngen.
#[export] Hint Rewrite open_TS_wrt_tau_lc_TS using solve [auto] : lngen.

Lemma open_G_wrt_tau_lc_G :
forall G1 tau1,
  lc_G G1 ->
  open_G_wrt_tau G1 tau1 = G1.
Proof.
unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_G_wrt_tau_lc_G : lngen.
#[export] Hint Rewrite open_G_wrt_tau_lc_G using solve [auto] : lngen.

Lemma open_H_wrt_tau_lc_H :
forall H1 tau1,
  lc_H H1 ->
  open_H_wrt_tau H1 tau1 = H1.
Proof.
unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_H_wrt_tau_lc_H : lngen.
#[export] Hint Rewrite open_H_wrt_tau_lc_H using solve [auto] : lngen.

Lemma open_t_wrt_t_lc_t :
forall t2 t1,
  lc_t t2 ->
  open_t_wrt_t t2 t1 = t2.
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_t_wrt_t_lc_t : lngen.
#[export] Hint Rewrite open_t_wrt_t_lc_t using solve [auto] : lngen.

Lemma open_tmrcd_wrt_t_lc_tmrcd :
forall tmrcd1 t1,
  lc_tmrcd tmrcd1 ->
  open_tmrcd_wrt_t tmrcd1 t1 = tmrcd1.
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_tmrcd_wrt_t_lc_tmrcd : lngen.
#[export] Hint Rewrite open_tmrcd_wrt_t_lc_tmrcd using solve [auto] : lngen.

Lemma open_t_wrt_tau_lc_t :
forall t1 tau1,
  lc_t t1 ->
  open_t_wrt_tau t1 tau1 = t1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_t_wrt_tau_lc_t : lngen.
#[export] Hint Rewrite open_t_wrt_tau_lc_t using solve [auto] : lngen.

Lemma open_tmrcd_wrt_tau_lc_tmrcd :
forall tmrcd1 tau1,
  lc_tmrcd tmrcd1 ->
  open_tmrcd_wrt_tau tmrcd1 tau1 = tmrcd1.
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_tmrcd_wrt_tau_lc_tmrcd : lngen.
#[export] Hint Rewrite open_tmrcd_wrt_tau_lc_tmrcd using solve [auto] : lngen.

Lemma open_K_wrt_t_lc_K :
forall K1 t1,
  lc_K K1 ->
  open_K_wrt_t K1 t1 = K1.
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_K_wrt_t_lc_K : lngen.
#[export] Hint Rewrite open_K_wrt_t_lc_K using solve [auto] : lngen.

Lemma open_K_wrt_tau_lc_K :
forall K1 tau1,
  lc_K K1 ->
  open_K_wrt_tau K1 tau1 = K1.
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_K_wrt_tau_lc_K : lngen.
#[export] Hint Rewrite open_K_wrt_tau_lc_K using solve [auto] : lngen.

Lemma open_Krcd_wrt_t_lc_Krcd :
forall Krcd1 t1,
  lc_Krcd Krcd1 ->
  open_Krcd_wrt_t Krcd1 t1 = Krcd1.
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_Krcd_wrt_t_lc_Krcd : lngen.
#[export] Hint Rewrite open_Krcd_wrt_t_lc_Krcd using solve [auto] : lngen.

Lemma open_Krcd_wrt_tau_lc_Krcd :
forall Krcd1 tau1,
  lc_Krcd Krcd1 ->
  open_Krcd_wrt_tau Krcd1 tau1 = Krcd1.
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_Krcd_wrt_tau_lc_Krcd : lngen.
#[export] Hint Rewrite open_Krcd_wrt_tau_lc_Krcd using solve [auto] : lngen.

Lemma open_Tau_wrt_tau_lc_Tau :
forall Tau1 tau1,
  lc_Tau Tau1 ->
  open_Tau_wrt_tau Tau1 tau1 = Tau1.
Proof.
unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_Tau_wrt_tau_lc_Tau : lngen.
#[export] Hint Rewrite open_Tau_wrt_tau_lc_Tau using solve [auto] : lngen.

Lemma open_PI_wrt_tau_lc_PI :
forall PI1 tau1,
  lc_PI PI1 ->
  open_PI_wrt_tau PI1 tau1 = PI1.
Proof.
unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_PI_wrt_tau_lc_PI : lngen.
#[export] Hint Rewrite open_PI_wrt_tau_lc_PI using solve [auto] : lngen.

(* *********************************************************************** *)
(** * Theorems about [fv] *)

Ltac default_auto ::= auto with set lngen; tauto.
Ltac default_autorewrite ::= autorewrite with lngen.

(* begin hide *)

Lemma ftv_tau_close_tau_wrt_tau_rec_ftv_tyrcd_close_tyrcd_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  ftv_tau (close_tau_wrt_tau_rec n1 alpha1 tau1) [=] remove alpha1 (ftv_tau tau1)) /\
(forall tyrcd1 alpha1 n1,
  ftv_tyrcd (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1) [=] remove alpha1 (ftv_tyrcd tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_tau_close_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  ftv_tau (close_tau_wrt_tau_rec n1 alpha1 tau1) [=] remove alpha1 (ftv_tau tau1).
Proof.
pose proof ftv_tau_close_tau_wrt_tau_rec_ftv_tyrcd_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_close_tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_tau_close_tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tyrcd_close_tyrcd_wrt_tau_rec :
forall tyrcd1 alpha1 n1,
  ftv_tyrcd (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1) [=] remove alpha1 (ftv_tyrcd tyrcd1).
Proof.
pose proof ftv_tau_close_tau_wrt_tau_rec_ftv_tyrcd_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tyrcd_close_tyrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_tyrcd_close_tyrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_D_close_D_wrt_tau_rec_mutual :
(forall D1 alpha1 n1,
  ftv_D (close_D_wrt_tau_rec n1 alpha1 D1) [=] remove alpha1 (ftv_D D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_D_close_D_wrt_tau_rec :
forall D1 alpha1 n1,
  ftv_D (close_D_wrt_tau_rec n1 alpha1 D1) [=] remove alpha1 (ftv_D D1).
Proof.
pose proof ftv_D_close_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_D_close_D_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_D_close_D_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_TS_close_TS_wrt_tau_rec_mutual :
(forall TS1 alpha1 n1,
  ftv_TS (close_TS_wrt_tau_rec n1 alpha1 TS1) [=] remove alpha1 (ftv_TS TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_TS_close_TS_wrt_tau_rec :
forall TS1 alpha1 n1,
  ftv_TS (close_TS_wrt_tau_rec n1 alpha1 TS1) [=] remove alpha1 (ftv_TS TS1).
Proof.
pose proof ftv_TS_close_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_TS_close_TS_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_TS_close_TS_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_G_close_G_wrt_tau_rec_mutual :
(forall G1 alpha1 n1,
  ftv_G (close_G_wrt_tau_rec n1 alpha1 G1) [=] remove alpha1 (ftv_G G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_G_close_G_wrt_tau_rec :
forall G1 alpha1 n1,
  ftv_G (close_G_wrt_tau_rec n1 alpha1 G1) [=] remove alpha1 (ftv_G G1).
Proof.
pose proof ftv_G_close_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_G_close_G_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_G_close_G_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_H_close_H_wrt_tau_rec_mutual :
(forall H1 alpha1 n1,
  ftv_H (close_H_wrt_tau_rec n1 alpha1 H1) [=] remove alpha1 (ftv_H H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_H_close_H_wrt_tau_rec :
forall H1 alpha1 n1,
  ftv_H (close_H_wrt_tau_rec n1 alpha1 H1) [=] remove alpha1 (ftv_H H1).
Proof.
pose proof ftv_H_close_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_H_close_H_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_H_close_H_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_close_t_wrt_t_rec_fv_tmrcd_close_tmrcd_wrt_t_rec_mutual :
(forall t1 x1 n1,
  fv_t (close_t_wrt_t_rec n1 x1 t1) [=] remove x1 (fv_t t1)) /\
(forall tmrcd1 x1 n1,
  fv_tmrcd (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) [=] remove x1 (fv_tmrcd tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_t_close_t_wrt_t_rec :
forall t1 x1 n1,
  fv_t (close_t_wrt_t_rec n1 x1 t1) [=] remove x1 (fv_t t1).
Proof.
pose proof fv_t_close_t_wrt_t_rec_fv_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_close_t_wrt_t_rec : lngen.
#[export] Hint Rewrite fv_t_close_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_tmrcd_close_tmrcd_wrt_t_rec :
forall tmrcd1 x1 n1,
  fv_tmrcd (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) [=] remove x1 (fv_tmrcd tmrcd1).
Proof.
pose proof fv_t_close_t_wrt_t_rec_fv_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_close_tmrcd_wrt_t_rec : lngen.
#[export] Hint Rewrite fv_tmrcd_close_tmrcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_close_t_wrt_tau_rec_fv_tmrcd_close_tmrcd_wrt_tau_rec_mutual :
(forall t1 alpha1 n1,
  fv_t (close_t_wrt_tau_rec n1 alpha1 t1) [=] fv_t t1) /\
(forall tmrcd1 alpha1 n1,
  fv_tmrcd (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) [=] fv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_t_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  fv_t (close_t_wrt_tau_rec n1 alpha1 t1) [=] fv_t t1.
Proof.
pose proof fv_t_close_t_wrt_tau_rec_fv_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_close_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite fv_t_close_t_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_tmrcd_close_tmrcd_wrt_tau_rec :
forall tmrcd1 alpha1 n1,
  fv_tmrcd (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) [=] fv_tmrcd tmrcd1.
Proof.
pose proof fv_t_close_t_wrt_tau_rec_fv_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_close_tmrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite fv_tmrcd_close_tmrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_close_t_wrt_t_rec_ftv_tmrcd_close_tmrcd_wrt_t_rec_mutual :
(forall t1 x1 n1,
  ftv_t (close_t_wrt_t_rec n1 x1 t1) [=] ftv_t t1) /\
(forall tmrcd1 x1 n1,
  ftv_tmrcd (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) [=] ftv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_t_close_t_wrt_t_rec :
forall t1 x1 n1,
  ftv_t (close_t_wrt_t_rec n1 x1 t1) [=] ftv_t t1.
Proof.
pose proof ftv_t_close_t_wrt_t_rec_ftv_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_close_t_wrt_t_rec : lngen.
#[export] Hint Rewrite ftv_t_close_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tmrcd_close_tmrcd_wrt_t_rec :
forall tmrcd1 x1 n1,
  ftv_tmrcd (close_tmrcd_wrt_t_rec n1 x1 tmrcd1) [=] ftv_tmrcd tmrcd1.
Proof.
pose proof ftv_t_close_t_wrt_t_rec_ftv_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_close_tmrcd_wrt_t_rec : lngen.
#[export] Hint Rewrite ftv_tmrcd_close_tmrcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_close_t_wrt_tau_rec_ftv_tmrcd_close_tmrcd_wrt_tau_rec_mutual :
(forall t1 alpha1 n1,
  ftv_t (close_t_wrt_tau_rec n1 alpha1 t1) [=] remove alpha1 (ftv_t t1)) /\
(forall tmrcd1 alpha1 n1,
  ftv_tmrcd (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) [=] remove alpha1 (ftv_tmrcd tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_t_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  ftv_t (close_t_wrt_tau_rec n1 alpha1 t1) [=] remove alpha1 (ftv_t t1).
Proof.
pose proof ftv_t_close_t_wrt_tau_rec_ftv_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_close_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_t_close_t_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tmrcd_close_tmrcd_wrt_tau_rec :
forall tmrcd1 alpha1 n1,
  ftv_tmrcd (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1) [=] remove alpha1 (ftv_tmrcd tmrcd1).
Proof.
pose proof ftv_t_close_t_wrt_tau_rec_ftv_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_close_tmrcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_tmrcd_close_tmrcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_K_close_K_wrt_t_rec_mutual :
(forall K1 x1 n1,
  fv_K (close_K_wrt_t_rec n1 x1 K1) [=] remove x1 (fv_K K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_K_close_K_wrt_t_rec :
forall K1 x1 n1,
  fv_K (close_K_wrt_t_rec n1 x1 K1) [=] remove x1 (fv_K K1).
Proof.
pose proof fv_K_close_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_close_K_wrt_t_rec : lngen.
#[export] Hint Rewrite fv_K_close_K_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_K_close_K_wrt_tau_rec_mutual :
(forall K1 alpha1 n1,
  fv_K (close_K_wrt_tau_rec n1 alpha1 K1) [=] fv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_K_close_K_wrt_tau_rec :
forall K1 alpha1 n1,
  fv_K (close_K_wrt_tau_rec n1 alpha1 K1) [=] fv_K K1.
Proof.
pose proof fv_K_close_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_close_K_wrt_tau_rec : lngen.
#[export] Hint Rewrite fv_K_close_K_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_K_close_K_wrt_t_rec_mutual :
(forall K1 x1 n1,
  ftv_K (close_K_wrt_t_rec n1 x1 K1) [=] ftv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_K_close_K_wrt_t_rec :
forall K1 x1 n1,
  ftv_K (close_K_wrt_t_rec n1 x1 K1) [=] ftv_K K1.
Proof.
pose proof ftv_K_close_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_close_K_wrt_t_rec : lngen.
#[export] Hint Rewrite ftv_K_close_K_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_K_close_K_wrt_tau_rec_mutual :
(forall K1 alpha1 n1,
  ftv_K (close_K_wrt_tau_rec n1 alpha1 K1) [=] remove alpha1 (ftv_K K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_K_close_K_wrt_tau_rec :
forall K1 alpha1 n1,
  ftv_K (close_K_wrt_tau_rec n1 alpha1 K1) [=] remove alpha1 (ftv_K K1).
Proof.
pose proof ftv_K_close_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_close_K_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_K_close_K_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_close_Krcd_wrt_t_rec_mutual :
(forall Krcd1 x1 n1,
  fv_Krcd (close_Krcd_wrt_t_rec n1 x1 Krcd1) [=] remove x1 (fv_Krcd Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_close_Krcd_wrt_t_rec :
forall Krcd1 x1 n1,
  fv_Krcd (close_Krcd_wrt_t_rec n1 x1 Krcd1) [=] remove x1 (fv_Krcd Krcd1).
Proof.
pose proof fv_Krcd_close_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_close_Krcd_wrt_t_rec : lngen.
#[export] Hint Rewrite fv_Krcd_close_Krcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_close_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 alpha1 n1,
  fv_Krcd (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) [=] fv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_close_Krcd_wrt_tau_rec :
forall Krcd1 alpha1 n1,
  fv_Krcd (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) [=] fv_Krcd Krcd1.
Proof.
pose proof fv_Krcd_close_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_close_Krcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite fv_Krcd_close_Krcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_close_Krcd_wrt_t_rec_mutual :
(forall Krcd1 x1 n1,
  ftv_Krcd (close_Krcd_wrt_t_rec n1 x1 Krcd1) [=] ftv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_close_Krcd_wrt_t_rec :
forall Krcd1 x1 n1,
  ftv_Krcd (close_Krcd_wrt_t_rec n1 x1 Krcd1) [=] ftv_Krcd Krcd1.
Proof.
pose proof ftv_Krcd_close_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_close_Krcd_wrt_t_rec : lngen.
#[export] Hint Rewrite ftv_Krcd_close_Krcd_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_close_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 alpha1 n1,
  ftv_Krcd (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) [=] remove alpha1 (ftv_Krcd Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_close_Krcd_wrt_tau_rec :
forall Krcd1 alpha1 n1,
  ftv_Krcd (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1) [=] remove alpha1 (ftv_Krcd Krcd1).
Proof.
pose proof ftv_Krcd_close_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_close_Krcd_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_Krcd_close_Krcd_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Tau_close_Tau_wrt_tau_rec_mutual :
(forall Tau1 alpha1 n1,
  ftv_Tau (close_Tau_wrt_tau_rec n1 alpha1 Tau1) [=] remove alpha1 (ftv_Tau Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Tau_close_Tau_wrt_tau_rec :
forall Tau1 alpha1 n1,
  ftv_Tau (close_Tau_wrt_tau_rec n1 alpha1 Tau1) [=] remove alpha1 (ftv_Tau Tau1).
Proof.
pose proof ftv_Tau_close_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Tau_close_Tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_Tau_close_Tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_PI_close_PI_wrt_tau_rec_mutual :
(forall PI1 alpha1 n1,
  ftv_PI (close_PI_wrt_tau_rec n1 alpha1 PI1) [=] remove alpha1 (ftv_PI PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_PI_close_PI_wrt_tau_rec :
forall PI1 alpha1 n1,
  ftv_PI (close_PI_wrt_tau_rec n1 alpha1 PI1) [=] remove alpha1 (ftv_PI PI1).
Proof.
pose proof ftv_PI_close_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_PI_close_PI_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_PI_close_PI_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

Lemma ftv_tau_close_tau_wrt_tau :
forall tau1 alpha1,
  ftv_tau (close_tau_wrt_tau alpha1 tau1) [=] remove alpha1 (ftv_tau tau1).
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tau_close_tau_wrt_tau : lngen.
#[export] Hint Rewrite ftv_tau_close_tau_wrt_tau using solve [auto] : lngen.

Lemma ftv_tyrcd_close_tyrcd_wrt_tau :
forall tyrcd1 alpha1,
  ftv_tyrcd (close_tyrcd_wrt_tau alpha1 tyrcd1) [=] remove alpha1 (ftv_tyrcd tyrcd1).
Proof.
unfold close_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tyrcd_close_tyrcd_wrt_tau : lngen.
#[export] Hint Rewrite ftv_tyrcd_close_tyrcd_wrt_tau using solve [auto] : lngen.

Lemma ftv_D_close_D_wrt_tau :
forall D1 alpha1,
  ftv_D (close_D_wrt_tau alpha1 D1) [=] remove alpha1 (ftv_D D1).
Proof.
unfold close_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_D_close_D_wrt_tau : lngen.
#[export] Hint Rewrite ftv_D_close_D_wrt_tau using solve [auto] : lngen.

Lemma ftv_TS_close_TS_wrt_tau :
forall TS1 alpha1,
  ftv_TS (close_TS_wrt_tau alpha1 TS1) [=] remove alpha1 (ftv_TS TS1).
Proof.
unfold close_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_TS_close_TS_wrt_tau : lngen.
#[export] Hint Rewrite ftv_TS_close_TS_wrt_tau using solve [auto] : lngen.

Lemma ftv_G_close_G_wrt_tau :
forall G1 alpha1,
  ftv_G (close_G_wrt_tau alpha1 G1) [=] remove alpha1 (ftv_G G1).
Proof.
unfold close_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_G_close_G_wrt_tau : lngen.
#[export] Hint Rewrite ftv_G_close_G_wrt_tau using solve [auto] : lngen.

Lemma ftv_H_close_H_wrt_tau :
forall H1 alpha1,
  ftv_H (close_H_wrt_tau alpha1 H1) [=] remove alpha1 (ftv_H H1).
Proof.
unfold close_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_H_close_H_wrt_tau : lngen.
#[export] Hint Rewrite ftv_H_close_H_wrt_tau using solve [auto] : lngen.

Lemma fv_t_close_t_wrt_t :
forall t1 x1,
  fv_t (close_t_wrt_t x1 t1) [=] remove x1 (fv_t t1).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_t_close_t_wrt_t : lngen.
#[export] Hint Rewrite fv_t_close_t_wrt_t using solve [auto] : lngen.

Lemma fv_tmrcd_close_tmrcd_wrt_t :
forall tmrcd1 x1,
  fv_tmrcd (close_tmrcd_wrt_t x1 tmrcd1) [=] remove x1 (fv_tmrcd tmrcd1).
Proof.
unfold close_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_tmrcd_close_tmrcd_wrt_t : lngen.
#[export] Hint Rewrite fv_tmrcd_close_tmrcd_wrt_t using solve [auto] : lngen.

Lemma fv_t_close_t_wrt_tau :
forall t1 alpha1,
  fv_t (close_t_wrt_tau alpha1 t1) [=] fv_t t1.
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_t_close_t_wrt_tau : lngen.
#[export] Hint Rewrite fv_t_close_t_wrt_tau using solve [auto] : lngen.

Lemma fv_tmrcd_close_tmrcd_wrt_tau :
forall tmrcd1 alpha1,
  fv_tmrcd (close_tmrcd_wrt_tau alpha1 tmrcd1) [=] fv_tmrcd tmrcd1.
Proof.
unfold close_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_tmrcd_close_tmrcd_wrt_tau : lngen.
#[export] Hint Rewrite fv_tmrcd_close_tmrcd_wrt_tau using solve [auto] : lngen.

Lemma ftv_t_close_t_wrt_t :
forall t1 x1,
  ftv_t (close_t_wrt_t x1 t1) [=] ftv_t t1.
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_t_close_t_wrt_t : lngen.
#[export] Hint Rewrite ftv_t_close_t_wrt_t using solve [auto] : lngen.

Lemma ftv_tmrcd_close_tmrcd_wrt_t :
forall tmrcd1 x1,
  ftv_tmrcd (close_tmrcd_wrt_t x1 tmrcd1) [=] ftv_tmrcd tmrcd1.
Proof.
unfold close_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_tmrcd_close_tmrcd_wrt_t : lngen.
#[export] Hint Rewrite ftv_tmrcd_close_tmrcd_wrt_t using solve [auto] : lngen.

Lemma ftv_t_close_t_wrt_tau :
forall t1 alpha1,
  ftv_t (close_t_wrt_tau alpha1 t1) [=] remove alpha1 (ftv_t t1).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_t_close_t_wrt_tau : lngen.
#[export] Hint Rewrite ftv_t_close_t_wrt_tau using solve [auto] : lngen.

Lemma ftv_tmrcd_close_tmrcd_wrt_tau :
forall tmrcd1 alpha1,
  ftv_tmrcd (close_tmrcd_wrt_tau alpha1 tmrcd1) [=] remove alpha1 (ftv_tmrcd tmrcd1).
Proof.
unfold close_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tmrcd_close_tmrcd_wrt_tau : lngen.
#[export] Hint Rewrite ftv_tmrcd_close_tmrcd_wrt_tau using solve [auto] : lngen.

Lemma fv_K_close_K_wrt_t :
forall K1 x1,
  fv_K (close_K_wrt_t x1 K1) [=] remove x1 (fv_K K1).
Proof.
unfold close_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_K_close_K_wrt_t : lngen.
#[export] Hint Rewrite fv_K_close_K_wrt_t using solve [auto] : lngen.

Lemma fv_K_close_K_wrt_tau :
forall K1 alpha1,
  fv_K (close_K_wrt_tau alpha1 K1) [=] fv_K K1.
Proof.
unfold close_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_K_close_K_wrt_tau : lngen.
#[export] Hint Rewrite fv_K_close_K_wrt_tau using solve [auto] : lngen.

Lemma ftv_K_close_K_wrt_t :
forall K1 x1,
  ftv_K (close_K_wrt_t x1 K1) [=] ftv_K K1.
Proof.
unfold close_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_K_close_K_wrt_t : lngen.
#[export] Hint Rewrite ftv_K_close_K_wrt_t using solve [auto] : lngen.

Lemma ftv_K_close_K_wrt_tau :
forall K1 alpha1,
  ftv_K (close_K_wrt_tau alpha1 K1) [=] remove alpha1 (ftv_K K1).
Proof.
unfold close_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_K_close_K_wrt_tau : lngen.
#[export] Hint Rewrite ftv_K_close_K_wrt_tau using solve [auto] : lngen.

Lemma fv_Krcd_close_Krcd_wrt_t :
forall Krcd1 x1,
  fv_Krcd (close_Krcd_wrt_t x1 Krcd1) [=] remove x1 (fv_Krcd Krcd1).
Proof.
unfold close_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_Krcd_close_Krcd_wrt_t : lngen.
#[export] Hint Rewrite fv_Krcd_close_Krcd_wrt_t using solve [auto] : lngen.

Lemma fv_Krcd_close_Krcd_wrt_tau :
forall Krcd1 alpha1,
  fv_Krcd (close_Krcd_wrt_tau alpha1 Krcd1) [=] fv_Krcd Krcd1.
Proof.
unfold close_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_Krcd_close_Krcd_wrt_tau : lngen.
#[export] Hint Rewrite fv_Krcd_close_Krcd_wrt_tau using solve [auto] : lngen.

Lemma ftv_Krcd_close_Krcd_wrt_t :
forall Krcd1 x1,
  ftv_Krcd (close_Krcd_wrt_t x1 Krcd1) [=] ftv_Krcd Krcd1.
Proof.
unfold close_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_Krcd_close_Krcd_wrt_t : lngen.
#[export] Hint Rewrite ftv_Krcd_close_Krcd_wrt_t using solve [auto] : lngen.

Lemma ftv_Krcd_close_Krcd_wrt_tau :
forall Krcd1 alpha1,
  ftv_Krcd (close_Krcd_wrt_tau alpha1 Krcd1) [=] remove alpha1 (ftv_Krcd Krcd1).
Proof.
unfold close_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_Krcd_close_Krcd_wrt_tau : lngen.
#[export] Hint Rewrite ftv_Krcd_close_Krcd_wrt_tau using solve [auto] : lngen.

Lemma ftv_Tau_close_Tau_wrt_tau :
forall Tau1 alpha1,
  ftv_Tau (close_Tau_wrt_tau alpha1 Tau1) [=] remove alpha1 (ftv_Tau Tau1).
Proof.
unfold close_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_Tau_close_Tau_wrt_tau : lngen.
#[export] Hint Rewrite ftv_Tau_close_Tau_wrt_tau using solve [auto] : lngen.

Lemma ftv_PI_close_PI_wrt_tau :
forall PI1 alpha1,
  ftv_PI (close_PI_wrt_tau alpha1 PI1) [=] remove alpha1 (ftv_PI PI1).
Proof.
unfold close_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_PI_close_PI_wrt_tau : lngen.
#[export] Hint Rewrite ftv_PI_close_PI_wrt_tau using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_tau_open_tau_wrt_tau_rec_lower_ftv_tyrcd_open_tyrcd_wrt_tau_rec_lower_mutual :
(forall tau1 tau2 n1,
  ftv_tau tau1 [<=] ftv_tau (open_tau_wrt_tau_rec n1 tau2 tau1)) /\
(forall tyrcd1 tau1 n1,
  ftv_tyrcd tyrcd1 [<=] ftv_tyrcd (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_tau_open_tau_wrt_tau_rec_lower :
forall tau1 tau2 n1,
  ftv_tau tau1 [<=] ftv_tau (open_tau_wrt_tau_rec n1 tau2 tau1).
Proof.
pose proof ftv_tau_open_tau_wrt_tau_rec_lower_ftv_tyrcd_open_tyrcd_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_open_tau_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tyrcd_open_tyrcd_wrt_tau_rec_lower :
forall tyrcd1 tau1 n1,
  ftv_tyrcd tyrcd1 [<=] ftv_tyrcd (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1).
Proof.
pose proof ftv_tau_open_tau_wrt_tau_rec_lower_ftv_tyrcd_open_tyrcd_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tyrcd_open_tyrcd_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_D_open_D_wrt_tau_rec_lower_mutual :
(forall D1 tau1 n1,
  ftv_D D1 [<=] ftv_D (open_D_wrt_tau_rec n1 tau1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_D_open_D_wrt_tau_rec_lower :
forall D1 tau1 n1,
  ftv_D D1 [<=] ftv_D (open_D_wrt_tau_rec n1 tau1 D1).
Proof.
pose proof ftv_D_open_D_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_D_open_D_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_TS_open_TS_wrt_tau_rec_lower_mutual :
(forall TS1 tau1 n1,
  ftv_TS TS1 [<=] ftv_TS (open_TS_wrt_tau_rec n1 tau1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_TS_open_TS_wrt_tau_rec_lower :
forall TS1 tau1 n1,
  ftv_TS TS1 [<=] ftv_TS (open_TS_wrt_tau_rec n1 tau1 TS1).
Proof.
pose proof ftv_TS_open_TS_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_TS_open_TS_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_G_open_G_wrt_tau_rec_lower_mutual :
(forall G1 tau1 n1,
  ftv_G G1 [<=] ftv_G (open_G_wrt_tau_rec n1 tau1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_G_open_G_wrt_tau_rec_lower :
forall G1 tau1 n1,
  ftv_G G1 [<=] ftv_G (open_G_wrt_tau_rec n1 tau1 G1).
Proof.
pose proof ftv_G_open_G_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_G_open_G_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_H_open_H_wrt_tau_rec_lower_mutual :
(forall H1 tau1 n1,
  ftv_H H1 [<=] ftv_H (open_H_wrt_tau_rec n1 tau1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_H_open_H_wrt_tau_rec_lower :
forall H1 tau1 n1,
  ftv_H H1 [<=] ftv_H (open_H_wrt_tau_rec n1 tau1 H1).
Proof.
pose proof ftv_H_open_H_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_H_open_H_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_t_rec_lower_fv_tmrcd_open_tmrcd_wrt_t_rec_lower_mutual :
(forall t1 t2 n1,
  fv_t t1 [<=] fv_t (open_t_wrt_t_rec n1 t2 t1)) /\
(forall tmrcd1 t1 n1,
  fv_tmrcd tmrcd1 [<=] fv_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_t_rec_lower :
forall t1 t2 n1,
  fv_t t1 [<=] fv_t (open_t_wrt_t_rec n1 t2 t1).
Proof.
pose proof fv_t_open_t_wrt_t_rec_lower_fv_tmrcd_open_tmrcd_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_tmrcd_open_tmrcd_wrt_t_rec_lower :
forall tmrcd1 t1 n1,
  fv_tmrcd tmrcd1 [<=] fv_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1).
Proof.
pose proof fv_t_open_t_wrt_t_rec_lower_fv_tmrcd_open_tmrcd_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_open_tmrcd_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_tau_rec_lower_fv_tmrcd_open_tmrcd_wrt_tau_rec_lower_mutual :
(forall t1 tau1 n1,
  fv_t t1 [<=] fv_t (open_t_wrt_tau_rec n1 tau1 t1)) /\
(forall tmrcd1 tau1 n1,
  fv_tmrcd tmrcd1 [<=] fv_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_tau_rec_lower :
forall t1 tau1 n1,
  fv_t t1 [<=] fv_t (open_t_wrt_tau_rec n1 tau1 t1).
Proof.
pose proof fv_t_open_t_wrt_tau_rec_lower_fv_tmrcd_open_tmrcd_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_tmrcd_open_tmrcd_wrt_tau_rec_lower :
forall tmrcd1 tau1 n1,
  fv_tmrcd tmrcd1 [<=] fv_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1).
Proof.
pose proof fv_t_open_t_wrt_tau_rec_lower_fv_tmrcd_open_tmrcd_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_open_tmrcd_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_t_rec_lower_ftv_tmrcd_open_tmrcd_wrt_t_rec_lower_mutual :
(forall t1 t2 n1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_t_rec n1 t2 t1)) /\
(forall tmrcd1 t1 n1,
  ftv_tmrcd tmrcd1 [<=] ftv_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_t_rec_lower :
forall t1 t2 n1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_t_rec n1 t2 t1).
Proof.
pose proof ftv_t_open_t_wrt_t_rec_lower_ftv_tmrcd_open_tmrcd_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tmrcd_open_tmrcd_wrt_t_rec_lower :
forall tmrcd1 t1 n1,
  ftv_tmrcd tmrcd1 [<=] ftv_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1).
Proof.
pose proof ftv_t_open_t_wrt_t_rec_lower_ftv_tmrcd_open_tmrcd_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_open_tmrcd_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_tau_rec_lower_ftv_tmrcd_open_tmrcd_wrt_tau_rec_lower_mutual :
(forall t1 tau1 n1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_tau_rec n1 tau1 t1)) /\
(forall tmrcd1 tau1 n1,
  ftv_tmrcd tmrcd1 [<=] ftv_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_tau_rec_lower :
forall t1 tau1 n1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_tau_rec n1 tau1 t1).
Proof.
pose proof ftv_t_open_t_wrt_tau_rec_lower_ftv_tmrcd_open_tmrcd_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tmrcd_open_tmrcd_wrt_tau_rec_lower :
forall tmrcd1 tau1 n1,
  ftv_tmrcd tmrcd1 [<=] ftv_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1).
Proof.
pose proof ftv_t_open_t_wrt_tau_rec_lower_ftv_tmrcd_open_tmrcd_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_open_tmrcd_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_K_open_K_wrt_t_rec_lower_mutual :
(forall K1 t1 n1,
  fv_K K1 [<=] fv_K (open_K_wrt_t_rec n1 t1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_K_open_K_wrt_t_rec_lower :
forall K1 t1 n1,
  fv_K K1 [<=] fv_K (open_K_wrt_t_rec n1 t1 K1).
Proof.
pose proof fv_K_open_K_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_open_K_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_K_open_K_wrt_tau_rec_lower_mutual :
(forall K1 tau1 n1,
  fv_K K1 [<=] fv_K (open_K_wrt_tau_rec n1 tau1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_K_open_K_wrt_tau_rec_lower :
forall K1 tau1 n1,
  fv_K K1 [<=] fv_K (open_K_wrt_tau_rec n1 tau1 K1).
Proof.
pose proof fv_K_open_K_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_open_K_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_K_open_K_wrt_t_rec_lower_mutual :
(forall K1 t1 n1,
  ftv_K K1 [<=] ftv_K (open_K_wrt_t_rec n1 t1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_K_open_K_wrt_t_rec_lower :
forall K1 t1 n1,
  ftv_K K1 [<=] ftv_K (open_K_wrt_t_rec n1 t1 K1).
Proof.
pose proof ftv_K_open_K_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_open_K_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_K_open_K_wrt_tau_rec_lower_mutual :
(forall K1 tau1 n1,
  ftv_K K1 [<=] ftv_K (open_K_wrt_tau_rec n1 tau1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_K_open_K_wrt_tau_rec_lower :
forall K1 tau1 n1,
  ftv_K K1 [<=] ftv_K (open_K_wrt_tau_rec n1 tau1 K1).
Proof.
pose proof ftv_K_open_K_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_open_K_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_open_Krcd_wrt_t_rec_lower_mutual :
(forall Krcd1 t1 n1,
  fv_Krcd Krcd1 [<=] fv_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_open_Krcd_wrt_t_rec_lower :
forall Krcd1 t1 n1,
  fv_Krcd Krcd1 [<=] fv_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1).
Proof.
pose proof fv_Krcd_open_Krcd_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_open_Krcd_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_open_Krcd_wrt_tau_rec_lower_mutual :
(forall Krcd1 tau1 n1,
  fv_Krcd Krcd1 [<=] fv_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_open_Krcd_wrt_tau_rec_lower :
forall Krcd1 tau1 n1,
  fv_Krcd Krcd1 [<=] fv_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1).
Proof.
pose proof fv_Krcd_open_Krcd_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_open_Krcd_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_open_Krcd_wrt_t_rec_lower_mutual :
(forall Krcd1 t1 n1,
  ftv_Krcd Krcd1 [<=] ftv_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_open_Krcd_wrt_t_rec_lower :
forall Krcd1 t1 n1,
  ftv_Krcd Krcd1 [<=] ftv_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1).
Proof.
pose proof ftv_Krcd_open_Krcd_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_open_Krcd_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_open_Krcd_wrt_tau_rec_lower_mutual :
(forall Krcd1 tau1 n1,
  ftv_Krcd Krcd1 [<=] ftv_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_open_Krcd_wrt_tau_rec_lower :
forall Krcd1 tau1 n1,
  ftv_Krcd Krcd1 [<=] ftv_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1).
Proof.
pose proof ftv_Krcd_open_Krcd_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_open_Krcd_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Tau_open_Tau_wrt_tau_rec_lower_mutual :
(forall Tau1 tau1 n1,
  ftv_Tau Tau1 [<=] ftv_Tau (open_Tau_wrt_tau_rec n1 tau1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Tau_open_Tau_wrt_tau_rec_lower :
forall Tau1 tau1 n1,
  ftv_Tau Tau1 [<=] ftv_Tau (open_Tau_wrt_tau_rec n1 tau1 Tau1).
Proof.
pose proof ftv_Tau_open_Tau_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Tau_open_Tau_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_PI_open_PI_wrt_tau_rec_lower_mutual :
(forall PI1 tau1 n1,
  ftv_PI PI1 [<=] ftv_PI (open_PI_wrt_tau_rec n1 tau1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_PI_open_PI_wrt_tau_rec_lower :
forall PI1 tau1 n1,
  ftv_PI PI1 [<=] ftv_PI (open_PI_wrt_tau_rec n1 tau1 PI1).
Proof.
pose proof ftv_PI_open_PI_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_PI_open_PI_wrt_tau_rec_lower : lngen.

(* end hide *)

Lemma ftv_tau_open_tau_wrt_tau_lower :
forall tau1 tau2,
  ftv_tau tau1 [<=] ftv_tau (open_tau_wrt_tau tau1 tau2).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tau_open_tau_wrt_tau_lower : lngen.

Lemma ftv_tyrcd_open_tyrcd_wrt_tau_lower :
forall tyrcd1 tau1,
  ftv_tyrcd tyrcd1 [<=] ftv_tyrcd (open_tyrcd_wrt_tau tyrcd1 tau1).
Proof.
unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tyrcd_open_tyrcd_wrt_tau_lower : lngen.

Lemma ftv_D_open_D_wrt_tau_lower :
forall D1 tau1,
  ftv_D D1 [<=] ftv_D (open_D_wrt_tau D1 tau1).
Proof.
unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_D_open_D_wrt_tau_lower : lngen.

Lemma ftv_TS_open_TS_wrt_tau_lower :
forall TS1 tau1,
  ftv_TS TS1 [<=] ftv_TS (open_TS_wrt_tau TS1 tau1).
Proof.
unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_TS_open_TS_wrt_tau_lower : lngen.

Lemma ftv_G_open_G_wrt_tau_lower :
forall G1 tau1,
  ftv_G G1 [<=] ftv_G (open_G_wrt_tau G1 tau1).
Proof.
unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_G_open_G_wrt_tau_lower : lngen.

Lemma ftv_H_open_H_wrt_tau_lower :
forall H1 tau1,
  ftv_H H1 [<=] ftv_H (open_H_wrt_tau H1 tau1).
Proof.
unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_H_open_H_wrt_tau_lower : lngen.

Lemma fv_t_open_t_wrt_t_lower :
forall t1 t2,
  fv_t t1 [<=] fv_t (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_t_lower : lngen.

Lemma fv_tmrcd_open_tmrcd_wrt_t_lower :
forall tmrcd1 t1,
  fv_tmrcd tmrcd1 [<=] fv_tmrcd (open_tmrcd_wrt_t tmrcd1 t1).
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_tmrcd_open_tmrcd_wrt_t_lower : lngen.

Lemma fv_t_open_t_wrt_tau_lower :
forall t1 tau1,
  fv_t t1 [<=] fv_t (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_tau_lower : lngen.

Lemma fv_tmrcd_open_tmrcd_wrt_tau_lower :
forall tmrcd1 tau1,
  fv_tmrcd tmrcd1 [<=] fv_tmrcd (open_tmrcd_wrt_tau tmrcd1 tau1).
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_tmrcd_open_tmrcd_wrt_tau_lower : lngen.

Lemma ftv_t_open_t_wrt_t_lower :
forall t1 t2,
  ftv_t t1 [<=] ftv_t (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_t_lower : lngen.

Lemma ftv_tmrcd_open_tmrcd_wrt_t_lower :
forall tmrcd1 t1,
  ftv_tmrcd tmrcd1 [<=] ftv_tmrcd (open_tmrcd_wrt_t tmrcd1 t1).
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_tmrcd_open_tmrcd_wrt_t_lower : lngen.

Lemma ftv_t_open_t_wrt_tau_lower :
forall t1 tau1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_tau_lower : lngen.

Lemma ftv_tmrcd_open_tmrcd_wrt_tau_lower :
forall tmrcd1 tau1,
  ftv_tmrcd tmrcd1 [<=] ftv_tmrcd (open_tmrcd_wrt_tau tmrcd1 tau1).
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tmrcd_open_tmrcd_wrt_tau_lower : lngen.

Lemma fv_K_open_K_wrt_t_lower :
forall K1 t1,
  fv_K K1 [<=] fv_K (open_K_wrt_t K1 t1).
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_K_open_K_wrt_t_lower : lngen.

Lemma fv_K_open_K_wrt_tau_lower :
forall K1 tau1,
  fv_K K1 [<=] fv_K (open_K_wrt_tau K1 tau1).
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_K_open_K_wrt_tau_lower : lngen.

Lemma ftv_K_open_K_wrt_t_lower :
forall K1 t1,
  ftv_K K1 [<=] ftv_K (open_K_wrt_t K1 t1).
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_K_open_K_wrt_t_lower : lngen.

Lemma ftv_K_open_K_wrt_tau_lower :
forall K1 tau1,
  ftv_K K1 [<=] ftv_K (open_K_wrt_tau K1 tau1).
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_K_open_K_wrt_tau_lower : lngen.

Lemma fv_Krcd_open_Krcd_wrt_t_lower :
forall Krcd1 t1,
  fv_Krcd Krcd1 [<=] fv_Krcd (open_Krcd_wrt_t Krcd1 t1).
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_Krcd_open_Krcd_wrt_t_lower : lngen.

Lemma fv_Krcd_open_Krcd_wrt_tau_lower :
forall Krcd1 tau1,
  fv_Krcd Krcd1 [<=] fv_Krcd (open_Krcd_wrt_tau Krcd1 tau1).
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_Krcd_open_Krcd_wrt_tau_lower : lngen.

Lemma ftv_Krcd_open_Krcd_wrt_t_lower :
forall Krcd1 t1,
  ftv_Krcd Krcd1 [<=] ftv_Krcd (open_Krcd_wrt_t Krcd1 t1).
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_Krcd_open_Krcd_wrt_t_lower : lngen.

Lemma ftv_Krcd_open_Krcd_wrt_tau_lower :
forall Krcd1 tau1,
  ftv_Krcd Krcd1 [<=] ftv_Krcd (open_Krcd_wrt_tau Krcd1 tau1).
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_Krcd_open_Krcd_wrt_tau_lower : lngen.

Lemma ftv_Tau_open_Tau_wrt_tau_lower :
forall Tau1 tau1,
  ftv_Tau Tau1 [<=] ftv_Tau (open_Tau_wrt_tau Tau1 tau1).
Proof.
unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_Tau_open_Tau_wrt_tau_lower : lngen.

Lemma ftv_PI_open_PI_wrt_tau_lower :
forall PI1 tau1,
  ftv_PI PI1 [<=] ftv_PI (open_PI_wrt_tau PI1 tau1).
Proof.
unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_PI_open_PI_wrt_tau_lower : lngen.

(* begin hide *)

Lemma ftv_tau_open_tau_wrt_tau_rec_upper_ftv_tyrcd_open_tyrcd_wrt_tau_rec_upper_mutual :
(forall tau1 tau2 n1,
  ftv_tau (open_tau_wrt_tau_rec n1 tau2 tau1) [<=] ftv_tau tau2 `union` ftv_tau tau1) /\
(forall tyrcd1 tau1 n1,
  ftv_tyrcd (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1) [<=] ftv_tau tau1 `union` ftv_tyrcd tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_tau_open_tau_wrt_tau_rec_upper :
forall tau1 tau2 n1,
  ftv_tau (open_tau_wrt_tau_rec n1 tau2 tau1) [<=] ftv_tau tau2 `union` ftv_tau tau1.
Proof.
pose proof ftv_tau_open_tau_wrt_tau_rec_upper_ftv_tyrcd_open_tyrcd_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_open_tau_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tyrcd_open_tyrcd_wrt_tau_rec_upper :
forall tyrcd1 tau1 n1,
  ftv_tyrcd (open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1) [<=] ftv_tau tau1 `union` ftv_tyrcd tyrcd1.
Proof.
pose proof ftv_tau_open_tau_wrt_tau_rec_upper_ftv_tyrcd_open_tyrcd_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tyrcd_open_tyrcd_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_D_open_D_wrt_tau_rec_upper_mutual :
(forall D1 tau1 n1,
  ftv_D (open_D_wrt_tau_rec n1 tau1 D1) [<=] ftv_tau tau1 `union` ftv_D D1).
Proof.
apply_mutual_ind D_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_D_open_D_wrt_tau_rec_upper :
forall D1 tau1 n1,
  ftv_D (open_D_wrt_tau_rec n1 tau1 D1) [<=] ftv_tau tau1 `union` ftv_D D1.
Proof.
pose proof ftv_D_open_D_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_D_open_D_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_TS_open_TS_wrt_tau_rec_upper_mutual :
(forall TS1 tau1 n1,
  ftv_TS (open_TS_wrt_tau_rec n1 tau1 TS1) [<=] ftv_tau tau1 `union` ftv_TS TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_TS_open_TS_wrt_tau_rec_upper :
forall TS1 tau1 n1,
  ftv_TS (open_TS_wrt_tau_rec n1 tau1 TS1) [<=] ftv_tau tau1 `union` ftv_TS TS1.
Proof.
pose proof ftv_TS_open_TS_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_TS_open_TS_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_G_open_G_wrt_tau_rec_upper_mutual :
(forall G1 tau1 n1,
  ftv_G (open_G_wrt_tau_rec n1 tau1 G1) [<=] ftv_tau tau1 `union` ftv_G G1).
Proof.
apply_mutual_ind G_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_G_open_G_wrt_tau_rec_upper :
forall G1 tau1 n1,
  ftv_G (open_G_wrt_tau_rec n1 tau1 G1) [<=] ftv_tau tau1 `union` ftv_G G1.
Proof.
pose proof ftv_G_open_G_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_G_open_G_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_H_open_H_wrt_tau_rec_upper_mutual :
(forall H1 tau1 n1,
  ftv_H (open_H_wrt_tau_rec n1 tau1 H1) [<=] ftv_tau tau1 `union` ftv_H H1).
Proof.
apply_mutual_ind H_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_H_open_H_wrt_tau_rec_upper :
forall H1 tau1 n1,
  ftv_H (open_H_wrt_tau_rec n1 tau1 H1) [<=] ftv_tau tau1 `union` ftv_H H1.
Proof.
pose proof ftv_H_open_H_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_H_open_H_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_t_rec_upper_fv_tmrcd_open_tmrcd_wrt_t_rec_upper_mutual :
(forall t1 t2 n1,
  fv_t (open_t_wrt_t_rec n1 t2 t1) [<=] fv_t t2 `union` fv_t t1) /\
(forall tmrcd1 t1 n1,
  fv_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1) [<=] fv_t t1 `union` fv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_t_rec_upper :
forall t1 t2 n1,
  fv_t (open_t_wrt_t_rec n1 t2 t1) [<=] fv_t t2 `union` fv_t t1.
Proof.
pose proof fv_t_open_t_wrt_t_rec_upper_fv_tmrcd_open_tmrcd_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_tmrcd_open_tmrcd_wrt_t_rec_upper :
forall tmrcd1 t1 n1,
  fv_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1) [<=] fv_t t1 `union` fv_tmrcd tmrcd1.
Proof.
pose proof fv_t_open_t_wrt_t_rec_upper_fv_tmrcd_open_tmrcd_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_open_tmrcd_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_tau_rec_upper_fv_tmrcd_open_tmrcd_wrt_tau_rec_upper_mutual :
(forall t1 tau1 n1,
  fv_t (open_t_wrt_tau_rec n1 tau1 t1) [<=] fv_t t1) /\
(forall tmrcd1 tau1 n1,
  fv_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1) [<=] fv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_tau_rec_upper :
forall t1 tau1 n1,
  fv_t (open_t_wrt_tau_rec n1 tau1 t1) [<=] fv_t t1.
Proof.
pose proof fv_t_open_t_wrt_tau_rec_upper_fv_tmrcd_open_tmrcd_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_tmrcd_open_tmrcd_wrt_tau_rec_upper :
forall tmrcd1 tau1 n1,
  fv_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1) [<=] fv_tmrcd tmrcd1.
Proof.
pose proof fv_t_open_t_wrt_tau_rec_upper_fv_tmrcd_open_tmrcd_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_open_tmrcd_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_t_rec_upper_ftv_tmrcd_open_tmrcd_wrt_t_rec_upper_mutual :
(forall t1 t2 n1,
  ftv_t (open_t_wrt_t_rec n1 t2 t1) [<=] ftv_t t2 `union` ftv_t t1) /\
(forall tmrcd1 t1 n1,
  ftv_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1) [<=] ftv_t t1 `union` ftv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_t_rec_upper :
forall t1 t2 n1,
  ftv_t (open_t_wrt_t_rec n1 t2 t1) [<=] ftv_t t2 `union` ftv_t t1.
Proof.
pose proof ftv_t_open_t_wrt_t_rec_upper_ftv_tmrcd_open_tmrcd_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tmrcd_open_tmrcd_wrt_t_rec_upper :
forall tmrcd1 t1 n1,
  ftv_tmrcd (open_tmrcd_wrt_t_rec n1 t1 tmrcd1) [<=] ftv_t t1 `union` ftv_tmrcd tmrcd1.
Proof.
pose proof ftv_t_open_t_wrt_t_rec_upper_ftv_tmrcd_open_tmrcd_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_open_tmrcd_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_tau_rec_upper_ftv_tmrcd_open_tmrcd_wrt_tau_rec_upper_mutual :
(forall t1 tau1 n1,
  ftv_t (open_t_wrt_tau_rec n1 tau1 t1) [<=] ftv_tau tau1 `union` ftv_t t1) /\
(forall tmrcd1 tau1 n1,
  ftv_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1) [<=] ftv_tau tau1 `union` ftv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_tau_rec_upper :
forall t1 tau1 n1,
  ftv_t (open_t_wrt_tau_rec n1 tau1 t1) [<=] ftv_tau tau1 `union` ftv_t t1.
Proof.
pose proof ftv_t_open_t_wrt_tau_rec_upper_ftv_tmrcd_open_tmrcd_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_tmrcd_open_tmrcd_wrt_tau_rec_upper :
forall tmrcd1 tau1 n1,
  ftv_tmrcd (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1) [<=] ftv_tau tau1 `union` ftv_tmrcd tmrcd1.
Proof.
pose proof ftv_t_open_t_wrt_tau_rec_upper_ftv_tmrcd_open_tmrcd_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_open_tmrcd_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_K_open_K_wrt_t_rec_upper_mutual :
(forall K1 t1 n1,
  fv_K (open_K_wrt_t_rec n1 t1 K1) [<=] fv_t t1 `union` fv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_K_open_K_wrt_t_rec_upper :
forall K1 t1 n1,
  fv_K (open_K_wrt_t_rec n1 t1 K1) [<=] fv_t t1 `union` fv_K K1.
Proof.
pose proof fv_K_open_K_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_open_K_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_K_open_K_wrt_tau_rec_upper_mutual :
(forall K1 tau1 n1,
  fv_K (open_K_wrt_tau_rec n1 tau1 K1) [<=] fv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_K_open_K_wrt_tau_rec_upper :
forall K1 tau1 n1,
  fv_K (open_K_wrt_tau_rec n1 tau1 K1) [<=] fv_K K1.
Proof.
pose proof fv_K_open_K_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_open_K_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_K_open_K_wrt_t_rec_upper_mutual :
(forall K1 t1 n1,
  ftv_K (open_K_wrt_t_rec n1 t1 K1) [<=] ftv_t t1 `union` ftv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_K_open_K_wrt_t_rec_upper :
forall K1 t1 n1,
  ftv_K (open_K_wrt_t_rec n1 t1 K1) [<=] ftv_t t1 `union` ftv_K K1.
Proof.
pose proof ftv_K_open_K_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_open_K_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_K_open_K_wrt_tau_rec_upper_mutual :
(forall K1 tau1 n1,
  ftv_K (open_K_wrt_tau_rec n1 tau1 K1) [<=] ftv_tau tau1 `union` ftv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_K_open_K_wrt_tau_rec_upper :
forall K1 tau1 n1,
  ftv_K (open_K_wrt_tau_rec n1 tau1 K1) [<=] ftv_tau tau1 `union` ftv_K K1.
Proof.
pose proof ftv_K_open_K_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_open_K_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_open_Krcd_wrt_t_rec_upper_mutual :
(forall Krcd1 t1 n1,
  fv_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1) [<=] fv_t t1 `union` fv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_open_Krcd_wrt_t_rec_upper :
forall Krcd1 t1 n1,
  fv_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1) [<=] fv_t t1 `union` fv_Krcd Krcd1.
Proof.
pose proof fv_Krcd_open_Krcd_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_open_Krcd_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_open_Krcd_wrt_tau_rec_upper_mutual :
(forall Krcd1 tau1 n1,
  fv_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1) [<=] fv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_Krcd_open_Krcd_wrt_tau_rec_upper :
forall Krcd1 tau1 n1,
  fv_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1) [<=] fv_Krcd Krcd1.
Proof.
pose proof fv_Krcd_open_Krcd_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_open_Krcd_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_open_Krcd_wrt_t_rec_upper_mutual :
(forall Krcd1 t1 n1,
  ftv_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1) [<=] ftv_t t1 `union` ftv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_open_Krcd_wrt_t_rec_upper :
forall Krcd1 t1 n1,
  ftv_Krcd (open_Krcd_wrt_t_rec n1 t1 Krcd1) [<=] ftv_t t1 `union` ftv_Krcd Krcd1.
Proof.
pose proof ftv_Krcd_open_Krcd_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_open_Krcd_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_open_Krcd_wrt_tau_rec_upper_mutual :
(forall Krcd1 tau1 n1,
  ftv_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1) [<=] ftv_tau tau1 `union` ftv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Krcd_open_Krcd_wrt_tau_rec_upper :
forall Krcd1 tau1 n1,
  ftv_Krcd (open_Krcd_wrt_tau_rec n1 tau1 Krcd1) [<=] ftv_tau tau1 `union` ftv_Krcd Krcd1.
Proof.
pose proof ftv_Krcd_open_Krcd_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_open_Krcd_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_Tau_open_Tau_wrt_tau_rec_upper_mutual :
(forall Tau1 tau1 n1,
  ftv_Tau (open_Tau_wrt_tau_rec n1 tau1 Tau1) [<=] ftv_tau tau1 `union` ftv_Tau Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_Tau_open_Tau_wrt_tau_rec_upper :
forall Tau1 tau1 n1,
  ftv_Tau (open_Tau_wrt_tau_rec n1 tau1 Tau1) [<=] ftv_tau tau1 `union` ftv_Tau Tau1.
Proof.
pose proof ftv_Tau_open_Tau_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Tau_open_Tau_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_PI_open_PI_wrt_tau_rec_upper_mutual :
(forall PI1 tau1 n1,
  ftv_PI (open_PI_wrt_tau_rec n1 tau1 PI1) [<=] ftv_tau tau1 `union` ftv_PI PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_PI_open_PI_wrt_tau_rec_upper :
forall PI1 tau1 n1,
  ftv_PI (open_PI_wrt_tau_rec n1 tau1 PI1) [<=] ftv_tau tau1 `union` ftv_PI PI1.
Proof.
pose proof ftv_PI_open_PI_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_PI_open_PI_wrt_tau_rec_upper : lngen.

(* end hide *)

Lemma ftv_tau_open_tau_wrt_tau_upper :
forall tau1 tau2,
  ftv_tau (open_tau_wrt_tau tau1 tau2) [<=] ftv_tau tau2 `union` ftv_tau tau1.
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tau_open_tau_wrt_tau_upper : lngen.

Lemma ftv_tyrcd_open_tyrcd_wrt_tau_upper :
forall tyrcd1 tau1,
  ftv_tyrcd (open_tyrcd_wrt_tau tyrcd1 tau1) [<=] ftv_tau tau1 `union` ftv_tyrcd tyrcd1.
Proof.
unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tyrcd_open_tyrcd_wrt_tau_upper : lngen.

Lemma ftv_D_open_D_wrt_tau_upper :
forall D1 tau1,
  ftv_D (open_D_wrt_tau D1 tau1) [<=] ftv_tau tau1 `union` ftv_D D1.
Proof.
unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_D_open_D_wrt_tau_upper : lngen.

Lemma ftv_TS_open_TS_wrt_tau_upper :
forall TS1 tau1,
  ftv_TS (open_TS_wrt_tau TS1 tau1) [<=] ftv_tau tau1 `union` ftv_TS TS1.
Proof.
unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_TS_open_TS_wrt_tau_upper : lngen.

Lemma ftv_G_open_G_wrt_tau_upper :
forall G1 tau1,
  ftv_G (open_G_wrt_tau G1 tau1) [<=] ftv_tau tau1 `union` ftv_G G1.
Proof.
unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_G_open_G_wrt_tau_upper : lngen.

Lemma ftv_H_open_H_wrt_tau_upper :
forall H1 tau1,
  ftv_H (open_H_wrt_tau H1 tau1) [<=] ftv_tau tau1 `union` ftv_H H1.
Proof.
unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_H_open_H_wrt_tau_upper : lngen.

Lemma fv_t_open_t_wrt_t_upper :
forall t1 t2,
  fv_t (open_t_wrt_t t1 t2) [<=] fv_t t2 `union` fv_t t1.
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_t_upper : lngen.

Lemma fv_tmrcd_open_tmrcd_wrt_t_upper :
forall tmrcd1 t1,
  fv_tmrcd (open_tmrcd_wrt_t tmrcd1 t1) [<=] fv_t t1 `union` fv_tmrcd tmrcd1.
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_tmrcd_open_tmrcd_wrt_t_upper : lngen.

Lemma fv_t_open_t_wrt_tau_upper :
forall t1 tau1,
  fv_t (open_t_wrt_tau t1 tau1) [<=] fv_t t1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_tau_upper : lngen.

Lemma fv_tmrcd_open_tmrcd_wrt_tau_upper :
forall tmrcd1 tau1,
  fv_tmrcd (open_tmrcd_wrt_tau tmrcd1 tau1) [<=] fv_tmrcd tmrcd1.
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_tmrcd_open_tmrcd_wrt_tau_upper : lngen.

Lemma ftv_t_open_t_wrt_t_upper :
forall t1 t2,
  ftv_t (open_t_wrt_t t1 t2) [<=] ftv_t t2 `union` ftv_t t1.
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_t_upper : lngen.

Lemma ftv_tmrcd_open_tmrcd_wrt_t_upper :
forall tmrcd1 t1,
  ftv_tmrcd (open_tmrcd_wrt_t tmrcd1 t1) [<=] ftv_t t1 `union` ftv_tmrcd tmrcd1.
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_tmrcd_open_tmrcd_wrt_t_upper : lngen.

Lemma ftv_t_open_t_wrt_tau_upper :
forall t1 tau1,
  ftv_t (open_t_wrt_tau t1 tau1) [<=] ftv_tau tau1 `union` ftv_t t1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_tau_upper : lngen.

Lemma ftv_tmrcd_open_tmrcd_wrt_tau_upper :
forall tmrcd1 tau1,
  ftv_tmrcd (open_tmrcd_wrt_tau tmrcd1 tau1) [<=] ftv_tau tau1 `union` ftv_tmrcd tmrcd1.
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tmrcd_open_tmrcd_wrt_tau_upper : lngen.

Lemma fv_K_open_K_wrt_t_upper :
forall K1 t1,
  fv_K (open_K_wrt_t K1 t1) [<=] fv_t t1 `union` fv_K K1.
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_K_open_K_wrt_t_upper : lngen.

Lemma fv_K_open_K_wrt_tau_upper :
forall K1 tau1,
  fv_K (open_K_wrt_tau K1 tau1) [<=] fv_K K1.
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_K_open_K_wrt_tau_upper : lngen.

Lemma ftv_K_open_K_wrt_t_upper :
forall K1 t1,
  ftv_K (open_K_wrt_t K1 t1) [<=] ftv_t t1 `union` ftv_K K1.
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_K_open_K_wrt_t_upper : lngen.

Lemma ftv_K_open_K_wrt_tau_upper :
forall K1 tau1,
  ftv_K (open_K_wrt_tau K1 tau1) [<=] ftv_tau tau1 `union` ftv_K K1.
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_K_open_K_wrt_tau_upper : lngen.

Lemma fv_Krcd_open_Krcd_wrt_t_upper :
forall Krcd1 t1,
  fv_Krcd (open_Krcd_wrt_t Krcd1 t1) [<=] fv_t t1 `union` fv_Krcd Krcd1.
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_Krcd_open_Krcd_wrt_t_upper : lngen.

Lemma fv_Krcd_open_Krcd_wrt_tau_upper :
forall Krcd1 tau1,
  fv_Krcd (open_Krcd_wrt_tau Krcd1 tau1) [<=] fv_Krcd Krcd1.
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_Krcd_open_Krcd_wrt_tau_upper : lngen.

Lemma ftv_Krcd_open_Krcd_wrt_t_upper :
forall Krcd1 t1,
  ftv_Krcd (open_Krcd_wrt_t Krcd1 t1) [<=] ftv_t t1 `union` ftv_Krcd Krcd1.
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_Krcd_open_Krcd_wrt_t_upper : lngen.

Lemma ftv_Krcd_open_Krcd_wrt_tau_upper :
forall Krcd1 tau1,
  ftv_Krcd (open_Krcd_wrt_tau Krcd1 tau1) [<=] ftv_tau tau1 `union` ftv_Krcd Krcd1.
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_Krcd_open_Krcd_wrt_tau_upper : lngen.

Lemma ftv_Tau_open_Tau_wrt_tau_upper :
forall Tau1 tau1,
  ftv_Tau (open_Tau_wrt_tau Tau1 tau1) [<=] ftv_tau tau1 `union` ftv_Tau Tau1.
Proof.
unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_Tau_open_Tau_wrt_tau_upper : lngen.

Lemma ftv_PI_open_PI_wrt_tau_upper :
forall PI1 tau1,
  ftv_PI (open_PI_wrt_tau PI1 tau1) [<=] ftv_tau tau1 `union` ftv_PI PI1.
Proof.
unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_PI_open_PI_wrt_tau_upper : lngen.

(* begin hide *)

Lemma ftv_tau_tysubst_tau_fresh_ftv_tyrcd_tysubst_tyrcd_fresh_mutual :
(forall tau1 tau2 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  ftv_tau (tysubst_tau tau2 alpha1 tau1) [=] ftv_tau tau1) /\
(forall tyrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1) [=] ftv_tyrcd tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_tau_tysubst_tau_fresh :
forall tau1 tau2 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  ftv_tau (tysubst_tau tau2 alpha1 tau1) [=] ftv_tau tau1.
Proof.
pose proof ftv_tau_tysubst_tau_fresh_ftv_tyrcd_tysubst_tyrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_tysubst_tau_fresh : lngen.
#[export] Hint Rewrite ftv_tau_tysubst_tau_fresh using solve [auto] : lngen.

Lemma ftv_tyrcd_tysubst_tyrcd_fresh :
forall tyrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1) [=] ftv_tyrcd tyrcd1.
Proof.
pose proof ftv_tau_tysubst_tau_fresh_ftv_tyrcd_tysubst_tyrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tyrcd_tysubst_tyrcd_fresh : lngen.
#[export] Hint Rewrite ftv_tyrcd_tysubst_tyrcd_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_D_tysubst_D_fresh_mutual :
(forall D1 tau1 alpha1,
  alpha1 `notin` ftv_D D1 ->
  ftv_D (tysubst_D tau1 alpha1 D1) [=] ftv_D D1).
Proof.
apply_mutual_ind D_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_D_tysubst_D_fresh :
forall D1 tau1 alpha1,
  alpha1 `notin` ftv_D D1 ->
  ftv_D (tysubst_D tau1 alpha1 D1) [=] ftv_D D1.
Proof.
pose proof ftv_D_tysubst_D_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_D_tysubst_D_fresh : lngen.
#[export] Hint Rewrite ftv_D_tysubst_D_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_TS_tysubst_TS_fresh_mutual :
(forall TS1 tau1 alpha1,
  alpha1 `notin` ftv_TS TS1 ->
  ftv_TS (tysubst_TS tau1 alpha1 TS1) [=] ftv_TS TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_TS_tysubst_TS_fresh :
forall TS1 tau1 alpha1,
  alpha1 `notin` ftv_TS TS1 ->
  ftv_TS (tysubst_TS tau1 alpha1 TS1) [=] ftv_TS TS1.
Proof.
pose proof ftv_TS_tysubst_TS_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_TS_tysubst_TS_fresh : lngen.
#[export] Hint Rewrite ftv_TS_tysubst_TS_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_G_tysubst_G_fresh_mutual :
(forall G1 tau1 alpha1,
  alpha1 `notin` ftv_G G1 ->
  ftv_G (tysubst_G tau1 alpha1 G1) [=] ftv_G G1).
Proof.
apply_mutual_ind G_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_G_tysubst_G_fresh :
forall G1 tau1 alpha1,
  alpha1 `notin` ftv_G G1 ->
  ftv_G (tysubst_G tau1 alpha1 G1) [=] ftv_G G1.
Proof.
pose proof ftv_G_tysubst_G_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_G_tysubst_G_fresh : lngen.
#[export] Hint Rewrite ftv_G_tysubst_G_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_H_tysubst_H_fresh_mutual :
(forall H1 tau1 alpha1,
  alpha1 `notin` ftv_H H1 ->
  ftv_H (tysubst_H tau1 alpha1 H1) [=] ftv_H H1).
Proof.
apply_mutual_ind H_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_H_tysubst_H_fresh :
forall H1 tau1 alpha1,
  alpha1 `notin` ftv_H H1 ->
  ftv_H (tysubst_H tau1 alpha1 H1) [=] ftv_H H1.
Proof.
pose proof ftv_H_tysubst_H_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_H_tysubst_H_fresh : lngen.
#[export] Hint Rewrite ftv_H_tysubst_H_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma fv_t_tsubst_t_fresh_fv_tmrcd_tsubst_tmrcd_fresh_mutual :
(forall t1 t2 x1,
  x1 `notin` fv_t t1 ->
  fv_t (tsubst_t t2 x1 t1) [=] fv_t t1) /\
(forall tmrcd1 t1 x1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1) [=] fv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_t_tsubst_t_fresh :
forall t1 t2 x1,
  x1 `notin` fv_t t1 ->
  fv_t (tsubst_t t2 x1 t1) [=] fv_t t1.
Proof.
pose proof fv_t_tsubst_t_fresh_fv_tmrcd_tsubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tsubst_t_fresh : lngen.
#[export] Hint Rewrite fv_t_tsubst_t_fresh using solve [auto] : lngen.

Lemma fv_tmrcd_tsubst_tmrcd_fresh :
forall tmrcd1 t1 x1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1) [=] fv_tmrcd tmrcd1.
Proof.
pose proof fv_t_tsubst_t_fresh_fv_tmrcd_tsubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_tsubst_tmrcd_fresh : lngen.
#[export] Hint Rewrite fv_tmrcd_tsubst_tmrcd_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_t_tsubst_t_fresh_ftv_tmrcd_tsubst_tmrcd_fresh_mutual :
(forall t1 tau1 alpha1,
  fv_t (tysubst_t tau1 alpha1 t1) [=] fv_t t1) /\
(forall tmrcd1 tau1 alpha1,
  fv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1) [=] fv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_t_tsubst_t_fresh :
forall t1 tau1 alpha1,
  fv_t (tysubst_t tau1 alpha1 t1) [=] fv_t t1.
Proof.
pose proof ftv_t_tsubst_t_fresh_ftv_tmrcd_tsubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tsubst_t_fresh : lngen.
#[export] Hint Rewrite ftv_t_tsubst_t_fresh using solve [auto] : lngen.

Lemma ftv_tmrcd_tsubst_tmrcd_fresh :
forall tmrcd1 tau1 alpha1,
  fv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1) [=] fv_tmrcd tmrcd1.
Proof.
pose proof ftv_t_tsubst_t_fresh_ftv_tmrcd_tsubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_tsubst_tmrcd_fresh : lngen.
#[export] Hint Rewrite ftv_tmrcd_tsubst_tmrcd_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_t_tysubst_t_fresh_ftv_tmrcd_tysubst_tmrcd_fresh_mutual :
(forall t1 tau1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  ftv_t (tysubst_t tau1 alpha1 t1) [=] ftv_t t1) /\
(forall tmrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1) [=] ftv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_t_tysubst_t_fresh :
forall t1 tau1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  ftv_t (tysubst_t tau1 alpha1 t1) [=] ftv_t t1.
Proof.
pose proof ftv_t_tysubst_t_fresh_ftv_tmrcd_tysubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tysubst_t_fresh : lngen.
#[export] Hint Rewrite ftv_t_tysubst_t_fresh using solve [auto] : lngen.

Lemma ftv_tmrcd_tysubst_tmrcd_fresh :
forall tmrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1) [=] ftv_tmrcd tmrcd1.
Proof.
pose proof ftv_t_tysubst_t_fresh_ftv_tmrcd_tysubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_tysubst_tmrcd_fresh : lngen.
#[export] Hint Rewrite ftv_tmrcd_tysubst_tmrcd_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma fv_K_tsubst_K_fresh_mutual :
(forall K1 t1 x1,
  x1 `notin` fv_K K1 ->
  fv_K (tsubst_K t1 x1 K1) [=] fv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_K_tsubst_K_fresh :
forall K1 t1 x1,
  x1 `notin` fv_K K1 ->
  fv_K (tsubst_K t1 x1 K1) [=] fv_K K1.
Proof.
pose proof fv_K_tsubst_K_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_tsubst_K_fresh : lngen.
#[export] Hint Rewrite fv_K_tsubst_K_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_K_tsubst_K_fresh_mutual :
(forall K1 tau1 alpha1,
  fv_K (tysubst_K tau1 alpha1 K1) [=] fv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_K_tsubst_K_fresh :
forall K1 tau1 alpha1,
  fv_K (tysubst_K tau1 alpha1 K1) [=] fv_K K1.
Proof.
pose proof ftv_K_tsubst_K_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_tsubst_K_fresh : lngen.
#[export] Hint Rewrite ftv_K_tsubst_K_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_K_tysubst_K_fresh_mutual :
(forall K1 tau1 alpha1,
  alpha1 `notin` ftv_K K1 ->
  ftv_K (tysubst_K tau1 alpha1 K1) [=] ftv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_K_tysubst_K_fresh :
forall K1 tau1 alpha1,
  alpha1 `notin` ftv_K K1 ->
  ftv_K (tysubst_K tau1 alpha1 K1) [=] ftv_K K1.
Proof.
pose proof ftv_K_tysubst_K_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_tysubst_K_fresh : lngen.
#[export] Hint Rewrite ftv_K_tysubst_K_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma fv_Krcd_tsubst_Krcd_fresh_mutual :
(forall Krcd1 t1 x1,
  x1 `notin` fv_Krcd Krcd1 ->
  fv_Krcd (tsubst_Krcd t1 x1 Krcd1) [=] fv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_Krcd_tsubst_Krcd_fresh :
forall Krcd1 t1 x1,
  x1 `notin` fv_Krcd Krcd1 ->
  fv_Krcd (tsubst_Krcd t1 x1 Krcd1) [=] fv_Krcd Krcd1.
Proof.
pose proof fv_Krcd_tsubst_Krcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_tsubst_Krcd_fresh : lngen.
#[export] Hint Rewrite fv_Krcd_tsubst_Krcd_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_Krcd_tsubst_Krcd_fresh_mutual :
(forall Krcd1 tau1 alpha1,
  fv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1) [=] fv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Krcd_tsubst_Krcd_fresh :
forall Krcd1 tau1 alpha1,
  fv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1) [=] fv_Krcd Krcd1.
Proof.
pose proof ftv_Krcd_tsubst_Krcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_tsubst_Krcd_fresh : lngen.
#[export] Hint Rewrite ftv_Krcd_tsubst_Krcd_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_Krcd_tysubst_Krcd_fresh_mutual :
(forall Krcd1 tau1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1) [=] ftv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Krcd_tysubst_Krcd_fresh :
forall Krcd1 tau1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1) [=] ftv_Krcd Krcd1.
Proof.
pose proof ftv_Krcd_tysubst_Krcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_tysubst_Krcd_fresh : lngen.
#[export] Hint Rewrite ftv_Krcd_tysubst_Krcd_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_Tau_tysubst_Tau_fresh_mutual :
(forall Tau1 tau1 alpha1,
  alpha1 `notin` ftv_Tau Tau1 ->
  ftv_Tau (tysubst_Tau tau1 alpha1 Tau1) [=] ftv_Tau Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Tau_tysubst_Tau_fresh :
forall Tau1 tau1 alpha1,
  alpha1 `notin` ftv_Tau Tau1 ->
  ftv_Tau (tysubst_Tau tau1 alpha1 Tau1) [=] ftv_Tau Tau1.
Proof.
pose proof ftv_Tau_tysubst_Tau_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Tau_tysubst_Tau_fresh : lngen.
#[export] Hint Rewrite ftv_Tau_tysubst_Tau_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_PI_tysubst_PI_fresh_mutual :
(forall PI1 tau1 alpha1,
  alpha1 `notin` ftv_PI PI1 ->
  ftv_PI (tysubst_PI tau1 alpha1 PI1) [=] ftv_PI PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_PI_tysubst_PI_fresh :
forall PI1 tau1 alpha1,
  alpha1 `notin` ftv_PI PI1 ->
  ftv_PI (tysubst_PI tau1 alpha1 PI1) [=] ftv_PI PI1.
Proof.
pose proof ftv_PI_tysubst_PI_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_PI_tysubst_PI_fresh : lngen.
#[export] Hint Rewrite ftv_PI_tysubst_PI_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_tau_tysubst_tau_lower_ftv_tyrcd_tysubst_tyrcd_lower_mutual :
(forall tau1 tau2 alpha1,
  remove alpha1 (ftv_tau tau1) [<=] ftv_tau (tysubst_tau tau2 alpha1 tau1)) /\
(forall tyrcd1 tau1 alpha1,
  remove alpha1 (ftv_tyrcd tyrcd1) [<=] ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_tau_tysubst_tau_lower :
forall tau1 tau2 alpha1,
  remove alpha1 (ftv_tau tau1) [<=] ftv_tau (tysubst_tau tau2 alpha1 tau1).
Proof.
pose proof ftv_tau_tysubst_tau_lower_ftv_tyrcd_tysubst_tyrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_tysubst_tau_lower : lngen.

Lemma ftv_tyrcd_tysubst_tyrcd_lower :
forall tyrcd1 tau1 alpha1,
  remove alpha1 (ftv_tyrcd tyrcd1) [<=] ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
pose proof ftv_tau_tysubst_tau_lower_ftv_tyrcd_tysubst_tyrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tyrcd_tysubst_tyrcd_lower : lngen.

(* begin hide *)

Lemma ftv_D_tysubst_D_lower_mutual :
(forall D1 tau1 alpha1,
  remove alpha1 (ftv_D D1) [<=] ftv_D (tysubst_D tau1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_D_tysubst_D_lower :
forall D1 tau1 alpha1,
  remove alpha1 (ftv_D D1) [<=] ftv_D (tysubst_D tau1 alpha1 D1).
Proof.
pose proof ftv_D_tysubst_D_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_D_tysubst_D_lower : lngen.

(* begin hide *)

Lemma ftv_TS_tysubst_TS_lower_mutual :
(forall TS1 tau1 alpha1,
  remove alpha1 (ftv_TS TS1) [<=] ftv_TS (tysubst_TS tau1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_TS_tysubst_TS_lower :
forall TS1 tau1 alpha1,
  remove alpha1 (ftv_TS TS1) [<=] ftv_TS (tysubst_TS tau1 alpha1 TS1).
Proof.
pose proof ftv_TS_tysubst_TS_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_TS_tysubst_TS_lower : lngen.

(* begin hide *)

Lemma ftv_G_tysubst_G_lower_mutual :
(forall G1 tau1 alpha1,
  remove alpha1 (ftv_G G1) [<=] ftv_G (tysubst_G tau1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_G_tysubst_G_lower :
forall G1 tau1 alpha1,
  remove alpha1 (ftv_G G1) [<=] ftv_G (tysubst_G tau1 alpha1 G1).
Proof.
pose proof ftv_G_tysubst_G_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_G_tysubst_G_lower : lngen.

(* begin hide *)

Lemma ftv_H_tysubst_H_lower_mutual :
(forall H1 tau1 alpha1,
  remove alpha1 (ftv_H H1) [<=] ftv_H (tysubst_H tau1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_H_tysubst_H_lower :
forall H1 tau1 alpha1,
  remove alpha1 (ftv_H H1) [<=] ftv_H (tysubst_H tau1 alpha1 H1).
Proof.
pose proof ftv_H_tysubst_H_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_H_tysubst_H_lower : lngen.

(* begin hide *)

Lemma fv_t_tsubst_t_lower_fv_tmrcd_tsubst_tmrcd_lower_mutual :
(forall t1 t2 x1,
  remove x1 (fv_t t1) [<=] fv_t (tsubst_t t2 x1 t1)) /\
(forall tmrcd1 t1 x1,
  remove x1 (fv_tmrcd tmrcd1) [<=] fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_t_tsubst_t_lower :
forall t1 t2 x1,
  remove x1 (fv_t t1) [<=] fv_t (tsubst_t t2 x1 t1).
Proof.
pose proof fv_t_tsubst_t_lower_fv_tmrcd_tsubst_tmrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tsubst_t_lower : lngen.

Lemma fv_tmrcd_tsubst_tmrcd_lower :
forall tmrcd1 t1 x1,
  remove x1 (fv_tmrcd tmrcd1) [<=] fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof fv_t_tsubst_t_lower_fv_tmrcd_tsubst_tmrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_tsubst_tmrcd_lower : lngen.

(* begin hide *)

Lemma fv_t_tysubst_t_lower_fv_tmrcd_tysubst_tmrcd_lower_mutual :
(forall t1 tau1 alpha1,
  fv_t t1 [<=] fv_t (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1,
  fv_tmrcd tmrcd1 [<=] fv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_t_tysubst_t_lower :
forall t1 tau1 alpha1,
  fv_t t1 [<=] fv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof fv_t_tysubst_t_lower_fv_tmrcd_tysubst_tmrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tysubst_t_lower : lngen.

Lemma fv_tmrcd_tysubst_tmrcd_lower :
forall tmrcd1 tau1 alpha1,
  fv_tmrcd tmrcd1 [<=] fv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof fv_t_tysubst_t_lower_fv_tmrcd_tysubst_tmrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_tysubst_tmrcd_lower : lngen.

(* begin hide *)

Lemma ftv_t_tsubst_t_lower_ftv_tmrcd_tsubst_tmrcd_lower_mutual :
(forall t1 t2 x1,
  ftv_t t1 [<=] ftv_t (tsubst_t t2 x1 t1)) /\
(forall tmrcd1 t1 x1,
  ftv_tmrcd tmrcd1 [<=] ftv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_t_tsubst_t_lower :
forall t1 t2 x1,
  ftv_t t1 [<=] ftv_t (tsubst_t t2 x1 t1).
Proof.
pose proof ftv_t_tsubst_t_lower_ftv_tmrcd_tsubst_tmrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tsubst_t_lower : lngen.

Lemma ftv_tmrcd_tsubst_tmrcd_lower :
forall tmrcd1 t1 x1,
  ftv_tmrcd tmrcd1 [<=] ftv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof ftv_t_tsubst_t_lower_ftv_tmrcd_tsubst_tmrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_tsubst_tmrcd_lower : lngen.

(* begin hide *)

Lemma ftv_t_tysubst_t_lower_ftv_tmrcd_tysubst_tmrcd_lower_mutual :
(forall t1 tau1 alpha1,
  remove alpha1 (ftv_t t1) [<=] ftv_t (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1,
  remove alpha1 (ftv_tmrcd tmrcd1) [<=] ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_t_tysubst_t_lower :
forall t1 tau1 alpha1,
  remove alpha1 (ftv_t t1) [<=] ftv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof ftv_t_tysubst_t_lower_ftv_tmrcd_tysubst_tmrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tysubst_t_lower : lngen.

Lemma ftv_tmrcd_tysubst_tmrcd_lower :
forall tmrcd1 tau1 alpha1,
  remove alpha1 (ftv_tmrcd tmrcd1) [<=] ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof ftv_t_tysubst_t_lower_ftv_tmrcd_tysubst_tmrcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_tysubst_tmrcd_lower : lngen.

(* begin hide *)

Lemma fv_K_tsubst_K_lower_mutual :
(forall K1 t1 x1,
  remove x1 (fv_K K1) [<=] fv_K (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_K_tsubst_K_lower :
forall K1 t1 x1,
  remove x1 (fv_K K1) [<=] fv_K (tsubst_K t1 x1 K1).
Proof.
pose proof fv_K_tsubst_K_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_tsubst_K_lower : lngen.

(* begin hide *)

Lemma fv_K_tysubst_K_lower_mutual :
(forall K1 tau1 alpha1,
  fv_K K1 [<=] fv_K (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_K_tysubst_K_lower :
forall K1 tau1 alpha1,
  fv_K K1 [<=] fv_K (tysubst_K tau1 alpha1 K1).
Proof.
pose proof fv_K_tysubst_K_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_tysubst_K_lower : lngen.

(* begin hide *)

Lemma ftv_K_tsubst_K_lower_mutual :
(forall K1 t1 x1,
  ftv_K K1 [<=] ftv_K (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_K_tsubst_K_lower :
forall K1 t1 x1,
  ftv_K K1 [<=] ftv_K (tsubst_K t1 x1 K1).
Proof.
pose proof ftv_K_tsubst_K_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_tsubst_K_lower : lngen.

(* begin hide *)

Lemma ftv_K_tysubst_K_lower_mutual :
(forall K1 tau1 alpha1,
  remove alpha1 (ftv_K K1) [<=] ftv_K (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_K_tysubst_K_lower :
forall K1 tau1 alpha1,
  remove alpha1 (ftv_K K1) [<=] ftv_K (tysubst_K tau1 alpha1 K1).
Proof.
pose proof ftv_K_tysubst_K_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_tysubst_K_lower : lngen.

(* begin hide *)

Lemma fv_Krcd_tsubst_Krcd_lower_mutual :
(forall Krcd1 t1 x1,
  remove x1 (fv_Krcd Krcd1) [<=] fv_Krcd (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_Krcd_tsubst_Krcd_lower :
forall Krcd1 t1 x1,
  remove x1 (fv_Krcd Krcd1) [<=] fv_Krcd (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof fv_Krcd_tsubst_Krcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_tsubst_Krcd_lower : lngen.

(* begin hide *)

Lemma fv_Krcd_tysubst_Krcd_lower_mutual :
(forall Krcd1 tau1 alpha1,
  fv_Krcd Krcd1 [<=] fv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_Krcd_tysubst_Krcd_lower :
forall Krcd1 tau1 alpha1,
  fv_Krcd Krcd1 [<=] fv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof fv_Krcd_tysubst_Krcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_tysubst_Krcd_lower : lngen.

(* begin hide *)

Lemma ftv_Krcd_tsubst_Krcd_lower_mutual :
(forall Krcd1 t1 x1,
  ftv_Krcd Krcd1 [<=] ftv_Krcd (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Krcd_tsubst_Krcd_lower :
forall Krcd1 t1 x1,
  ftv_Krcd Krcd1 [<=] ftv_Krcd (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof ftv_Krcd_tsubst_Krcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_tsubst_Krcd_lower : lngen.

(* begin hide *)

Lemma ftv_Krcd_tysubst_Krcd_lower_mutual :
(forall Krcd1 tau1 alpha1,
  remove alpha1 (ftv_Krcd Krcd1) [<=] ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Krcd_tysubst_Krcd_lower :
forall Krcd1 tau1 alpha1,
  remove alpha1 (ftv_Krcd Krcd1) [<=] ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof ftv_Krcd_tysubst_Krcd_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_tysubst_Krcd_lower : lngen.

(* begin hide *)

Lemma ftv_Tau_tysubst_Tau_lower_mutual :
(forall Tau1 tau1 alpha1,
  remove alpha1 (ftv_Tau Tau1) [<=] ftv_Tau (tysubst_Tau tau1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Tau_tysubst_Tau_lower :
forall Tau1 tau1 alpha1,
  remove alpha1 (ftv_Tau Tau1) [<=] ftv_Tau (tysubst_Tau tau1 alpha1 Tau1).
Proof.
pose proof ftv_Tau_tysubst_Tau_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Tau_tysubst_Tau_lower : lngen.

(* begin hide *)

Lemma ftv_PI_tysubst_PI_lower_mutual :
(forall PI1 tau1 alpha1,
  remove alpha1 (ftv_PI PI1) [<=] ftv_PI (tysubst_PI tau1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_PI_tysubst_PI_lower :
forall PI1 tau1 alpha1,
  remove alpha1 (ftv_PI PI1) [<=] ftv_PI (tysubst_PI tau1 alpha1 PI1).
Proof.
pose proof ftv_PI_tysubst_PI_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_PI_tysubst_PI_lower : lngen.

(* begin hide *)

Lemma ftv_tau_tysubst_tau_notin_ftv_tyrcd_tysubst_tyrcd_notin_mutual :
(forall tau1 tau2 alpha1 alpha2,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 `notin` ftv_tau (tysubst_tau tau2 alpha1 tau1)) /\
(forall tyrcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_tyrcd tyrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_tau_tysubst_tau_notin :
forall tau1 tau2 alpha1 alpha2,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 `notin` ftv_tau (tysubst_tau tau2 alpha1 tau1).
Proof.
pose proof ftv_tau_tysubst_tau_notin_ftv_tyrcd_tysubst_tyrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_tysubst_tau_notin : lngen.

Lemma ftv_tyrcd_tysubst_tyrcd_notin :
forall tyrcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_tyrcd tyrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
pose proof ftv_tau_tysubst_tau_notin_ftv_tyrcd_tysubst_tyrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tyrcd_tysubst_tyrcd_notin : lngen.

(* begin hide *)

Lemma ftv_D_tysubst_D_notin_mutual :
(forall D1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_D D1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_D (tysubst_D tau1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_D_tysubst_D_notin :
forall D1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_D D1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_D (tysubst_D tau1 alpha1 D1).
Proof.
pose proof ftv_D_tysubst_D_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_D_tysubst_D_notin : lngen.

(* begin hide *)

Lemma ftv_TS_tysubst_TS_notin_mutual :
(forall TS1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_TS TS1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_TS (tysubst_TS tau1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_TS_tysubst_TS_notin :
forall TS1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_TS TS1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_TS (tysubst_TS tau1 alpha1 TS1).
Proof.
pose proof ftv_TS_tysubst_TS_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_TS_tysubst_TS_notin : lngen.

(* begin hide *)

Lemma ftv_G_tysubst_G_notin_mutual :
(forall G1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_G G1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_G (tysubst_G tau1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_G_tysubst_G_notin :
forall G1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_G G1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_G (tysubst_G tau1 alpha1 G1).
Proof.
pose proof ftv_G_tysubst_G_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_G_tysubst_G_notin : lngen.

(* begin hide *)

Lemma ftv_H_tysubst_H_notin_mutual :
(forall H1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_H H1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_H (tysubst_H tau1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_H_tysubst_H_notin :
forall H1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_H H1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_H (tysubst_H tau1 alpha1 H1).
Proof.
pose proof ftv_H_tysubst_H_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_H_tysubst_H_notin : lngen.

(* begin hide *)

Lemma fv_t_tsubst_t_notin_fv_tmrcd_tsubst_tmrcd_notin_mutual :
(forall t1 t2 x1 x2,
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_t t2 ->
  x2 `notin` fv_t (tsubst_t t2 x1 t1)) /\
(forall tmrcd1 t1 x1 x2,
  x2 `notin` fv_tmrcd tmrcd1 ->
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_t_tsubst_t_notin :
forall t1 t2 x1 x2,
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_t t2 ->
  x2 `notin` fv_t (tsubst_t t2 x1 t1).
Proof.
pose proof fv_t_tsubst_t_notin_fv_tmrcd_tsubst_tmrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tsubst_t_notin : lngen.

Lemma fv_tmrcd_tsubst_tmrcd_notin :
forall tmrcd1 t1 x1 x2,
  x2 `notin` fv_tmrcd tmrcd1 ->
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof fv_t_tsubst_t_notin_fv_tmrcd_tsubst_tmrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_tsubst_tmrcd_notin : lngen.

(* begin hide *)

Lemma fv_t_tysubst_t_notin_fv_tmrcd_tysubst_tmrcd_notin_mutual :
(forall t1 tau1 alpha1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1 x1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  x1 `notin` fv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_t_tysubst_t_notin :
forall t1 tau1 alpha1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof fv_t_tysubst_t_notin_fv_tmrcd_tysubst_tmrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tysubst_t_notin : lngen.

Lemma fv_tmrcd_tysubst_tmrcd_notin :
forall tmrcd1 tau1 alpha1 x1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  x1 `notin` fv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof fv_t_tysubst_t_notin_fv_tmrcd_tysubst_tmrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_tysubst_tmrcd_notin : lngen.

(* begin hide *)

Lemma ftv_t_tsubst_t_notin_ftv_tmrcd_tsubst_tmrcd_notin_mutual :
(forall t1 t2 x1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t (tsubst_t t2 x1 t1)) /\
(forall tmrcd1 t1 x1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_t_tsubst_t_notin :
forall t1 t2 x1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t (tsubst_t t2 x1 t1).
Proof.
pose proof ftv_t_tsubst_t_notin_ftv_tmrcd_tsubst_tmrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tsubst_t_notin : lngen.

Lemma ftv_tmrcd_tsubst_tmrcd_notin :
forall tmrcd1 t1 x1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof ftv_t_tsubst_t_notin_ftv_tmrcd_tsubst_tmrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_tsubst_tmrcd_notin : lngen.

(* begin hide *)

Lemma ftv_t_tysubst_t_notin_ftv_tmrcd_tysubst_tmrcd_notin_mutual :
(forall t1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_t t1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_t (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_tmrcd tmrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_t_tysubst_t_notin :
forall t1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_t t1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof ftv_t_tysubst_t_notin_ftv_tmrcd_tysubst_tmrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tysubst_t_notin : lngen.

Lemma ftv_tmrcd_tysubst_tmrcd_notin :
forall tmrcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_tmrcd tmrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof ftv_t_tysubst_t_notin_ftv_tmrcd_tysubst_tmrcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_tysubst_tmrcd_notin : lngen.

(* begin hide *)

Lemma fv_K_tsubst_K_notin_mutual :
(forall K1 t1 x1 x2,
  x2 `notin` fv_K K1 ->
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_K (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_K_tsubst_K_notin :
forall K1 t1 x1 x2,
  x2 `notin` fv_K K1 ->
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_K (tsubst_K t1 x1 K1).
Proof.
pose proof fv_K_tsubst_K_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_tsubst_K_notin : lngen.

(* begin hide *)

Lemma fv_K_tysubst_K_notin_mutual :
(forall K1 tau1 alpha1 x1,
  x1 `notin` fv_K K1 ->
  x1 `notin` fv_K (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_K_tysubst_K_notin :
forall K1 tau1 alpha1 x1,
  x1 `notin` fv_K K1 ->
  x1 `notin` fv_K (tysubst_K tau1 alpha1 K1).
Proof.
pose proof fv_K_tysubst_K_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_tysubst_K_notin : lngen.

(* begin hide *)

Lemma ftv_K_tsubst_K_notin_mutual :
(forall K1 t1 x1 alpha1,
  alpha1 `notin` ftv_K K1 ->
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_K (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_K_tsubst_K_notin :
forall K1 t1 x1 alpha1,
  alpha1 `notin` ftv_K K1 ->
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_K (tsubst_K t1 x1 K1).
Proof.
pose proof ftv_K_tsubst_K_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_tsubst_K_notin : lngen.

(* begin hide *)

Lemma ftv_K_tysubst_K_notin_mutual :
(forall K1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_K K1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_K (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_K_tysubst_K_notin :
forall K1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_K K1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_K (tysubst_K tau1 alpha1 K1).
Proof.
pose proof ftv_K_tysubst_K_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_tysubst_K_notin : lngen.

(* begin hide *)

Lemma fv_Krcd_tsubst_Krcd_notin_mutual :
(forall Krcd1 t1 x1 x2,
  x2 `notin` fv_Krcd Krcd1 ->
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_Krcd (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_Krcd_tsubst_Krcd_notin :
forall Krcd1 t1 x1 x2,
  x2 `notin` fv_Krcd Krcd1 ->
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_Krcd (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof fv_Krcd_tsubst_Krcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_tsubst_Krcd_notin : lngen.

(* begin hide *)

Lemma fv_Krcd_tysubst_Krcd_notin_mutual :
(forall Krcd1 tau1 alpha1 x1,
  x1 `notin` fv_Krcd Krcd1 ->
  x1 `notin` fv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_Krcd_tysubst_Krcd_notin :
forall Krcd1 tau1 alpha1 x1,
  x1 `notin` fv_Krcd Krcd1 ->
  x1 `notin` fv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof fv_Krcd_tysubst_Krcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_tysubst_Krcd_notin : lngen.

(* begin hide *)

Lemma ftv_Krcd_tsubst_Krcd_notin_mutual :
(forall Krcd1 t1 x1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_Krcd (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Krcd_tsubst_Krcd_notin :
forall Krcd1 t1 x1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_Krcd (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof ftv_Krcd_tsubst_Krcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_tsubst_Krcd_notin : lngen.

(* begin hide *)

Lemma ftv_Krcd_tysubst_Krcd_notin_mutual :
(forall Krcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_Krcd Krcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Krcd_tysubst_Krcd_notin :
forall Krcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_Krcd Krcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof ftv_Krcd_tysubst_Krcd_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_tysubst_Krcd_notin : lngen.

(* begin hide *)

Lemma ftv_Tau_tysubst_Tau_notin_mutual :
(forall Tau1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_Tau Tau1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_Tau (tysubst_Tau tau1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Tau_tysubst_Tau_notin :
forall Tau1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_Tau Tau1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_Tau (tysubst_Tau tau1 alpha1 Tau1).
Proof.
pose proof ftv_Tau_tysubst_Tau_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Tau_tysubst_Tau_notin : lngen.

(* begin hide *)

Lemma ftv_PI_tysubst_PI_notin_mutual :
(forall PI1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_PI PI1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_PI (tysubst_PI tau1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_PI_tysubst_PI_notin :
forall PI1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_PI PI1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_PI (tysubst_PI tau1 alpha1 PI1).
Proof.
pose proof ftv_PI_tysubst_PI_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_PI_tysubst_PI_notin : lngen.

(* begin hide *)

Lemma ftv_tau_tysubst_tau_upper_ftv_tyrcd_tysubst_tyrcd_upper_mutual :
(forall tau1 tau2 alpha1,
  ftv_tau (tysubst_tau tau2 alpha1 tau1) [<=] ftv_tau tau2 `union` remove alpha1 (ftv_tau tau1)) /\
(forall tyrcd1 tau1 alpha1,
  ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_tyrcd tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_tau_tysubst_tau_upper :
forall tau1 tau2 alpha1,
  ftv_tau (tysubst_tau tau2 alpha1 tau1) [<=] ftv_tau tau2 `union` remove alpha1 (ftv_tau tau1).
Proof.
pose proof ftv_tau_tysubst_tau_upper_ftv_tyrcd_tysubst_tyrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_tysubst_tau_upper : lngen.

Lemma ftv_tyrcd_tysubst_tyrcd_upper :
forall tyrcd1 tau1 alpha1,
  ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_tyrcd tyrcd1).
Proof.
pose proof ftv_tau_tysubst_tau_upper_ftv_tyrcd_tysubst_tyrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tyrcd_tysubst_tyrcd_upper : lngen.

(* begin hide *)

Lemma ftv_D_tysubst_D_upper_mutual :
(forall D1 tau1 alpha1,
  ftv_D (tysubst_D tau1 alpha1 D1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_D D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_D_tysubst_D_upper :
forall D1 tau1 alpha1,
  ftv_D (tysubst_D tau1 alpha1 D1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_D D1).
Proof.
pose proof ftv_D_tysubst_D_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_D_tysubst_D_upper : lngen.

(* begin hide *)

Lemma ftv_TS_tysubst_TS_upper_mutual :
(forall TS1 tau1 alpha1,
  ftv_TS (tysubst_TS tau1 alpha1 TS1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_TS TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_TS_tysubst_TS_upper :
forall TS1 tau1 alpha1,
  ftv_TS (tysubst_TS tau1 alpha1 TS1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_TS TS1).
Proof.
pose proof ftv_TS_tysubst_TS_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_TS_tysubst_TS_upper : lngen.

(* begin hide *)

Lemma ftv_G_tysubst_G_upper_mutual :
(forall G1 tau1 alpha1,
  ftv_G (tysubst_G tau1 alpha1 G1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_G G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_G_tysubst_G_upper :
forall G1 tau1 alpha1,
  ftv_G (tysubst_G tau1 alpha1 G1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_G G1).
Proof.
pose proof ftv_G_tysubst_G_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_G_tysubst_G_upper : lngen.

(* begin hide *)

Lemma ftv_H_tysubst_H_upper_mutual :
(forall H1 tau1 alpha1,
  ftv_H (tysubst_H tau1 alpha1 H1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_H H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_H_tysubst_H_upper :
forall H1 tau1 alpha1,
  ftv_H (tysubst_H tau1 alpha1 H1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_H H1).
Proof.
pose proof ftv_H_tysubst_H_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_H_tysubst_H_upper : lngen.

(* begin hide *)

Lemma fv_t_tsubst_t_upper_fv_tmrcd_tsubst_tmrcd_upper_mutual :
(forall t1 t2 x1,
  fv_t (tsubst_t t2 x1 t1) [<=] fv_t t2 `union` remove x1 (fv_t t1)) /\
(forall tmrcd1 t1 x1,
  fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1) [<=] fv_t t1 `union` remove x1 (fv_tmrcd tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_t_tsubst_t_upper :
forall t1 t2 x1,
  fv_t (tsubst_t t2 x1 t1) [<=] fv_t t2 `union` remove x1 (fv_t t1).
Proof.
pose proof fv_t_tsubst_t_upper_fv_tmrcd_tsubst_tmrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tsubst_t_upper : lngen.

Lemma fv_tmrcd_tsubst_tmrcd_upper :
forall tmrcd1 t1 x1,
  fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1) [<=] fv_t t1 `union` remove x1 (fv_tmrcd tmrcd1).
Proof.
pose proof fv_t_tsubst_t_upper_fv_tmrcd_tsubst_tmrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_tsubst_tmrcd_upper : lngen.

(* begin hide *)

Lemma fv_t_tysubst_t_upper_fv_tmrcd_tysubst_tmrcd_upper_mutual :
(forall t1 tau1 alpha1,
  fv_t (tysubst_t tau1 alpha1 t1) [<=] fv_t t1) /\
(forall tmrcd1 tau1 alpha1,
  fv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1) [<=] fv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_t_tysubst_t_upper :
forall t1 tau1 alpha1,
  fv_t (tysubst_t tau1 alpha1 t1) [<=] fv_t t1.
Proof.
pose proof fv_t_tysubst_t_upper_fv_tmrcd_tysubst_tmrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tysubst_t_upper : lngen.

Lemma fv_tmrcd_tysubst_tmrcd_upper :
forall tmrcd1 tau1 alpha1,
  fv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1) [<=] fv_tmrcd tmrcd1.
Proof.
pose proof fv_t_tysubst_t_upper_fv_tmrcd_tysubst_tmrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_tmrcd_tysubst_tmrcd_upper : lngen.

(* begin hide *)

Lemma ftv_t_tsubst_t_upper_ftv_tmrcd_tsubst_tmrcd_upper_mutual :
(forall t1 t2 x1,
  ftv_t (tsubst_t t2 x1 t1) [<=] ftv_t t2 `union` ftv_t t1) /\
(forall tmrcd1 t1 x1,
  ftv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1) [<=] ftv_t t1 `union` ftv_tmrcd tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_t_tsubst_t_upper :
forall t1 t2 x1,
  ftv_t (tsubst_t t2 x1 t1) [<=] ftv_t t2 `union` ftv_t t1.
Proof.
pose proof ftv_t_tsubst_t_upper_ftv_tmrcd_tsubst_tmrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tsubst_t_upper : lngen.

Lemma ftv_tmrcd_tsubst_tmrcd_upper :
forall tmrcd1 t1 x1,
  ftv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1) [<=] ftv_t t1 `union` ftv_tmrcd tmrcd1.
Proof.
pose proof ftv_t_tsubst_t_upper_ftv_tmrcd_tsubst_tmrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_tsubst_tmrcd_upper : lngen.

(* begin hide *)

Lemma ftv_t_tysubst_t_upper_ftv_tmrcd_tysubst_tmrcd_upper_mutual :
(forall t1 tau1 alpha1,
  ftv_t (tysubst_t tau1 alpha1 t1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_t t1)) /\
(forall tmrcd1 tau1 alpha1,
  ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_tmrcd tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_t_tysubst_t_upper :
forall t1 tau1 alpha1,
  ftv_t (tysubst_t tau1 alpha1 t1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_t t1).
Proof.
pose proof ftv_t_tysubst_t_upper_ftv_tmrcd_tysubst_tmrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tysubst_t_upper : lngen.

Lemma ftv_tmrcd_tysubst_tmrcd_upper :
forall tmrcd1 tau1 alpha1,
  ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_tmrcd tmrcd1).
Proof.
pose proof ftv_t_tysubst_t_upper_ftv_tmrcd_tysubst_tmrcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tmrcd_tysubst_tmrcd_upper : lngen.

(* begin hide *)

Lemma fv_K_tsubst_K_upper_mutual :
(forall K1 t1 x1,
  fv_K (tsubst_K t1 x1 K1) [<=] fv_t t1 `union` remove x1 (fv_K K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_K_tsubst_K_upper :
forall K1 t1 x1,
  fv_K (tsubst_K t1 x1 K1) [<=] fv_t t1 `union` remove x1 (fv_K K1).
Proof.
pose proof fv_K_tsubst_K_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_tsubst_K_upper : lngen.

(* begin hide *)

Lemma fv_K_tysubst_K_upper_mutual :
(forall K1 tau1 alpha1,
  fv_K (tysubst_K tau1 alpha1 K1) [<=] fv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_K_tysubst_K_upper :
forall K1 tau1 alpha1,
  fv_K (tysubst_K tau1 alpha1 K1) [<=] fv_K K1.
Proof.
pose proof fv_K_tysubst_K_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_K_tysubst_K_upper : lngen.

(* begin hide *)

Lemma ftv_K_tsubst_K_upper_mutual :
(forall K1 t1 x1,
  ftv_K (tsubst_K t1 x1 K1) [<=] ftv_t t1 `union` ftv_K K1).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_K_tsubst_K_upper :
forall K1 t1 x1,
  ftv_K (tsubst_K t1 x1 K1) [<=] ftv_t t1 `union` ftv_K K1.
Proof.
pose proof ftv_K_tsubst_K_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_tsubst_K_upper : lngen.

(* begin hide *)

Lemma ftv_K_tysubst_K_upper_mutual :
(forall K1 tau1 alpha1,
  ftv_K (tysubst_K tau1 alpha1 K1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_K K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_K_tysubst_K_upper :
forall K1 tau1 alpha1,
  ftv_K (tysubst_K tau1 alpha1 K1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_K K1).
Proof.
pose proof ftv_K_tysubst_K_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_K_tysubst_K_upper : lngen.

(* begin hide *)

Lemma fv_Krcd_tsubst_Krcd_upper_mutual :
(forall Krcd1 t1 x1,
  fv_Krcd (tsubst_Krcd t1 x1 Krcd1) [<=] fv_t t1 `union` remove x1 (fv_Krcd Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_Krcd_tsubst_Krcd_upper :
forall Krcd1 t1 x1,
  fv_Krcd (tsubst_Krcd t1 x1 Krcd1) [<=] fv_t t1 `union` remove x1 (fv_Krcd Krcd1).
Proof.
pose proof fv_Krcd_tsubst_Krcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_tsubst_Krcd_upper : lngen.

(* begin hide *)

Lemma fv_Krcd_tysubst_Krcd_upper_mutual :
(forall Krcd1 tau1 alpha1,
  fv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1) [<=] fv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_Krcd_tysubst_Krcd_upper :
forall Krcd1 tau1 alpha1,
  fv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1) [<=] fv_Krcd Krcd1.
Proof.
pose proof fv_Krcd_tysubst_Krcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_Krcd_tysubst_Krcd_upper : lngen.

(* begin hide *)

Lemma ftv_Krcd_tsubst_Krcd_upper_mutual :
(forall Krcd1 t1 x1,
  ftv_Krcd (tsubst_Krcd t1 x1 Krcd1) [<=] ftv_t t1 `union` ftv_Krcd Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Krcd_tsubst_Krcd_upper :
forall Krcd1 t1 x1,
  ftv_Krcd (tsubst_Krcd t1 x1 Krcd1) [<=] ftv_t t1 `union` ftv_Krcd Krcd1.
Proof.
pose proof ftv_Krcd_tsubst_Krcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_tsubst_Krcd_upper : lngen.

(* begin hide *)

Lemma ftv_Krcd_tysubst_Krcd_upper_mutual :
(forall Krcd1 tau1 alpha1,
  ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_Krcd Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Krcd_tysubst_Krcd_upper :
forall Krcd1 tau1 alpha1,
  ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_Krcd Krcd1).
Proof.
pose proof ftv_Krcd_tysubst_Krcd_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Krcd_tysubst_Krcd_upper : lngen.

(* begin hide *)

Lemma ftv_Tau_tysubst_Tau_upper_mutual :
(forall Tau1 tau1 alpha1,
  ftv_Tau (tysubst_Tau tau1 alpha1 Tau1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_Tau Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_Tau_tysubst_Tau_upper :
forall Tau1 tau1 alpha1,
  ftv_Tau (tysubst_Tau tau1 alpha1 Tau1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_Tau Tau1).
Proof.
pose proof ftv_Tau_tysubst_Tau_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_Tau_tysubst_Tau_upper : lngen.

(* begin hide *)

Lemma ftv_PI_tysubst_PI_upper_mutual :
(forall PI1 tau1 alpha1,
  ftv_PI (tysubst_PI tau1 alpha1 PI1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_PI PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_PI_tysubst_PI_upper :
forall PI1 tau1 alpha1,
  ftv_PI (tysubst_PI tau1 alpha1 PI1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_PI PI1).
Proof.
pose proof ftv_PI_tysubst_PI_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_PI_tysubst_PI_upper : lngen.

(* *********************************************************************** *)
(** * Theorems about [subst] *)

Ltac default_auto ::= auto with lngen brute_force; tauto.
Ltac default_autorewrite ::= autorewrite with lngen.

(* begin hide *)

Lemma tysubst_tau_close_tau_wrt_tau_rec_tysubst_tyrcd_close_tyrcd_wrt_tau_rec_mutual :
(forall tau2 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tau tau1 alpha1 (close_tau_wrt_tau_rec n1 alpha2 tau2) = close_tau_wrt_tau_rec n1 alpha2 (tysubst_tau tau1 alpha1 tau2)) /\
(forall tyrcd1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tyrcd tau1 alpha1 (close_tyrcd_wrt_tau_rec n1 alpha2 tyrcd1) = close_tyrcd_wrt_tau_rec n1 alpha2 (tysubst_tyrcd tau1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_close_tau_wrt_tau_rec :
forall tau2 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tau tau1 alpha1 (close_tau_wrt_tau_rec n1 alpha2 tau2) = close_tau_wrt_tau_rec n1 alpha2 (tysubst_tau tau1 alpha1 tau2).
Proof.
pose proof tysubst_tau_close_tau_wrt_tau_rec_tysubst_tyrcd_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_close_tau_wrt_tau_rec : lngen.

Lemma tysubst_tyrcd_close_tyrcd_wrt_tau_rec :
forall tyrcd1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tyrcd tau1 alpha1 (close_tyrcd_wrt_tau_rec n1 alpha2 tyrcd1) = close_tyrcd_wrt_tau_rec n1 alpha2 (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
pose proof tysubst_tau_close_tau_wrt_tau_rec_tysubst_tyrcd_close_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_close_tyrcd_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_D_close_D_wrt_tau_rec_mutual :
(forall D1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_D tau1 alpha1 (close_D_wrt_tau_rec n1 alpha2 D1) = close_D_wrt_tau_rec n1 alpha2 (tysubst_D tau1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_D_close_D_wrt_tau_rec :
forall D1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_D tau1 alpha1 (close_D_wrt_tau_rec n1 alpha2 D1) = close_D_wrt_tau_rec n1 alpha2 (tysubst_D tau1 alpha1 D1).
Proof.
pose proof tysubst_D_close_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_close_D_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_TS_close_TS_wrt_tau_rec_mutual :
(forall TS1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_TS tau1 alpha1 (close_TS_wrt_tau_rec n1 alpha2 TS1) = close_TS_wrt_tau_rec n1 alpha2 (tysubst_TS tau1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_TS_close_TS_wrt_tau_rec :
forall TS1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_TS tau1 alpha1 (close_TS_wrt_tau_rec n1 alpha2 TS1) = close_TS_wrt_tau_rec n1 alpha2 (tysubst_TS tau1 alpha1 TS1).
Proof.
pose proof tysubst_TS_close_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_close_TS_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_G_close_G_wrt_tau_rec_mutual :
(forall G1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_G tau1 alpha1 (close_G_wrt_tau_rec n1 alpha2 G1) = close_G_wrt_tau_rec n1 alpha2 (tysubst_G tau1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_G_close_G_wrt_tau_rec :
forall G1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_G tau1 alpha1 (close_G_wrt_tau_rec n1 alpha2 G1) = close_G_wrt_tau_rec n1 alpha2 (tysubst_G tau1 alpha1 G1).
Proof.
pose proof tysubst_G_close_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_close_G_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_H_close_H_wrt_tau_rec_mutual :
(forall H1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_H tau1 alpha1 (close_H_wrt_tau_rec n1 alpha2 H1) = close_H_wrt_tau_rec n1 alpha2 (tysubst_H tau1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_H_close_H_wrt_tau_rec :
forall H1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_H tau1 alpha1 (close_H_wrt_tau_rec n1 alpha2 H1) = close_H_wrt_tau_rec n1 alpha2 (tysubst_H tau1 alpha1 H1).
Proof.
pose proof tysubst_H_close_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_close_H_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tsubst_t_close_t_wrt_t_rec_tsubst_tmrcd_close_tmrcd_wrt_t_rec_mutual :
(forall t2 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_t t1 x1 (close_t_wrt_t_rec n1 x2 t2) = close_t_wrt_t_rec n1 x2 (tsubst_t t1 x1 t2)) /\
(forall tmrcd1 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_tmrcd t1 x1 (close_tmrcd_wrt_t_rec n1 x2 tmrcd1) = close_tmrcd_wrt_t_rec n1 x2 (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_close_t_wrt_t_rec :
forall t2 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_t t1 x1 (close_t_wrt_t_rec n1 x2 t2) = close_t_wrt_t_rec n1 x2 (tsubst_t t1 x1 t2).
Proof.
pose proof tsubst_t_close_t_wrt_t_rec_tsubst_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_t_rec : lngen.

Lemma tsubst_tmrcd_close_tmrcd_wrt_t_rec :
forall tmrcd1 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_tmrcd t1 x1 (close_tmrcd_wrt_t_rec n1 x2 tmrcd1) = close_tmrcd_wrt_t_rec n1 x2 (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof tsubst_t_close_t_wrt_t_rec_tsubst_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_close_tmrcd_wrt_t_rec : lngen.

(* begin hide *)

Lemma tsubst_t_close_t_wrt_tau_rec_tsubst_tmrcd_close_tmrcd_wrt_tau_rec_mutual :
(forall t2 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_t t1 alpha1 (close_t_wrt_tau_rec n1 x1 t2) = close_t_wrt_tau_rec n1 x1 (tsubst_t t1 alpha1 t2)) /\
(forall tmrcd1 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_tmrcd t1 alpha1 (close_tmrcd_wrt_tau_rec n1 x1 tmrcd1) = close_tmrcd_wrt_tau_rec n1 x1 (tsubst_tmrcd t1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_close_t_wrt_tau_rec :
forall t2 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_t t1 alpha1 (close_t_wrt_tau_rec n1 x1 t2) = close_t_wrt_tau_rec n1 x1 (tsubst_t t1 alpha1 t2).
Proof.
pose proof tsubst_t_close_t_wrt_tau_rec_tsubst_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_tau_rec : lngen.

Lemma tsubst_tmrcd_close_tmrcd_wrt_tau_rec :
forall tmrcd1 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_tmrcd t1 alpha1 (close_tmrcd_wrt_tau_rec n1 x1 tmrcd1) = close_tmrcd_wrt_tau_rec n1 x1 (tsubst_tmrcd t1 alpha1 tmrcd1).
Proof.
pose proof tsubst_t_close_t_wrt_tau_rec_tsubst_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_close_tmrcd_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_t_close_t_wrt_t_rec_tysubst_tmrcd_close_tmrcd_wrt_t_rec_mutual :
(forall t1 tau1 x1 alpha1 n1,
  tysubst_t tau1 x1 (close_t_wrt_t_rec n1 alpha1 t1) = close_t_wrt_t_rec n1 alpha1 (tysubst_t tau1 x1 t1)) /\
(forall tmrcd1 tau1 x1 alpha1 n1,
  tysubst_tmrcd tau1 x1 (close_tmrcd_wrt_t_rec n1 alpha1 tmrcd1) = close_tmrcd_wrt_t_rec n1 alpha1 (tysubst_tmrcd tau1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_close_t_wrt_t_rec :
forall t1 tau1 x1 alpha1 n1,
  tysubst_t tau1 x1 (close_t_wrt_t_rec n1 alpha1 t1) = close_t_wrt_t_rec n1 alpha1 (tysubst_t tau1 x1 t1).
Proof.
pose proof tysubst_t_close_t_wrt_t_rec_tysubst_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_t_rec : lngen.

Lemma tysubst_tmrcd_close_tmrcd_wrt_t_rec :
forall tmrcd1 tau1 x1 alpha1 n1,
  tysubst_tmrcd tau1 x1 (close_tmrcd_wrt_t_rec n1 alpha1 tmrcd1) = close_tmrcd_wrt_t_rec n1 alpha1 (tysubst_tmrcd tau1 x1 tmrcd1).
Proof.
pose proof tysubst_t_close_t_wrt_t_rec_tysubst_tmrcd_close_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_close_tmrcd_wrt_t_rec : lngen.

(* begin hide *)

Lemma tysubst_t_close_t_wrt_tau_rec_tysubst_tmrcd_close_tmrcd_wrt_tau_rec_mutual :
(forall t1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_t tau1 alpha1 (close_t_wrt_tau_rec n1 alpha2 t1) = close_t_wrt_tau_rec n1 alpha2 (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tmrcd tau1 alpha1 (close_tmrcd_wrt_tau_rec n1 alpha2 tmrcd1) = close_tmrcd_wrt_tau_rec n1 alpha2 (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_close_t_wrt_tau_rec :
forall t1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_t tau1 alpha1 (close_t_wrt_tau_rec n1 alpha2 t1) = close_t_wrt_tau_rec n1 alpha2 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_t_close_t_wrt_tau_rec_tysubst_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_tau_rec : lngen.

Lemma tysubst_tmrcd_close_tmrcd_wrt_tau_rec :
forall tmrcd1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tmrcd tau1 alpha1 (close_tmrcd_wrt_tau_rec n1 alpha2 tmrcd1) = close_tmrcd_wrt_tau_rec n1 alpha2 (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_close_t_wrt_tau_rec_tysubst_tmrcd_close_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_close_tmrcd_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tsubst_K_close_K_wrt_t_rec_mutual :
(forall K1 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_K t1 x1 (close_K_wrt_t_rec n1 x2 K1) = close_K_wrt_t_rec n1 x2 (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_close_K_wrt_t_rec :
forall K1 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_K t1 x1 (close_K_wrt_t_rec n1 x2 K1) = close_K_wrt_t_rec n1 x2 (tsubst_K t1 x1 K1).
Proof.
pose proof tsubst_K_close_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_close_K_wrt_t_rec : lngen.

(* begin hide *)

Lemma tsubst_K_close_K_wrt_tau_rec_mutual :
(forall K1 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_K t1 alpha1 (close_K_wrt_tau_rec n1 x1 K1) = close_K_wrt_tau_rec n1 x1 (tsubst_K t1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_close_K_wrt_tau_rec :
forall K1 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_K t1 alpha1 (close_K_wrt_tau_rec n1 x1 K1) = close_K_wrt_tau_rec n1 x1 (tsubst_K t1 alpha1 K1).
Proof.
pose proof tsubst_K_close_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_close_K_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_K_close_K_wrt_t_rec_mutual :
(forall K1 tau1 x1 alpha1 n1,
  tysubst_K tau1 x1 (close_K_wrt_t_rec n1 alpha1 K1) = close_K_wrt_t_rec n1 alpha1 (tysubst_K tau1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_close_K_wrt_t_rec :
forall K1 tau1 x1 alpha1 n1,
  tysubst_K tau1 x1 (close_K_wrt_t_rec n1 alpha1 K1) = close_K_wrt_t_rec n1 alpha1 (tysubst_K tau1 x1 K1).
Proof.
pose proof tysubst_K_close_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_close_K_wrt_t_rec : lngen.

(* begin hide *)

Lemma tysubst_K_close_K_wrt_tau_rec_mutual :
(forall K1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_K tau1 alpha1 (close_K_wrt_tau_rec n1 alpha2 K1) = close_K_wrt_tau_rec n1 alpha2 (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_close_K_wrt_tau_rec :
forall K1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_K tau1 alpha1 (close_K_wrt_tau_rec n1 alpha2 K1) = close_K_wrt_tau_rec n1 alpha2 (tysubst_K tau1 alpha1 K1).
Proof.
pose proof tysubst_K_close_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_close_K_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tsubst_Krcd_close_Krcd_wrt_t_rec_mutual :
(forall Krcd1 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_Krcd t1 x1 (close_Krcd_wrt_t_rec n1 x2 Krcd1) = close_Krcd_wrt_t_rec n1 x2 (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_close_Krcd_wrt_t_rec :
forall Krcd1 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_Krcd t1 x1 (close_Krcd_wrt_t_rec n1 x2 Krcd1) = close_Krcd_wrt_t_rec n1 x2 (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_close_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_close_Krcd_wrt_t_rec : lngen.

(* begin hide *)

Lemma tsubst_Krcd_close_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_Krcd t1 alpha1 (close_Krcd_wrt_tau_rec n1 x1 Krcd1) = close_Krcd_wrt_tau_rec n1 x1 (tsubst_Krcd t1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_close_Krcd_wrt_tau_rec :
forall Krcd1 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_Krcd t1 alpha1 (close_Krcd_wrt_tau_rec n1 x1 Krcd1) = close_Krcd_wrt_tau_rec n1 x1 (tsubst_Krcd t1 alpha1 Krcd1).
Proof.
pose proof tsubst_Krcd_close_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_close_Krcd_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_Krcd_close_Krcd_wrt_t_rec_mutual :
(forall Krcd1 tau1 x1 alpha1 n1,
  tysubst_Krcd tau1 x1 (close_Krcd_wrt_t_rec n1 alpha1 Krcd1) = close_Krcd_wrt_t_rec n1 alpha1 (tysubst_Krcd tau1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_close_Krcd_wrt_t_rec :
forall Krcd1 tau1 x1 alpha1 n1,
  tysubst_Krcd tau1 x1 (close_Krcd_wrt_t_rec n1 alpha1 Krcd1) = close_Krcd_wrt_t_rec n1 alpha1 (tysubst_Krcd tau1 x1 Krcd1).
Proof.
pose proof tysubst_Krcd_close_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_close_Krcd_wrt_t_rec : lngen.

(* begin hide *)

Lemma tysubst_Krcd_close_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_Krcd tau1 alpha1 (close_Krcd_wrt_tau_rec n1 alpha2 Krcd1) = close_Krcd_wrt_tau_rec n1 alpha2 (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_close_Krcd_wrt_tau_rec :
forall Krcd1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_Krcd tau1 alpha1 (close_Krcd_wrt_tau_rec n1 alpha2 Krcd1) = close_Krcd_wrt_tau_rec n1 alpha2 (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_close_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_close_Krcd_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_Tau_close_Tau_wrt_tau_rec_mutual :
(forall Tau1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_Tau tau1 alpha1 (close_Tau_wrt_tau_rec n1 alpha2 Tau1) = close_Tau_wrt_tau_rec n1 alpha2 (tysubst_Tau tau1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Tau_close_Tau_wrt_tau_rec :
forall Tau1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_Tau tau1 alpha1 (close_Tau_wrt_tau_rec n1 alpha2 Tau1) = close_Tau_wrt_tau_rec n1 alpha2 (tysubst_Tau tau1 alpha1 Tau1).
Proof.
pose proof tysubst_Tau_close_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_close_Tau_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_PI_close_PI_wrt_tau_rec_mutual :
(forall PI1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_PI tau1 alpha1 (close_PI_wrt_tau_rec n1 alpha2 PI1) = close_PI_wrt_tau_rec n1 alpha2 (tysubst_PI tau1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_PI_close_PI_wrt_tau_rec :
forall PI1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_PI tau1 alpha1 (close_PI_wrt_tau_rec n1 alpha2 PI1) = close_PI_wrt_tau_rec n1 alpha2 (tysubst_PI tau1 alpha1 PI1).
Proof.
pose proof tysubst_PI_close_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_close_PI_wrt_tau_rec : lngen.

Lemma tysubst_tau_close_tau_wrt_tau :
forall tau2 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tau tau1 alpha1 (close_tau_wrt_tau alpha2 tau2) = close_tau_wrt_tau alpha2 (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_close_tau_wrt_tau : lngen.

Lemma tysubst_tyrcd_close_tyrcd_wrt_tau :
forall tyrcd1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tyrcd tau1 alpha1 (close_tyrcd_wrt_tau alpha2 tyrcd1) = close_tyrcd_wrt_tau alpha2 (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
unfold close_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tyrcd_close_tyrcd_wrt_tau : lngen.

Lemma tysubst_D_close_D_wrt_tau :
forall D1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_D tau1 alpha1 (close_D_wrt_tau alpha2 D1) = close_D_wrt_tau alpha2 (tysubst_D tau1 alpha1 D1).
Proof.
unfold close_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_D_close_D_wrt_tau : lngen.

Lemma tysubst_TS_close_TS_wrt_tau :
forall TS1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_TS tau1 alpha1 (close_TS_wrt_tau alpha2 TS1) = close_TS_wrt_tau alpha2 (tysubst_TS tau1 alpha1 TS1).
Proof.
unfold close_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_close_TS_wrt_tau : lngen.

Lemma tysubst_G_close_G_wrt_tau :
forall G1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_G tau1 alpha1 (close_G_wrt_tau alpha2 G1) = close_G_wrt_tau alpha2 (tysubst_G tau1 alpha1 G1).
Proof.
unfold close_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_G_close_G_wrt_tau : lngen.

Lemma tysubst_H_close_H_wrt_tau :
forall H1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_H tau1 alpha1 (close_H_wrt_tau alpha2 H1) = close_H_wrt_tau alpha2 (tysubst_H tau1 alpha1 H1).
Proof.
unfold close_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_H_close_H_wrt_tau : lngen.

Lemma tsubst_t_close_t_wrt_t :
forall t2 t1 x1 x2,
  lc_t t1 ->  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_t t1 x1 (close_t_wrt_t x2 t2) = close_t_wrt_t x2 (tsubst_t t1 x1 t2).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_t : lngen.

Lemma tsubst_tmrcd_close_tmrcd_wrt_t :
forall tmrcd1 t1 x1 x2,
  lc_t t1 ->  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_tmrcd t1 x1 (close_tmrcd_wrt_t x2 tmrcd1) = close_tmrcd_wrt_t x2 (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
unfold close_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_close_tmrcd_wrt_t : lngen.

Lemma tsubst_t_close_t_wrt_tau :
forall t2 t1 alpha1 x1,
  lc_t t1 ->  x1 `notin` ftv_t t1 ->
  tsubst_t t1 alpha1 (close_t_wrt_tau x1 t2) = close_t_wrt_tau x1 (tsubst_t t1 alpha1 t2).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_tau : lngen.

Lemma tsubst_tmrcd_close_tmrcd_wrt_tau :
forall tmrcd1 t1 alpha1 x1,
  lc_t t1 ->  x1 `notin` ftv_t t1 ->
  tsubst_tmrcd t1 alpha1 (close_tmrcd_wrt_tau x1 tmrcd1) = close_tmrcd_wrt_tau x1 (tsubst_tmrcd t1 alpha1 tmrcd1).
Proof.
unfold close_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_close_tmrcd_wrt_tau : lngen.

Lemma tysubst_t_close_t_wrt_t :
forall t1 tau1 x1 alpha1,
  lc_tau tau1 ->  tysubst_t tau1 x1 (close_t_wrt_t alpha1 t1) = close_t_wrt_t alpha1 (tysubst_t tau1 x1 t1).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_t : lngen.

Lemma tysubst_tmrcd_close_tmrcd_wrt_t :
forall tmrcd1 tau1 x1 alpha1,
  lc_tau tau1 ->  tysubst_tmrcd tau1 x1 (close_tmrcd_wrt_t alpha1 tmrcd1) = close_tmrcd_wrt_t alpha1 (tysubst_tmrcd tau1 x1 tmrcd1).
Proof.
unfold close_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_close_tmrcd_wrt_t : lngen.

Lemma tysubst_t_close_t_wrt_tau :
forall t1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_t tau1 alpha1 (close_t_wrt_tau alpha2 t1) = close_t_wrt_tau alpha2 (tysubst_t tau1 alpha1 t1).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_tau : lngen.

Lemma tysubst_tmrcd_close_tmrcd_wrt_tau :
forall tmrcd1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tmrcd tau1 alpha1 (close_tmrcd_wrt_tau alpha2 tmrcd1) = close_tmrcd_wrt_tau alpha2 (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
unfold close_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_close_tmrcd_wrt_tau : lngen.

Lemma tsubst_K_close_K_wrt_t :
forall K1 t1 x1 x2,
  lc_t t1 ->  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_K t1 x1 (close_K_wrt_t x2 K1) = close_K_wrt_t x2 (tsubst_K t1 x1 K1).
Proof.
unfold close_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_close_K_wrt_t : lngen.

Lemma tsubst_K_close_K_wrt_tau :
forall K1 t1 alpha1 x1,
  lc_t t1 ->  x1 `notin` ftv_t t1 ->
  tsubst_K t1 alpha1 (close_K_wrt_tau x1 K1) = close_K_wrt_tau x1 (tsubst_K t1 alpha1 K1).
Proof.
unfold close_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_close_K_wrt_tau : lngen.

Lemma tysubst_K_close_K_wrt_t :
forall K1 tau1 x1 alpha1,
  lc_tau tau1 ->  tysubst_K tau1 x1 (close_K_wrt_t alpha1 K1) = close_K_wrt_t alpha1 (tysubst_K tau1 x1 K1).
Proof.
unfold close_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_close_K_wrt_t : lngen.

Lemma tysubst_K_close_K_wrt_tau :
forall K1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_K tau1 alpha1 (close_K_wrt_tau alpha2 K1) = close_K_wrt_tau alpha2 (tysubst_K tau1 alpha1 K1).
Proof.
unfold close_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_close_K_wrt_tau : lngen.

Lemma tsubst_Krcd_close_Krcd_wrt_t :
forall Krcd1 t1 x1 x2,
  lc_t t1 ->  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_Krcd t1 x1 (close_Krcd_wrt_t x2 Krcd1) = close_Krcd_wrt_t x2 (tsubst_Krcd t1 x1 Krcd1).
Proof.
unfold close_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_close_Krcd_wrt_t : lngen.

Lemma tsubst_Krcd_close_Krcd_wrt_tau :
forall Krcd1 t1 alpha1 x1,
  lc_t t1 ->  x1 `notin` ftv_t t1 ->
  tsubst_Krcd t1 alpha1 (close_Krcd_wrt_tau x1 Krcd1) = close_Krcd_wrt_tau x1 (tsubst_Krcd t1 alpha1 Krcd1).
Proof.
unfold close_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_close_Krcd_wrt_tau : lngen.

Lemma tysubst_Krcd_close_Krcd_wrt_t :
forall Krcd1 tau1 x1 alpha1,
  lc_tau tau1 ->  tysubst_Krcd tau1 x1 (close_Krcd_wrt_t alpha1 Krcd1) = close_Krcd_wrt_t alpha1 (tysubst_Krcd tau1 x1 Krcd1).
Proof.
unfold close_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_close_Krcd_wrt_t : lngen.

Lemma tysubst_Krcd_close_Krcd_wrt_tau :
forall Krcd1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_Krcd tau1 alpha1 (close_Krcd_wrt_tau alpha2 Krcd1) = close_Krcd_wrt_tau alpha2 (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
unfold close_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_close_Krcd_wrt_tau : lngen.

Lemma tysubst_Tau_close_Tau_wrt_tau :
forall Tau1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_Tau tau1 alpha1 (close_Tau_wrt_tau alpha2 Tau1) = close_Tau_wrt_tau alpha2 (tysubst_Tau tau1 alpha1 Tau1).
Proof.
unfold close_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Tau_close_Tau_wrt_tau : lngen.

Lemma tysubst_PI_close_PI_wrt_tau :
forall PI1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_PI tau1 alpha1 (close_PI_wrt_tau alpha2 PI1) = close_PI_wrt_tau alpha2 (tysubst_PI tau1 alpha1 PI1).
Proof.
unfold close_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_PI_close_PI_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_tau_degree_tau_wrt_tau_tysubst_tyrcd_degree_tyrcd_wrt_tau_mutual :
(forall tau1 tau2 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau n1 tau2 ->
  degree_tau_wrt_tau n1 (tysubst_tau tau2 alpha1 tau1)) /\
(forall tyrcd1 tau1 alpha1 n1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_tyrcd_wrt_tau n1 (tysubst_tyrcd tau1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_degree_tau_wrt_tau :
forall tau1 tau2 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau n1 tau2 ->
  degree_tau_wrt_tau n1 (tysubst_tau tau2 alpha1 tau1).
Proof.
pose proof tysubst_tau_degree_tau_wrt_tau_tysubst_tyrcd_degree_tyrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_degree_tau_wrt_tau : lngen.

Lemma tysubst_tyrcd_degree_tyrcd_wrt_tau :
forall tyrcd1 tau1 alpha1 n1,
  degree_tyrcd_wrt_tau n1 tyrcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_tyrcd_wrt_tau n1 (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
pose proof tysubst_tau_degree_tau_wrt_tau_tysubst_tyrcd_degree_tyrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_degree_tyrcd_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_D_degree_D_wrt_tau_mutual :
(forall D1 tau1 alpha1 n1,
  degree_D_wrt_tau n1 D1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_D_wrt_tau n1 (tysubst_D tau1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_D_degree_D_wrt_tau :
forall D1 tau1 alpha1 n1,
  degree_D_wrt_tau n1 D1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_D_wrt_tau n1 (tysubst_D tau1 alpha1 D1).
Proof.
pose proof tysubst_D_degree_D_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_degree_D_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_TS_degree_TS_wrt_tau_mutual :
(forall TS1 tau1 alpha1 n1,
  degree_TS_wrt_tau n1 TS1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_TS_wrt_tau n1 (tysubst_TS tau1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_TS_degree_TS_wrt_tau :
forall TS1 tau1 alpha1 n1,
  degree_TS_wrt_tau n1 TS1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_TS_wrt_tau n1 (tysubst_TS tau1 alpha1 TS1).
Proof.
pose proof tysubst_TS_degree_TS_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_degree_TS_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_G_degree_G_wrt_tau_mutual :
(forall G1 tau1 alpha1 n1,
  degree_G_wrt_tau n1 G1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_G_wrt_tau n1 (tysubst_G tau1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_G_degree_G_wrt_tau :
forall G1 tau1 alpha1 n1,
  degree_G_wrt_tau n1 G1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_G_wrt_tau n1 (tysubst_G tau1 alpha1 G1).
Proof.
pose proof tysubst_G_degree_G_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_degree_G_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_H_degree_H_wrt_tau_mutual :
(forall H1 tau1 alpha1 n1,
  degree_H_wrt_tau n1 H1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_H_wrt_tau n1 (tysubst_H tau1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_H_degree_H_wrt_tau :
forall H1 tau1 alpha1 n1,
  degree_H_wrt_tau n1 H1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_H_wrt_tau n1 (tysubst_H tau1 alpha1 H1).
Proof.
pose proof tysubst_H_degree_H_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_degree_H_wrt_tau : lngen.

(* begin hide *)

Lemma tsubst_t_degree_t_wrt_t_tsubst_tmrcd_degree_tmrcd_wrt_t_mutual :
(forall t1 t2 x1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 t2 ->
  degree_t_wrt_t n1 (tsubst_t t2 x1 t1)) /\
(forall tmrcd1 t1 x1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_t_wrt_t n1 t1 ->
  degree_tmrcd_wrt_t n1 (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_degree_t_wrt_t :
forall t1 t2 x1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 t2 ->
  degree_t_wrt_t n1 (tsubst_t t2 x1 t1).
Proof.
pose proof tsubst_t_degree_t_wrt_t_tsubst_tmrcd_degree_tmrcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_degree_t_wrt_t : lngen.

Lemma tsubst_tmrcd_degree_tmrcd_wrt_t :
forall tmrcd1 t1 x1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_t_wrt_t n1 t1 ->
  degree_tmrcd_wrt_t n1 (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof tsubst_t_degree_t_wrt_t_tsubst_tmrcd_degree_tmrcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_degree_tmrcd_wrt_t : lngen.

(* begin hide *)

Lemma tsubst_t_degree_t_wrt_tau_tsubst_tmrcd_degree_tmrcd_wrt_tau_mutual :
(forall t1 t2 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (tsubst_t t2 x1 t1)) /\
(forall tmrcd1 t1 x1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_tmrcd_wrt_tau n1 (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_degree_t_wrt_tau :
forall t1 t2 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (tsubst_t t2 x1 t1).
Proof.
pose proof tsubst_t_degree_t_wrt_tau_tsubst_tmrcd_degree_tmrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_degree_t_wrt_tau : lngen.

Lemma tsubst_tmrcd_degree_tmrcd_wrt_tau :
forall tmrcd1 t1 x1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_tmrcd_wrt_tau n1 (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof tsubst_t_degree_t_wrt_tau_tsubst_tmrcd_degree_tmrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_degree_tmrcd_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_t_degree_t_wrt_t_tysubst_tmrcd_degree_tmrcd_wrt_t_mutual :
(forall t1 tau1 alpha1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t n1 (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_degree_t_wrt_t :
forall t1 tau1 alpha1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_t_degree_t_wrt_t_tysubst_tmrcd_degree_tmrcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_degree_t_wrt_t : lngen.

Lemma tysubst_tmrcd_degree_tmrcd_wrt_t :
forall tmrcd1 tau1 alpha1 n1,
  degree_tmrcd_wrt_t n1 tmrcd1 ->
  degree_tmrcd_wrt_t n1 (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_degree_t_wrt_t_tysubst_tmrcd_degree_tmrcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_degree_tmrcd_wrt_t : lngen.

(* begin hide *)

Lemma tysubst_t_degree_t_wrt_tau_tysubst_tmrcd_degree_tmrcd_wrt_tau_mutual :
(forall t1 tau1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_t_wrt_tau n1 (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_tmrcd_wrt_tau n1 (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_degree_t_wrt_tau :
forall t1 tau1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_t_wrt_tau n1 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_t_degree_t_wrt_tau_tysubst_tmrcd_degree_tmrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_degree_t_wrt_tau : lngen.

Lemma tysubst_tmrcd_degree_tmrcd_wrt_tau :
forall tmrcd1 tau1 alpha1 n1,
  degree_tmrcd_wrt_tau n1 tmrcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_tmrcd_wrt_tau n1 (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_degree_t_wrt_tau_tysubst_tmrcd_degree_tmrcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_degree_tmrcd_wrt_tau : lngen.

(* begin hide *)

Lemma tsubst_K_degree_K_wrt_t_mutual :
(forall K1 t1 x1 n1,
  degree_K_wrt_t n1 K1 ->
  degree_t_wrt_t n1 t1 ->
  degree_K_wrt_t n1 (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_degree_K_wrt_t :
forall K1 t1 x1 n1,
  degree_K_wrt_t n1 K1 ->
  degree_t_wrt_t n1 t1 ->
  degree_K_wrt_t n1 (tsubst_K t1 x1 K1).
Proof.
pose proof tsubst_K_degree_K_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_degree_K_wrt_t : lngen.

(* begin hide *)

Lemma tsubst_K_degree_K_wrt_tau_mutual :
(forall K1 t1 x1 n1,
  degree_K_wrt_tau n1 K1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_K_wrt_tau n1 (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_degree_K_wrt_tau :
forall K1 t1 x1 n1,
  degree_K_wrt_tau n1 K1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_K_wrt_tau n1 (tsubst_K t1 x1 K1).
Proof.
pose proof tsubst_K_degree_K_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_degree_K_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_K_degree_K_wrt_t_mutual :
(forall K1 tau1 alpha1 n1,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t n1 (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_degree_K_wrt_t :
forall K1 tau1 alpha1 n1,
  degree_K_wrt_t n1 K1 ->
  degree_K_wrt_t n1 (tysubst_K tau1 alpha1 K1).
Proof.
pose proof tysubst_K_degree_K_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_degree_K_wrt_t : lngen.

(* begin hide *)

Lemma tysubst_K_degree_K_wrt_tau_mutual :
(forall K1 tau1 alpha1 n1,
  degree_K_wrt_tau n1 K1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_K_wrt_tau n1 (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_degree_K_wrt_tau :
forall K1 tau1 alpha1 n1,
  degree_K_wrt_tau n1 K1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_K_wrt_tau n1 (tysubst_K tau1 alpha1 K1).
Proof.
pose proof tysubst_K_degree_K_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_degree_K_wrt_tau : lngen.

(* begin hide *)

Lemma tsubst_Krcd_degree_Krcd_wrt_t_mutual :
(forall Krcd1 t1 x1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_t_wrt_t n1 t1 ->
  degree_Krcd_wrt_t n1 (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_degree_Krcd_wrt_t :
forall Krcd1 t1 x1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_t_wrt_t n1 t1 ->
  degree_Krcd_wrt_t n1 (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_degree_Krcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_degree_Krcd_wrt_t : lngen.

(* begin hide *)

Lemma tsubst_Krcd_degree_Krcd_wrt_tau_mutual :
(forall Krcd1 t1 x1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_Krcd_wrt_tau n1 (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_degree_Krcd_wrt_tau :
forall Krcd1 t1 x1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_Krcd_wrt_tau n1 (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_degree_Krcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_degree_Krcd_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_Krcd_degree_Krcd_wrt_t_mutual :
(forall Krcd1 tau1 alpha1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t n1 (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_degree_Krcd_wrt_t :
forall Krcd1 tau1 alpha1 n1,
  degree_Krcd_wrt_t n1 Krcd1 ->
  degree_Krcd_wrt_t n1 (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_degree_Krcd_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_degree_Krcd_wrt_t : lngen.

(* begin hide *)

Lemma tysubst_Krcd_degree_Krcd_wrt_tau_mutual :
(forall Krcd1 tau1 alpha1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_Krcd_wrt_tau n1 (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_degree_Krcd_wrt_tau :
forall Krcd1 tau1 alpha1 n1,
  degree_Krcd_wrt_tau n1 Krcd1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_Krcd_wrt_tau n1 (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_degree_Krcd_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_degree_Krcd_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_Tau_degree_Tau_wrt_tau_mutual :
(forall Tau1 tau1 alpha1 n1,
  degree_Tau_wrt_tau n1 Tau1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_Tau_wrt_tau n1 (tysubst_Tau tau1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Tau_degree_Tau_wrt_tau :
forall Tau1 tau1 alpha1 n1,
  degree_Tau_wrt_tau n1 Tau1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_Tau_wrt_tau n1 (tysubst_Tau tau1 alpha1 Tau1).
Proof.
pose proof tysubst_Tau_degree_Tau_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_degree_Tau_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_PI_degree_PI_wrt_tau_mutual :
(forall PI1 tau1 alpha1 n1,
  degree_PI_wrt_tau n1 PI1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_PI_wrt_tau n1 (tysubst_PI tau1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_PI_degree_PI_wrt_tau :
forall PI1 tau1 alpha1 n1,
  degree_PI_wrt_tau n1 PI1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_PI_wrt_tau n1 (tysubst_PI tau1 alpha1 PI1).
Proof.
pose proof tysubst_PI_degree_PI_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_degree_PI_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_tau_fresh_eq_tysubst_tyrcd_fresh_eq_mutual :
(forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau2 ->
  tysubst_tau tau1 alpha1 tau2 = tau2) /\
(forall tyrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  tysubst_tyrcd tau1 alpha1 tyrcd1 = tyrcd1).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_fresh_eq :
forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau2 ->
  tysubst_tau tau1 alpha1 tau2 = tau2.
Proof.
pose proof tysubst_tau_fresh_eq_tysubst_tyrcd_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_tau_fresh_eq using solve [auto] : lngen.

Lemma tysubst_tyrcd_fresh_eq :
forall tyrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  tysubst_tyrcd tau1 alpha1 tyrcd1 = tyrcd1.
Proof.
pose proof tysubst_tau_fresh_eq_tysubst_tyrcd_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_tyrcd_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_D_fresh_eq_mutual :
(forall D1 tau1 alpha1,
  alpha1 `notin` ftv_D D1 ->
  tysubst_D tau1 alpha1 D1 = D1).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_D_fresh_eq :
forall D1 tau1 alpha1,
  alpha1 `notin` ftv_D D1 ->
  tysubst_D tau1 alpha1 D1 = D1.
Proof.
pose proof tysubst_D_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_D_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_TS_fresh_eq_mutual :
(forall TS1 tau1 alpha1,
  alpha1 `notin` ftv_TS TS1 ->
  tysubst_TS tau1 alpha1 TS1 = TS1).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_TS_fresh_eq :
forall TS1 tau1 alpha1,
  alpha1 `notin` ftv_TS TS1 ->
  tysubst_TS tau1 alpha1 TS1 = TS1.
Proof.
pose proof tysubst_TS_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_TS_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_G_fresh_eq_mutual :
(forall G1 tau1 alpha1,
  alpha1 `notin` ftv_G G1 ->
  tysubst_G tau1 alpha1 G1 = G1).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_G_fresh_eq :
forall G1 tau1 alpha1,
  alpha1 `notin` ftv_G G1 ->
  tysubst_G tau1 alpha1 G1 = G1.
Proof.
pose proof tysubst_G_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_G_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_H_fresh_eq_mutual :
(forall H1 tau1 alpha1,
  alpha1 `notin` ftv_H H1 ->
  tysubst_H tau1 alpha1 H1 = H1).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_H_fresh_eq :
forall H1 tau1 alpha1,
  alpha1 `notin` ftv_H H1 ->
  tysubst_H tau1 alpha1 H1 = H1.
Proof.
pose proof tysubst_H_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_H_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tsubst_t_fresh_eq_tsubst_tmrcd_fresh_eq_mutual :
(forall t2 t1 x1,
  x1 `notin` fv_t t2 ->
  tsubst_t t1 x1 t2 = t2) /\
(forall tmrcd1 t1 x1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  tsubst_tmrcd t1 x1 tmrcd1 = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_fresh_eq :
forall t2 t1 x1,
  x1 `notin` fv_t t2 ->
  tsubst_t t1 x1 t2 = t2.
Proof.
pose proof tsubst_t_fresh_eq_tsubst_tmrcd_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_fresh_eq : lngen.
#[export] Hint Rewrite tsubst_t_fresh_eq using solve [auto] : lngen.

Lemma tsubst_tmrcd_fresh_eq :
forall tmrcd1 t1 x1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  tsubst_tmrcd t1 x1 tmrcd1 = tmrcd1.
Proof.
pose proof tsubst_t_fresh_eq_tsubst_tmrcd_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_fresh_eq : lngen.
#[export] Hint Rewrite tsubst_tmrcd_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_t_fresh_eq_tysubst_tmrcd_fresh_eq_mutual :
(forall t1 tau1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  tysubst_t tau1 alpha1 t1 = t1) /\
(forall tmrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  tysubst_tmrcd tau1 alpha1 tmrcd1 = tmrcd1).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_fresh_eq :
forall t1 tau1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  tysubst_t tau1 alpha1 t1 = t1.
Proof.
pose proof tysubst_t_fresh_eq_tysubst_tmrcd_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_t_fresh_eq using solve [auto] : lngen.

Lemma tysubst_tmrcd_fresh_eq :
forall tmrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  tysubst_tmrcd tau1 alpha1 tmrcd1 = tmrcd1.
Proof.
pose proof tysubst_t_fresh_eq_tysubst_tmrcd_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_tmrcd_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tsubst_K_fresh_eq_mutual :
(forall K1 t1 x1,
  x1 `notin` fv_K K1 ->
  tsubst_K t1 x1 K1 = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_fresh_eq :
forall K1 t1 x1,
  x1 `notin` fv_K K1 ->
  tsubst_K t1 x1 K1 = K1.
Proof.
pose proof tsubst_K_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_fresh_eq : lngen.
#[export] Hint Rewrite tsubst_K_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_K_fresh_eq_mutual :
(forall K1 tau1 alpha1,
  alpha1 `notin` ftv_K K1 ->
  tysubst_K tau1 alpha1 K1 = K1).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_fresh_eq :
forall K1 tau1 alpha1,
  alpha1 `notin` ftv_K K1 ->
  tysubst_K tau1 alpha1 K1 = K1.
Proof.
pose proof tysubst_K_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_K_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tsubst_Krcd_fresh_eq_mutual :
(forall Krcd1 t1 x1,
  x1 `notin` fv_Krcd Krcd1 ->
  tsubst_Krcd t1 x1 Krcd1 = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_fresh_eq :
forall Krcd1 t1 x1,
  x1 `notin` fv_Krcd Krcd1 ->
  tsubst_Krcd t1 x1 Krcd1 = Krcd1.
Proof.
pose proof tsubst_Krcd_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_fresh_eq : lngen.
#[export] Hint Rewrite tsubst_Krcd_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_Krcd_fresh_eq_mutual :
(forall Krcd1 tau1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  tysubst_Krcd tau1 alpha1 Krcd1 = Krcd1).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_fresh_eq :
forall Krcd1 tau1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  tysubst_Krcd tau1 alpha1 Krcd1 = Krcd1.
Proof.
pose proof tysubst_Krcd_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_Krcd_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_Tau_fresh_eq_mutual :
(forall Tau1 tau1 alpha1,
  alpha1 `notin` ftv_Tau Tau1 ->
  tysubst_Tau tau1 alpha1 Tau1 = Tau1).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Tau_fresh_eq :
forall Tau1 tau1 alpha1,
  alpha1 `notin` ftv_Tau Tau1 ->
  tysubst_Tau tau1 alpha1 Tau1 = Tau1.
Proof.
pose proof tysubst_Tau_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_Tau_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_PI_fresh_eq_mutual :
(forall PI1 tau1 alpha1,
  alpha1 `notin` ftv_PI PI1 ->
  tysubst_PI tau1 alpha1 PI1 = PI1).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_PI_fresh_eq :
forall PI1 tau1 alpha1,
  alpha1 `notin` ftv_PI PI1 ->
  tysubst_PI tau1 alpha1 PI1 = PI1.
Proof.
pose proof tysubst_PI_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_PI_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_tau_fresh_same_tysubst_tyrcd_fresh_same_mutual :
(forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tau (tysubst_tau tau1 alpha1 tau2)) /\
(forall tyrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_fresh_same :
forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tau (tysubst_tau tau1 alpha1 tau2).
Proof.
pose proof tysubst_tau_fresh_same_tysubst_tyrcd_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_fresh_same : lngen.

Lemma tysubst_tyrcd_fresh_same :
forall tyrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
pose proof tysubst_tau_fresh_same_tysubst_tyrcd_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_D_fresh_same_mutual :
(forall D1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_D (tysubst_D tau1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_D_fresh_same :
forall D1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_D (tysubst_D tau1 alpha1 D1).
Proof.
pose proof tysubst_D_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_TS_fresh_same_mutual :
(forall TS1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_TS (tysubst_TS tau1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_TS_fresh_same :
forall TS1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_TS (tysubst_TS tau1 alpha1 TS1).
Proof.
pose proof tysubst_TS_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_G_fresh_same_mutual :
(forall G1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_G (tysubst_G tau1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_G_fresh_same :
forall G1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_G (tysubst_G tau1 alpha1 G1).
Proof.
pose proof tysubst_G_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_H_fresh_same_mutual :
(forall H1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_H (tysubst_H tau1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_H_fresh_same :
forall H1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_H (tysubst_H tau1 alpha1 H1).
Proof.
pose proof tysubst_H_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_fresh_same : lngen.

(* begin hide *)

Lemma tsubst_t_fresh_same_tsubst_tmrcd_fresh_same_mutual :
(forall t2 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tsubst_t t1 x1 t2)) /\
(forall tmrcd1 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_fresh_same :
forall t2 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tsubst_t t1 x1 t2).
Proof.
pose proof tsubst_t_fresh_same_tsubst_tmrcd_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_fresh_same : lngen.

Lemma tsubst_tmrcd_fresh_same :
forall tmrcd1 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_tmrcd (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof tsubst_t_fresh_same_tsubst_tmrcd_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_t_fresh_same_tysubst_tmrcd_fresh_same_mutual :
(forall t1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_t (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_fresh_same :
forall t1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_t_fresh_same_tysubst_tmrcd_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_fresh_same : lngen.

Lemma tysubst_tmrcd_fresh_same :
forall tmrcd1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_fresh_same_tysubst_tmrcd_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_fresh_same : lngen.

(* begin hide *)

Lemma tsubst_K_fresh_same_mutual :
(forall K1 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_K (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_fresh_same :
forall K1 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_K (tsubst_K t1 x1 K1).
Proof.
pose proof tsubst_K_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_K_fresh_same_mutual :
(forall K1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_K (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_fresh_same :
forall K1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_K (tysubst_K tau1 alpha1 K1).
Proof.
pose proof tysubst_K_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_fresh_same : lngen.

(* begin hide *)

Lemma tsubst_Krcd_fresh_same_mutual :
(forall Krcd1 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_Krcd (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_fresh_same :
forall Krcd1 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_Krcd (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_Krcd_fresh_same_mutual :
(forall Krcd1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_fresh_same :
forall Krcd1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_Krcd (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_Tau_fresh_same_mutual :
(forall Tau1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_Tau (tysubst_Tau tau1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Tau_fresh_same :
forall Tau1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_Tau (tysubst_Tau tau1 alpha1 Tau1).
Proof.
pose proof tysubst_Tau_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_PI_fresh_same_mutual :
(forall PI1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_PI (tysubst_PI tau1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_PI_fresh_same :
forall PI1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_PI (tysubst_PI tau1 alpha1 PI1).
Proof.
pose proof tysubst_PI_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_tau_fresh_tysubst_tyrcd_fresh_mutual :
(forall tau2 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_tau tau2 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tau (tysubst_tau tau1 alpha2 tau2)) /\
(forall tyrcd1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tyrcd (tysubst_tyrcd tau1 alpha2 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_fresh :
forall tau2 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_tau tau2 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tau (tysubst_tau tau1 alpha2 tau2).
Proof.
pose proof tysubst_tau_fresh_tysubst_tyrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_fresh : lngen.

Lemma tysubst_tyrcd_fresh :
forall tyrcd1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tyrcd (tysubst_tyrcd tau1 alpha2 tyrcd1).
Proof.
pose proof tysubst_tau_fresh_tysubst_tyrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_fresh : lngen.

(* begin hide *)

Lemma tysubst_D_fresh_mutual :
(forall D1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_D D1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_D (tysubst_D tau1 alpha2 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_D_fresh :
forall D1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_D D1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_D (tysubst_D tau1 alpha2 D1).
Proof.
pose proof tysubst_D_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_fresh : lngen.

(* begin hide *)

Lemma tysubst_TS_fresh_mutual :
(forall TS1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_TS TS1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_TS (tysubst_TS tau1 alpha2 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_TS_fresh :
forall TS1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_TS TS1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_TS (tysubst_TS tau1 alpha2 TS1).
Proof.
pose proof tysubst_TS_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_fresh : lngen.

(* begin hide *)

Lemma tysubst_G_fresh_mutual :
(forall G1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_G G1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_G (tysubst_G tau1 alpha2 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_G_fresh :
forall G1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_G G1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_G (tysubst_G tau1 alpha2 G1).
Proof.
pose proof tysubst_G_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_fresh : lngen.

(* begin hide *)

Lemma tysubst_H_fresh_mutual :
(forall H1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_H H1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_H (tysubst_H tau1 alpha2 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_H_fresh :
forall H1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_H H1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_H (tysubst_H tau1 alpha2 H1).
Proof.
pose proof tysubst_H_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_fresh : lngen.

(* begin hide *)

Lemma tsubst_t_fresh_tsubst_tmrcd_fresh_mutual :
(forall t2 t1 x1 x2,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tsubst_t t1 x2 t2)) /\
(forall tmrcd1 t1 x1 x2,
  x1 `notin` fv_tmrcd tmrcd1 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_tmrcd (tsubst_tmrcd t1 x2 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_fresh :
forall t2 t1 x1 x2,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tsubst_t t1 x2 t2).
Proof.
pose proof tsubst_t_fresh_tsubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_fresh : lngen.

Lemma tsubst_tmrcd_fresh :
forall tmrcd1 t1 x1 x2,
  x1 `notin` fv_tmrcd tmrcd1 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_tmrcd (tsubst_tmrcd t1 x2 tmrcd1).
Proof.
pose proof tsubst_t_fresh_tsubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_fresh : lngen.

(* begin hide *)

Lemma tysubst_t_fresh_tysubst_tmrcd_fresh_mutual :
(forall t1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_t (tysubst_t tau1 alpha2 t1)) /\
(forall tmrcd1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tmrcd (tysubst_tmrcd tau1 alpha2 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_fresh :
forall t1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_t (tysubst_t tau1 alpha2 t1).
Proof.
pose proof tysubst_t_fresh_tysubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_fresh : lngen.

Lemma tysubst_tmrcd_fresh :
forall tmrcd1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tmrcd (tysubst_tmrcd tau1 alpha2 tmrcd1).
Proof.
pose proof tysubst_t_fresh_tysubst_tmrcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_fresh : lngen.

(* begin hide *)

Lemma tsubst_K_fresh_mutual :
(forall K1 t1 x1 x2,
  x1 `notin` fv_K K1 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_K (tsubst_K t1 x2 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_fresh :
forall K1 t1 x1 x2,
  x1 `notin` fv_K K1 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_K (tsubst_K t1 x2 K1).
Proof.
pose proof tsubst_K_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_fresh : lngen.

(* begin hide *)

Lemma tysubst_K_fresh_mutual :
(forall K1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_K K1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_K (tysubst_K tau1 alpha2 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_fresh :
forall K1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_K K1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_K (tysubst_K tau1 alpha2 K1).
Proof.
pose proof tysubst_K_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_fresh : lngen.

(* begin hide *)

Lemma tsubst_Krcd_fresh_mutual :
(forall Krcd1 t1 x1 x2,
  x1 `notin` fv_Krcd Krcd1 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_Krcd (tsubst_Krcd t1 x2 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_fresh :
forall Krcd1 t1 x1 x2,
  x1 `notin` fv_Krcd Krcd1 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_Krcd (tsubst_Krcd t1 x2 Krcd1).
Proof.
pose proof tsubst_Krcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_fresh : lngen.

(* begin hide *)

Lemma tysubst_Krcd_fresh_mutual :
(forall Krcd1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_Krcd (tysubst_Krcd tau1 alpha2 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_fresh :
forall Krcd1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_Krcd (tysubst_Krcd tau1 alpha2 Krcd1).
Proof.
pose proof tysubst_Krcd_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_fresh : lngen.

(* begin hide *)

Lemma tysubst_Tau_fresh_mutual :
(forall Tau1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_Tau Tau1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_Tau (tysubst_Tau tau1 alpha2 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Tau_fresh :
forall Tau1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_Tau Tau1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_Tau (tysubst_Tau tau1 alpha2 Tau1).
Proof.
pose proof tysubst_Tau_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_fresh : lngen.

(* begin hide *)

Lemma tysubst_PI_fresh_mutual :
(forall PI1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_PI PI1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_PI (tysubst_PI tau1 alpha2 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_PI_fresh :
forall PI1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_PI PI1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_PI (tysubst_PI tau1 alpha2 PI1).
Proof.
pose proof tysubst_PI_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_fresh : lngen.

Lemma tysubst_tau_lc_tau :
forall tau1 tau2 alpha1,
  lc_tau tau1 ->
  lc_tau tau2 ->
  lc_tau (tysubst_tau tau2 alpha1 tau1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_lc_tau : lngen.

Lemma tysubst_tyrcd_lc_tyrcd :
forall tyrcd1 tau1 alpha1,
  lc_tyrcd tyrcd1 ->
  lc_tau tau1 ->
  lc_tyrcd (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_tyrcd_lc_tyrcd : lngen.

Lemma tysubst_D_lc_D :
forall D1 tau1 alpha1,
  lc_D D1 ->
  lc_tau tau1 ->
  lc_D (tysubst_D tau1 alpha1 D1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_D_lc_D : lngen.

Lemma tysubst_TS_lc_TS :
forall TS1 tau1 alpha1,
  lc_TS TS1 ->
  lc_tau tau1 ->
  lc_TS (tysubst_TS tau1 alpha1 TS1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_lc_TS : lngen.

Lemma tysubst_G_lc_G :
forall G1 tau1 alpha1,
  lc_G G1 ->
  lc_tau tau1 ->
  lc_G (tysubst_G tau1 alpha1 G1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_G_lc_G : lngen.

Lemma tysubst_H_lc_H :
forall H1 tau1 alpha1,
  lc_H H1 ->
  lc_tau tau1 ->
  lc_H (tysubst_H tau1 alpha1 H1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_H_lc_H : lngen.

Lemma tsubst_t_lc_t :
forall t1 t2 x1,
  lc_t t1 ->
  lc_t t2 ->
  lc_t (tsubst_t t2 x1 t1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_t_lc_t : lngen.

Lemma tsubst_tmrcd_lc_tmrcd :
forall tmrcd1 t1 x1,
  lc_tmrcd tmrcd1 ->
  lc_t t1 ->
  lc_tmrcd (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_lc_tmrcd : lngen.

Lemma tysubst_t_lc_t :
forall t1 tau1 alpha1,
  lc_t t1 ->
  lc_tau tau1 ->
  lc_t (tysubst_t tau1 alpha1 t1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_t_lc_t : lngen.

Lemma tysubst_tmrcd_lc_tmrcd :
forall tmrcd1 tau1 alpha1,
  lc_tmrcd tmrcd1 ->
  lc_tau tau1 ->
  lc_tmrcd (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_lc_tmrcd : lngen.

Lemma tsubst_K_lc_K :
forall K1 t1 x1,
  lc_K K1 ->
  lc_t t1 ->
  lc_K (tsubst_K t1 x1 K1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_K_lc_K : lngen.

Lemma tysubst_K_lc_K :
forall K1 tau1 alpha1,
  lc_K K1 ->
  lc_tau tau1 ->
  lc_K (tysubst_K tau1 alpha1 K1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_K_lc_K : lngen.

Lemma tsubst_Krcd_lc_Krcd :
forall Krcd1 t1 x1,
  lc_Krcd Krcd1 ->
  lc_t t1 ->
  lc_Krcd (tsubst_Krcd t1 x1 Krcd1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_lc_Krcd : lngen.

Lemma tysubst_Krcd_lc_Krcd :
forall Krcd1 tau1 alpha1,
  lc_Krcd Krcd1 ->
  lc_tau tau1 ->
  lc_Krcd (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_lc_Krcd : lngen.

Lemma tysubst_Tau_lc_Tau :
forall Tau1 tau1 alpha1,
  lc_Tau Tau1 ->
  lc_tau tau1 ->
  lc_Tau (tysubst_Tau tau1 alpha1 Tau1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_Tau_lc_Tau : lngen.

Lemma tysubst_PI_lc_PI :
forall PI1 tau1 alpha1,
  lc_PI PI1 ->
  lc_tau tau1 ->
  lc_PI (tysubst_PI tau1 alpha1 PI1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_PI_lc_PI : lngen.

(* begin hide *)

Lemma tysubst_tau_open_tau_wrt_tau_rec_tysubst_tyrcd_open_tyrcd_wrt_tau_rec_mutual :
(forall tau3 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_tau tau1 alpha1 (open_tau_wrt_tau_rec n1 tau2 tau3) = open_tau_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_tau tau1 alpha1 tau3)) /\
(forall tyrcd1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau_rec n1 tau2 tyrcd1) = open_tyrcd_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_tyrcd tau1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_tau_open_tau_wrt_tau_rec :
forall tau3 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_tau tau1 alpha1 (open_tau_wrt_tau_rec n1 tau2 tau3) = open_tau_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_tau tau1 alpha1 tau3).
Proof.
pose proof tysubst_tau_open_tau_wrt_tau_rec_tysubst_tyrcd_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_open_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_tyrcd_open_tyrcd_wrt_tau_rec :
forall tyrcd1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau_rec n1 tau2 tyrcd1) = open_tyrcd_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
pose proof tysubst_tau_open_tau_wrt_tau_rec_tysubst_tyrcd_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_open_tyrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_D_open_D_wrt_tau_rec_mutual :
(forall D1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_D tau1 alpha1 (open_D_wrt_tau_rec n1 tau2 D1) = open_D_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_D tau1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_D_open_D_wrt_tau_rec :
forall D1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_D tau1 alpha1 (open_D_wrt_tau_rec n1 tau2 D1) = open_D_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_D tau1 alpha1 D1).
Proof.
pose proof tysubst_D_open_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_open_D_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_TS_open_TS_wrt_tau_rec_mutual :
(forall TS1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_TS tau1 alpha1 (open_TS_wrt_tau_rec n1 tau2 TS1) = open_TS_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_TS tau1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_TS_open_TS_wrt_tau_rec :
forall TS1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_TS tau1 alpha1 (open_TS_wrt_tau_rec n1 tau2 TS1) = open_TS_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_TS tau1 alpha1 TS1).
Proof.
pose proof tysubst_TS_open_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_open_TS_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_G_open_G_wrt_tau_rec_mutual :
(forall G1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_G tau1 alpha1 (open_G_wrt_tau_rec n1 tau2 G1) = open_G_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_G tau1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_G_open_G_wrt_tau_rec :
forall G1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_G tau1 alpha1 (open_G_wrt_tau_rec n1 tau2 G1) = open_G_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_G tau1 alpha1 G1).
Proof.
pose proof tysubst_G_open_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_open_G_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_H_open_H_wrt_tau_rec_mutual :
(forall H1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_H tau1 alpha1 (open_H_wrt_tau_rec n1 tau2 H1) = open_H_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_H tau1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_H_open_H_wrt_tau_rec :
forall H1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_H tau1 alpha1 (open_H_wrt_tau_rec n1 tau2 H1) = open_H_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_H tau1 alpha1 H1).
Proof.
pose proof tysubst_H_open_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_open_H_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_open_t_wrt_t_rec_tsubst_tmrcd_open_tmrcd_wrt_t_rec_mutual :
(forall t3 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_t_rec n1 t2 t3) = open_t_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_t t1 x1 t3)) /\
(forall tmrcd1 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t_rec n1 t2 tmrcd1) = open_tmrcd_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_open_t_wrt_t_rec :
forall t3 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_t_rec n1 t2 t3) = open_t_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_t t1 x1 t3).
Proof.
pose proof tsubst_t_open_t_wrt_t_rec_tsubst_tmrcd_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_tmrcd_open_tmrcd_wrt_t_rec :
forall tmrcd1 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t_rec n1 t2 tmrcd1) = open_tmrcd_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof tsubst_t_open_t_wrt_t_rec_tsubst_tmrcd_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_open_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_open_t_wrt_tau_rec_tsubst_tmrcd_open_tmrcd_wrt_tau_rec_mutual :
(forall t2 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_tau_rec n1 tau1 t2) = open_t_wrt_tau_rec n1 tau1 (tsubst_t t1 x1 t2)) /\
(forall tmrcd1 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_tmrcd t1 x1 (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1) = open_tmrcd_wrt_tau_rec n1 tau1 (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_open_t_wrt_tau_rec :
forall t2 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_tau_rec n1 tau1 t2) = open_t_wrt_tau_rec n1 tau1 (tsubst_t t1 x1 t2).
Proof.
pose proof tsubst_t_open_t_wrt_tau_rec_tsubst_tmrcd_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_tmrcd_open_tmrcd_wrt_tau_rec :
forall tmrcd1 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_tmrcd t1 x1 (open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1) = open_tmrcd_wrt_tau_rec n1 tau1 (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof tsubst_t_open_t_wrt_tau_rec_tsubst_tmrcd_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_open_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_open_t_wrt_t_rec_tysubst_tmrcd_open_tmrcd_wrt_t_rec_mutual :
(forall t2 tau1 t1 alpha1 n1,
  tysubst_t tau1 alpha1 (open_t_wrt_t_rec n1 t1 t2) = open_t_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_t tau1 alpha1 t2)) /\
(forall tmrcd1 tau1 t1 alpha1 n1,
  tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_t_rec n1 t1 tmrcd1) = open_tmrcd_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_open_t_wrt_t_rec :
forall t2 tau1 t1 alpha1 n1,
  tysubst_t tau1 alpha1 (open_t_wrt_t_rec n1 t1 t2) = open_t_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_t tau1 alpha1 t2).
Proof.
pose proof tysubst_t_open_t_wrt_t_rec_tysubst_tmrcd_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_tmrcd_open_tmrcd_wrt_t_rec :
forall tmrcd1 tau1 t1 alpha1 n1,
  tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_t_rec n1 t1 tmrcd1) = open_tmrcd_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_open_t_wrt_t_rec_tysubst_tmrcd_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_open_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_open_t_wrt_tau_rec_tysubst_tmrcd_open_tmrcd_wrt_tau_rec_mutual :
(forall t1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 tau2 t1) = open_t_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau_rec n1 tau2 tmrcd1) = open_tmrcd_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_open_t_wrt_tau_rec :
forall t1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 tau2 t1) = open_t_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_t_open_t_wrt_tau_rec_tysubst_tmrcd_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_tmrcd_open_tmrcd_wrt_tau_rec :
forall tmrcd1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau_rec n1 tau2 tmrcd1) = open_tmrcd_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_open_t_wrt_tau_rec_tysubst_tmrcd_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_open_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_open_K_wrt_t_rec_mutual :
(forall K1 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_K t1 x1 (open_K_wrt_t_rec n1 t2 K1) = open_K_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_open_K_wrt_t_rec :
forall K1 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_K t1 x1 (open_K_wrt_t_rec n1 t2 K1) = open_K_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_K t1 x1 K1).
Proof.
pose proof tsubst_K_open_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_open_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_open_K_wrt_tau_rec_mutual :
(forall K1 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_K t1 x1 (open_K_wrt_tau_rec n1 tau1 K1) = open_K_wrt_tau_rec n1 tau1 (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_open_K_wrt_tau_rec :
forall K1 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_K t1 x1 (open_K_wrt_tau_rec n1 tau1 K1) = open_K_wrt_tau_rec n1 tau1 (tsubst_K t1 x1 K1).
Proof.
pose proof tsubst_K_open_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_open_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_open_K_wrt_t_rec_mutual :
(forall K1 tau1 t1 alpha1 n1,
  tysubst_K tau1 alpha1 (open_K_wrt_t_rec n1 t1 K1) = open_K_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_open_K_wrt_t_rec :
forall K1 tau1 t1 alpha1 n1,
  tysubst_K tau1 alpha1 (open_K_wrt_t_rec n1 t1 K1) = open_K_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_K tau1 alpha1 K1).
Proof.
pose proof tysubst_K_open_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_open_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_open_K_wrt_tau_rec_mutual :
(forall K1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_K tau1 alpha1 (open_K_wrt_tau_rec n1 tau2 K1) = open_K_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_open_K_wrt_tau_rec :
forall K1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_K tau1 alpha1 (open_K_wrt_tau_rec n1 tau2 K1) = open_K_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_K tau1 alpha1 K1).
Proof.
pose proof tysubst_K_open_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_open_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_open_Krcd_wrt_t_rec_mutual :
(forall Krcd1 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_Krcd t1 x1 (open_Krcd_wrt_t_rec n1 t2 Krcd1) = open_Krcd_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_open_Krcd_wrt_t_rec :
forall Krcd1 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_Krcd t1 x1 (open_Krcd_wrt_t_rec n1 t2 Krcd1) = open_Krcd_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_open_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_open_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_open_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_Krcd t1 x1 (open_Krcd_wrt_tau_rec n1 tau1 Krcd1) = open_Krcd_wrt_tau_rec n1 tau1 (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_open_Krcd_wrt_tau_rec :
forall Krcd1 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_Krcd t1 x1 (open_Krcd_wrt_tau_rec n1 tau1 Krcd1) = open_Krcd_wrt_tau_rec n1 tau1 (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_open_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_open_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_open_Krcd_wrt_t_rec_mutual :
(forall Krcd1 tau1 t1 alpha1 n1,
  tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_t_rec n1 t1 Krcd1) = open_Krcd_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_open_Krcd_wrt_t_rec :
forall Krcd1 tau1 t1 alpha1 n1,
  tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_t_rec n1 t1 Krcd1) = open_Krcd_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_open_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_open_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_open_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau_rec n1 tau2 Krcd1) = open_Krcd_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_open_Krcd_wrt_tau_rec :
forall Krcd1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau_rec n1 tau2 Krcd1) = open_Krcd_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_open_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_open_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_Tau_open_Tau_wrt_tau_rec_mutual :
(forall Tau1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau_rec n1 tau2 Tau1) = open_Tau_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_Tau tau1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_Tau_open_Tau_wrt_tau_rec :
forall Tau1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau_rec n1 tau2 Tau1) = open_Tau_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_Tau tau1 alpha1 Tau1).
Proof.
pose proof tysubst_Tau_open_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_open_Tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_PI_open_PI_wrt_tau_rec_mutual :
(forall PI1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_PI tau1 alpha1 (open_PI_wrt_tau_rec n1 tau2 PI1) = open_PI_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_PI tau1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_PI_open_PI_wrt_tau_rec :
forall PI1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_PI tau1 alpha1 (open_PI_wrt_tau_rec n1 tau2 PI1) = open_PI_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_PI tau1 alpha1 PI1).
Proof.
pose proof tysubst_PI_open_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_open_PI_wrt_tau_rec : lngen.

(* end hide *)

Lemma tysubst_tau_open_tau_wrt_tau :
forall tau3 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_tau tau1 alpha1 (open_tau_wrt_tau tau3 tau2) = open_tau_wrt_tau (tysubst_tau tau1 alpha1 tau3) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_open_tau_wrt_tau : lngen.

Lemma tysubst_tyrcd_open_tyrcd_wrt_tau :
forall tyrcd1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau tyrcd1 tau2) = open_tyrcd_wrt_tau (tysubst_tyrcd tau1 alpha1 tyrcd1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tyrcd_open_tyrcd_wrt_tau : lngen.

Lemma tysubst_D_open_D_wrt_tau :
forall D1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_D tau1 alpha1 (open_D_wrt_tau D1 tau2) = open_D_wrt_tau (tysubst_D tau1 alpha1 D1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_D_open_D_wrt_tau : lngen.

Lemma tysubst_TS_open_TS_wrt_tau :
forall TS1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_TS tau1 alpha1 (open_TS_wrt_tau TS1 tau2) = open_TS_wrt_tau (tysubst_TS tau1 alpha1 TS1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_open_TS_wrt_tau : lngen.

Lemma tysubst_G_open_G_wrt_tau :
forall G1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_G tau1 alpha1 (open_G_wrt_tau G1 tau2) = open_G_wrt_tau (tysubst_G tau1 alpha1 G1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_G_open_G_wrt_tau : lngen.

Lemma tysubst_H_open_H_wrt_tau :
forall H1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_H tau1 alpha1 (open_H_wrt_tau H1 tau2) = open_H_wrt_tau (tysubst_H tau1 alpha1 H1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_H_open_H_wrt_tau : lngen.

Lemma tsubst_t_open_t_wrt_t :
forall t3 t1 t2 x1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_t t3 t2) = open_t_wrt_t (tsubst_t t1 x1 t3) (tsubst_t t1 x1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_t : lngen.

Lemma tsubst_tmrcd_open_tmrcd_wrt_t :
forall tmrcd1 t1 t2 x1,
  lc_t t1 ->
  tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t tmrcd1 t2) = open_tmrcd_wrt_t (tsubst_tmrcd t1 x1 tmrcd1) (tsubst_t t1 x1 t2).
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_open_tmrcd_wrt_t : lngen.

Lemma tsubst_t_open_t_wrt_tau :
forall t2 t1 tau1 x1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_tau t2 tau1) = open_t_wrt_tau (tsubst_t t1 x1 t2) tau1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_tau : lngen.

Lemma tsubst_tmrcd_open_tmrcd_wrt_tau :
forall tmrcd1 t1 tau1 x1,
  lc_t t1 ->
  tsubst_tmrcd t1 x1 (open_tmrcd_wrt_tau tmrcd1 tau1) = open_tmrcd_wrt_tau (tsubst_tmrcd t1 x1 tmrcd1) tau1.
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_open_tmrcd_wrt_tau : lngen.

Lemma tysubst_t_open_t_wrt_t :
forall t2 tau1 t1 alpha1,
  tysubst_t tau1 alpha1 (open_t_wrt_t t2 t1) = open_t_wrt_t (tysubst_t tau1 alpha1 t2) (tysubst_t tau1 alpha1 t1).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_t : lngen.

Lemma tysubst_tmrcd_open_tmrcd_wrt_t :
forall tmrcd1 tau1 t1 alpha1,
  tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_t tmrcd1 t1) = open_tmrcd_wrt_t (tysubst_tmrcd tau1 alpha1 tmrcd1) (tysubst_t tau1 alpha1 t1).
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_open_tmrcd_wrt_t : lngen.

Lemma tysubst_t_open_t_wrt_tau :
forall t1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 (open_t_wrt_tau t1 tau2) = open_t_wrt_tau (tysubst_t tau1 alpha1 t1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_tau : lngen.

Lemma tysubst_tmrcd_open_tmrcd_wrt_tau :
forall tmrcd1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau tmrcd1 tau2) = open_tmrcd_wrt_tau (tysubst_tmrcd tau1 alpha1 tmrcd1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_open_tmrcd_wrt_tau : lngen.

Lemma tsubst_K_open_K_wrt_t :
forall K1 t1 t2 x1,
  lc_t t1 ->
  tsubst_K t1 x1 (open_K_wrt_t K1 t2) = open_K_wrt_t (tsubst_K t1 x1 K1) (tsubst_t t1 x1 t2).
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_open_K_wrt_t : lngen.

Lemma tsubst_K_open_K_wrt_tau :
forall K1 t1 tau1 x1,
  lc_t t1 ->
  tsubst_K t1 x1 (open_K_wrt_tau K1 tau1) = open_K_wrt_tau (tsubst_K t1 x1 K1) tau1.
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_open_K_wrt_tau : lngen.

Lemma tysubst_K_open_K_wrt_t :
forall K1 tau1 t1 alpha1,
  tysubst_K tau1 alpha1 (open_K_wrt_t K1 t1) = open_K_wrt_t (tysubst_K tau1 alpha1 K1) (tysubst_t tau1 alpha1 t1).
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_open_K_wrt_t : lngen.

Lemma tysubst_K_open_K_wrt_tau :
forall K1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_K tau1 alpha1 (open_K_wrt_tau K1 tau2) = open_K_wrt_tau (tysubst_K tau1 alpha1 K1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_open_K_wrt_tau : lngen.

Lemma tsubst_Krcd_open_Krcd_wrt_t :
forall Krcd1 t1 t2 x1,
  lc_t t1 ->
  tsubst_Krcd t1 x1 (open_Krcd_wrt_t Krcd1 t2) = open_Krcd_wrt_t (tsubst_Krcd t1 x1 Krcd1) (tsubst_t t1 x1 t2).
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_open_Krcd_wrt_t : lngen.

Lemma tsubst_Krcd_open_Krcd_wrt_tau :
forall Krcd1 t1 tau1 x1,
  lc_t t1 ->
  tsubst_Krcd t1 x1 (open_Krcd_wrt_tau Krcd1 tau1) = open_Krcd_wrt_tau (tsubst_Krcd t1 x1 Krcd1) tau1.
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_open_Krcd_wrt_tau : lngen.

Lemma tysubst_Krcd_open_Krcd_wrt_t :
forall Krcd1 tau1 t1 alpha1,
  tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_t Krcd1 t1) = open_Krcd_wrt_t (tysubst_Krcd tau1 alpha1 Krcd1) (tysubst_t tau1 alpha1 t1).
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_open_Krcd_wrt_t : lngen.

Lemma tysubst_Krcd_open_Krcd_wrt_tau :
forall Krcd1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau Krcd1 tau2) = open_Krcd_wrt_tau (tysubst_Krcd tau1 alpha1 Krcd1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_open_Krcd_wrt_tau : lngen.

Lemma tysubst_Tau_open_Tau_wrt_tau :
forall Tau1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau Tau1 tau2) = open_Tau_wrt_tau (tysubst_Tau tau1 alpha1 Tau1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Tau_open_Tau_wrt_tau : lngen.

Lemma tysubst_PI_open_PI_wrt_tau :
forall PI1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_PI tau1 alpha1 (open_PI_wrt_tau PI1 tau2) = open_PI_wrt_tau (tysubst_PI tau1 alpha1 PI1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_PI_open_PI_wrt_tau : lngen.

Lemma tysubst_tau_open_tau_wrt_tau_var :
forall tau2 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_tau_wrt_tau (tysubst_tau tau1 alpha1 tau2) (tau_var_f alpha2) = tysubst_tau tau1 alpha1 (open_tau_wrt_tau tau2 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_tau_open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_open_tau_wrt_tau_var : lngen.

Lemma tysubst_tyrcd_open_tyrcd_wrt_tau_var :
forall tyrcd1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_tyrcd_wrt_tau (tysubst_tyrcd tau1 alpha1 tyrcd1) (tau_var_f alpha2) = tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau tyrcd1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_tyrcd_open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tyrcd_open_tyrcd_wrt_tau_var : lngen.

Lemma tysubst_D_open_D_wrt_tau_var :
forall D1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_D_wrt_tau (tysubst_D tau1 alpha1 D1) (tau_var_f alpha2) = tysubst_D tau1 alpha1 (open_D_wrt_tau D1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_D_open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_D_open_D_wrt_tau_var : lngen.

Lemma tysubst_TS_open_TS_wrt_tau_var :
forall TS1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_TS_wrt_tau (tysubst_TS tau1 alpha1 TS1) (tau_var_f alpha2) = tysubst_TS tau1 alpha1 (open_TS_wrt_tau TS1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_TS_open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_open_TS_wrt_tau_var : lngen.

Lemma tysubst_G_open_G_wrt_tau_var :
forall G1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_G_wrt_tau (tysubst_G tau1 alpha1 G1) (tau_var_f alpha2) = tysubst_G tau1 alpha1 (open_G_wrt_tau G1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_G_open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_G_open_G_wrt_tau_var : lngen.

Lemma tysubst_H_open_H_wrt_tau_var :
forall H1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_H_wrt_tau (tysubst_H tau1 alpha1 H1) (tau_var_f alpha2) = tysubst_H tau1 alpha1 (open_H_wrt_tau H1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_H_open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_H_open_H_wrt_tau_var : lngen.

Lemma tsubst_t_open_t_wrt_t_var :
forall t2 t1 x1 x2,
  x1 <> x2 ->
  lc_t t1 ->
  open_t_wrt_t (tsubst_t t1 x1 t2) (t_var_f x2) = tsubst_t t1 x1 (open_t_wrt_t t2 (t_var_f x2)).
Proof.
intros; rewrite tsubst_t_open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_t_var : lngen.

Lemma tsubst_tmrcd_open_tmrcd_wrt_t_var :
forall tmrcd1 t1 x1 x2,
  x1 <> x2 ->
  lc_t t1 ->
  open_tmrcd_wrt_t (tsubst_tmrcd t1 x1 tmrcd1) (t_var_f x2) = tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t tmrcd1 (t_var_f x2)).
Proof.
intros; rewrite tsubst_tmrcd_open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_open_tmrcd_wrt_t_var : lngen.

Lemma tsubst_t_open_t_wrt_tau_var :
forall t2 t1 x1 alpha1,
  lc_t t1 ->
  open_t_wrt_tau (tsubst_t t1 x1 t2) (tau_var_f alpha1) = tsubst_t t1 x1 (open_t_wrt_tau t2 (tau_var_f alpha1)).
Proof.
intros; rewrite tsubst_t_open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_tau_var : lngen.

Lemma tsubst_tmrcd_open_tmrcd_wrt_tau_var :
forall tmrcd1 t1 x1 alpha1,
  lc_t t1 ->
  open_tmrcd_wrt_tau (tsubst_tmrcd t1 x1 tmrcd1) (tau_var_f alpha1) = tsubst_tmrcd t1 x1 (open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha1)).
Proof.
intros; rewrite tsubst_tmrcd_open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_open_tmrcd_wrt_tau_var : lngen.

Lemma tysubst_t_open_t_wrt_t_var :
forall t1 tau1 alpha1 x1,
  open_t_wrt_t (tysubst_t tau1 alpha1 t1) (t_var_f x1) = tysubst_t tau1 alpha1 (open_t_wrt_t t1 (t_var_f x1)).
Proof.
intros; rewrite tysubst_t_open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_t_var : lngen.

Lemma tysubst_tmrcd_open_tmrcd_wrt_t_var :
forall tmrcd1 tau1 alpha1 x1,
  open_tmrcd_wrt_t (tysubst_tmrcd tau1 alpha1 tmrcd1) (t_var_f x1) = tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_t tmrcd1 (t_var_f x1)).
Proof.
intros; rewrite tysubst_tmrcd_open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_open_tmrcd_wrt_t_var : lngen.

Lemma tysubst_t_open_t_wrt_tau_var :
forall t1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_t_wrt_tau (tysubst_t tau1 alpha1 t1) (tau_var_f alpha2) = tysubst_t tau1 alpha1 (open_t_wrt_tau t1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_t_open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_tau_var : lngen.

Lemma tysubst_tmrcd_open_tmrcd_wrt_tau_var :
forall tmrcd1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_tmrcd_wrt_tau (tysubst_tmrcd tau1 alpha1 tmrcd1) (tau_var_f alpha2) = tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_tmrcd_open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_open_tmrcd_wrt_tau_var : lngen.

Lemma tsubst_K_open_K_wrt_t_var :
forall K1 t1 x1 x2,
  x1 <> x2 ->
  lc_t t1 ->
  open_K_wrt_t (tsubst_K t1 x1 K1) (t_var_f x2) = tsubst_K t1 x1 (open_K_wrt_t K1 (t_var_f x2)).
Proof.
intros; rewrite tsubst_K_open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_open_K_wrt_t_var : lngen.

Lemma tsubst_K_open_K_wrt_tau_var :
forall K1 t1 x1 alpha1,
  lc_t t1 ->
  open_K_wrt_tau (tsubst_K t1 x1 K1) (tau_var_f alpha1) = tsubst_K t1 x1 (open_K_wrt_tau K1 (tau_var_f alpha1)).
Proof.
intros; rewrite tsubst_K_open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_open_K_wrt_tau_var : lngen.

Lemma tysubst_K_open_K_wrt_t_var :
forall K1 tau1 alpha1 x1,
  open_K_wrt_t (tysubst_K tau1 alpha1 K1) (t_var_f x1) = tysubst_K tau1 alpha1 (open_K_wrt_t K1 (t_var_f x1)).
Proof.
intros; rewrite tysubst_K_open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_open_K_wrt_t_var : lngen.

Lemma tysubst_K_open_K_wrt_tau_var :
forall K1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_K_wrt_tau (tysubst_K tau1 alpha1 K1) (tau_var_f alpha2) = tysubst_K tau1 alpha1 (open_K_wrt_tau K1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_K_open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_open_K_wrt_tau_var : lngen.

Lemma tsubst_Krcd_open_Krcd_wrt_t_var :
forall Krcd1 t1 x1 x2,
  x1 <> x2 ->
  lc_t t1 ->
  open_Krcd_wrt_t (tsubst_Krcd t1 x1 Krcd1) (t_var_f x2) = tsubst_Krcd t1 x1 (open_Krcd_wrt_t Krcd1 (t_var_f x2)).
Proof.
intros; rewrite tsubst_Krcd_open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_open_Krcd_wrt_t_var : lngen.

Lemma tsubst_Krcd_open_Krcd_wrt_tau_var :
forall Krcd1 t1 x1 alpha1,
  lc_t t1 ->
  open_Krcd_wrt_tau (tsubst_Krcd t1 x1 Krcd1) (tau_var_f alpha1) = tsubst_Krcd t1 x1 (open_Krcd_wrt_tau Krcd1 (tau_var_f alpha1)).
Proof.
intros; rewrite tsubst_Krcd_open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_open_Krcd_wrt_tau_var : lngen.

Lemma tysubst_Krcd_open_Krcd_wrt_t_var :
forall Krcd1 tau1 alpha1 x1,
  open_Krcd_wrt_t (tysubst_Krcd tau1 alpha1 Krcd1) (t_var_f x1) = tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_t Krcd1 (t_var_f x1)).
Proof.
intros; rewrite tysubst_Krcd_open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_open_Krcd_wrt_t_var : lngen.

Lemma tysubst_Krcd_open_Krcd_wrt_tau_var :
forall Krcd1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_Krcd_wrt_tau (tysubst_Krcd tau1 alpha1 Krcd1) (tau_var_f alpha2) = tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau Krcd1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_Krcd_open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_open_Krcd_wrt_tau_var : lngen.

Lemma tysubst_Tau_open_Tau_wrt_tau_var :
forall Tau1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_Tau_wrt_tau (tysubst_Tau tau1 alpha1 Tau1) (tau_var_f alpha2) = tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau Tau1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_Tau_open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Tau_open_Tau_wrt_tau_var : lngen.

Lemma tysubst_PI_open_PI_wrt_tau_var :
forall PI1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_PI_wrt_tau (tysubst_PI tau1 alpha1 PI1) (tau_var_f alpha2) = tysubst_PI tau1 alpha1 (open_PI_wrt_tau PI1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_PI_open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_PI_open_PI_wrt_tau_var : lngen.

(* begin hide *)

Lemma tysubst_tau_spec_rec_tysubst_tyrcd_spec_rec_mutual :
(forall tau1 tau2 alpha1 n1,
  tysubst_tau tau2 alpha1 tau1 = open_tau_wrt_tau_rec n1 tau2 (close_tau_wrt_tau_rec n1 alpha1 tau1)) /\
(forall tyrcd1 tau1 alpha1 n1,
  tysubst_tyrcd tau1 alpha1 tyrcd1 = open_tyrcd_wrt_tau_rec n1 tau1 (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_tau_spec_rec :
forall tau1 tau2 alpha1 n1,
  tysubst_tau tau2 alpha1 tau1 = open_tau_wrt_tau_rec n1 tau2 (close_tau_wrt_tau_rec n1 alpha1 tau1).
Proof.
pose proof tysubst_tau_spec_rec_tysubst_tyrcd_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_tyrcd_spec_rec :
forall tyrcd1 tau1 alpha1 n1,
  tysubst_tyrcd tau1 alpha1 tyrcd1 = open_tyrcd_wrt_tau_rec n1 tau1 (close_tyrcd_wrt_tau_rec n1 alpha1 tyrcd1).
Proof.
pose proof tysubst_tau_spec_rec_tysubst_tyrcd_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_D_spec_rec_mutual :
(forall D1 tau1 alpha1 n1,
  tysubst_D tau1 alpha1 D1 = open_D_wrt_tau_rec n1 tau1 (close_D_wrt_tau_rec n1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_D_spec_rec :
forall D1 tau1 alpha1 n1,
  tysubst_D tau1 alpha1 D1 = open_D_wrt_tau_rec n1 tau1 (close_D_wrt_tau_rec n1 alpha1 D1).
Proof.
pose proof tysubst_D_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_TS_spec_rec_mutual :
(forall TS1 tau1 alpha1 n1,
  tysubst_TS tau1 alpha1 TS1 = open_TS_wrt_tau_rec n1 tau1 (close_TS_wrt_tau_rec n1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_TS_spec_rec :
forall TS1 tau1 alpha1 n1,
  tysubst_TS tau1 alpha1 TS1 = open_TS_wrt_tau_rec n1 tau1 (close_TS_wrt_tau_rec n1 alpha1 TS1).
Proof.
pose proof tysubst_TS_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_G_spec_rec_mutual :
(forall G1 tau1 alpha1 n1,
  tysubst_G tau1 alpha1 G1 = open_G_wrt_tau_rec n1 tau1 (close_G_wrt_tau_rec n1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_G_spec_rec :
forall G1 tau1 alpha1 n1,
  tysubst_G tau1 alpha1 G1 = open_G_wrt_tau_rec n1 tau1 (close_G_wrt_tau_rec n1 alpha1 G1).
Proof.
pose proof tysubst_G_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_H_spec_rec_mutual :
(forall H1 tau1 alpha1 n1,
  tysubst_H tau1 alpha1 H1 = open_H_wrt_tau_rec n1 tau1 (close_H_wrt_tau_rec n1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_H_spec_rec :
forall H1 tau1 alpha1 n1,
  tysubst_H tau1 alpha1 H1 = open_H_wrt_tau_rec n1 tau1 (close_H_wrt_tau_rec n1 alpha1 H1).
Proof.
pose proof tysubst_H_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_spec_rec_tsubst_tmrcd_spec_rec_mutual :
(forall t1 t2 x1 n1,
  tsubst_t t2 x1 t1 = open_t_wrt_t_rec n1 t2 (close_t_wrt_t_rec n1 x1 t1)) /\
(forall tmrcd1 t1 x1 n1,
  tsubst_tmrcd t1 x1 tmrcd1 = open_tmrcd_wrt_t_rec n1 t1 (close_tmrcd_wrt_t_rec n1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_spec_rec :
forall t1 t2 x1 n1,
  tsubst_t t2 x1 t1 = open_t_wrt_t_rec n1 t2 (close_t_wrt_t_rec n1 x1 t1).
Proof.
pose proof tsubst_t_spec_rec_tsubst_tmrcd_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_tmrcd_spec_rec :
forall tmrcd1 t1 x1 n1,
  tsubst_tmrcd t1 x1 tmrcd1 = open_tmrcd_wrt_t_rec n1 t1 (close_tmrcd_wrt_t_rec n1 x1 tmrcd1).
Proof.
pose proof tsubst_t_spec_rec_tsubst_tmrcd_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_spec_rec_tysubst_tmrcd_spec_rec_mutual :
(forall t1 tau1 alpha1 n1,
  tysubst_t tau1 alpha1 t1 = open_t_wrt_tau_rec n1 tau1 (close_t_wrt_tau_rec n1 alpha1 t1)) /\
(forall tmrcd1 tau1 alpha1 n1,
  tysubst_tmrcd tau1 alpha1 tmrcd1 = open_tmrcd_wrt_tau_rec n1 tau1 (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_spec_rec :
forall t1 tau1 alpha1 n1,
  tysubst_t tau1 alpha1 t1 = open_t_wrt_tau_rec n1 tau1 (close_t_wrt_tau_rec n1 alpha1 t1).
Proof.
pose proof tysubst_t_spec_rec_tysubst_tmrcd_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_tmrcd_spec_rec :
forall tmrcd1 tau1 alpha1 n1,
  tysubst_tmrcd tau1 alpha1 tmrcd1 = open_tmrcd_wrt_tau_rec n1 tau1 (close_tmrcd_wrt_tau_rec n1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_spec_rec_tysubst_tmrcd_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_spec_rec_mutual :
(forall K1 t1 x1 n1,
  tsubst_K t1 x1 K1 = open_K_wrt_t_rec n1 t1 (close_K_wrt_t_rec n1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_spec_rec :
forall K1 t1 x1 n1,
  tsubst_K t1 x1 K1 = open_K_wrt_t_rec n1 t1 (close_K_wrt_t_rec n1 x1 K1).
Proof.
pose proof tsubst_K_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_spec_rec_mutual :
(forall K1 tau1 alpha1 n1,
  tysubst_K tau1 alpha1 K1 = open_K_wrt_tau_rec n1 tau1 (close_K_wrt_tau_rec n1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_spec_rec :
forall K1 tau1 alpha1 n1,
  tysubst_K tau1 alpha1 K1 = open_K_wrt_tau_rec n1 tau1 (close_K_wrt_tau_rec n1 alpha1 K1).
Proof.
pose proof tysubst_K_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_spec_rec_mutual :
(forall Krcd1 t1 x1 n1,
  tsubst_Krcd t1 x1 Krcd1 = open_Krcd_wrt_t_rec n1 t1 (close_Krcd_wrt_t_rec n1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_spec_rec :
forall Krcd1 t1 x1 n1,
  tsubst_Krcd t1 x1 Krcd1 = open_Krcd_wrt_t_rec n1 t1 (close_Krcd_wrt_t_rec n1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_spec_rec_mutual :
(forall Krcd1 tau1 alpha1 n1,
  tysubst_Krcd tau1 alpha1 Krcd1 = open_Krcd_wrt_tau_rec n1 tau1 (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_spec_rec :
forall Krcd1 tau1 alpha1 n1,
  tysubst_Krcd tau1 alpha1 Krcd1 = open_Krcd_wrt_tau_rec n1 tau1 (close_Krcd_wrt_tau_rec n1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_Tau_spec_rec_mutual :
(forall Tau1 tau1 alpha1 n1,
  tysubst_Tau tau1 alpha1 Tau1 = open_Tau_wrt_tau_rec n1 tau1 (close_Tau_wrt_tau_rec n1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_Tau_spec_rec :
forall Tau1 tau1 alpha1 n1,
  tysubst_Tau tau1 alpha1 Tau1 = open_Tau_wrt_tau_rec n1 tau1 (close_Tau_wrt_tau_rec n1 alpha1 Tau1).
Proof.
pose proof tysubst_Tau_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_PI_spec_rec_mutual :
(forall PI1 tau1 alpha1 n1,
  tysubst_PI tau1 alpha1 PI1 = open_PI_wrt_tau_rec n1 tau1 (close_PI_wrt_tau_rec n1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_PI_spec_rec :
forall PI1 tau1 alpha1 n1,
  tysubst_PI tau1 alpha1 PI1 = open_PI_wrt_tau_rec n1 tau1 (close_PI_wrt_tau_rec n1 alpha1 PI1).
Proof.
pose proof tysubst_PI_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_spec_rec : lngen.

(* end hide *)

Lemma tysubst_tau_spec :
forall tau1 tau2 alpha1,
  tysubst_tau tau2 alpha1 tau1 = open_tau_wrt_tau (close_tau_wrt_tau alpha1 tau1) tau2.
Proof.
unfold close_tau_wrt_tau; unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_spec : lngen.

Lemma tysubst_tyrcd_spec :
forall tyrcd1 tau1 alpha1,
  tysubst_tyrcd tau1 alpha1 tyrcd1 = open_tyrcd_wrt_tau (close_tyrcd_wrt_tau alpha1 tyrcd1) tau1.
Proof.
unfold close_tyrcd_wrt_tau; unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tyrcd_spec : lngen.

Lemma tysubst_D_spec :
forall D1 tau1 alpha1,
  tysubst_D tau1 alpha1 D1 = open_D_wrt_tau (close_D_wrt_tau alpha1 D1) tau1.
Proof.
unfold close_D_wrt_tau; unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_D_spec : lngen.

Lemma tysubst_TS_spec :
forall TS1 tau1 alpha1,
  tysubst_TS tau1 alpha1 TS1 = open_TS_wrt_tau (close_TS_wrt_tau alpha1 TS1) tau1.
Proof.
unfold close_TS_wrt_tau; unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_spec : lngen.

Lemma tysubst_G_spec :
forall G1 tau1 alpha1,
  tysubst_G tau1 alpha1 G1 = open_G_wrt_tau (close_G_wrt_tau alpha1 G1) tau1.
Proof.
unfold close_G_wrt_tau; unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_G_spec : lngen.

Lemma tysubst_H_spec :
forall H1 tau1 alpha1,
  tysubst_H tau1 alpha1 H1 = open_H_wrt_tau (close_H_wrt_tau alpha1 H1) tau1.
Proof.
unfold close_H_wrt_tau; unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_H_spec : lngen.

Lemma tsubst_t_spec :
forall t1 t2 x1,
  tsubst_t t2 x1 t1 = open_t_wrt_t (close_t_wrt_t x1 t1) t2.
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_spec : lngen.

Lemma tsubst_tmrcd_spec :
forall tmrcd1 t1 x1,
  tsubst_tmrcd t1 x1 tmrcd1 = open_tmrcd_wrt_t (close_tmrcd_wrt_t x1 tmrcd1) t1.
Proof.
unfold close_tmrcd_wrt_t; unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_spec : lngen.

Lemma tysubst_t_spec :
forall t1 tau1 alpha1,
  tysubst_t tau1 alpha1 t1 = open_t_wrt_tau (close_t_wrt_tau alpha1 t1) tau1.
Proof.
unfold close_t_wrt_tau; unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_spec : lngen.

Lemma tysubst_tmrcd_spec :
forall tmrcd1 tau1 alpha1,
  tysubst_tmrcd tau1 alpha1 tmrcd1 = open_tmrcd_wrt_tau (close_tmrcd_wrt_tau alpha1 tmrcd1) tau1.
Proof.
unfold close_tmrcd_wrt_tau; unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_spec : lngen.

Lemma tsubst_K_spec :
forall K1 t1 x1,
  tsubst_K t1 x1 K1 = open_K_wrt_t (close_K_wrt_t x1 K1) t1.
Proof.
unfold close_K_wrt_t; unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_spec : lngen.

Lemma tysubst_K_spec :
forall K1 tau1 alpha1,
  tysubst_K tau1 alpha1 K1 = open_K_wrt_tau (close_K_wrt_tau alpha1 K1) tau1.
Proof.
unfold close_K_wrt_tau; unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_spec : lngen.

Lemma tsubst_Krcd_spec :
forall Krcd1 t1 x1,
  tsubst_Krcd t1 x1 Krcd1 = open_Krcd_wrt_t (close_Krcd_wrt_t x1 Krcd1) t1.
Proof.
unfold close_Krcd_wrt_t; unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_spec : lngen.

Lemma tysubst_Krcd_spec :
forall Krcd1 tau1 alpha1,
  tysubst_Krcd tau1 alpha1 Krcd1 = open_Krcd_wrt_tau (close_Krcd_wrt_tau alpha1 Krcd1) tau1.
Proof.
unfold close_Krcd_wrt_tau; unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_spec : lngen.

Lemma tysubst_Tau_spec :
forall Tau1 tau1 alpha1,
  tysubst_Tau tau1 alpha1 Tau1 = open_Tau_wrt_tau (close_Tau_wrt_tau alpha1 Tau1) tau1.
Proof.
unfold close_Tau_wrt_tau; unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Tau_spec : lngen.

Lemma tysubst_PI_spec :
forall PI1 tau1 alpha1,
  tysubst_PI tau1 alpha1 PI1 = open_PI_wrt_tau (close_PI_wrt_tau alpha1 PI1) tau1.
Proof.
unfold close_PI_wrt_tau; unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_PI_spec : lngen.

(* begin hide *)

Lemma tysubst_tau_tysubst_tau_tysubst_tyrcd_tysubst_tyrcd_mutual :
(forall tau1 tau2 tau3 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 <> alpha1 ->
  tysubst_tau tau2 alpha1 (tysubst_tau tau3 alpha2 tau1) = tysubst_tau (tysubst_tau tau2 alpha1 tau3) alpha2 (tysubst_tau tau2 alpha1 tau1)) /\
(forall tyrcd1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_tyrcd tau1 alpha1 (tysubst_tyrcd tau2 alpha2 tyrcd1) = tysubst_tyrcd (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_tyrcd tau1 alpha1 tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_tysubst_tau :
forall tau1 tau2 tau3 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 <> alpha1 ->
  tysubst_tau tau2 alpha1 (tysubst_tau tau3 alpha2 tau1) = tysubst_tau (tysubst_tau tau2 alpha1 tau3) alpha2 (tysubst_tau tau2 alpha1 tau1).
Proof.
pose proof tysubst_tau_tysubst_tau_tysubst_tyrcd_tysubst_tyrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_tysubst_tau : lngen.

Lemma tysubst_tyrcd_tysubst_tyrcd :
forall tyrcd1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_tyrcd tau1 alpha1 (tysubst_tyrcd tau2 alpha2 tyrcd1) = tysubst_tyrcd (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_tyrcd tau1 alpha1 tyrcd1).
Proof.
pose proof tysubst_tau_tysubst_tau_tysubst_tyrcd_tysubst_tyrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_tysubst_tyrcd : lngen.

(* begin hide *)

Lemma tysubst_D_tysubst_D_mutual :
(forall D1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_D tau1 alpha1 (tysubst_D tau2 alpha2 D1) = tysubst_D (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_D tau1 alpha1 D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_D_tysubst_D :
forall D1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_D tau1 alpha1 (tysubst_D tau2 alpha2 D1) = tysubst_D (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_D tau1 alpha1 D1).
Proof.
pose proof tysubst_D_tysubst_D_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_tysubst_D : lngen.

(* begin hide *)

Lemma tysubst_TS_tysubst_TS_mutual :
(forall TS1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_TS tau1 alpha1 (tysubst_TS tau2 alpha2 TS1) = tysubst_TS (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_TS tau1 alpha1 TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_TS_tysubst_TS :
forall TS1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_TS tau1 alpha1 (tysubst_TS tau2 alpha2 TS1) = tysubst_TS (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_TS tau1 alpha1 TS1).
Proof.
pose proof tysubst_TS_tysubst_TS_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_tysubst_TS : lngen.

(* begin hide *)

Lemma tysubst_G_tysubst_G_mutual :
(forall G1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_G tau1 alpha1 (tysubst_G tau2 alpha2 G1) = tysubst_G (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_G tau1 alpha1 G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_G_tysubst_G :
forall G1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_G tau1 alpha1 (tysubst_G tau2 alpha2 G1) = tysubst_G (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_G tau1 alpha1 G1).
Proof.
pose proof tysubst_G_tysubst_G_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_tysubst_G : lngen.

(* begin hide *)

Lemma tysubst_H_tysubst_H_mutual :
(forall H1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_H tau1 alpha1 (tysubst_H tau2 alpha2 H1) = tysubst_H (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_H tau1 alpha1 H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_H_tysubst_H :
forall H1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_H tau1 alpha1 (tysubst_H tau2 alpha2 H1) = tysubst_H (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_H tau1 alpha1 H1).
Proof.
pose proof tysubst_H_tysubst_H_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_tysubst_H : lngen.

(* begin hide *)

Lemma tsubst_t_tsubst_t_tsubst_tmrcd_tsubst_tmrcd_mutual :
(forall t1 t2 t3 x2 x1,
  x2 `notin` fv_t t2 ->
  x2 <> x1 ->
  tsubst_t t2 x1 (tsubst_t t3 x2 t1) = tsubst_t (tsubst_t t2 x1 t3) x2 (tsubst_t t2 x1 t1)) /\
(forall tmrcd1 t1 t2 x2 x1,
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  tsubst_tmrcd t1 x1 (tsubst_tmrcd t2 x2 tmrcd1) = tsubst_tmrcd (tsubst_t t1 x1 t2) x2 (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_tsubst_t :
forall t1 t2 t3 x2 x1,
  x2 `notin` fv_t t2 ->
  x2 <> x1 ->
  tsubst_t t2 x1 (tsubst_t t3 x2 t1) = tsubst_t (tsubst_t t2 x1 t3) x2 (tsubst_t t2 x1 t1).
Proof.
pose proof tsubst_t_tsubst_t_tsubst_tmrcd_tsubst_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_tsubst_t : lngen.

Lemma tsubst_tmrcd_tsubst_tmrcd :
forall tmrcd1 t1 t2 x2 x1,
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  tsubst_tmrcd t1 x1 (tsubst_tmrcd t2 x2 tmrcd1) = tsubst_tmrcd (tsubst_t t1 x1 t2) x2 (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof tsubst_t_tsubst_t_tsubst_tmrcd_tsubst_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_tsubst_tmrcd : lngen.

(* begin hide *)

Lemma tsubst_t_tysubst_t_tsubst_tmrcd_tysubst_tmrcd_mutual :
(forall t1 t2 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t2 ->
  tsubst_t t2 x1 (tysubst_t tau1 alpha1 t1) = tysubst_t tau1 alpha1 (tsubst_t t2 x1 t1)) /\
(forall tmrcd1 t1 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t1 ->
  tsubst_tmrcd t1 x1 (tysubst_tmrcd tau1 alpha1 tmrcd1) = tysubst_tmrcd tau1 alpha1 (tsubst_tmrcd t1 x1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_tysubst_t :
forall t1 t2 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t2 ->
  tsubst_t t2 x1 (tysubst_t tau1 alpha1 t1) = tysubst_t tau1 alpha1 (tsubst_t t2 x1 t1).
Proof.
pose proof tsubst_t_tysubst_t_tsubst_tmrcd_tysubst_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_tysubst_t : lngen.

Lemma tsubst_tmrcd_tysubst_tmrcd :
forall tmrcd1 t1 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t1 ->
  tsubst_tmrcd t1 x1 (tysubst_tmrcd tau1 alpha1 tmrcd1) = tysubst_tmrcd tau1 alpha1 (tsubst_tmrcd t1 x1 tmrcd1).
Proof.
pose proof tsubst_t_tysubst_t_tsubst_tmrcd_tysubst_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_tysubst_tmrcd : lngen.

(* begin hide *)

Lemma tysubst_t_tsubst_t_tysubst_tmrcd_tsubst_tmrcd_mutual :
(forall t1 tau1 t2 x1 alpha1,
  tysubst_t tau1 alpha1 (tsubst_t t2 x1 t1) = tsubst_t (tysubst_t tau1 alpha1 t2) x1 (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 t1 x1 alpha1,
  tysubst_tmrcd tau1 alpha1 (tsubst_tmrcd t1 x1 tmrcd1) = tsubst_tmrcd (tysubst_t tau1 alpha1 t1) x1 (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_tsubst_t :
forall t1 tau1 t2 x1 alpha1,
  tysubst_t tau1 alpha1 (tsubst_t t2 x1 t1) = tsubst_t (tysubst_t tau1 alpha1 t2) x1 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_t_tsubst_t_tysubst_tmrcd_tsubst_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_tsubst_t : lngen.

Lemma tysubst_tmrcd_tsubst_tmrcd :
forall tmrcd1 tau1 t1 x1 alpha1,
  tysubst_tmrcd tau1 alpha1 (tsubst_tmrcd t1 x1 tmrcd1) = tsubst_tmrcd (tysubst_t tau1 alpha1 t1) x1 (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_tsubst_t_tysubst_tmrcd_tsubst_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_tsubst_tmrcd : lngen.

(* begin hide *)

Lemma tysubst_t_tysubst_t_tysubst_tmrcd_tysubst_tmrcd_mutual :
(forall t1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_t tau1 alpha1 (tysubst_t tau2 alpha2 t1) = tysubst_t (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_t tau1 alpha1 t1)) /\
(forall tmrcd1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_tmrcd tau1 alpha1 (tysubst_tmrcd tau2 alpha2 tmrcd1) = tysubst_tmrcd (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_tmrcd tau1 alpha1 tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_tysubst_t :
forall t1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_t tau1 alpha1 (tysubst_t tau2 alpha2 t1) = tysubst_t (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_t_tysubst_t_tysubst_tmrcd_tysubst_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_tysubst_t : lngen.

Lemma tysubst_tmrcd_tysubst_tmrcd :
forall tmrcd1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_tmrcd tau1 alpha1 (tysubst_tmrcd tau2 alpha2 tmrcd1) = tysubst_tmrcd (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_tmrcd tau1 alpha1 tmrcd1).
Proof.
pose proof tysubst_t_tysubst_t_tysubst_tmrcd_tysubst_tmrcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_tysubst_tmrcd : lngen.

(* begin hide *)

Lemma tsubst_K_tsubst_K_mutual :
(forall K1 t1 t2 x2 x1,
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  tsubst_K t1 x1 (tsubst_K t2 x2 K1) = tsubst_K (tsubst_t t1 x1 t2) x2 (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_tsubst_K :
forall K1 t1 t2 x2 x1,
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  tsubst_K t1 x1 (tsubst_K t2 x2 K1) = tsubst_K (tsubst_t t1 x1 t2) x2 (tsubst_K t1 x1 K1).
Proof.
pose proof tsubst_K_tsubst_K_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_tsubst_K : lngen.

(* begin hide *)

Lemma tsubst_K_tysubst_K_mutual :
(forall K1 t1 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t1 ->
  tsubst_K t1 x1 (tysubst_K tau1 alpha1 K1) = tysubst_K tau1 alpha1 (tsubst_K t1 x1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_tysubst_K :
forall K1 t1 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t1 ->
  tsubst_K t1 x1 (tysubst_K tau1 alpha1 K1) = tysubst_K tau1 alpha1 (tsubst_K t1 x1 K1).
Proof.
pose proof tsubst_K_tysubst_K_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_tysubst_K : lngen.

(* begin hide *)

Lemma tysubst_K_tsubst_K_mutual :
(forall K1 tau1 t1 x1 alpha1,
  tysubst_K tau1 alpha1 (tsubst_K t1 x1 K1) = tsubst_K (tysubst_t tau1 alpha1 t1) x1 (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_tsubst_K :
forall K1 tau1 t1 x1 alpha1,
  tysubst_K tau1 alpha1 (tsubst_K t1 x1 K1) = tsubst_K (tysubst_t tau1 alpha1 t1) x1 (tysubst_K tau1 alpha1 K1).
Proof.
pose proof tysubst_K_tsubst_K_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_tsubst_K : lngen.

(* begin hide *)

Lemma tysubst_K_tysubst_K_mutual :
(forall K1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_K tau1 alpha1 (tysubst_K tau2 alpha2 K1) = tysubst_K (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_K tau1 alpha1 K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_tysubst_K :
forall K1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_K tau1 alpha1 (tysubst_K tau2 alpha2 K1) = tysubst_K (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_K tau1 alpha1 K1).
Proof.
pose proof tysubst_K_tysubst_K_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_tysubst_K : lngen.

(* begin hide *)

Lemma tsubst_Krcd_tsubst_Krcd_mutual :
(forall Krcd1 t1 t2 x2 x1,
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  tsubst_Krcd t1 x1 (tsubst_Krcd t2 x2 Krcd1) = tsubst_Krcd (tsubst_t t1 x1 t2) x2 (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_tsubst_Krcd :
forall Krcd1 t1 t2 x2 x1,
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  tsubst_Krcd t1 x1 (tsubst_Krcd t2 x2 Krcd1) = tsubst_Krcd (tsubst_t t1 x1 t2) x2 (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_tsubst_Krcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_tsubst_Krcd : lngen.

(* begin hide *)

Lemma tsubst_Krcd_tysubst_Krcd_mutual :
(forall Krcd1 t1 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t1 ->
  tsubst_Krcd t1 x1 (tysubst_Krcd tau1 alpha1 Krcd1) = tysubst_Krcd tau1 alpha1 (tsubst_Krcd t1 x1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_tysubst_Krcd :
forall Krcd1 t1 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t1 ->
  tsubst_Krcd t1 x1 (tysubst_Krcd tau1 alpha1 Krcd1) = tysubst_Krcd tau1 alpha1 (tsubst_Krcd t1 x1 Krcd1).
Proof.
pose proof tsubst_Krcd_tysubst_Krcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_tysubst_Krcd : lngen.

(* begin hide *)

Lemma tysubst_Krcd_tsubst_Krcd_mutual :
(forall Krcd1 tau1 t1 x1 alpha1,
  tysubst_Krcd tau1 alpha1 (tsubst_Krcd t1 x1 Krcd1) = tsubst_Krcd (tysubst_t tau1 alpha1 t1) x1 (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_tsubst_Krcd :
forall Krcd1 tau1 t1 x1 alpha1,
  tysubst_Krcd tau1 alpha1 (tsubst_Krcd t1 x1 Krcd1) = tsubst_Krcd (tysubst_t tau1 alpha1 t1) x1 (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_tsubst_Krcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_tsubst_Krcd : lngen.

(* begin hide *)

Lemma tysubst_Krcd_tysubst_Krcd_mutual :
(forall Krcd1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_Krcd tau1 alpha1 (tysubst_Krcd tau2 alpha2 Krcd1) = tysubst_Krcd (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_Krcd tau1 alpha1 Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_tysubst_Krcd :
forall Krcd1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_Krcd tau1 alpha1 (tysubst_Krcd tau2 alpha2 Krcd1) = tysubst_Krcd (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_Krcd tau1 alpha1 Krcd1).
Proof.
pose proof tysubst_Krcd_tysubst_Krcd_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_tysubst_Krcd : lngen.

(* begin hide *)

Lemma tysubst_Tau_tysubst_Tau_mutual :
(forall Tau1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_Tau tau1 alpha1 (tysubst_Tau tau2 alpha2 Tau1) = tysubst_Tau (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_Tau tau1 alpha1 Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Tau_tysubst_Tau :
forall Tau1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_Tau tau1 alpha1 (tysubst_Tau tau2 alpha2 Tau1) = tysubst_Tau (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_Tau tau1 alpha1 Tau1).
Proof.
pose proof tysubst_Tau_tysubst_Tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_tysubst_Tau : lngen.

(* begin hide *)

Lemma tysubst_PI_tysubst_PI_mutual :
(forall PI1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_PI tau1 alpha1 (tysubst_PI tau2 alpha2 PI1) = tysubst_PI (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_PI tau1 alpha1 PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_PI_tysubst_PI :
forall PI1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_PI tau1 alpha1 (tysubst_PI tau2 alpha2 PI1) = tysubst_PI (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_PI tau1 alpha1 PI1).
Proof.
pose proof tysubst_PI_tysubst_PI_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_tysubst_PI : lngen.

(* begin hide *)

Lemma tysubst_tau_close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_tysubst_tyrcd_close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec_mutual :
(forall tau2 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_tau tau1 alpha1 tau2 = close_tau_wrt_tau_rec n1 alpha2 (tysubst_tau tau1 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha2) tau2))) *
(forall tyrcd1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_tyrcd tyrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_tyrcd tau1 alpha1 tyrcd1 = close_tyrcd_wrt_tau_rec n1 alpha2 (tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha2) tyrcd1))).
Proof.
apply_mutual_ind tau_tyrcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_tau_close_tau_wrt_tau_rec_open_tau_wrt_tau_rec :
forall tau2 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_tau tau1 alpha1 tau2 = close_tau_wrt_tau_rec n1 alpha2 (tysubst_tau tau1 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha2) tau2)).
Proof.
pose proof tysubst_tau_close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_tysubst_tyrcd_close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_close_tau_wrt_tau_rec_open_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_tyrcd_close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec :
forall tyrcd1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_tyrcd tyrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_tyrcd tau1 alpha1 tyrcd1 = close_tyrcd_wrt_tau_rec n1 alpha2 (tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha2) tyrcd1)).
Proof.
pose proof tysubst_tau_close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_tysubst_tyrcd_close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_close_tyrcd_wrt_tau_rec_open_tyrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_D_close_D_wrt_tau_rec_open_D_wrt_tau_rec_mutual :
(forall D1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_D D1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_D tau1 alpha1 D1 = close_D_wrt_tau_rec n1 alpha2 (tysubst_D tau1 alpha1 (open_D_wrt_tau_rec n1 (tau_var_f alpha2) D1))).
Proof.
apply_mutual_ind D_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_D_close_D_wrt_tau_rec_open_D_wrt_tau_rec :
forall D1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_D D1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_D tau1 alpha1 D1 = close_D_wrt_tau_rec n1 alpha2 (tysubst_D tau1 alpha1 (open_D_wrt_tau_rec n1 (tau_var_f alpha2) D1)).
Proof.
pose proof tysubst_D_close_D_wrt_tau_rec_open_D_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_close_D_wrt_tau_rec_open_D_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_TS_close_TS_wrt_tau_rec_open_TS_wrt_tau_rec_mutual :
(forall TS1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_TS TS1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_TS tau1 alpha1 TS1 = close_TS_wrt_tau_rec n1 alpha2 (tysubst_TS tau1 alpha1 (open_TS_wrt_tau_rec n1 (tau_var_f alpha2) TS1))).
Proof.
apply_mutual_ind TS_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_TS_close_TS_wrt_tau_rec_open_TS_wrt_tau_rec :
forall TS1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_TS TS1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_TS tau1 alpha1 TS1 = close_TS_wrt_tau_rec n1 alpha2 (tysubst_TS tau1 alpha1 (open_TS_wrt_tau_rec n1 (tau_var_f alpha2) TS1)).
Proof.
pose proof tysubst_TS_close_TS_wrt_tau_rec_open_TS_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_close_TS_wrt_tau_rec_open_TS_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_G_close_G_wrt_tau_rec_open_G_wrt_tau_rec_mutual :
(forall G1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_G G1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_G tau1 alpha1 G1 = close_G_wrt_tau_rec n1 alpha2 (tysubst_G tau1 alpha1 (open_G_wrt_tau_rec n1 (tau_var_f alpha2) G1))).
Proof.
apply_mutual_ind G_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_G_close_G_wrt_tau_rec_open_G_wrt_tau_rec :
forall G1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_G G1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_G tau1 alpha1 G1 = close_G_wrt_tau_rec n1 alpha2 (tysubst_G tau1 alpha1 (open_G_wrt_tau_rec n1 (tau_var_f alpha2) G1)).
Proof.
pose proof tysubst_G_close_G_wrt_tau_rec_open_G_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_close_G_wrt_tau_rec_open_G_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_H_close_H_wrt_tau_rec_open_H_wrt_tau_rec_mutual :
(forall H1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_H H1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_H tau1 alpha1 H1 = close_H_wrt_tau_rec n1 alpha2 (tysubst_H tau1 alpha1 (open_H_wrt_tau_rec n1 (tau_var_f alpha2) H1))).
Proof.
apply_mutual_ind H_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_H_close_H_wrt_tau_rec_open_H_wrt_tau_rec :
forall H1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_H H1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_H tau1 alpha1 H1 = close_H_wrt_tau_rec n1 alpha2 (tysubst_H tau1 alpha1 (open_H_wrt_tau_rec n1 (tau_var_f alpha2) H1)).
Proof.
pose proof tysubst_H_close_H_wrt_tau_rec_open_H_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_close_H_wrt_tau_rec_open_H_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_tsubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual :
(forall t2 t1 x1 x2 n1,
  x2 `notin` fv_t t2 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_t_rec n1 x2 (tsubst_t t1 x1 (open_t_wrt_t_rec n1 (t_var_f x2) t2))) *
(forall tmrcd1 t1 x1 x2 n1,
  x2 `notin` fv_tmrcd tmrcd1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_tmrcd t1 x1 tmrcd1 = close_tmrcd_wrt_t_rec n1 x2 (tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t_rec n1 (t_var_f x2) tmrcd1))).
Proof.
apply_mutual_ind t_tmrcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec :
forall t2 t1 x1 x2 n1,
  x2 `notin` fv_t t2 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_t_rec n1 x2 (tsubst_t t1 x1 (open_t_wrt_t_rec n1 (t_var_f x2) t2)).
Proof.
pose proof tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_tsubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec :
forall tmrcd1 t1 x1 x2 n1,
  x2 `notin` fv_tmrcd tmrcd1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_tmrcd t1 x1 tmrcd1 = close_tmrcd_wrt_t_rec n1 x2 (tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t_rec n1 (t_var_f x2) tmrcd1)).
Proof.
pose proof tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_tsubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_tsubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual :
(forall t2 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_tau_rec n1 alpha1 (tsubst_t t1 x1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t2))) *
(forall tmrcd1 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_tmrcd t1 x1 tmrcd1 = close_tmrcd_wrt_tau_rec n1 alpha1 (tsubst_tmrcd t1 x1 (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1))).
Proof.
apply_mutual_ind t_tmrcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec :
forall t2 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_tau_rec n1 alpha1 (tsubst_t t1 x1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t2)).
Proof.
pose proof tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_tsubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec :
forall tmrcd1 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_tmrcd t1 x1 tmrcd1 = close_tmrcd_wrt_tau_rec n1 alpha1 (tsubst_tmrcd t1 x1 (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1)).
Proof.
pose proof tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_tsubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_tysubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual :
(forall t1 tau1 alpha1 x1 n1,
  x1 `notin` fv_t t1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_t_rec n1 x1 (tysubst_t tau1 alpha1 (open_t_wrt_t_rec n1 (t_var_f x1) t1))) *
(forall tmrcd1 tau1 alpha1 x1 n1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  tysubst_tmrcd tau1 alpha1 tmrcd1 = close_tmrcd_wrt_t_rec n1 x1 (tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1))).
Proof.
apply_mutual_ind t_tmrcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec :
forall t1 tau1 alpha1 x1 n1,
  x1 `notin` fv_t t1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_t_rec n1 x1 (tysubst_t tau1 alpha1 (open_t_wrt_t_rec n1 (t_var_f x1) t1)).
Proof.
pose proof tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_tysubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec :
forall tmrcd1 tau1 alpha1 x1 n1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  tysubst_tmrcd tau1 alpha1 tmrcd1 = close_tmrcd_wrt_t_rec n1 x1 (tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1)).
Proof.
pose proof tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_tysubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_close_tmrcd_wrt_t_rec_open_tmrcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_tysubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual :
(forall t1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_t t1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_tau_rec n1 alpha2 (tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha2) t1))) *
(forall tmrcd1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_tmrcd tmrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_tmrcd tau1 alpha1 tmrcd1 = close_tmrcd_wrt_tau_rec n1 alpha2 (tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha2) tmrcd1))).
Proof.
apply_mutual_ind t_tmrcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec :
forall t1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_t t1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_tau_rec n1 alpha2 (tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha2) t1)).
Proof.
pose proof tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_tysubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec :
forall tmrcd1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_tmrcd tmrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_tmrcd tau1 alpha1 tmrcd1 = close_tmrcd_wrt_tau_rec n1 alpha2 (tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha2) tmrcd1)).
Proof.
pose proof tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_tysubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_close_tmrcd_wrt_tau_rec_open_tmrcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_close_K_wrt_t_rec_open_K_wrt_t_rec_mutual :
(forall K1 t1 x1 x2 n1,
  x2 `notin` fv_K K1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_K t1 x1 K1 = close_K_wrt_t_rec n1 x2 (tsubst_K t1 x1 (open_K_wrt_t_rec n1 (t_var_f x2) K1))).
Proof.
apply_mutual_ind K_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_close_K_wrt_t_rec_open_K_wrt_t_rec :
forall K1 t1 x1 x2 n1,
  x2 `notin` fv_K K1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_K t1 x1 K1 = close_K_wrt_t_rec n1 x2 (tsubst_K t1 x1 (open_K_wrt_t_rec n1 (t_var_f x2) K1)).
Proof.
pose proof tsubst_K_close_K_wrt_t_rec_open_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_close_K_wrt_t_rec_open_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_close_K_wrt_tau_rec_open_K_wrt_tau_rec_mutual :
(forall K1 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_K K1 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_K t1 x1 K1 = close_K_wrt_tau_rec n1 alpha1 (tsubst_K t1 x1 (open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1))).
Proof.
apply_mutual_ind K_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_K_close_K_wrt_tau_rec_open_K_wrt_tau_rec :
forall K1 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_K K1 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_K t1 x1 K1 = close_K_wrt_tau_rec n1 alpha1 (tsubst_K t1 x1 (open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1)).
Proof.
pose proof tsubst_K_close_K_wrt_tau_rec_open_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_close_K_wrt_tau_rec_open_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_close_K_wrt_t_rec_open_K_wrt_t_rec_mutual :
(forall K1 tau1 alpha1 x1 n1,
  x1 `notin` fv_K K1 ->
  tysubst_K tau1 alpha1 K1 = close_K_wrt_t_rec n1 x1 (tysubst_K tau1 alpha1 (open_K_wrt_t_rec n1 (t_var_f x1) K1))).
Proof.
apply_mutual_ind K_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_close_K_wrt_t_rec_open_K_wrt_t_rec :
forall K1 tau1 alpha1 x1 n1,
  x1 `notin` fv_K K1 ->
  tysubst_K tau1 alpha1 K1 = close_K_wrt_t_rec n1 x1 (tysubst_K tau1 alpha1 (open_K_wrt_t_rec n1 (t_var_f x1) K1)).
Proof.
pose proof tysubst_K_close_K_wrt_t_rec_open_K_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_close_K_wrt_t_rec_open_K_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_close_K_wrt_tau_rec_open_K_wrt_tau_rec_mutual :
(forall K1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_K K1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_K tau1 alpha1 K1 = close_K_wrt_tau_rec n1 alpha2 (tysubst_K tau1 alpha1 (open_K_wrt_tau_rec n1 (tau_var_f alpha2) K1))).
Proof.
apply_mutual_ind K_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_K_close_K_wrt_tau_rec_open_K_wrt_tau_rec :
forall K1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_K K1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_K tau1 alpha1 K1 = close_K_wrt_tau_rec n1 alpha2 (tysubst_K tau1 alpha1 (open_K_wrt_tau_rec n1 (tau_var_f alpha2) K1)).
Proof.
pose proof tysubst_K_close_K_wrt_tau_rec_open_K_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_close_K_wrt_tau_rec_open_K_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec_mutual :
(forall Krcd1 t1 x1 x2 n1,
  x2 `notin` fv_Krcd Krcd1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_Krcd t1 x1 Krcd1 = close_Krcd_wrt_t_rec n1 x2 (tsubst_Krcd t1 x1 (open_Krcd_wrt_t_rec n1 (t_var_f x2) Krcd1))).
Proof.
apply_mutual_ind Krcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec :
forall Krcd1 t1 x1 x2 n1,
  x2 `notin` fv_Krcd Krcd1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_Krcd t1 x1 Krcd1 = close_Krcd_wrt_t_rec n1 x2 (tsubst_Krcd t1 x1 (open_Krcd_wrt_t_rec n1 (t_var_f x2) Krcd1)).
Proof.
pose proof tsubst_Krcd_close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_Krcd t1 x1 Krcd1 = close_Krcd_wrt_tau_rec n1 alpha1 (tsubst_Krcd t1 x1 (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1))).
Proof.
apply_mutual_ind Krcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_Krcd_close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec :
forall Krcd1 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_Krcd t1 x1 Krcd1 = close_Krcd_wrt_tau_rec n1 alpha1 (tsubst_Krcd t1 x1 (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1)).
Proof.
pose proof tsubst_Krcd_close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec_mutual :
(forall Krcd1 tau1 alpha1 x1 n1,
  x1 `notin` fv_Krcd Krcd1 ->
  tysubst_Krcd tau1 alpha1 Krcd1 = close_Krcd_wrt_t_rec n1 x1 (tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1))).
Proof.
apply_mutual_ind Krcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec :
forall Krcd1 tau1 alpha1 x1 n1,
  x1 `notin` fv_Krcd Krcd1 ->
  tysubst_Krcd tau1 alpha1 Krcd1 = close_Krcd_wrt_t_rec n1 x1 (tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1)).
Proof.
pose proof tysubst_Krcd_close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_close_Krcd_wrt_t_rec_open_Krcd_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec_mutual :
(forall Krcd1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_Krcd Krcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_Krcd tau1 alpha1 Krcd1 = close_Krcd_wrt_tau_rec n1 alpha2 (tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha2) Krcd1))).
Proof.
apply_mutual_ind Krcd_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_Krcd_close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec :
forall Krcd1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_Krcd Krcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_Krcd tau1 alpha1 Krcd1 = close_Krcd_wrt_tau_rec n1 alpha2 (tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha2) Krcd1)).
Proof.
pose proof tysubst_Krcd_close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_close_Krcd_wrt_tau_rec_open_Krcd_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_Tau_close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec_mutual :
(forall Tau1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_Tau Tau1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_Tau tau1 alpha1 Tau1 = close_Tau_wrt_tau_rec n1 alpha2 (tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau_rec n1 (tau_var_f alpha2) Tau1))).
Proof.
apply_mutual_ind Tau_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_Tau_close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec :
forall Tau1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_Tau Tau1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_Tau tau1 alpha1 Tau1 = close_Tau_wrt_tau_rec n1 alpha2 (tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau_rec n1 (tau_var_f alpha2) Tau1)).
Proof.
pose proof tysubst_Tau_close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_close_Tau_wrt_tau_rec_open_Tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_PI_close_PI_wrt_tau_rec_open_PI_wrt_tau_rec_mutual :
(forall PI1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_PI PI1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_PI tau1 alpha1 PI1 = close_PI_wrt_tau_rec n1 alpha2 (tysubst_PI tau1 alpha1 (open_PI_wrt_tau_rec n1 (tau_var_f alpha2) PI1))).
Proof.
apply_mutual_ind PI_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_PI_close_PI_wrt_tau_rec_open_PI_wrt_tau_rec :
forall PI1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_PI PI1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_PI tau1 alpha1 PI1 = close_PI_wrt_tau_rec n1 alpha2 (tysubst_PI tau1 alpha1 (open_PI_wrt_tau_rec n1 (tau_var_f alpha2) PI1)).
Proof.
pose proof tysubst_PI_close_PI_wrt_tau_rec_open_PI_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_close_PI_wrt_tau_rec_open_PI_wrt_tau_rec : lngen.

(* end hide *)

Lemma tysubst_tau_close_tau_wrt_tau_open_tau_wrt_tau :
forall tau2 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_tau tau1 alpha1 tau2 = close_tau_wrt_tau alpha2 (tysubst_tau tau1 alpha1 (open_tau_wrt_tau tau2 (tau_var_f alpha2))).
Proof.
unfold close_tau_wrt_tau; unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_close_tau_wrt_tau_open_tau_wrt_tau : lngen.

Lemma tysubst_tyrcd_close_tyrcd_wrt_tau_open_tyrcd_wrt_tau :
forall tyrcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_tyrcd tyrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_tyrcd tau1 alpha1 tyrcd1 = close_tyrcd_wrt_tau alpha2 (tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau tyrcd1 (tau_var_f alpha2))).
Proof.
unfold close_tyrcd_wrt_tau; unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tyrcd_close_tyrcd_wrt_tau_open_tyrcd_wrt_tau : lngen.

Lemma tysubst_D_close_D_wrt_tau_open_D_wrt_tau :
forall D1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_D D1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_D tau1 alpha1 D1 = close_D_wrt_tau alpha2 (tysubst_D tau1 alpha1 (open_D_wrt_tau D1 (tau_var_f alpha2))).
Proof.
unfold close_D_wrt_tau; unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_D_close_D_wrt_tau_open_D_wrt_tau : lngen.

Lemma tysubst_TS_close_TS_wrt_tau_open_TS_wrt_tau :
forall TS1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_TS TS1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_TS tau1 alpha1 TS1 = close_TS_wrt_tau alpha2 (tysubst_TS tau1 alpha1 (open_TS_wrt_tau TS1 (tau_var_f alpha2))).
Proof.
unfold close_TS_wrt_tau; unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_close_TS_wrt_tau_open_TS_wrt_tau : lngen.

Lemma tysubst_G_close_G_wrt_tau_open_G_wrt_tau :
forall G1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_G G1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_G tau1 alpha1 G1 = close_G_wrt_tau alpha2 (tysubst_G tau1 alpha1 (open_G_wrt_tau G1 (tau_var_f alpha2))).
Proof.
unfold close_G_wrt_tau; unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_G_close_G_wrt_tau_open_G_wrt_tau : lngen.

Lemma tysubst_H_close_H_wrt_tau_open_H_wrt_tau :
forall H1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_H H1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_H tau1 alpha1 H1 = close_H_wrt_tau alpha2 (tysubst_H tau1 alpha1 (open_H_wrt_tau H1 (tau_var_f alpha2))).
Proof.
unfold close_H_wrt_tau; unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_H_close_H_wrt_tau_open_H_wrt_tau : lngen.

Lemma tsubst_t_close_t_wrt_t_open_t_wrt_t :
forall t2 t1 x1 x2,
  x2 `notin` fv_t t2 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  lc_t t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_t x2 (tsubst_t t1 x1 (open_t_wrt_t t2 (t_var_f x2))).
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_t_open_t_wrt_t : lngen.

Lemma tsubst_tmrcd_close_tmrcd_wrt_t_open_tmrcd_wrt_t :
forall tmrcd1 t1 x1 x2,
  x2 `notin` fv_tmrcd tmrcd1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  lc_t t1 ->
  tsubst_tmrcd t1 x1 tmrcd1 = close_tmrcd_wrt_t x2 (tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t tmrcd1 (t_var_f x2))).
Proof.
unfold close_tmrcd_wrt_t; unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_close_tmrcd_wrt_t_open_tmrcd_wrt_t : lngen.

Lemma tsubst_t_close_t_wrt_tau_open_t_wrt_tau :
forall t2 t1 x1 alpha1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  lc_t t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_tau alpha1 (tsubst_t t1 x1 (open_t_wrt_tau t2 (tau_var_f alpha1))).
Proof.
unfold close_t_wrt_tau; unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_tau_open_t_wrt_tau : lngen.

Lemma tsubst_tmrcd_close_tmrcd_wrt_tau_open_tmrcd_wrt_tau :
forall tmrcd1 t1 x1 alpha1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  alpha1 `notin` ftv_t t1 ->
  lc_t t1 ->
  tsubst_tmrcd t1 x1 tmrcd1 = close_tmrcd_wrt_tau alpha1 (tsubst_tmrcd t1 x1 (open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha1))).
Proof.
unfold close_tmrcd_wrt_tau; unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_close_tmrcd_wrt_tau_open_tmrcd_wrt_tau : lngen.

Lemma tysubst_t_close_t_wrt_t_open_t_wrt_t :
forall t1 tau1 alpha1 x1,
  x1 `notin` fv_t t1 ->
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_t x1 (tysubst_t tau1 alpha1 (open_t_wrt_t t1 (t_var_f x1))).
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_t_open_t_wrt_t : lngen.

Lemma tysubst_tmrcd_close_tmrcd_wrt_t_open_tmrcd_wrt_t :
forall tmrcd1 tau1 alpha1 x1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  lc_tau tau1 ->
  tysubst_tmrcd tau1 alpha1 tmrcd1 = close_tmrcd_wrt_t x1 (tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_t tmrcd1 (t_var_f x1))).
Proof.
unfold close_tmrcd_wrt_t; unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_close_tmrcd_wrt_t_open_tmrcd_wrt_t : lngen.

Lemma tysubst_t_close_t_wrt_tau_open_t_wrt_tau :
forall t1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_t t1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_tau alpha2 (tysubst_t tau1 alpha1 (open_t_wrt_tau t1 (tau_var_f alpha2))).
Proof.
unfold close_t_wrt_tau; unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_tau_open_t_wrt_tau : lngen.

Lemma tysubst_tmrcd_close_tmrcd_wrt_tau_open_tmrcd_wrt_tau :
forall tmrcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_tmrcd tmrcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_tmrcd tau1 alpha1 tmrcd1 = close_tmrcd_wrt_tau alpha2 (tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha2))).
Proof.
unfold close_tmrcd_wrt_tau; unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_close_tmrcd_wrt_tau_open_tmrcd_wrt_tau : lngen.

Lemma tsubst_K_close_K_wrt_t_open_K_wrt_t :
forall K1 t1 x1 x2,
  x2 `notin` fv_K K1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  lc_t t1 ->
  tsubst_K t1 x1 K1 = close_K_wrt_t x2 (tsubst_K t1 x1 (open_K_wrt_t K1 (t_var_f x2))).
Proof.
unfold close_K_wrt_t; unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_close_K_wrt_t_open_K_wrt_t : lngen.

Lemma tsubst_K_close_K_wrt_tau_open_K_wrt_tau :
forall K1 t1 x1 alpha1,
  alpha1 `notin` ftv_K K1 ->
  alpha1 `notin` ftv_t t1 ->
  lc_t t1 ->
  tsubst_K t1 x1 K1 = close_K_wrt_tau alpha1 (tsubst_K t1 x1 (open_K_wrt_tau K1 (tau_var_f alpha1))).
Proof.
unfold close_K_wrt_tau; unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_close_K_wrt_tau_open_K_wrt_tau : lngen.

Lemma tysubst_K_close_K_wrt_t_open_K_wrt_t :
forall K1 tau1 alpha1 x1,
  x1 `notin` fv_K K1 ->
  lc_tau tau1 ->
  tysubst_K tau1 alpha1 K1 = close_K_wrt_t x1 (tysubst_K tau1 alpha1 (open_K_wrt_t K1 (t_var_f x1))).
Proof.
unfold close_K_wrt_t; unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_close_K_wrt_t_open_K_wrt_t : lngen.

Lemma tysubst_K_close_K_wrt_tau_open_K_wrt_tau :
forall K1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_K K1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_K tau1 alpha1 K1 = close_K_wrt_tau alpha2 (tysubst_K tau1 alpha1 (open_K_wrt_tau K1 (tau_var_f alpha2))).
Proof.
unfold close_K_wrt_tau; unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_close_K_wrt_tau_open_K_wrt_tau : lngen.

Lemma tsubst_Krcd_close_Krcd_wrt_t_open_Krcd_wrt_t :
forall Krcd1 t1 x1 x2,
  x2 `notin` fv_Krcd Krcd1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  lc_t t1 ->
  tsubst_Krcd t1 x1 Krcd1 = close_Krcd_wrt_t x2 (tsubst_Krcd t1 x1 (open_Krcd_wrt_t Krcd1 (t_var_f x2))).
Proof.
unfold close_Krcd_wrt_t; unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_close_Krcd_wrt_t_open_Krcd_wrt_t : lngen.

Lemma tsubst_Krcd_close_Krcd_wrt_tau_open_Krcd_wrt_tau :
forall Krcd1 t1 x1 alpha1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  alpha1 `notin` ftv_t t1 ->
  lc_t t1 ->
  tsubst_Krcd t1 x1 Krcd1 = close_Krcd_wrt_tau alpha1 (tsubst_Krcd t1 x1 (open_Krcd_wrt_tau Krcd1 (tau_var_f alpha1))).
Proof.
unfold close_Krcd_wrt_tau; unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_close_Krcd_wrt_tau_open_Krcd_wrt_tau : lngen.

Lemma tysubst_Krcd_close_Krcd_wrt_t_open_Krcd_wrt_t :
forall Krcd1 tau1 alpha1 x1,
  x1 `notin` fv_Krcd Krcd1 ->
  lc_tau tau1 ->
  tysubst_Krcd tau1 alpha1 Krcd1 = close_Krcd_wrt_t x1 (tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_t Krcd1 (t_var_f x1))).
Proof.
unfold close_Krcd_wrt_t; unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_close_Krcd_wrt_t_open_Krcd_wrt_t : lngen.

Lemma tysubst_Krcd_close_Krcd_wrt_tau_open_Krcd_wrt_tau :
forall Krcd1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_Krcd Krcd1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_Krcd tau1 alpha1 Krcd1 = close_Krcd_wrt_tau alpha2 (tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau Krcd1 (tau_var_f alpha2))).
Proof.
unfold close_Krcd_wrt_tau; unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_close_Krcd_wrt_tau_open_Krcd_wrt_tau : lngen.

Lemma tysubst_Tau_close_Tau_wrt_tau_open_Tau_wrt_tau :
forall Tau1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_Tau Tau1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_Tau tau1 alpha1 Tau1 = close_Tau_wrt_tau alpha2 (tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau Tau1 (tau_var_f alpha2))).
Proof.
unfold close_Tau_wrt_tau; unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Tau_close_Tau_wrt_tau_open_Tau_wrt_tau : lngen.

Lemma tysubst_PI_close_PI_wrt_tau_open_PI_wrt_tau :
forall PI1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_PI PI1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_PI tau1 alpha1 PI1 = close_PI_wrt_tau alpha2 (tysubst_PI tau1 alpha1 (open_PI_wrt_tau PI1 (tau_var_f alpha2))).
Proof.
unfold close_PI_wrt_tau; unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_PI_close_PI_wrt_tau_open_PI_wrt_tau : lngen.

Lemma tysubst_tau_tau_fix :
forall alpha2 tau2 tau1 alpha1,
  lc_tau tau1 ->
  alpha2 `notin` ftv_tau tau1 `union` ftv_tau tau2 `union` singleton alpha1 ->
  tysubst_tau tau1 alpha1 (tau_fix tau2) = tau_fix (close_tau_wrt_tau alpha2 (tysubst_tau tau1 alpha1 (open_tau_wrt_tau tau2 (tau_var_f alpha2)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_tau_fix : lngen.

Lemma tysubst_TS_TS_polytype :
forall alpha2 sigma1 tau1 alpha1,
  lc_tau tau1 ->
  alpha2 `notin` ftv_tau tau1 `union` ftv_TS sigma1 `union` singleton alpha1 ->
  tysubst_TS tau1 alpha1 (TS_polytype sigma1) = TS_polytype (close_TS_wrt_tau alpha2 (tysubst_TS tau1 alpha1 (open_TS_wrt_tau sigma1 (tau_var_f alpha2)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_TS_polytype : lngen.

Lemma tsubst_t_t_function :
forall x2 t2 t1 x1,
  lc_t t1 ->
  x2 `notin` fv_t t1 `union` fv_t t2 `union` singleton x1 ->
  tsubst_t t1 x1 (t_function t2) = t_function (close_t_wrt_t x2 (tsubst_t t1 x1 (open_t_wrt_t t2 (t_var_f x2)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_t_t_function : lngen.

Lemma tsubst_t_t_genrec :
forall f1 t2 t1 x1,
  lc_t t1 ->
  f1 `notin` fv_t t1 `union` fv_t t2 `union` singleton x1 ->
  tsubst_t t1 x1 (t_genrec t2) = t_genrec (close_t_wrt_t f1 (tsubst_t t1 x1 (open_t_wrt_t t2 (t_var_f f1)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_t_t_genrec : lngen.

Lemma tsubst_t_t_let :
forall x2 t2 t3 t1 x1,
  lc_t t1 ->
  x2 `notin` fv_t t1 `union` fv_t t3 `union` singleton x1 ->
  tsubst_t t1 x1 (t_let t2 t3) = t_let (tsubst_t t1 x1 t2) (close_t_wrt_t x2 (tsubst_t t1 x1 (open_t_wrt_t t3 (t_var_f x2)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_t_t_let : lngen.

Lemma tysubst_t_t_function :
forall x1 t1 tau1 alpha1,
  lc_tau tau1 ->
  x1 `notin` fv_t t1 ->
  tysubst_t tau1 alpha1 (t_function t1) = t_function (close_t_wrt_t x1 (tysubst_t tau1 alpha1 (open_t_wrt_t t1 (t_var_f x1)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_t_t_function : lngen.

Lemma tysubst_t_t_genrec :
forall f1 t1 tau1 alpha1,
  lc_tau tau1 ->
  f1 `notin` fv_t t1 ->
  tysubst_t tau1 alpha1 (t_genrec t1) = t_genrec (close_t_wrt_t f1 (tysubst_t tau1 alpha1 (open_t_wrt_t t1 (t_var_f f1)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_t_t_genrec : lngen.

Lemma tysubst_t_t_let :
forall x1 t1 t2 tau1 alpha1,
  lc_tau tau1 ->
  x1 `notin` fv_t t2 ->
  tysubst_t tau1 alpha1 (t_let t1 t2) = t_let (tysubst_t tau1 alpha1 t1) (close_t_wrt_t x1 (tysubst_t tau1 alpha1 (open_t_wrt_t t2 (t_var_f x1)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_t_t_let : lngen.

(* begin hide *)

Lemma tysubst_tau_intro_rec_tysubst_tyrcd_intro_rec_mutual :
(forall tau1 alpha1 tau2 n1,
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau_rec n1 tau2 tau1 = tysubst_tau tau2 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1)) /\
(forall tyrcd1 alpha1 tau1 n1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1 = tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd1)).
Proof.
apply_mutual_ind tau_tyrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_intro_rec :
forall tau1 alpha1 tau2 n1,
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau_rec n1 tau2 tau1 = tysubst_tau tau2 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1).
Proof.
pose proof tysubst_tau_intro_rec_tysubst_tyrcd_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_intro_rec : lngen.
#[export] Hint Rewrite tysubst_tau_intro_rec using solve [auto] : lngen.

Lemma tysubst_tyrcd_intro_rec :
forall tyrcd1 alpha1 tau1 n1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  open_tyrcd_wrt_tau_rec n1 tau1 tyrcd1 = tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau_rec n1 (tau_var_f alpha1) tyrcd1).
Proof.
pose proof tysubst_tau_intro_rec_tysubst_tyrcd_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tyrcd_intro_rec : lngen.
#[export] Hint Rewrite tysubst_tyrcd_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_D_intro_rec_mutual :
(forall D1 alpha1 tau1 n1,
  alpha1 `notin` ftv_D D1 ->
  open_D_wrt_tau_rec n1 tau1 D1 = tysubst_D tau1 alpha1 (open_D_wrt_tau_rec n1 (tau_var_f alpha1) D1)).
Proof.
apply_mutual_ind D_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_D_intro_rec :
forall D1 alpha1 tau1 n1,
  alpha1 `notin` ftv_D D1 ->
  open_D_wrt_tau_rec n1 tau1 D1 = tysubst_D tau1 alpha1 (open_D_wrt_tau_rec n1 (tau_var_f alpha1) D1).
Proof.
pose proof tysubst_D_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_D_intro_rec : lngen.
#[export] Hint Rewrite tysubst_D_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_TS_intro_rec_mutual :
(forall TS1 alpha1 tau1 n1,
  alpha1 `notin` ftv_TS TS1 ->
  open_TS_wrt_tau_rec n1 tau1 TS1 = tysubst_TS tau1 alpha1 (open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS1)).
Proof.
apply_mutual_ind TS_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_TS_intro_rec :
forall TS1 alpha1 tau1 n1,
  alpha1 `notin` ftv_TS TS1 ->
  open_TS_wrt_tau_rec n1 tau1 TS1 = tysubst_TS tau1 alpha1 (open_TS_wrt_tau_rec n1 (tau_var_f alpha1) TS1).
Proof.
pose proof tysubst_TS_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_TS_intro_rec : lngen.
#[export] Hint Rewrite tysubst_TS_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_G_intro_rec_mutual :
(forall G1 alpha1 tau1 n1,
  alpha1 `notin` ftv_G G1 ->
  open_G_wrt_tau_rec n1 tau1 G1 = tysubst_G tau1 alpha1 (open_G_wrt_tau_rec n1 (tau_var_f alpha1) G1)).
Proof.
apply_mutual_ind G_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_G_intro_rec :
forall G1 alpha1 tau1 n1,
  alpha1 `notin` ftv_G G1 ->
  open_G_wrt_tau_rec n1 tau1 G1 = tysubst_G tau1 alpha1 (open_G_wrt_tau_rec n1 (tau_var_f alpha1) G1).
Proof.
pose proof tysubst_G_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_G_intro_rec : lngen.
#[export] Hint Rewrite tysubst_G_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_H_intro_rec_mutual :
(forall H1 alpha1 tau1 n1,
  alpha1 `notin` ftv_H H1 ->
  open_H_wrt_tau_rec n1 tau1 H1 = tysubst_H tau1 alpha1 (open_H_wrt_tau_rec n1 (tau_var_f alpha1) H1)).
Proof.
apply_mutual_ind H_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_H_intro_rec :
forall H1 alpha1 tau1 n1,
  alpha1 `notin` ftv_H H1 ->
  open_H_wrt_tau_rec n1 tau1 H1 = tysubst_H tau1 alpha1 (open_H_wrt_tau_rec n1 (tau_var_f alpha1) H1).
Proof.
pose proof tysubst_H_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_H_intro_rec : lngen.
#[export] Hint Rewrite tysubst_H_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tsubst_t_intro_rec_tsubst_tmrcd_intro_rec_mutual :
(forall t1 x1 t2 n1,
  x1 `notin` fv_t t1 ->
  open_t_wrt_t_rec n1 t2 t1 = tsubst_t t2 x1 (open_t_wrt_t_rec n1 (t_var_f x1) t1)) /\
(forall tmrcd1 x1 t1 n1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_t_rec n1 t1 tmrcd1 = tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_t_intro_rec :
forall t1 x1 t2 n1,
  x1 `notin` fv_t t1 ->
  open_t_wrt_t_rec n1 t2 t1 = tsubst_t t2 x1 (open_t_wrt_t_rec n1 (t_var_f x1) t1).
Proof.
pose proof tsubst_t_intro_rec_tsubst_tmrcd_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_intro_rec : lngen.
#[export] Hint Rewrite tsubst_t_intro_rec using solve [auto] : lngen.

Lemma tsubst_tmrcd_intro_rec :
forall tmrcd1 x1 t1 n1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_t_rec n1 t1 tmrcd1 = tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t_rec n1 (t_var_f x1) tmrcd1).
Proof.
pose proof tsubst_t_intro_rec_tsubst_tmrcd_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_tmrcd_intro_rec : lngen.
#[export] Hint Rewrite tsubst_tmrcd_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_t_intro_rec_tysubst_tmrcd_intro_rec_mutual :
(forall t1 alpha1 tau1 n1,
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau_rec n1 tau1 t1 = tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1)) /\
(forall tmrcd1 alpha1 tau1 n1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1 = tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1)).
Proof.
apply_mutual_ind t_tmrcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_t_intro_rec :
forall t1 alpha1 tau1 n1,
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau_rec n1 tau1 t1 = tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1).
Proof.
pose proof tysubst_t_intro_rec_tysubst_tmrcd_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_intro_rec : lngen.
#[export] Hint Rewrite tysubst_t_intro_rec using solve [auto] : lngen.

Lemma tysubst_tmrcd_intro_rec :
forall tmrcd1 alpha1 tau1 n1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_tau_rec n1 tau1 tmrcd1 = tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau_rec n1 (tau_var_f alpha1) tmrcd1).
Proof.
pose proof tysubst_t_intro_rec_tysubst_tmrcd_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tmrcd_intro_rec : lngen.
#[export] Hint Rewrite tysubst_tmrcd_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tsubst_K_intro_rec_mutual :
(forall K1 x1 t1 n1,
  x1 `notin` fv_K K1 ->
  open_K_wrt_t_rec n1 t1 K1 = tsubst_K t1 x1 (open_K_wrt_t_rec n1 (t_var_f x1) K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_K_intro_rec :
forall K1 x1 t1 n1,
  x1 `notin` fv_K K1 ->
  open_K_wrt_t_rec n1 t1 K1 = tsubst_K t1 x1 (open_K_wrt_t_rec n1 (t_var_f x1) K1).
Proof.
pose proof tsubst_K_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_K_intro_rec : lngen.
#[export] Hint Rewrite tsubst_K_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_K_intro_rec_mutual :
(forall K1 alpha1 tau1 n1,
  alpha1 `notin` ftv_K K1 ->
  open_K_wrt_tau_rec n1 tau1 K1 = tysubst_K tau1 alpha1 (open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1)).
Proof.
apply_mutual_ind K_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_K_intro_rec :
forall K1 alpha1 tau1 n1,
  alpha1 `notin` ftv_K K1 ->
  open_K_wrt_tau_rec n1 tau1 K1 = tysubst_K tau1 alpha1 (open_K_wrt_tau_rec n1 (tau_var_f alpha1) K1).
Proof.
pose proof tysubst_K_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_K_intro_rec : lngen.
#[export] Hint Rewrite tysubst_K_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tsubst_Krcd_intro_rec_mutual :
(forall Krcd1 x1 t1 n1,
  x1 `notin` fv_Krcd Krcd1 ->
  open_Krcd_wrt_t_rec n1 t1 Krcd1 = tsubst_Krcd t1 x1 (open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_Krcd_intro_rec :
forall Krcd1 x1 t1 n1,
  x1 `notin` fv_Krcd Krcd1 ->
  open_Krcd_wrt_t_rec n1 t1 Krcd1 = tsubst_Krcd t1 x1 (open_Krcd_wrt_t_rec n1 (t_var_f x1) Krcd1).
Proof.
pose proof tsubst_Krcd_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_Krcd_intro_rec : lngen.
#[export] Hint Rewrite tsubst_Krcd_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_Krcd_intro_rec_mutual :
(forall Krcd1 alpha1 tau1 n1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  open_Krcd_wrt_tau_rec n1 tau1 Krcd1 = tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1)).
Proof.
apply_mutual_ind Krcd_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Krcd_intro_rec :
forall Krcd1 alpha1 tau1 n1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  open_Krcd_wrt_tau_rec n1 tau1 Krcd1 = tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau_rec n1 (tau_var_f alpha1) Krcd1).
Proof.
pose proof tysubst_Krcd_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Krcd_intro_rec : lngen.
#[export] Hint Rewrite tysubst_Krcd_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_Tau_intro_rec_mutual :
(forall Tau1 alpha1 tau1 n1,
  alpha1 `notin` ftv_Tau Tau1 ->
  open_Tau_wrt_tau_rec n1 tau1 Tau1 = tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau1)).
Proof.
apply_mutual_ind Tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_Tau_intro_rec :
forall Tau1 alpha1 tau1 n1,
  alpha1 `notin` ftv_Tau Tau1 ->
  open_Tau_wrt_tau_rec n1 tau1 Tau1 = tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau_rec n1 (tau_var_f alpha1) Tau1).
Proof.
pose proof tysubst_Tau_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_Tau_intro_rec : lngen.
#[export] Hint Rewrite tysubst_Tau_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_PI_intro_rec_mutual :
(forall PI1 alpha1 tau1 n1,
  alpha1 `notin` ftv_PI PI1 ->
  open_PI_wrt_tau_rec n1 tau1 PI1 = tysubst_PI tau1 alpha1 (open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI1)).
Proof.
apply_mutual_ind PI_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_PI_intro_rec :
forall PI1 alpha1 tau1 n1,
  alpha1 `notin` ftv_PI PI1 ->
  open_PI_wrt_tau_rec n1 tau1 PI1 = tysubst_PI tau1 alpha1 (open_PI_wrt_tau_rec n1 (tau_var_f alpha1) PI1).
Proof.
pose proof tysubst_PI_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_PI_intro_rec : lngen.
#[export] Hint Rewrite tysubst_PI_intro_rec using solve [auto] : lngen.

Lemma tysubst_tau_intro :
forall alpha1 tau1 tau2,
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau tau1 tau2 = tysubst_tau tau2 alpha1 (open_tau_wrt_tau tau1 (tau_var_f alpha1)).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_intro : lngen.

Lemma tysubst_tyrcd_intro :
forall alpha1 tyrcd1 tau1,
  alpha1 `notin` ftv_tyrcd tyrcd1 ->
  open_tyrcd_wrt_tau tyrcd1 tau1 = tysubst_tyrcd tau1 alpha1 (open_tyrcd_wrt_tau tyrcd1 (tau_var_f alpha1)).
Proof.
unfold open_tyrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tyrcd_intro : lngen.

Lemma tysubst_D_intro :
forall alpha1 D1 tau1,
  alpha1 `notin` ftv_D D1 ->
  open_D_wrt_tau D1 tau1 = tysubst_D tau1 alpha1 (open_D_wrt_tau D1 (tau_var_f alpha1)).
Proof.
unfold open_D_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_D_intro : lngen.

Lemma tysubst_TS_intro :
forall alpha1 TS1 tau1,
  alpha1 `notin` ftv_TS TS1 ->
  open_TS_wrt_tau TS1 tau1 = tysubst_TS tau1 alpha1 (open_TS_wrt_tau TS1 (tau_var_f alpha1)).
Proof.
unfold open_TS_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_intro : lngen.

Lemma tysubst_G_intro :
forall alpha1 G1 tau1,
  alpha1 `notin` ftv_G G1 ->
  open_G_wrt_tau G1 tau1 = tysubst_G tau1 alpha1 (open_G_wrt_tau G1 (tau_var_f alpha1)).
Proof.
unfold open_G_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_G_intro : lngen.

Lemma tysubst_H_intro :
forall alpha1 H1 tau1,
  alpha1 `notin` ftv_H H1 ->
  open_H_wrt_tau H1 tau1 = tysubst_H tau1 alpha1 (open_H_wrt_tau H1 (tau_var_f alpha1)).
Proof.
unfold open_H_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_H_intro : lngen.

Lemma tsubst_t_intro :
forall x1 t1 t2,
  x1 `notin` fv_t t1 ->
  open_t_wrt_t t1 t2 = tsubst_t t2 x1 (open_t_wrt_t t1 (t_var_f x1)).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_intro : lngen.

Lemma tsubst_tmrcd_intro :
forall x1 tmrcd1 t1,
  x1 `notin` fv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_t tmrcd1 t1 = tsubst_tmrcd t1 x1 (open_tmrcd_wrt_t tmrcd1 (t_var_f x1)).
Proof.
unfold open_tmrcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_tmrcd_intro : lngen.

Lemma tysubst_t_intro :
forall alpha1 t1 tau1,
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau t1 tau1 = tysubst_t tau1 alpha1 (open_t_wrt_tau t1 (tau_var_f alpha1)).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_intro : lngen.

Lemma tysubst_tmrcd_intro :
forall alpha1 tmrcd1 tau1,
  alpha1 `notin` ftv_tmrcd tmrcd1 ->
  open_tmrcd_wrt_tau tmrcd1 tau1 = tysubst_tmrcd tau1 alpha1 (open_tmrcd_wrt_tau tmrcd1 (tau_var_f alpha1)).
Proof.
unfold open_tmrcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tmrcd_intro : lngen.

Lemma tsubst_K_intro :
forall x1 K1 t1,
  x1 `notin` fv_K K1 ->
  open_K_wrt_t K1 t1 = tsubst_K t1 x1 (open_K_wrt_t K1 (t_var_f x1)).
Proof.
unfold open_K_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_K_intro : lngen.

Lemma tysubst_K_intro :
forall alpha1 K1 tau1,
  alpha1 `notin` ftv_K K1 ->
  open_K_wrt_tau K1 tau1 = tysubst_K tau1 alpha1 (open_K_wrt_tau K1 (tau_var_f alpha1)).
Proof.
unfold open_K_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_K_intro : lngen.

Lemma tsubst_Krcd_intro :
forall x1 Krcd1 t1,
  x1 `notin` fv_Krcd Krcd1 ->
  open_Krcd_wrt_t Krcd1 t1 = tsubst_Krcd t1 x1 (open_Krcd_wrt_t Krcd1 (t_var_f x1)).
Proof.
unfold open_Krcd_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_Krcd_intro : lngen.

Lemma tysubst_Krcd_intro :
forall alpha1 Krcd1 tau1,
  alpha1 `notin` ftv_Krcd Krcd1 ->
  open_Krcd_wrt_tau Krcd1 tau1 = tysubst_Krcd tau1 alpha1 (open_Krcd_wrt_tau Krcd1 (tau_var_f alpha1)).
Proof.
unfold open_Krcd_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Krcd_intro : lngen.

Lemma tysubst_Tau_intro :
forall alpha1 Tau1 tau1,
  alpha1 `notin` ftv_Tau Tau1 ->
  open_Tau_wrt_tau Tau1 tau1 = tysubst_Tau tau1 alpha1 (open_Tau_wrt_tau Tau1 (tau_var_f alpha1)).
Proof.
unfold open_Tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_Tau_intro : lngen.

Lemma tysubst_PI_intro :
forall alpha1 PI1 tau1,
  alpha1 `notin` ftv_PI PI1 ->
  open_PI_wrt_tau PI1 tau1 = tysubst_PI tau1 alpha1 (open_PI_wrt_tau PI1 (tau_var_f alpha1)).
Proof.
unfold open_PI_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_PI_intro : lngen.

(* *********************************************************************** *)
(** * "Restore" tactics *)

Ltac default_auto ::= auto; tauto.
Ltac default_autorewrite ::= fail.
