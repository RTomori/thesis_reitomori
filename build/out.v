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

Scheme tau_ind' := Induction for tau Sort Prop.

Combined Scheme tau_mutind from tau_ind'.

Scheme tau_rec' := Induction for tau Sort Set.

Combined Scheme tau_mutrec from tau_rec'.

Scheme c_ind' := Induction for c Sort Prop.

Combined Scheme c_mutind from c_ind'.

Scheme c_rec' := Induction for c Sort Set.

Combined Scheme c_mutrec from c_rec'.

Scheme C_ind' := Induction for C Sort Prop
  with t_ind' := Induction for t Sort Prop.

Combined Scheme C_t_mutind from C_ind',t_ind'.

Scheme C_rec' := Induction for C Sort Set
  with t_rec' := Induction for t Sort Set.

Combined Scheme C_t_mutrec from C_rec',t_rec'.

Scheme TS_ind' := Induction for TS Sort Prop.

Combined Scheme TS_mutind from TS_ind'.

Scheme TS_rec' := Induction for TS Sort Set.

Combined Scheme TS_mutrec from TS_rec'.

Scheme G_ind' := Induction for G Sort Prop.

Combined Scheme G_mutind from G_ind'.

Scheme G_rec' := Induction for G Sort Set.

Combined Scheme G_mutrec from G_rec'.

Scheme N_ind' := Induction for N Sort Prop
  with P_ind' := Induction for P Sort Prop.

Combined Scheme N_P_mutind from N_ind',P_ind'.

Scheme N_rec' := Induction for N Sort Set
  with P_rec' := Induction for P Sort Set.

Combined Scheme N_P_mutrec from N_rec',P_rec'.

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

Fixpoint close_tau_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (tau1 : tau) {struct tau1} : tau :=
  match tau1 with
    | tau_arr tau2 tau3 => tau_arr (close_tau_wrt_tau_rec n1 alpha1 tau2) (close_tau_wrt_tau_rec n1 alpha1 tau3)
    | tau_bool => tau_bool
    | tau_int => tau_int
    | tau_unit => tau_unit
    | tau_var_f alpha2 => if (alpha1 == alpha2) then (tau_var_b n1) else (tau_var_f alpha2)
    | tau_var_b n2 => if (lt_ge_dec n2 n1) then (tau_var_b n2) else (tau_var_b (S n2))
    | tau_pair tau2 tau3 => tau_pair (close_tau_wrt_tau_rec n1 alpha1 tau2) (close_tau_wrt_tau_rec n1 alpha1 tau3)
    | tau_meet tau2 tau3 => tau_meet (close_tau_wrt_tau_rec n1 alpha1 tau2) (close_tau_wrt_tau_rec n1 alpha1 tau3)
    | tau_join tau2 tau3 => tau_join (close_tau_wrt_tau_rec n1 alpha1 tau2) (close_tau_wrt_tau_rec n1 alpha1 tau3)
    | tau_fix tau2 => tau_fix (close_tau_wrt_tau_rec (S n1) alpha1 tau2)
    | tau_rcd l1 tau2 => tau_rcd l1 (close_tau_wrt_tau_rec n1 alpha1 tau2)
    | tau_variant l1 tau2 => tau_variant l1 (close_tau_wrt_tau_rec n1 alpha1 tau2)
  end.

Definition close_tau_wrt_tau alpha1 tau1 := close_tau_wrt_tau_rec 0 alpha1 tau1.

Fixpoint close_C_wrt_t_rec (n1 : nat) (x1 : termvar) (C1 : C) {struct C1} : C :=
  match C1 with
    | C_empty => C_empty
    | C_cons l1 t1 C2 => C_cons l1 (close_t_wrt_t_rec n1 x1 t1) (close_C_wrt_t_rec n1 x1 C2)
  end

with close_t_wrt_t_rec (n1 : nat) (x1 : termvar) (t1 : t) {struct t1} : t :=
  match t1 with
    | t_const c1 => t_const c1
    | t_var_f x2 => if (x1 == x2) then (t_var_b n1) else (t_var_f x2)
    | t_var_b n2 => if (lt_ge_dec n2 n1) then (t_var_b n2) else (t_var_b (S n2))
    | t_prod t2 t3 => t_prod (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec n1 x1 t3)
    | t_rcd l1 t2 => t_rcd l1 (close_t_wrt_t_rec n1 x1 t2)
    | t_variant l1 t2 => t_variant l1 (close_t_wrt_t_rec n1 x1 t2)
    | t_fst t2 => t_fst (close_t_wrt_t_rec n1 x1 t2)
    | t_snd t2 => t_snd (close_t_wrt_t_rec n1 x1 t2)
    | t_ann t2 tau1 => t_ann (close_t_wrt_t_rec n1 x1 t2) tau1
    | t_proj t2 l1 => t_proj (close_t_wrt_t_rec n1 x1 t2) l1
    | t_apply t2 t3 => t_apply (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec n1 x1 t3)
    | t_function t2 => t_function (close_t_wrt_t_rec (S n1) x1 t2)
    | t_recursive_defn t2 => t_recursive_defn (close_t_wrt_t_rec (S n1) x1 t2)
    | t_let t2 t3 => t_let (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec (S n1) x1 t3)
    | t_ifc t2 t3 t4 => t_ifc (close_t_wrt_t_rec n1 x1 t2) (close_t_wrt_t_rec n1 x1 t3) (close_t_wrt_t_rec n1 x1 t4)
    | t_fold t2 => t_fold (close_t_wrt_t_rec n1 x1 t2)
    | t_unfold t2 => t_unfold (close_t_wrt_t_rec n1 x1 t2)
    | t_case t2 C1 => t_case (close_t_wrt_t_rec n1 x1 t2) (close_C_wrt_t_rec n1 x1 C1)
  end.

Fixpoint close_C_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (C1 : C) {struct C1} : C :=
  match C1 with
    | C_empty => C_empty
    | C_cons l1 t1 C2 => C_cons l1 (close_t_wrt_tau_rec n1 alpha1 t1) (close_C_wrt_tau_rec n1 alpha1 C2)
  end

with close_t_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (t1 : t) {struct t1} : t :=
  match t1 with
    | t_const c1 => t_const c1
    | t_var_f x1 => t_var_f x1
    | t_var_b n2 => t_var_b n2
    | t_prod t2 t3 => t_prod (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3)
    | t_rcd l1 t2 => t_rcd l1 (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_variant l1 t2 => t_variant l1 (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_fst t2 => t_fst (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_snd t2 => t_snd (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_ann t2 tau1 => t_ann (close_t_wrt_tau_rec n1 alpha1 t2) (close_tau_wrt_tau_rec n1 alpha1 tau1)
    | t_proj t2 l1 => t_proj (close_t_wrt_tau_rec n1 alpha1 t2) l1
    | t_apply t2 t3 => t_apply (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3)
    | t_function t2 => t_function (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_recursive_defn t2 => t_recursive_defn (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_let t2 t3 => t_let (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3)
    | t_ifc t2 t3 t4 => t_ifc (close_t_wrt_tau_rec n1 alpha1 t2) (close_t_wrt_tau_rec n1 alpha1 t3) (close_t_wrt_tau_rec n1 alpha1 t4)
    | t_fold t2 => t_fold (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_unfold t2 => t_unfold (close_t_wrt_tau_rec n1 alpha1 t2)
    | t_case t2 C1 => t_case (close_t_wrt_tau_rec n1 alpha1 t2) (close_C_wrt_tau_rec n1 alpha1 C1)
  end.

Definition close_C_wrt_t x1 C1 := close_C_wrt_t_rec 0 x1 C1.

Definition close_t_wrt_t x1 t1 := close_t_wrt_t_rec 0 x1 t1.

Definition close_C_wrt_tau alpha1 C1 := close_C_wrt_tau_rec 0 alpha1 C1.

Definition close_t_wrt_tau alpha1 t1 := close_t_wrt_tau_rec 0 alpha1 t1.

Fixpoint close_TS_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (TS1 : TS) {struct TS1} : TS :=
  match TS1 with
    | TS_monotype tau1 => TS_monotype (close_tau_wrt_tau_rec n1 alpha1 tau1)
    | TS_polytype sigma1 => TS_polytype (close_TS_wrt_tau_rec (S n1) alpha1 sigma1)
  end.

Definition close_TS_wrt_tau alpha1 TS1 := close_TS_wrt_tau_rec 0 alpha1 TS1.

Fixpoint close_G_wrt_tau_rec (n1 : nat) (alpha1 : typevar) (G1 : G) {struct G1} : G :=
  match G1 with
    | ctx_empty => ctx_empty
    | ctx_cons G2 x1 sigma1 => ctx_cons (close_G_wrt_tau_rec n1 alpha1 G2) x1 (close_TS_wrt_tau_rec n1 alpha1 sigma1)
  end.

Definition close_G_wrt_tau alpha1 G1 := close_G_wrt_tau_rec 0 alpha1 G1.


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
    | tau_rcd l1 tau2 => 1 + (size_tau tau2)
    | tau_variant l1 tau2 => 1 + (size_tau tau2)
  end.

Fixpoint size_c (c1 : c) {struct c1} : nat :=
  match c1 with
    | c_int n1 => 1
    | c_bool b1 => 1
    | c_unit => 1
    | c_iszero => 1
    | c_succ => 1
    | c_pred => 1
    | c_not => 1
    | c_and => 1
    | c_or => 1
  end.

Fixpoint size_C (C1 : C) {struct C1} : nat :=
  match C1 with
    | C_empty => 1
    | C_cons l1 t1 C2 => 1 + (size_t t1) + (size_C C2)
  end

with size_t (t1 : t) {struct t1} : nat :=
  match t1 with
    | t_const c1 => 1 + (size_c c1)
    | t_var_f x1 => 1
    | t_var_b n1 => 1
    | t_prod t2 t3 => 1 + (size_t t2) + (size_t t3)
    | t_rcd l1 t2 => 1 + (size_t t2)
    | t_variant l1 t2 => 1 + (size_t t2)
    | t_fst t2 => 1 + (size_t t2)
    | t_snd t2 => 1 + (size_t t2)
    | t_ann t2 tau1 => 1 + (size_t t2) + (size_tau tau1)
    | t_proj t2 l1 => 1 + (size_t t2)
    | t_apply t2 t3 => 1 + (size_t t2) + (size_t t3)
    | t_function t2 => 1 + (size_t t2)
    | t_recursive_defn t2 => 1 + (size_t t2)
    | t_let t2 t3 => 1 + (size_t t2) + (size_t t3)
    | t_ifc t2 t3 t4 => 1 + (size_t t2) + (size_t t3) + (size_t t4)
    | t_fold t2 => 1 + (size_t t2)
    | t_unfold t2 => 1 + (size_t t2)
    | t_case t2 C1 => 1 + (size_t t2) + (size_C C1)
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

Fixpoint size_N (N1 : N) {struct N1} : nat :=
  match N1 with
    | N_var beta1 => 1
    | N_int => 1
    | N_bool => 1
    | N_unit => 1
    | N_inter N2 N3 => 1 + (size_N N2) + (size_N N3)
    | N_pair N2 N3 => 1 + (size_N N2) + (size_N N3)
    | N_rcd l1 N2 => 1 + (size_N N2)
    | N_variant l1 N2 => 1 + (size_N N2)
    | N_arr P1 N2 => 1 + (size_P P1) + (size_N N2)
    | N_fix beta1 N2 => 1 + (size_N N2)
    | N_downshift P1 => 1 + (size_P P1)
  end

with size_P (P1 : P) {struct P1} : nat :=
  match P1 with
    | P_var beta1 => 1
    | P_int => 1
    | P_bool => 1
    | P_unit => 1
    | P_union P2 P3 => 1 + (size_P P2) + (size_P P3)
    | P_pair P2 P3 => 1 + (size_P P2) + (size_P P3)
    | P_rcd l1 P2 => 1 + (size_P P2)
    | P_variant l1 P2 => 1 + (size_P P2)
    | P_arr N1 P2 => 1 + (size_N N1) + (size_P P2)
    | P_fix beta1 P2 => 1 + (size_P P2)
    | P_upshift N1 => 1 + (size_N N1)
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
  | degree_wrt_tau_tau_rcd : forall n1 l1 tau1,
    degree_tau_wrt_tau n1 tau1 ->
    degree_tau_wrt_tau n1 (tau_rcd l1 tau1)
  | degree_wrt_tau_tau_variant : forall n1 l1 tau1,
    degree_tau_wrt_tau n1 tau1 ->
    degree_tau_wrt_tau n1 (tau_variant l1 tau1).

Scheme degree_tau_wrt_tau_ind' := Induction for degree_tau_wrt_tau Sort Prop.

Combined Scheme degree_tau_wrt_tau_mutind from degree_tau_wrt_tau_ind'.

#[export] Hint Constructors degree_tau_wrt_tau : core lngen.

Inductive degree_C_wrt_t : nat -> C -> Prop :=
  | degree_wrt_t_C_empty : forall n1,
    degree_C_wrt_t n1 (C_empty)
  | degree_wrt_t_C_cons : forall n1 l1 t1 C1,
    degree_t_wrt_t n1 t1 ->
    degree_C_wrt_t n1 C1 ->
    degree_C_wrt_t n1 (C_cons l1 t1 C1)

with degree_t_wrt_t : nat -> t -> Prop :=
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
  | degree_wrt_t_t_rcd : forall n1 l1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_rcd l1 t1)
  | degree_wrt_t_t_variant : forall n1 l1 t1,
    degree_t_wrt_t n1 t1 ->
    degree_t_wrt_t n1 (t_variant l1 t1)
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
  | degree_wrt_t_t_recursive_defn : forall n1 t1,
    degree_t_wrt_t (S n1) t1 ->
    degree_t_wrt_t n1 (t_recursive_defn t1)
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
  | degree_wrt_t_t_case : forall n1 t1 C1,
    degree_t_wrt_t n1 t1 ->
    degree_C_wrt_t n1 C1 ->
    degree_t_wrt_t n1 (t_case t1 C1).

Inductive degree_C_wrt_tau : nat -> C -> Prop :=
  | degree_wrt_tau_C_empty : forall n1,
    degree_C_wrt_tau n1 (C_empty)
  | degree_wrt_tau_C_cons : forall n1 l1 t1 C1,
    degree_t_wrt_tau n1 t1 ->
    degree_C_wrt_tau n1 C1 ->
    degree_C_wrt_tau n1 (C_cons l1 t1 C1)

with degree_t_wrt_tau : nat -> t -> Prop :=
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
  | degree_wrt_tau_t_rcd : forall n1 l1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_rcd l1 t1)
  | degree_wrt_tau_t_variant : forall n1 l1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_variant l1 t1)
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
  | degree_wrt_tau_t_recursive_defn : forall n1 t1,
    degree_t_wrt_tau n1 t1 ->
    degree_t_wrt_tau n1 (t_recursive_defn t1)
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
  | degree_wrt_tau_t_case : forall n1 t1 C1,
    degree_t_wrt_tau n1 t1 ->
    degree_C_wrt_tau n1 C1 ->
    degree_t_wrt_tau n1 (t_case t1 C1).

Scheme degree_C_wrt_t_ind' := Induction for degree_C_wrt_t Sort Prop
  with degree_t_wrt_t_ind' := Induction for degree_t_wrt_t Sort Prop.

Combined Scheme degree_C_wrt_t_degree_t_wrt_t_mutind from degree_C_wrt_t_ind',degree_t_wrt_t_ind'.

Scheme degree_C_wrt_tau_ind' := Induction for degree_C_wrt_tau Sort Prop
  with degree_t_wrt_tau_ind' := Induction for degree_t_wrt_tau Sort Prop.

Combined Scheme degree_C_wrt_tau_degree_t_wrt_tau_mutind from degree_C_wrt_tau_ind',degree_t_wrt_tau_ind'.

#[export] Hint Constructors degree_C_wrt_t : core lngen.

#[export] Hint Constructors degree_t_wrt_t : core lngen.

#[export] Hint Constructors degree_C_wrt_tau : core lngen.

#[export] Hint Constructors degree_t_wrt_tau : core lngen.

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
  | lc_set_tau_rcd : forall l1 tau1,
    lc_set_tau tau1 ->
    lc_set_tau (tau_rcd l1 tau1)
  | lc_set_tau_variant : forall l1 tau1,
    lc_set_tau tau1 ->
    lc_set_tau (tau_variant l1 tau1).
Scheme lc_tau_ind' := Induction for lc_tau Sort Prop.

Combined Scheme lc_tau_mutind from lc_tau_ind'.

Scheme lc_set_tau_ind' := Induction for lc_set_tau Sort Prop.

Combined Scheme lc_set_tau_mutind from lc_set_tau_ind'.

Scheme lc_set_tau_rec' := Induction for lc_set_tau Sort Set.

Combined Scheme lc_set_tau_mutrec from lc_set_tau_rec'.

#[export] Hint Constructors lc_tau : core lngen.

#[export] Hint Constructors lc_set_tau : core lngen.

Inductive lc_set_C : C -> Set :=
  | lc_set_C_empty :
    lc_set_C (C_empty)
  | lc_set_C_cons : forall l1 t1 C1,
    lc_set_t t1 ->
    lc_set_C C1 ->
    lc_set_C (C_cons l1 t1 C1)

with lc_set_t : t -> Set :=
  | lc_set_t_const : forall c1,
    lc_set_t (t_const c1)
  | lc_set_t_var_f : forall x1,
    lc_set_t (t_var_f x1)
  | lc_set_t_prod : forall t1 t2,
    lc_set_t t1 ->
    lc_set_t t2 ->
    lc_set_t (t_prod t1 t2)
  | lc_set_t_rcd : forall l1 t1,
    lc_set_t t1 ->
    lc_set_t (t_rcd l1 t1)
  | lc_set_t_variant : forall l1 t1,
    lc_set_t t1 ->
    lc_set_t (t_variant l1 t1)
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
  | lc_set_t_recursive_defn : forall t1,
    (forall f1 : termvar, lc_set_t (open_t_wrt_t t1 (t_var_f f1))) ->
    lc_set_t (t_recursive_defn t1)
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
  | lc_set_t_case : forall t1 C1,
    lc_set_t t1 ->
    lc_set_C C1 ->
    lc_set_t (t_case t1 C1).
Scheme lc_C_ind' := Induction for lc_C Sort Prop
  with lc_t_ind' := Induction for lc_t Sort Prop.

Combined Scheme lc_C_lc_t_mutind from lc_C_ind',lc_t_ind'.

Scheme lc_set_C_ind' := Induction for lc_set_C Sort Prop
  with lc_set_t_ind' := Induction for lc_set_t Sort Prop.

Combined Scheme lc_set_C_lc_set_t_mutind from lc_set_C_ind',lc_set_t_ind'.

Scheme lc_set_C_rec' := Induction for lc_set_C Sort Set
  with lc_set_t_rec' := Induction for lc_set_t Sort Set.

Combined Scheme lc_set_C_lc_set_t_mutrec from lc_set_C_rec',lc_set_t_rec'.

#[export] Hint Constructors lc_C : core lngen.

#[export] Hint Constructors lc_t : core lngen.

#[export] Hint Constructors lc_set_C : core lngen.

#[export] Hint Constructors lc_set_t : core lngen.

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


(* *********************************************************************** *)
(** * Body *)

Definition body_tau_wrt_tau tau1 := forall alpha1, lc_tau (open_tau_wrt_tau tau1 (tau_var_f alpha1)).

#[export] Hint Unfold body_tau_wrt_tau : core.

Definition body_C_wrt_t C1 := forall x1, lc_C (open_C_wrt_t C1 (t_var_f x1)).

Definition body_t_wrt_t t1 := forall x1, lc_t (open_t_wrt_t t1 (t_var_f x1)).

Definition body_C_wrt_tau C1 := forall alpha1, lc_C (open_C_wrt_tau C1 (tau_var_f alpha1)).

Definition body_t_wrt_tau t1 := forall alpha1, lc_t (open_t_wrt_tau t1 (tau_var_f alpha1)).

#[export] Hint Unfold body_C_wrt_t : core.

#[export] Hint Unfold body_t_wrt_t : core.

#[export] Hint Unfold body_C_wrt_tau : core.

#[export] Hint Unfold body_t_wrt_tau : core.

Definition body_TS_wrt_tau TS1 := forall alpha1, lc_TS (open_TS_wrt_tau TS1 (tau_var_f alpha1)).

#[export] Hint Unfold body_TS_wrt_tau : core.

Definition body_G_wrt_tau G1 := forall alpha1, lc_G (open_G_wrt_tau G1 (tau_var_f alpha1)).

#[export] Hint Unfold body_G_wrt_tau : core.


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

Lemma size_tau_min_mutual :
(forall tau1, 1 <= size_tau tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_tau_min :
forall tau1, 1 <= size_tau tau1.
Proof.
pose proof size_tau_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tau_min : lngen.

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

Lemma size_C_min_size_t_min_mutual :
(forall C1, 1 <= size_C C1) /\
(forall t1, 1 <= size_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_C_min :
forall C1, 1 <= size_C C1.
Proof.
pose proof size_C_min_size_t_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_C_min : lngen.

Lemma size_t_min :
forall t1, 1 <= size_t t1.
Proof.
pose proof size_C_min_size_t_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_min : lngen.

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

Lemma size_N_min_size_P_min_mutual :
(forall N1, 1 <= size_N N1) /\
(forall P1, 1 <= size_P P1).
Proof.
apply_mutual_ind N_P_mutind;
default_simp.
Qed.

(* end hide *)

Lemma size_N_min :
forall N1, 1 <= size_N N1.
Proof.
pose proof size_N_min_size_P_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_N_min : lngen.

Lemma size_P_min :
forall P1, 1 <= size_P P1.
Proof.
pose proof size_N_min_size_P_min_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_P_min : lngen.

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

Lemma size_tau_close_tau_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  size_tau (close_tau_wrt_tau_rec n1 alpha1 tau1) = size_tau tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_tau_close_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  size_tau (close_tau_wrt_tau_rec n1 alpha1 tau1) = size_tau tau1.
Proof.
pose proof size_tau_close_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tau_close_tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_tau_close_tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_C_close_C_wrt_t_rec_size_t_close_t_wrt_t_rec_mutual :
(forall C1 x1 n1,
  size_C (close_C_wrt_t_rec n1 x1 C1) = size_C C1) /\
(forall t1 x1 n1,
  size_t (close_t_wrt_t_rec n1 x1 t1) = size_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_C_close_C_wrt_t_rec :
forall C1 x1 n1,
  size_C (close_C_wrt_t_rec n1 x1 C1) = size_C C1.
Proof.
pose proof size_C_close_C_wrt_t_rec_size_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_C_close_C_wrt_t_rec : lngen.
#[export] Hint Rewrite size_C_close_C_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_close_t_wrt_t_rec :
forall t1 x1 n1,
  size_t (close_t_wrt_t_rec n1 x1 t1) = size_t t1.
Proof.
pose proof size_C_close_C_wrt_t_rec_size_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_close_t_wrt_t_rec : lngen.
#[export] Hint Rewrite size_t_close_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_C_close_C_wrt_tau_rec_size_t_close_t_wrt_tau_rec_mutual :
(forall C1 alpha1 n1,
  size_C (close_C_wrt_tau_rec n1 alpha1 C1) = size_C C1) /\
(forall t1 alpha1 n1,
  size_t (close_t_wrt_tau_rec n1 alpha1 t1) = size_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_C_close_C_wrt_tau_rec :
forall C1 alpha1 n1,
  size_C (close_C_wrt_tau_rec n1 alpha1 C1) = size_C C1.
Proof.
pose proof size_C_close_C_wrt_tau_rec_size_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_C_close_C_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_C_close_C_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  size_t (close_t_wrt_tau_rec n1 alpha1 t1) = size_t t1.
Proof.
pose proof size_C_close_C_wrt_tau_rec_size_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_close_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite size_t_close_t_wrt_tau_rec using solve [auto] : lngen.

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

Lemma size_tau_close_tau_wrt_tau :
forall tau1 alpha1,
  size_tau (close_tau_wrt_tau alpha1 tau1) = size_tau tau1.
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tau_close_tau_wrt_tau : lngen.
#[export] Hint Rewrite size_tau_close_tau_wrt_tau using solve [auto] : lngen.

Lemma size_C_close_C_wrt_t :
forall C1 x1,
  size_C (close_C_wrt_t x1 C1) = size_C C1.
Proof.
unfold close_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_C_close_C_wrt_t : lngen.
#[export] Hint Rewrite size_C_close_C_wrt_t using solve [auto] : lngen.

Lemma size_t_close_t_wrt_t :
forall t1 x1,
  size_t (close_t_wrt_t x1 t1) = size_t t1.
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_t_close_t_wrt_t : lngen.
#[export] Hint Rewrite size_t_close_t_wrt_t using solve [auto] : lngen.

Lemma size_C_close_C_wrt_tau :
forall C1 alpha1,
  size_C (close_C_wrt_tau alpha1 C1) = size_C C1.
Proof.
unfold close_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_C_close_C_wrt_tau : lngen.
#[export] Hint Rewrite size_C_close_C_wrt_tau using solve [auto] : lngen.

Lemma size_t_close_t_wrt_tau :
forall t1 alpha1,
  size_t (close_t_wrt_tau alpha1 t1) = size_t t1.
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_t_close_t_wrt_tau : lngen.
#[export] Hint Rewrite size_t_close_t_wrt_tau using solve [auto] : lngen.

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

(* begin hide *)

Lemma size_tau_open_tau_wrt_tau_rec_mutual :
(forall tau1 tau2 n1,
  size_tau tau1 <= size_tau (open_tau_wrt_tau_rec n1 tau2 tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_tau_open_tau_wrt_tau_rec :
forall tau1 tau2 n1,
  size_tau tau1 <= size_tau (open_tau_wrt_tau_rec n1 tau2 tau1).
Proof.
pose proof size_tau_open_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tau_open_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_C_open_C_wrt_t_rec_size_t_open_t_wrt_t_rec_mutual :
(forall C1 t1 n1,
  size_C C1 <= size_C (open_C_wrt_t_rec n1 t1 C1)) /\
(forall t1 t2 n1,
  size_t t1 <= size_t (open_t_wrt_t_rec n1 t2 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_C_open_C_wrt_t_rec :
forall C1 t1 n1,
  size_C C1 <= size_C (open_C_wrt_t_rec n1 t1 C1).
Proof.
pose proof size_C_open_C_wrt_t_rec_size_t_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_C_open_C_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_t_rec :
forall t1 t2 n1,
  size_t t1 <= size_t (open_t_wrt_t_rec n1 t2 t1).
Proof.
pose proof size_C_open_C_wrt_t_rec_size_t_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_C_open_C_wrt_tau_rec_size_t_open_t_wrt_tau_rec_mutual :
(forall C1 tau1 n1,
  size_C C1 <= size_C (open_C_wrt_tau_rec n1 tau1 C1)) /\
(forall t1 tau1 n1,
  size_t t1 <= size_t (open_t_wrt_tau_rec n1 tau1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_C_open_C_wrt_tau_rec :
forall C1 tau1 n1,
  size_C C1 <= size_C (open_C_wrt_tau_rec n1 tau1 C1).
Proof.
pose proof size_C_open_C_wrt_tau_rec_size_t_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_C_open_C_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_tau_rec :
forall t1 tau1 n1,
  size_t t1 <= size_t (open_t_wrt_tau_rec n1 tau1 t1).
Proof.
pose proof size_C_open_C_wrt_tau_rec_size_t_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_tau_rec : lngen.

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

Lemma size_tau_open_tau_wrt_tau :
forall tau1 tau2,
  size_tau tau1 <= size_tau (open_tau_wrt_tau tau1 tau2).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tau_open_tau_wrt_tau : lngen.

Lemma size_C_open_C_wrt_t :
forall C1 t1,
  size_C C1 <= size_C (open_C_wrt_t C1 t1).
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_C_open_C_wrt_t : lngen.

Lemma size_t_open_t_wrt_t :
forall t1 t2,
  size_t t1 <= size_t (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_t : lngen.

Lemma size_C_open_C_wrt_tau :
forall C1 tau1,
  size_C C1 <= size_C (open_C_wrt_tau C1 tau1).
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_C_open_C_wrt_tau : lngen.

Lemma size_t_open_t_wrt_tau :
forall t1 tau1,
  size_t t1 <= size_t (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_tau : lngen.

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

(* begin hide *)

Lemma size_tau_open_tau_wrt_tau_rec_var_mutual :
(forall tau1 alpha1 n1,
  size_tau (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1) = size_tau tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_tau_open_tau_wrt_tau_rec_var :
forall tau1 alpha1 n1,
  size_tau (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1) = size_tau tau1.
Proof.
pose proof size_tau_open_tau_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_tau_open_tau_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_tau_open_tau_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_C_open_C_wrt_t_rec_var_size_t_open_t_wrt_t_rec_var_mutual :
(forall C1 x1 n1,
  size_C (open_C_wrt_t_rec n1 (t_var_f x1) C1) = size_C C1) /\
(forall t1 x1 n1,
  size_t (open_t_wrt_t_rec n1 (t_var_f x1) t1) = size_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_C_open_C_wrt_t_rec_var :
forall C1 x1 n1,
  size_C (open_C_wrt_t_rec n1 (t_var_f x1) C1) = size_C C1.
Proof.
pose proof size_C_open_C_wrt_t_rec_var_size_t_open_t_wrt_t_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_C_open_C_wrt_t_rec_var : lngen.
#[export] Hint Rewrite size_C_open_C_wrt_t_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_t_rec_var :
forall t1 x1 n1,
  size_t (open_t_wrt_t_rec n1 (t_var_f x1) t1) = size_t t1.
Proof.
pose proof size_C_open_C_wrt_t_rec_var_size_t_open_t_wrt_t_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_t_rec_var : lngen.
#[export] Hint Rewrite size_t_open_t_wrt_t_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_C_open_C_wrt_tau_rec_var_size_t_open_t_wrt_tau_rec_var_mutual :
(forall C1 alpha1 n1,
  size_C (open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1) = size_C C1) /\
(forall t1 alpha1 n1,
  size_t (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1) = size_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma size_C_open_C_wrt_tau_rec_var :
forall C1 alpha1 n1,
  size_C (open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1) = size_C C1.
Proof.
pose proof size_C_open_C_wrt_tau_rec_var_size_t_open_t_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_C_open_C_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_C_open_C_wrt_tau_rec_var using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma size_t_open_t_wrt_tau_rec_var :
forall t1 alpha1 n1,
  size_t (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1) = size_t t1.
Proof.
pose proof size_C_open_C_wrt_tau_rec_var_size_t_open_t_wrt_tau_rec_var_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_tau_rec_var : lngen.
#[export] Hint Rewrite size_t_open_t_wrt_tau_rec_var using solve [auto] : lngen.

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

Lemma size_tau_open_tau_wrt_tau_var :
forall tau1 alpha1,
  size_tau (open_tau_wrt_tau tau1 (tau_var_f alpha1)) = size_tau tau1.
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_tau_open_tau_wrt_tau_var : lngen.
#[export] Hint Rewrite size_tau_open_tau_wrt_tau_var using solve [auto] : lngen.

Lemma size_C_open_C_wrt_t_var :
forall C1 x1,
  size_C (open_C_wrt_t C1 (t_var_f x1)) = size_C C1.
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_C_open_C_wrt_t_var : lngen.
#[export] Hint Rewrite size_C_open_C_wrt_t_var using solve [auto] : lngen.

Lemma size_t_open_t_wrt_t_var :
forall t1 x1,
  size_t (open_t_wrt_t t1 (t_var_f x1)) = size_t t1.
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_t_var : lngen.
#[export] Hint Rewrite size_t_open_t_wrt_t_var using solve [auto] : lngen.

Lemma size_C_open_C_wrt_tau_var :
forall C1 alpha1,
  size_C (open_C_wrt_tau C1 (tau_var_f alpha1)) = size_C C1.
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_C_open_C_wrt_tau_var : lngen.
#[export] Hint Rewrite size_C_open_C_wrt_tau_var using solve [auto] : lngen.

Lemma size_t_open_t_wrt_tau_var :
forall t1 alpha1,
  size_t (open_t_wrt_tau t1 (tau_var_f alpha1)) = size_t t1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve size_t_open_t_wrt_tau_var : lngen.
#[export] Hint Rewrite size_t_open_t_wrt_tau_var using solve [auto] : lngen.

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


(* *********************************************************************** *)
(** * Theorems about [degree] *)

Ltac default_auto ::= auto with lngen; tauto.
Ltac default_autorewrite ::= fail.

(* begin hide *)

Lemma degree_tau_wrt_tau_S_mutual :
(forall n1 tau1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau (S n1) tau1).
Proof.
apply_mutual_ind degree_tau_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_tau_wrt_tau_S :
forall n1 tau1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau (S n1) tau1.
Proof.
pose proof degree_tau_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_S : lngen.

(* begin hide *)

Lemma degree_C_wrt_t_S_degree_t_wrt_t_S_mutual :
(forall n1 C1,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t (S n1) C1) /\
(forall n1 t1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t (S n1) t1).
Proof.
apply_mutual_ind degree_C_wrt_t_degree_t_wrt_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_C_wrt_t_S :
forall n1 C1,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t (S n1) C1.
Proof.
pose proof degree_C_wrt_t_S_degree_t_wrt_t_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_t_S : lngen.

Lemma degree_t_wrt_t_S :
forall n1 t1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t (S n1) t1.
Proof.
pose proof degree_C_wrt_t_S_degree_t_wrt_t_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_S : lngen.

(* begin hide *)

Lemma degree_C_wrt_tau_S_degree_t_wrt_tau_S_mutual :
(forall n1 C1,
  degree_C_wrt_tau n1 C1 ->
  degree_C_wrt_tau (S n1) C1) /\
(forall n1 t1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau (S n1) t1).
Proof.
apply_mutual_ind degree_C_wrt_tau_degree_t_wrt_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma degree_C_wrt_tau_S :
forall n1 C1,
  degree_C_wrt_tau n1 C1 ->
  degree_C_wrt_tau (S n1) C1.
Proof.
pose proof degree_C_wrt_tau_S_degree_t_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_S : lngen.

Lemma degree_t_wrt_tau_S :
forall n1 t1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau (S n1) t1.
Proof.
pose proof degree_C_wrt_tau_S_degree_t_wrt_tau_S_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_S : lngen.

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

Lemma degree_tau_wrt_tau_O :
forall n1 tau1,
  degree_tau_wrt_tau O tau1 ->
  degree_tau_wrt_tau n1 tau1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_O : lngen.

Lemma degree_C_wrt_t_O :
forall n1 C1,
  degree_C_wrt_t O C1 ->
  degree_C_wrt_t n1 C1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_t_O : lngen.

Lemma degree_t_wrt_t_O :
forall n1 t1,
  degree_t_wrt_t O t1 ->
  degree_t_wrt_t n1 t1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_O : lngen.

Lemma degree_C_wrt_tau_O :
forall n1 C1,
  degree_C_wrt_tau O C1 ->
  degree_C_wrt_tau n1 C1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_O : lngen.

Lemma degree_t_wrt_tau_O :
forall n1 t1,
  degree_t_wrt_tau O t1 ->
  degree_t_wrt_tau n1 t1.
Proof.
induction n1; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_O : lngen.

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

(* begin hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau (S n1) (close_tau_wrt_tau_rec n1 alpha1 tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau (S n1) (close_tau_wrt_tau_rec n1 alpha1 tau1).
Proof.
pose proof degree_tau_wrt_tau_close_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_close_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_close_C_wrt_t_rec_degree_t_wrt_t_close_t_wrt_t_rec_mutual :
(forall C1 x1 n1,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t (S n1) (close_C_wrt_t_rec n1 x1 C1)) /\
(forall t1 x1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t (S n1) (close_t_wrt_t_rec n1 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_close_C_wrt_t_rec :
forall C1 x1 n1,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t (S n1) (close_C_wrt_t_rec n1 x1 C1).
Proof.
pose proof degree_C_wrt_t_close_C_wrt_t_rec_degree_t_wrt_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_t_close_C_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_t_rec :
forall t1 x1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t (S n1) (close_t_wrt_t_rec n1 x1 t1).
Proof.
pose proof degree_C_wrt_t_close_C_wrt_t_rec_degree_t_wrt_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_close_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_close_C_wrt_tau_rec_degree_t_wrt_t_close_t_wrt_tau_rec_mutual :
(forall C1 alpha1 n1 n2,
  degree_C_wrt_t n2 C1 ->
  degree_C_wrt_t n2 (close_C_wrt_tau_rec n1 alpha1 C1)) /\
(forall t1 alpha1 n1 n2,
  degree_t_wrt_t n2 t1 ->
  degree_t_wrt_t n2 (close_t_wrt_tau_rec n1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_close_C_wrt_tau_rec :
forall C1 alpha1 n1 n2,
  degree_C_wrt_t n2 C1 ->
  degree_C_wrt_t n2 (close_C_wrt_tau_rec n1 alpha1 C1).
Proof.
pose proof degree_C_wrt_t_close_C_wrt_tau_rec_degree_t_wrt_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_t_close_C_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_tau_rec :
forall t1 alpha1 n1 n2,
  degree_t_wrt_t n2 t1 ->
  degree_t_wrt_t n2 (close_t_wrt_tau_rec n1 alpha1 t1).
Proof.
pose proof degree_C_wrt_t_close_C_wrt_tau_rec_degree_t_wrt_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_close_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_close_C_wrt_t_rec_degree_t_wrt_tau_close_t_wrt_t_rec_mutual :
(forall C1 x1 n1 n2,
  degree_C_wrt_tau n2 C1 ->
  degree_C_wrt_tau n2 (close_C_wrt_t_rec n1 x1 C1)) /\
(forall t1 x1 n1 n2,
  degree_t_wrt_tau n2 t1 ->
  degree_t_wrt_tau n2 (close_t_wrt_t_rec n1 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_close_C_wrt_t_rec :
forall C1 x1 n1 n2,
  degree_C_wrt_tau n2 C1 ->
  degree_C_wrt_tau n2 (close_C_wrt_t_rec n1 x1 C1).
Proof.
pose proof degree_C_wrt_tau_close_C_wrt_t_rec_degree_t_wrt_tau_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_close_C_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_t_rec :
forall t1 x1 n1 n2,
  degree_t_wrt_tau n2 t1 ->
  degree_t_wrt_tau n2 (close_t_wrt_t_rec n1 x1 t1).
Proof.
pose proof degree_C_wrt_tau_close_C_wrt_t_rec_degree_t_wrt_tau_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_close_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_close_C_wrt_tau_rec_degree_t_wrt_tau_close_t_wrt_tau_rec_mutual :
(forall C1 alpha1 n1,
  degree_C_wrt_tau n1 C1 ->
  degree_C_wrt_tau (S n1) (close_C_wrt_tau_rec n1 alpha1 C1)) /\
(forall t1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau (S n1) (close_t_wrt_tau_rec n1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_close_C_wrt_tau_rec :
forall C1 alpha1 n1,
  degree_C_wrt_tau n1 C1 ->
  degree_C_wrt_tau (S n1) (close_C_wrt_tau_rec n1 alpha1 C1).
Proof.
pose proof degree_C_wrt_tau_close_C_wrt_tau_rec_degree_t_wrt_tau_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_close_C_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau (S n1) (close_t_wrt_tau_rec n1 alpha1 t1).
Proof.
pose proof degree_C_wrt_tau_close_C_wrt_tau_rec_degree_t_wrt_tau_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_close_t_wrt_tau_rec : lngen.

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

Lemma degree_tau_wrt_tau_close_tau_wrt_tau :
forall tau1 alpha1,
  degree_tau_wrt_tau 0 tau1 ->
  degree_tau_wrt_tau 1 (close_tau_wrt_tau alpha1 tau1).
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_close_tau_wrt_tau : lngen.

Lemma degree_C_wrt_t_close_C_wrt_t :
forall C1 x1,
  degree_C_wrt_t 0 C1 ->
  degree_C_wrt_t 1 (close_C_wrt_t x1 C1).
Proof.
unfold close_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_t_close_C_wrt_t : lngen.

Lemma degree_t_wrt_t_close_t_wrt_t :
forall t1 x1,
  degree_t_wrt_t 0 t1 ->
  degree_t_wrt_t 1 (close_t_wrt_t x1 t1).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_close_t_wrt_t : lngen.

Lemma degree_C_wrt_t_close_C_wrt_tau :
forall C1 alpha1 n1,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t n1 (close_C_wrt_tau alpha1 C1).
Proof.
unfold close_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_t_close_C_wrt_tau : lngen.

Lemma degree_t_wrt_t_close_t_wrt_tau :
forall t1 alpha1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (close_t_wrt_tau alpha1 t1).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_close_t_wrt_tau : lngen.

Lemma degree_C_wrt_tau_close_C_wrt_t :
forall C1 x1 n1,
  degree_C_wrt_tau n1 C1 ->
  degree_C_wrt_tau n1 (close_C_wrt_t x1 C1).
Proof.
unfold close_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_close_C_wrt_t : lngen.

Lemma degree_t_wrt_tau_close_t_wrt_t :
forall t1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 (close_t_wrt_t x1 t1).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_close_t_wrt_t : lngen.

Lemma degree_C_wrt_tau_close_C_wrt_tau :
forall C1 alpha1,
  degree_C_wrt_tau 0 C1 ->
  degree_C_wrt_tau 1 (close_C_wrt_tau alpha1 C1).
Proof.
unfold close_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_close_C_wrt_tau : lngen.

Lemma degree_t_wrt_tau_close_t_wrt_tau :
forall t1 alpha1,
  degree_t_wrt_tau 0 t1 ->
  degree_t_wrt_tau 1 (close_t_wrt_tau alpha1 t1).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_close_t_wrt_tau : lngen.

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

(* begin hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv_mutual :
(forall tau1 alpha1 n1,
  degree_tau_wrt_tau (S n1) (close_tau_wrt_tau_rec n1 alpha1 tau1) ->
  degree_tau_wrt_tau n1 tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv :
forall tau1 alpha1 n1,
  degree_tau_wrt_tau (S n1) (close_tau_wrt_tau_rec n1 alpha1 tau1) ->
  degree_tau_wrt_tau n1 tau1.
Proof.
pose proof degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tau_wrt_tau_close_tau_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_close_C_wrt_t_rec_inv_degree_t_wrt_t_close_t_wrt_t_rec_inv_mutual :
(forall C1 x1 n1,
  degree_C_wrt_t (S n1) (close_C_wrt_t_rec n1 x1 C1) ->
  degree_C_wrt_t n1 C1) /\
(forall t1 x1 n1,
  degree_t_wrt_t (S n1) (close_t_wrt_t_rec n1 x1 t1) ->
  degree_t_wrt_t n1 t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_close_C_wrt_t_rec_inv :
forall C1 x1 n1,
  degree_C_wrt_t (S n1) (close_C_wrt_t_rec n1 x1 C1) ->
  degree_C_wrt_t n1 C1.
Proof.
pose proof degree_C_wrt_t_close_C_wrt_t_rec_inv_degree_t_wrt_t_close_t_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_C_wrt_t_close_C_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_t_rec_inv :
forall t1 x1 n1,
  degree_t_wrt_t (S n1) (close_t_wrt_t_rec n1 x1 t1) ->
  degree_t_wrt_t n1 t1.
Proof.
pose proof degree_C_wrt_t_close_C_wrt_t_rec_inv_degree_t_wrt_t_close_t_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_t_close_t_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_close_C_wrt_tau_rec_inv_degree_t_wrt_t_close_t_wrt_tau_rec_inv_mutual :
(forall C1 alpha1 n1 n2,
  degree_C_wrt_t n2 (close_C_wrt_tau_rec n1 alpha1 C1) ->
  degree_C_wrt_t n2 C1) /\
(forall t1 alpha1 n1 n2,
  degree_t_wrt_t n2 (close_t_wrt_tau_rec n1 alpha1 t1) ->
  degree_t_wrt_t n2 t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_close_C_wrt_tau_rec_inv :
forall C1 alpha1 n1 n2,
  degree_C_wrt_t n2 (close_C_wrt_tau_rec n1 alpha1 C1) ->
  degree_C_wrt_t n2 C1.
Proof.
pose proof degree_C_wrt_t_close_C_wrt_tau_rec_inv_degree_t_wrt_t_close_t_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_C_wrt_t_close_C_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_close_t_wrt_tau_rec_inv :
forall t1 alpha1 n1 n2,
  degree_t_wrt_t n2 (close_t_wrt_tau_rec n1 alpha1 t1) ->
  degree_t_wrt_t n2 t1.
Proof.
pose proof degree_C_wrt_t_close_C_wrt_tau_rec_inv_degree_t_wrt_t_close_t_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_t_close_t_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_close_C_wrt_t_rec_inv_degree_t_wrt_tau_close_t_wrt_t_rec_inv_mutual :
(forall C1 x1 n1 n2,
  degree_C_wrt_tau n2 (close_C_wrt_t_rec n1 x1 C1) ->
  degree_C_wrt_tau n2 C1) /\
(forall t1 x1 n1 n2,
  degree_t_wrt_tau n2 (close_t_wrt_t_rec n1 x1 t1) ->
  degree_t_wrt_tau n2 t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_close_C_wrt_t_rec_inv :
forall C1 x1 n1 n2,
  degree_C_wrt_tau n2 (close_C_wrt_t_rec n1 x1 C1) ->
  degree_C_wrt_tau n2 C1.
Proof.
pose proof degree_C_wrt_tau_close_C_wrt_t_rec_inv_degree_t_wrt_tau_close_t_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_C_wrt_tau_close_C_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_t_rec_inv :
forall t1 x1 n1 n2,
  degree_t_wrt_tau n2 (close_t_wrt_t_rec n1 x1 t1) ->
  degree_t_wrt_tau n2 t1.
Proof.
pose proof degree_C_wrt_tau_close_C_wrt_t_rec_inv_degree_t_wrt_tau_close_t_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_close_t_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_close_C_wrt_tau_rec_inv_degree_t_wrt_tau_close_t_wrt_tau_rec_inv_mutual :
(forall C1 alpha1 n1,
  degree_C_wrt_tau (S n1) (close_C_wrt_tau_rec n1 alpha1 C1) ->
  degree_C_wrt_tau n1 C1) /\
(forall t1 alpha1 n1,
  degree_t_wrt_tau (S n1) (close_t_wrt_tau_rec n1 alpha1 t1) ->
  degree_t_wrt_tau n1 t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_close_C_wrt_tau_rec_inv :
forall C1 alpha1 n1,
  degree_C_wrt_tau (S n1) (close_C_wrt_tau_rec n1 alpha1 C1) ->
  degree_C_wrt_tau n1 C1.
Proof.
pose proof degree_C_wrt_tau_close_C_wrt_tau_rec_inv_degree_t_wrt_tau_close_t_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_C_wrt_tau_close_C_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_close_t_wrt_tau_rec_inv :
forall t1 alpha1 n1,
  degree_t_wrt_tau (S n1) (close_t_wrt_tau_rec n1 alpha1 t1) ->
  degree_t_wrt_tau n1 t1.
Proof.
pose proof degree_C_wrt_tau_close_C_wrt_tau_rec_inv_degree_t_wrt_tau_close_t_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_close_t_wrt_tau_rec_inv : lngen.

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

Lemma degree_tau_wrt_tau_close_tau_wrt_tau_inv :
forall tau1 alpha1,
  degree_tau_wrt_tau 1 (close_tau_wrt_tau alpha1 tau1) ->
  degree_tau_wrt_tau 0 tau1.
Proof.
unfold close_tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tau_wrt_tau_close_tau_wrt_tau_inv : lngen.

Lemma degree_C_wrt_t_close_C_wrt_t_inv :
forall C1 x1,
  degree_C_wrt_t 1 (close_C_wrt_t x1 C1) ->
  degree_C_wrt_t 0 C1.
Proof.
unfold close_C_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_C_wrt_t_close_C_wrt_t_inv : lngen.

Lemma degree_t_wrt_t_close_t_wrt_t_inv :
forall t1 x1,
  degree_t_wrt_t 1 (close_t_wrt_t x1 t1) ->
  degree_t_wrt_t 0 t1.
Proof.
unfold close_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_t_close_t_wrt_t_inv : lngen.

Lemma degree_C_wrt_t_close_C_wrt_tau_inv :
forall C1 alpha1 n1,
  degree_C_wrt_t n1 (close_C_wrt_tau alpha1 C1) ->
  degree_C_wrt_t n1 C1.
Proof.
unfold close_C_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_C_wrt_t_close_C_wrt_tau_inv : lngen.

Lemma degree_t_wrt_t_close_t_wrt_tau_inv :
forall t1 alpha1 n1,
  degree_t_wrt_t n1 (close_t_wrt_tau alpha1 t1) ->
  degree_t_wrt_t n1 t1.
Proof.
unfold close_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_t_close_t_wrt_tau_inv : lngen.

Lemma degree_C_wrt_tau_close_C_wrt_t_inv :
forall C1 x1 n1,
  degree_C_wrt_tau n1 (close_C_wrt_t x1 C1) ->
  degree_C_wrt_tau n1 C1.
Proof.
unfold close_C_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_C_wrt_tau_close_C_wrt_t_inv : lngen.

Lemma degree_t_wrt_tau_close_t_wrt_t_inv :
forall t1 x1 n1,
  degree_t_wrt_tau n1 (close_t_wrt_t x1 t1) ->
  degree_t_wrt_tau n1 t1.
Proof.
unfold close_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_close_t_wrt_t_inv : lngen.

Lemma degree_C_wrt_tau_close_C_wrt_tau_inv :
forall C1 alpha1,
  degree_C_wrt_tau 1 (close_C_wrt_tau alpha1 C1) ->
  degree_C_wrt_tau 0 C1.
Proof.
unfold close_C_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_C_wrt_tau_close_C_wrt_tau_inv : lngen.

Lemma degree_t_wrt_tau_close_t_wrt_tau_inv :
forall t1 alpha1,
  degree_t_wrt_tau 1 (close_t_wrt_tau alpha1 t1) ->
  degree_t_wrt_tau 0 t1.
Proof.
unfold close_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_close_t_wrt_tau_inv : lngen.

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

(* begin hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_rec_mutual :
(forall tau1 tau2 n1,
  degree_tau_wrt_tau (S n1) tau1 ->
  degree_tau_wrt_tau n1 tau2 ->
  degree_tau_wrt_tau n1 (open_tau_wrt_tau_rec n1 tau2 tau1)).
Proof.
apply_mutual_ind tau_mutind;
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
pose proof degree_tau_wrt_tau_open_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_open_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_open_C_wrt_t_rec_degree_t_wrt_t_open_t_wrt_t_rec_mutual :
(forall C1 t1 n1,
  degree_C_wrt_t (S n1) C1 ->
  degree_t_wrt_t n1 t1 ->
  degree_C_wrt_t n1 (open_C_wrt_t_rec n1 t1 C1)) /\
(forall t1 t2 n1,
  degree_t_wrt_t (S n1) t1 ->
  degree_t_wrt_t n1 t2 ->
  degree_t_wrt_t n1 (open_t_wrt_t_rec n1 t2 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_open_C_wrt_t_rec :
forall C1 t1 n1,
  degree_C_wrt_t (S n1) C1 ->
  degree_t_wrt_t n1 t1 ->
  degree_C_wrt_t n1 (open_C_wrt_t_rec n1 t1 C1).
Proof.
pose proof degree_C_wrt_t_open_C_wrt_t_rec_degree_t_wrt_t_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_t_open_C_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_t_rec :
forall t1 t2 n1,
  degree_t_wrt_t (S n1) t1 ->
  degree_t_wrt_t n1 t2 ->
  degree_t_wrt_t n1 (open_t_wrt_t_rec n1 t2 t1).
Proof.
pose proof degree_C_wrt_t_open_C_wrt_t_rec_degree_t_wrt_t_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_open_C_wrt_tau_rec_degree_t_wrt_t_open_t_wrt_tau_rec_mutual :
(forall C1 tau1 n1 n2,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t n1 (open_C_wrt_tau_rec n2 tau1 C1)) /\
(forall t1 tau1 n1 n2,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (open_t_wrt_tau_rec n2 tau1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_open_C_wrt_tau_rec :
forall C1 tau1 n1 n2,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t n1 (open_C_wrt_tau_rec n2 tau1 C1).
Proof.
pose proof degree_C_wrt_t_open_C_wrt_tau_rec_degree_t_wrt_t_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_t_open_C_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_tau_rec :
forall t1 tau1 n1 n2,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (open_t_wrt_tau_rec n2 tau1 t1).
Proof.
pose proof degree_C_wrt_t_open_C_wrt_tau_rec_degree_t_wrt_t_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_open_C_wrt_t_rec_degree_t_wrt_tau_open_t_wrt_t_rec_mutual :
(forall C1 t1 n1 n2,
  degree_C_wrt_tau n1 C1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_C_wrt_tau n1 (open_C_wrt_t_rec n2 t1 C1)) /\
(forall t1 t2 n1 n2,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (open_t_wrt_t_rec n2 t2 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_open_C_wrt_t_rec :
forall C1 t1 n1 n2,
  degree_C_wrt_tau n1 C1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_C_wrt_tau n1 (open_C_wrt_t_rec n2 t1 C1).
Proof.
pose proof degree_C_wrt_tau_open_C_wrt_t_rec_degree_t_wrt_tau_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_open_C_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_t_rec :
forall t1 t2 n1 n2,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (open_t_wrt_t_rec n2 t2 t1).
Proof.
pose proof degree_C_wrt_tau_open_C_wrt_t_rec_degree_t_wrt_tau_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_open_C_wrt_tau_rec_degree_t_wrt_tau_open_t_wrt_tau_rec_mutual :
(forall C1 tau1 n1,
  degree_C_wrt_tau (S n1) C1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_C_wrt_tau n1 (open_C_wrt_tau_rec n1 tau1 C1)) /\
(forall t1 tau1 n1,
  degree_t_wrt_tau (S n1) t1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_t_wrt_tau n1 (open_t_wrt_tau_rec n1 tau1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_open_C_wrt_tau_rec :
forall C1 tau1 n1,
  degree_C_wrt_tau (S n1) C1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_C_wrt_tau n1 (open_C_wrt_tau_rec n1 tau1 C1).
Proof.
pose proof degree_C_wrt_tau_open_C_wrt_tau_rec_degree_t_wrt_tau_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_open_C_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_tau_rec :
forall t1 tau1 n1,
  degree_t_wrt_tau (S n1) t1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_t_wrt_tau n1 (open_t_wrt_tau_rec n1 tau1 t1).
Proof.
pose proof degree_C_wrt_tau_open_C_wrt_tau_rec_degree_t_wrt_tau_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_open_t_wrt_tau_rec : lngen.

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

Lemma degree_tau_wrt_tau_open_tau_wrt_tau :
forall tau1 tau2,
  degree_tau_wrt_tau 1 tau1 ->
  degree_tau_wrt_tau 0 tau2 ->
  degree_tau_wrt_tau 0 (open_tau_wrt_tau tau1 tau2).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_open_tau_wrt_tau : lngen.

Lemma degree_C_wrt_t_open_C_wrt_t :
forall C1 t1,
  degree_C_wrt_t 1 C1 ->
  degree_t_wrt_t 0 t1 ->
  degree_C_wrt_t 0 (open_C_wrt_t C1 t1).
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_t_open_C_wrt_t : lngen.

Lemma degree_t_wrt_t_open_t_wrt_t :
forall t1 t2,
  degree_t_wrt_t 1 t1 ->
  degree_t_wrt_t 0 t2 ->
  degree_t_wrt_t 0 (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_open_t_wrt_t : lngen.

Lemma degree_C_wrt_t_open_C_wrt_tau :
forall C1 tau1 n1,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t n1 (open_C_wrt_tau C1 tau1).
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_t_open_C_wrt_tau : lngen.

Lemma degree_t_wrt_t_open_t_wrt_tau :
forall t1 tau1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_t_open_t_wrt_tau : lngen.

Lemma degree_C_wrt_tau_open_C_wrt_t :
forall C1 t1 n1,
  degree_C_wrt_tau n1 C1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_C_wrt_tau n1 (open_C_wrt_t C1 t1).
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_open_C_wrt_t : lngen.

Lemma degree_t_wrt_tau_open_t_wrt_t :
forall t1 t2 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_open_t_wrt_t : lngen.

Lemma degree_C_wrt_tau_open_C_wrt_tau :
forall C1 tau1,
  degree_C_wrt_tau 1 C1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_C_wrt_tau 0 (open_C_wrt_tau C1 tau1).
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_open_C_wrt_tau : lngen.

Lemma degree_t_wrt_tau_open_t_wrt_tau :
forall t1 tau1,
  degree_t_wrt_tau 1 t1 ->
  degree_tau_wrt_tau 0 tau1 ->
  degree_t_wrt_tau 0 (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_open_t_wrt_tau : lngen.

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

(* begin hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv_mutual :
(forall tau1 tau2 n1,
  degree_tau_wrt_tau n1 (open_tau_wrt_tau_rec n1 tau2 tau1) ->
  degree_tau_wrt_tau (S n1) tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv :
forall tau1 tau2 n1,
  degree_tau_wrt_tau n1 (open_tau_wrt_tau_rec n1 tau2 tau1) ->
  degree_tau_wrt_tau (S n1) tau1.
Proof.
pose proof degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_tau_wrt_tau_open_tau_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_open_C_wrt_t_rec_inv_degree_t_wrt_t_open_t_wrt_t_rec_inv_mutual :
(forall C1 t1 n1,
  degree_C_wrt_t n1 (open_C_wrt_t_rec n1 t1 C1) ->
  degree_C_wrt_t (S n1) C1) /\
(forall t1 t2 n1,
  degree_t_wrt_t n1 (open_t_wrt_t_rec n1 t2 t1) ->
  degree_t_wrt_t (S n1) t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_open_C_wrt_t_rec_inv :
forall C1 t1 n1,
  degree_C_wrt_t n1 (open_C_wrt_t_rec n1 t1 C1) ->
  degree_C_wrt_t (S n1) C1.
Proof.
pose proof degree_C_wrt_t_open_C_wrt_t_rec_inv_degree_t_wrt_t_open_t_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_C_wrt_t_open_C_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_t_rec_inv :
forall t1 t2 n1,
  degree_t_wrt_t n1 (open_t_wrt_t_rec n1 t2 t1) ->
  degree_t_wrt_t (S n1) t1.
Proof.
pose proof degree_C_wrt_t_open_C_wrt_t_rec_inv_degree_t_wrt_t_open_t_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_t_open_t_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_open_C_wrt_tau_rec_inv_degree_t_wrt_t_open_t_wrt_tau_rec_inv_mutual :
(forall C1 tau1 n1 n2,
  degree_C_wrt_t n1 (open_C_wrt_tau_rec n2 tau1 C1) ->
  degree_C_wrt_t n1 C1) /\
(forall t1 tau1 n1 n2,
  degree_t_wrt_t n1 (open_t_wrt_tau_rec n2 tau1 t1) ->
  degree_t_wrt_t n1 t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_t_open_C_wrt_tau_rec_inv :
forall C1 tau1 n1 n2,
  degree_C_wrt_t n1 (open_C_wrt_tau_rec n2 tau1 C1) ->
  degree_C_wrt_t n1 C1.
Proof.
pose proof degree_C_wrt_t_open_C_wrt_tau_rec_inv_degree_t_wrt_t_open_t_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_C_wrt_t_open_C_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_t_open_t_wrt_tau_rec_inv :
forall t1 tau1 n1 n2,
  degree_t_wrt_t n1 (open_t_wrt_tau_rec n2 tau1 t1) ->
  degree_t_wrt_t n1 t1.
Proof.
pose proof degree_C_wrt_t_open_C_wrt_tau_rec_inv_degree_t_wrt_t_open_t_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_t_open_t_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_open_C_wrt_t_rec_inv_degree_t_wrt_tau_open_t_wrt_t_rec_inv_mutual :
(forall C1 t1 n1 n2,
  degree_C_wrt_tau n1 (open_C_wrt_t_rec n2 t1 C1) ->
  degree_C_wrt_tau n1 C1) /\
(forall t1 t2 n1 n2,
  degree_t_wrt_tau n1 (open_t_wrt_t_rec n2 t2 t1) ->
  degree_t_wrt_tau n1 t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_open_C_wrt_t_rec_inv :
forall C1 t1 n1 n2,
  degree_C_wrt_tau n1 (open_C_wrt_t_rec n2 t1 C1) ->
  degree_C_wrt_tau n1 C1.
Proof.
pose proof degree_C_wrt_tau_open_C_wrt_t_rec_inv_degree_t_wrt_tau_open_t_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_C_wrt_tau_open_C_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_t_rec_inv :
forall t1 t2 n1 n2,
  degree_t_wrt_tau n1 (open_t_wrt_t_rec n2 t2 t1) ->
  degree_t_wrt_tau n1 t1.
Proof.
pose proof degree_C_wrt_tau_open_C_wrt_t_rec_inv_degree_t_wrt_tau_open_t_wrt_t_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_open_t_wrt_t_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_open_C_wrt_tau_rec_inv_degree_t_wrt_tau_open_t_wrt_tau_rec_inv_mutual :
(forall C1 tau1 n1,
  degree_C_wrt_tau n1 (open_C_wrt_tau_rec n1 tau1 C1) ->
  degree_C_wrt_tau (S n1) C1) /\
(forall t1 tau1 n1,
  degree_t_wrt_tau n1 (open_t_wrt_tau_rec n1 tau1 t1) ->
  degree_t_wrt_tau (S n1) t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma degree_C_wrt_tau_open_C_wrt_tau_rec_inv :
forall C1 tau1 n1,
  degree_C_wrt_tau n1 (open_C_wrt_tau_rec n1 tau1 C1) ->
  degree_C_wrt_tau (S n1) C1.
Proof.
pose proof degree_C_wrt_tau_open_C_wrt_tau_rec_inv_degree_t_wrt_tau_open_t_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_C_wrt_tau_open_C_wrt_tau_rec_inv : lngen.

(* end hide *)

(* begin hide *)

Lemma degree_t_wrt_tau_open_t_wrt_tau_rec_inv :
forall t1 tau1 n1,
  degree_t_wrt_tau n1 (open_t_wrt_tau_rec n1 tau1 t1) ->
  degree_t_wrt_tau (S n1) t1.
Proof.
pose proof degree_C_wrt_tau_open_C_wrt_tau_rec_inv_degree_t_wrt_tau_open_t_wrt_tau_rec_inv_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_open_t_wrt_tau_rec_inv : lngen.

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

Lemma degree_tau_wrt_tau_open_tau_wrt_tau_inv :
forall tau1 tau2,
  degree_tau_wrt_tau 0 (open_tau_wrt_tau tau1 tau2) ->
  degree_tau_wrt_tau 1 tau1.
Proof.
unfold open_tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_tau_wrt_tau_open_tau_wrt_tau_inv : lngen.

Lemma degree_C_wrt_t_open_C_wrt_t_inv :
forall C1 t1,
  degree_C_wrt_t 0 (open_C_wrt_t C1 t1) ->
  degree_C_wrt_t 1 C1.
Proof.
unfold open_C_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_C_wrt_t_open_C_wrt_t_inv : lngen.

Lemma degree_t_wrt_t_open_t_wrt_t_inv :
forall t1 t2,
  degree_t_wrt_t 0 (open_t_wrt_t t1 t2) ->
  degree_t_wrt_t 1 t1.
Proof.
unfold open_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_t_open_t_wrt_t_inv : lngen.

Lemma degree_C_wrt_t_open_C_wrt_tau_inv :
forall C1 tau1 n1,
  degree_C_wrt_t n1 (open_C_wrt_tau C1 tau1) ->
  degree_C_wrt_t n1 C1.
Proof.
unfold open_C_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_C_wrt_t_open_C_wrt_tau_inv : lngen.

Lemma degree_t_wrt_t_open_t_wrt_tau_inv :
forall t1 tau1 n1,
  degree_t_wrt_t n1 (open_t_wrt_tau t1 tau1) ->
  degree_t_wrt_t n1 t1.
Proof.
unfold open_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_t_open_t_wrt_tau_inv : lngen.

Lemma degree_C_wrt_tau_open_C_wrt_t_inv :
forall C1 t1 n1,
  degree_C_wrt_tau n1 (open_C_wrt_t C1 t1) ->
  degree_C_wrt_tau n1 C1.
Proof.
unfold open_C_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_C_wrt_tau_open_C_wrt_t_inv : lngen.

Lemma degree_t_wrt_tau_open_t_wrt_t_inv :
forall t1 t2 n1,
  degree_t_wrt_tau n1 (open_t_wrt_t t1 t2) ->
  degree_t_wrt_tau n1 t1.
Proof.
unfold open_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_open_t_wrt_t_inv : lngen.

Lemma degree_C_wrt_tau_open_C_wrt_tau_inv :
forall C1 tau1,
  degree_C_wrt_tau 0 (open_C_wrt_tau C1 tau1) ->
  degree_C_wrt_tau 1 C1.
Proof.
unfold open_C_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_C_wrt_tau_open_C_wrt_tau_inv : lngen.

Lemma degree_t_wrt_tau_open_t_wrt_tau_inv :
forall t1 tau1,
  degree_t_wrt_tau 0 (open_t_wrt_tau t1 tau1) ->
  degree_t_wrt_tau 1 t1.
Proof.
unfold open_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate degree_t_wrt_tau_open_t_wrt_tau_inv : lngen.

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


(* *********************************************************************** *)
(** * Theorems about [open] and [close] *)

Ltac default_auto ::= auto with lngen brute_force; tauto.
Ltac default_autorewrite ::= fail.

(* begin hide *)

Lemma close_tau_wrt_tau_rec_inj_mutual :
(forall tau1 tau2 alpha1 n1,
  close_tau_wrt_tau_rec n1 alpha1 tau1 = close_tau_wrt_tau_rec n1 alpha1 tau2 ->
  tau1 = tau2).
Proof.
apply_mutual_ind tau_mutind;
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
pose proof close_tau_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_tau_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_t_rec_inj_close_t_wrt_t_rec_inj_mutual :
(forall C1 C2 x1 n1,
  close_C_wrt_t_rec n1 x1 C1 = close_C_wrt_t_rec n1 x1 C2 ->
  C1 = C2) /\
(forall t1 t2 x1 n1,
  close_t_wrt_t_rec n1 x1 t1 = close_t_wrt_t_rec n1 x1 t2 ->
  t1 = t2).
Proof.
apply_mutual_ind C_t_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_t_rec_inj :
forall C1 C2 x1 n1,
  close_C_wrt_t_rec n1 x1 C1 = close_C_wrt_t_rec n1 x1 C2 ->
  C1 = C2.
Proof.
pose proof close_C_wrt_t_rec_inj_close_t_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_C_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_inj :
forall t1 t2 x1 n1,
  close_t_wrt_t_rec n1 x1 t1 = close_t_wrt_t_rec n1 x1 t2 ->
  t1 = t2.
Proof.
pose proof close_C_wrt_t_rec_inj_close_t_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_t_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_tau_rec_inj_close_t_wrt_tau_rec_inj_mutual :
(forall C1 C2 alpha1 n1,
  close_C_wrt_tau_rec n1 alpha1 C1 = close_C_wrt_tau_rec n1 alpha1 C2 ->
  C1 = C2) /\
(forall t1 t2 alpha1 n1,
  close_t_wrt_tau_rec n1 alpha1 t1 = close_t_wrt_tau_rec n1 alpha1 t2 ->
  t1 = t2).
Proof.
apply_mutual_ind C_t_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_tau_rec_inj :
forall C1 C2 alpha1 n1,
  close_C_wrt_tau_rec n1 alpha1 C1 = close_C_wrt_tau_rec n1 alpha1 C2 ->
  C1 = C2.
Proof.
pose proof close_C_wrt_tau_rec_inj_close_t_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_C_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_inj :
forall t1 t2 alpha1 n1,
  close_t_wrt_tau_rec n1 alpha1 t1 = close_t_wrt_tau_rec n1 alpha1 t2 ->
  t1 = t2.
Proof.
pose proof close_C_wrt_tau_rec_inj_close_t_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate close_t_wrt_tau_rec_inj : lngen.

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

Lemma close_tau_wrt_tau_inj :
forall tau1 tau2 alpha1,
  close_tau_wrt_tau alpha1 tau1 = close_tau_wrt_tau alpha1 tau2 ->
  tau1 = tau2.
Proof.
unfold close_tau_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_tau_wrt_tau_inj : lngen.

Lemma close_C_wrt_t_inj :
forall C1 C2 x1,
  close_C_wrt_t x1 C1 = close_C_wrt_t x1 C2 ->
  C1 = C2.
Proof.
unfold close_C_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate close_C_wrt_t_inj : lngen.

Lemma close_t_wrt_t_inj :
forall t1 t2 x1,
  close_t_wrt_t x1 t1 = close_t_wrt_t x1 t2 ->
  t1 = t2.
Proof.
unfold close_t_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate close_t_wrt_t_inj : lngen.

Lemma close_C_wrt_tau_inj :
forall C1 C2 alpha1,
  close_C_wrt_tau alpha1 C1 = close_C_wrt_tau alpha1 C2 ->
  C1 = C2.
Proof.
unfold close_C_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_C_wrt_tau_inj : lngen.

Lemma close_t_wrt_tau_inj :
forall t1 t2 alpha1,
  close_t_wrt_tau alpha1 t1 = close_t_wrt_tau alpha1 t2 ->
  t1 = t2.
Proof.
unfold close_t_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate close_t_wrt_tau_inj : lngen.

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

(* begin hide *)

Lemma close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau_rec n1 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1) = tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_tau_wrt_tau_rec_open_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau_rec n1 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1) = tau1.
Proof.
pose proof close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tau_wrt_tau_rec_open_tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_tau_wrt_tau_rec_open_tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_t_rec_open_C_wrt_t_rec_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual :
(forall C1 x1 n1,
  x1 `notin` fv_C C1 ->
  close_C_wrt_t_rec n1 x1 (open_C_wrt_t_rec n1 (t_var_f x1) C1) = C1) /\
(forall t1 x1 n1,
  x1 `notin` fv_t t1 ->
  close_t_wrt_t_rec n1 x1 (open_t_wrt_t_rec n1 (t_var_f x1) t1) = t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_t_rec_open_C_wrt_t_rec :
forall C1 x1 n1,
  x1 `notin` fv_C C1 ->
  close_C_wrt_t_rec n1 x1 (open_C_wrt_t_rec n1 (t_var_f x1) C1) = C1.
Proof.
pose proof close_C_wrt_t_rec_open_C_wrt_t_rec_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_C_wrt_t_rec_open_C_wrt_t_rec : lngen.
#[export] Hint Rewrite close_C_wrt_t_rec_open_C_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_open_t_wrt_t_rec :
forall t1 x1 n1,
  x1 `notin` fv_t t1 ->
  close_t_wrt_t_rec n1 x1 (open_t_wrt_t_rec n1 (t_var_f x1) t1) = t1.
Proof.
pose proof close_C_wrt_t_rec_open_C_wrt_t_rec_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_t_wrt_t_rec_open_t_wrt_t_rec : lngen.
#[export] Hint Rewrite close_t_wrt_t_rec_open_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_tau_rec_open_C_wrt_tau_rec_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual :
(forall C1 alpha1 n1,
  alpha1 `notin` ftv_C C1 ->
  close_C_wrt_tau_rec n1 alpha1 (open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1) = C1) /\
(forall t1 alpha1 n1,
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau_rec n1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1) = t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_tau_rec_open_C_wrt_tau_rec :
forall C1 alpha1 n1,
  alpha1 `notin` ftv_C C1 ->
  close_C_wrt_tau_rec n1 alpha1 (open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1) = C1.
Proof.
pose proof close_C_wrt_tau_rec_open_C_wrt_tau_rec_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_C_wrt_tau_rec_open_C_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_C_wrt_tau_rec_open_C_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_open_t_wrt_tau_rec :
forall t1 alpha1 n1,
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau_rec n1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1) = t1.
Proof.
pose proof close_C_wrt_tau_rec_open_C_wrt_tau_rec_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_t_wrt_tau_rec_open_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite close_t_wrt_tau_rec_open_t_wrt_tau_rec using solve [auto] : lngen.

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

Lemma close_tau_wrt_tau_open_tau_wrt_tau :
forall tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau alpha1 (open_tau_wrt_tau tau1 (tau_var_f alpha1)) = tau1.
Proof.
unfold close_tau_wrt_tau; unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_tau_wrt_tau_open_tau_wrt_tau : lngen.
#[export] Hint Rewrite close_tau_wrt_tau_open_tau_wrt_tau using solve [auto] : lngen.

Lemma close_C_wrt_t_open_C_wrt_t :
forall C1 x1,
  x1 `notin` fv_C C1 ->
  close_C_wrt_t x1 (open_C_wrt_t C1 (t_var_f x1)) = C1.
Proof.
unfold close_C_wrt_t; unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_C_wrt_t_open_C_wrt_t : lngen.
#[export] Hint Rewrite close_C_wrt_t_open_C_wrt_t using solve [auto] : lngen.

Lemma close_t_wrt_t_open_t_wrt_t :
forall t1 x1,
  x1 `notin` fv_t t1 ->
  close_t_wrt_t x1 (open_t_wrt_t t1 (t_var_f x1)) = t1.
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_t_wrt_t_open_t_wrt_t : lngen.
#[export] Hint Rewrite close_t_wrt_t_open_t_wrt_t using solve [auto] : lngen.

Lemma close_C_wrt_tau_open_C_wrt_tau :
forall C1 alpha1,
  alpha1 `notin` ftv_C C1 ->
  close_C_wrt_tau alpha1 (open_C_wrt_tau C1 (tau_var_f alpha1)) = C1.
Proof.
unfold close_C_wrt_tau; unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_C_wrt_tau_open_C_wrt_tau : lngen.
#[export] Hint Rewrite close_C_wrt_tau_open_C_wrt_tau using solve [auto] : lngen.

Lemma close_t_wrt_tau_open_t_wrt_tau :
forall t1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau alpha1 (open_t_wrt_tau t1 (tau_var_f alpha1)) = t1.
Proof.
unfold close_t_wrt_tau; unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_t_wrt_tau_open_t_wrt_tau : lngen.
#[export] Hint Rewrite close_t_wrt_tau_open_t_wrt_tau using solve [auto] : lngen.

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

(* begin hide *)

Lemma open_tau_wrt_tau_rec_close_tau_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  open_tau_wrt_tau_rec n1 (tau_var_f alpha1) (close_tau_wrt_tau_rec n1 alpha1 tau1) = tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_tau_wrt_tau_rec_close_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  open_tau_wrt_tau_rec n1 (tau_var_f alpha1) (close_tau_wrt_tau_rec n1 alpha1 tau1) = tau1.
Proof.
pose proof open_tau_wrt_tau_rec_close_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tau_wrt_tau_rec_close_tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_tau_wrt_tau_rec_close_tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_t_rec_close_C_wrt_t_rec_open_t_wrt_t_rec_close_t_wrt_t_rec_mutual :
(forall C1 x1 n1,
  open_C_wrt_t_rec n1 (t_var_f x1) (close_C_wrt_t_rec n1 x1 C1) = C1) /\
(forall t1 x1 n1,
  open_t_wrt_t_rec n1 (t_var_f x1) (close_t_wrt_t_rec n1 x1 t1) = t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_t_rec_close_C_wrt_t_rec :
forall C1 x1 n1,
  open_C_wrt_t_rec n1 (t_var_f x1) (close_C_wrt_t_rec n1 x1 C1) = C1.
Proof.
pose proof open_C_wrt_t_rec_close_C_wrt_t_rec_open_t_wrt_t_rec_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_C_wrt_t_rec_close_C_wrt_t_rec : lngen.
#[export] Hint Rewrite open_C_wrt_t_rec_close_C_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_close_t_wrt_t_rec :
forall t1 x1 n1,
  open_t_wrt_t_rec n1 (t_var_f x1) (close_t_wrt_t_rec n1 x1 t1) = t1.
Proof.
pose proof open_C_wrt_t_rec_close_C_wrt_t_rec_open_t_wrt_t_rec_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_t_wrt_t_rec_close_t_wrt_t_rec : lngen.
#[export] Hint Rewrite open_t_wrt_t_rec_close_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_tau_rec_close_C_wrt_tau_rec_open_t_wrt_tau_rec_close_t_wrt_tau_rec_mutual :
(forall C1 alpha1 n1,
  open_C_wrt_tau_rec n1 (tau_var_f alpha1) (close_C_wrt_tau_rec n1 alpha1 C1) = C1) /\
(forall t1 alpha1 n1,
  open_t_wrt_tau_rec n1 (tau_var_f alpha1) (close_t_wrt_tau_rec n1 alpha1 t1) = t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_tau_rec_close_C_wrt_tau_rec :
forall C1 alpha1 n1,
  open_C_wrt_tau_rec n1 (tau_var_f alpha1) (close_C_wrt_tau_rec n1 alpha1 C1) = C1.
Proof.
pose proof open_C_wrt_tau_rec_close_C_wrt_tau_rec_open_t_wrt_tau_rec_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_C_wrt_tau_rec_close_C_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_C_wrt_tau_rec_close_C_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  open_t_wrt_tau_rec n1 (tau_var_f alpha1) (close_t_wrt_tau_rec n1 alpha1 t1) = t1.
Proof.
pose proof open_C_wrt_tau_rec_close_C_wrt_tau_rec_open_t_wrt_tau_rec_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_t_wrt_tau_rec_close_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite open_t_wrt_tau_rec_close_t_wrt_tau_rec using solve [auto] : lngen.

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

Lemma open_tau_wrt_tau_close_tau_wrt_tau :
forall tau1 alpha1,
  open_tau_wrt_tau (close_tau_wrt_tau alpha1 tau1) (tau_var_f alpha1) = tau1.
Proof.
unfold close_tau_wrt_tau; unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_tau_wrt_tau_close_tau_wrt_tau : lngen.
#[export] Hint Rewrite open_tau_wrt_tau_close_tau_wrt_tau using solve [auto] : lngen.

Lemma open_C_wrt_t_close_C_wrt_t :
forall C1 x1,
  open_C_wrt_t (close_C_wrt_t x1 C1) (t_var_f x1) = C1.
Proof.
unfold close_C_wrt_t; unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_C_wrt_t_close_C_wrt_t : lngen.
#[export] Hint Rewrite open_C_wrt_t_close_C_wrt_t using solve [auto] : lngen.

Lemma open_t_wrt_t_close_t_wrt_t :
forall t1 x1,
  open_t_wrt_t (close_t_wrt_t x1 t1) (t_var_f x1) = t1.
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_t_wrt_t_close_t_wrt_t : lngen.
#[export] Hint Rewrite open_t_wrt_t_close_t_wrt_t using solve [auto] : lngen.

Lemma open_C_wrt_tau_close_C_wrt_tau :
forall C1 alpha1,
  open_C_wrt_tau (close_C_wrt_tau alpha1 C1) (tau_var_f alpha1) = C1.
Proof.
unfold close_C_wrt_tau; unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_C_wrt_tau_close_C_wrt_tau : lngen.
#[export] Hint Rewrite open_C_wrt_tau_close_C_wrt_tau using solve [auto] : lngen.

Lemma open_t_wrt_tau_close_t_wrt_tau :
forall t1 alpha1,
  open_t_wrt_tau (close_t_wrt_tau alpha1 t1) (tau_var_f alpha1) = t1.
Proof.
unfold close_t_wrt_tau; unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_t_wrt_tau_close_t_wrt_tau : lngen.
#[export] Hint Rewrite open_t_wrt_tau_close_t_wrt_tau using solve [auto] : lngen.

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

(* begin hide *)

Lemma open_tau_wrt_tau_rec_inj_mutual :
(forall tau2 tau1 alpha1 n1,
  alpha1 `notin` ftv_tau tau2 ->
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau2 = open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1 ->
  tau2 = tau1).
Proof.
apply_mutual_ind tau_mutind;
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
pose proof open_tau_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_tau_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_t_rec_inj_open_t_wrt_t_rec_inj_mutual :
(forall C2 C1 x1 n1,
  x1 `notin` fv_C C2 ->
  x1 `notin` fv_C C1 ->
  open_C_wrt_t_rec n1 (t_var_f x1) C2 = open_C_wrt_t_rec n1 (t_var_f x1) C1 ->
  C2 = C1) /\
(forall t2 t1 x1 n1,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  open_t_wrt_t_rec n1 (t_var_f x1) t2 = open_t_wrt_t_rec n1 (t_var_f x1) t1 ->
  t2 = t1).
Proof.
apply_mutual_ind C_t_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_t_rec_inj :
forall C2 C1 x1 n1,
  x1 `notin` fv_C C2 ->
  x1 `notin` fv_C C1 ->
  open_C_wrt_t_rec n1 (t_var_f x1) C2 = open_C_wrt_t_rec n1 (t_var_f x1) C1 ->
  C2 = C1.
Proof.
pose proof open_C_wrt_t_rec_inj_open_t_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_C_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_inj :
forall t2 t1 x1 n1,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  open_t_wrt_t_rec n1 (t_var_f x1) t2 = open_t_wrt_t_rec n1 (t_var_f x1) t1 ->
  t2 = t1.
Proof.
pose proof open_C_wrt_t_rec_inj_open_t_wrt_t_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_t_wrt_t_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_tau_rec_inj_open_t_wrt_tau_rec_inj_mutual :
(forall C2 C1 alpha1 n1,
  alpha1 `notin` ftv_C C2 ->
  alpha1 `notin` ftv_C C1 ->
  open_C_wrt_tau_rec n1 (tau_var_f alpha1) C2 = open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1 ->
  C2 = C1) /\
(forall t2 t1 alpha1 n1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau_rec n1 (tau_var_f alpha1) t2 = open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1 ->
  t2 = t1).
Proof.
apply_mutual_ind C_t_mutind;
intros; match goal with
          | |- _ = ?term => destruct term
        end;
default_simp; eauto with lngen.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_tau_rec_inj :
forall C2 C1 alpha1 n1,
  alpha1 `notin` ftv_C C2 ->
  alpha1 `notin` ftv_C C1 ->
  open_C_wrt_tau_rec n1 (tau_var_f alpha1) C2 = open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1 ->
  C2 = C1.
Proof.
pose proof open_C_wrt_tau_rec_inj_open_t_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_C_wrt_tau_rec_inj : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_inj :
forall t2 t1 alpha1 n1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau_rec n1 (tau_var_f alpha1) t2 = open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1 ->
  t2 = t1.
Proof.
pose proof open_C_wrt_tau_rec_inj_open_t_wrt_tau_rec_inj_mutual as H; intuition eauto.
Qed.

#[export] Hint Immediate open_t_wrt_tau_rec_inj : lngen.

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

Lemma open_C_wrt_t_inj :
forall C2 C1 x1,
  x1 `notin` fv_C C2 ->
  x1 `notin` fv_C C1 ->
  open_C_wrt_t C2 (t_var_f x1) = open_C_wrt_t C1 (t_var_f x1) ->
  C2 = C1.
Proof.
unfold open_C_wrt_t; eauto with lngen.
Qed.

#[export] Hint Immediate open_C_wrt_t_inj : lngen.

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

Lemma open_C_wrt_tau_inj :
forall C2 C1 alpha1,
  alpha1 `notin` ftv_C C2 ->
  alpha1 `notin` ftv_C C1 ->
  open_C_wrt_tau C2 (tau_var_f alpha1) = open_C_wrt_tau C1 (tau_var_f alpha1) ->
  C2 = C1.
Proof.
unfold open_C_wrt_tau; eauto with lngen.
Qed.

#[export] Hint Immediate open_C_wrt_tau_inj : lngen.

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


(* *********************************************************************** *)
(** * Theorems about [lc] *)

Ltac default_auto ::= auto with lngen brute_force; tauto.
Ltac default_autorewrite ::= autorewrite with lngen.

(* begin hide *)

Lemma degree_tau_wrt_tau_of_lc_tau_mutual :
(forall tau1,
  lc_tau tau1 ->
  degree_tau_wrt_tau 0 tau1).
Proof.
apply_mutual_ind lc_tau_mutind;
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
pose proof degree_tau_wrt_tau_of_lc_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_tau_wrt_tau_of_lc_tau : lngen.

(* begin hide *)

Lemma degree_C_wrt_t_of_lc_C_degree_t_wrt_t_of_lc_t_mutual :
(forall C1,
  lc_C C1 ->
  degree_C_wrt_t 0 C1) /\
(forall t1,
  lc_t t1 ->
  degree_t_wrt_t 0 t1).
Proof.
apply_mutual_ind lc_C_lc_t_mutind;
intros;
let x1 := fresh "x1" in pick_fresh x1;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_C_wrt_t_of_lc_C :
forall C1,
  lc_C C1 ->
  degree_C_wrt_t 0 C1.
Proof.
pose proof degree_C_wrt_t_of_lc_C_degree_t_wrt_t_of_lc_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_t_of_lc_C : lngen.

Lemma degree_t_wrt_t_of_lc_t :
forall t1,
  lc_t t1 ->
  degree_t_wrt_t 0 t1.
Proof.
pose proof degree_C_wrt_t_of_lc_C_degree_t_wrt_t_of_lc_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_t_of_lc_t : lngen.

(* begin hide *)

Lemma degree_C_wrt_tau_of_lc_C_degree_t_wrt_tau_of_lc_t_mutual :
(forall C1,
  lc_C C1 ->
  degree_C_wrt_tau 0 C1) /\
(forall t1,
  lc_t t1 ->
  degree_t_wrt_tau 0 t1).
Proof.
apply_mutual_ind lc_C_lc_t_mutind;
intros;
let x1 := fresh "x1" in pick_fresh x1;
let alpha1 := fresh "alpha1" in pick_fresh alpha1;
repeat (match goal with
          | H1 : _, H2 : _ |- _ => specialize H1 with H2
        end);
default_simp; eauto with lngen.
Qed.

(* end hide *)

Lemma degree_C_wrt_tau_of_lc_C :
forall C1,
  lc_C C1 ->
  degree_C_wrt_tau 0 C1.
Proof.
pose proof degree_C_wrt_tau_of_lc_C_degree_t_wrt_tau_of_lc_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_C_wrt_tau_of_lc_C : lngen.

Lemma degree_t_wrt_tau_of_lc_t :
forall t1,
  lc_t t1 ->
  degree_t_wrt_tau 0 t1.
Proof.
pose proof degree_C_wrt_tau_of_lc_C_degree_t_wrt_tau_of_lc_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve degree_t_wrt_tau_of_lc_t : lngen.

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

Lemma lc_tau_of_degree_size_mutual :
forall i1,
(forall tau1,
  size_tau tau1 = i1 ->
  degree_tau_wrt_tau 0 tau1 ->
  lc_tau tau1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind tau_mutind;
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
pose proof (lc_tau_of_degree_size_mutual (size_tau tau1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_tau_of_degree : lngen.

(* begin hide *)

Lemma lc_C_of_degree_lc_t_of_degree_size_mutual :
forall i1,
(forall C1,
  size_C C1 = i1 ->
  degree_C_wrt_t 0 C1 ->
  degree_C_wrt_tau 0 C1 ->
  lc_C C1) /\
(forall t1,
  size_t t1 = i1 ->
  degree_t_wrt_t 0 t1 ->
  degree_t_wrt_tau 0 t1 ->
  lc_t t1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind C_t_mutind;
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

Lemma lc_C_of_degree :
forall C1,
  degree_C_wrt_t 0 C1 ->
  degree_C_wrt_tau 0 C1 ->
  lc_C C1.
Proof.
intros C1; intros;
pose proof (lc_C_of_degree_lc_t_of_degree_size_mutual (size_C C1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_C_of_degree : lngen.

Lemma lc_t_of_degree :
forall t1,
  degree_t_wrt_t 0 t1 ->
  degree_t_wrt_tau 0 t1 ->
  lc_t t1.
Proof.
intros t1; intros;
pose proof (lc_C_of_degree_lc_t_of_degree_size_mutual (size_t t1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_t_of_degree : lngen.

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

Ltac tau_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_tau_wrt_tau_of_lc_tau in J1; clear H
          end).

Ltac c_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              fail 1
          end).

Ltac C_t_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_C_wrt_t_of_lc_C in J1;
              let J2 := fresh in pose proof H as J2; apply degree_C_wrt_tau_of_lc_C in J2; clear H
            | H : _ |- _ =>
              let J1 := fresh in pose proof H as J1; apply degree_t_wrt_t_of_lc_t in J1;
              let J2 := fresh in pose proof H as J2; apply degree_t_wrt_tau_of_lc_t in J2; clear H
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

Ltac N_P_lc_exists_tac :=
  repeat (match goal with
            | H : _ |- _ =>
              fail 1
            | H : _ |- _ =>
              fail 1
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
intros; tau_lc_exists_tac; eauto 6 with lngen.
Qed.

Lemma lc_t_function_exists :
forall x1 t1,
  lc_t (open_t_wrt_t t1 (t_var_f x1)) ->
  lc_t (t_function t1).
Proof.
intros; C_t_lc_exists_tac; eauto 6 with lngen.
Qed.

Lemma lc_t_recursive_defn_exists :
forall f1 t1,
  lc_t (open_t_wrt_t t1 (t_var_f f1)) ->
  lc_t (t_recursive_defn t1).
Proof.
intros; C_t_lc_exists_tac; eauto 6 with lngen.
Qed.

Lemma lc_t_let_exists :
forall x1 t1 t2,
  lc_t t1 ->
  lc_t (open_t_wrt_t t2 (t_var_f x1)) ->
  lc_t (t_let t1 t2).
Proof.
intros; C_t_lc_exists_tac; eauto 6 with lngen.
Qed.

Lemma lc_TS_polytype_exists :
forall alpha1 sigma1,
  lc_TS (open_TS_wrt_tau sigma1 (tau_var_f alpha1)) ->
  lc_TS (TS_polytype sigma1).
Proof.
intros; TS_lc_exists_tac; eauto 6 with lngen.
Qed.

#[export] Hint Extern 1 (lc_tau (tau_fix _)) =>
  let alpha1 := fresh in
  pick_fresh alpha1;
  apply (lc_tau_fix_exists alpha1) : core.

#[export] Hint Extern 1 (lc_t (t_function _)) =>
  let x1 := fresh in
  pick_fresh x1;
  apply (lc_t_function_exists x1) : core.

#[export] Hint Extern 1 (lc_t (t_recursive_defn _)) =>
  let f1 := fresh in
  pick_fresh f1;
  apply (lc_t_recursive_defn_exists f1) : core.

#[export] Hint Extern 1 (lc_t (t_let _ _)) =>
  let x1 := fresh in
  pick_fresh x1;
  apply (lc_t_let_exists x1) : core.

#[export] Hint Extern 1 (lc_TS (TS_polytype _)) =>
  let alpha1 := fresh in
  pick_fresh alpha1;
  apply (lc_TS_polytype_exists alpha1) : core.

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
tau_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_tau_wrt_tau : lngen.

Lemma lc_body_C_wrt_t :
forall C1 t1,
  body_C_wrt_t C1 ->
  lc_t t1 ->
  lc_C (open_C_wrt_t C1 t1).
Proof.
unfold body_C_wrt_t;
default_simp;
let x1 := fresh "x" in
pick_fresh x1;
specialize_all x1;
C_t_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_C_wrt_t : lngen.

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
C_t_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_t_wrt_t : lngen.

Lemma lc_body_C_wrt_tau :
forall C1 tau1,
  body_C_wrt_tau C1 ->
  lc_tau tau1 ->
  lc_C (open_C_wrt_tau C1 tau1).
Proof.
unfold body_C_wrt_tau;
default_simp;
let alpha1 := fresh "x" in
pick_fresh alpha1;
specialize_all alpha1;
C_t_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_C_wrt_tau : lngen.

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
C_t_lc_exists_tac;
eauto 7 with lngen.
Qed.

#[export] Hint Resolve lc_body_t_wrt_tau : lngen.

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

Lemma lc_body_tau_fix_1 :
forall tau1,
  lc_tau (tau_fix tau1) ->
  body_tau_wrt_tau tau1.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_tau_fix_1 : lngen.

Lemma lc_body_t_function_1 :
forall t1,
  lc_t (t_function t1) ->
  body_t_wrt_t t1.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_t_function_1 : lngen.

Lemma lc_body_t_recursive_defn_1 :
forall t1,
  lc_t (t_recursive_defn t1) ->
  body_t_wrt_t t1.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_t_recursive_defn_1 : lngen.

Lemma lc_body_t_let_2 :
forall t1 t2,
  lc_t (t_let t1 t2) ->
  body_t_wrt_t t2.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_t_let_2 : lngen.

Lemma lc_body_TS_polytype_1 :
forall sigma1,
  lc_TS (TS_polytype sigma1) ->
  body_TS_wrt_tau sigma1.
Proof.
default_simp.
Qed.

#[export] Hint Resolve lc_body_TS_polytype_1 : lngen.

(* begin hide *)

Lemma lc_tau_unique_mutual :
(forall tau1 (proof2 proof3 : lc_tau tau1), proof2 = proof3).
Proof.
apply_mutual_ind lc_tau_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_tau_unique :
forall tau1 (proof2 proof3 : lc_tau tau1), proof2 = proof3.
Proof.
pose proof lc_tau_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_tau_unique : lngen.

(* begin hide *)

Lemma lc_C_unique_lc_t_unique_mutual :
(forall C1 (proof2 proof3 : lc_C C1), proof2 = proof3) /\
(forall t1 (proof2 proof3 : lc_t t1), proof2 = proof3).
Proof.
apply_mutual_ind lc_C_lc_t_mutind;
intros;
let proof1 := fresh "proof1" in
rename_last_into proof1; dependent destruction proof1;
f_equal; default_simp; auto using @functional_extensionality_dep with lngen.
Qed.

(* end hide *)

Lemma lc_C_unique :
forall C1 (proof2 proof3 : lc_C C1), proof2 = proof3.
Proof.
pose proof lc_C_unique_lc_t_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_C_unique : lngen.

Lemma lc_t_unique :
forall t1 (proof2 proof3 : lc_t t1), proof2 = proof3.
Proof.
pose proof lc_C_unique_lc_t_unique_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_t_unique : lngen.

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

Lemma lc_tau_of_lc_set_tau_mutual :
(forall tau1, lc_set_tau tau1 -> lc_tau tau1).
Proof.
apply_mutual_ind lc_set_tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_tau_of_lc_set_tau :
forall tau1, lc_set_tau tau1 -> lc_tau tau1.
Proof.
pose proof lc_tau_of_lc_set_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_tau_of_lc_set_tau : lngen.

(* begin hide *)

Lemma lc_C_of_lc_set_C_lc_t_of_lc_set_t_mutual :
(forall C1, lc_set_C C1 -> lc_C C1) /\
(forall t1, lc_set_t t1 -> lc_t t1).
Proof.
apply_mutual_ind lc_set_C_lc_set_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma lc_C_of_lc_set_C :
forall C1, lc_set_C C1 -> lc_C C1.
Proof.
pose proof lc_C_of_lc_set_C_lc_t_of_lc_set_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_C_of_lc_set_C : lngen.

Lemma lc_t_of_lc_set_t :
forall t1, lc_set_t t1 -> lc_t t1.
Proof.
pose proof lc_C_of_lc_set_C_lc_t_of_lc_set_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve lc_t_of_lc_set_t : lngen.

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

Lemma lc_set_tau_of_lc_tau_size_mutual :
forall i1,
(forall tau1,
  size_tau tau1 = i1 ->
  lc_tau tau1 ->
  lc_set_tau tau1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind tau_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_tau_of_lc_tau];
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
pose proof (lc_set_tau_of_lc_tau_size_mutual (size_tau tau1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_tau_of_lc_tau : lngen.

(* begin hide *)

Lemma lc_set_C_of_lc_C_lc_set_t_of_lc_t_size_mutual :
forall i1,
(forall C1,
  size_C C1 = i1 ->
  lc_C C1 ->
  lc_set_C C1) *
(forall t1,
  size_t t1 = i1 ->
  lc_t t1 ->
  lc_set_t t1).
Proof.
intros i1; pattern i1; apply lt_wf_rec;
clear i1; intros i1 H1;
apply_mutual_ind C_t_mutrec;
default_simp;
try solve [assert False by default_simp; tauto];
(* non-trivial cases *)
constructor; default_simp;
try first [apply lc_set_C_of_lc_C
 | apply lc_set_c_of_lc_c
 | apply lc_set_t_of_lc_t
 | apply lc_set_tau_of_lc_tau
 | apply lc_set_C_of_lc_C
 | apply lc_set_c_of_lc_c
 | apply lc_set_t_of_lc_t
 | apply lc_set_tau_of_lc_tau];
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

Lemma lc_set_C_of_lc_C :
forall C1,
  lc_C C1 ->
  lc_set_C C1.
Proof.
intros C1; intros;
pose proof (lc_set_C_of_lc_C_lc_set_t_of_lc_t_size_mutual (size_C C1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_C_of_lc_C : lngen.

Lemma lc_set_t_of_lc_t :
forall t1,
  lc_t t1 ->
  lc_set_t t1.
Proof.
intros t1; intros;
pose proof (lc_set_C_of_lc_C_lc_set_t_of_lc_t_size_mutual (size_t t1));
intuition eauto.
Qed.

#[export] Hint Resolve lc_set_t_of_lc_t : lngen.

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
 | apply lc_set_tau_of_lc_tau];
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
 | apply lc_set_tau_of_lc_tau];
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


(* *********************************************************************** *)
(** * More theorems about [open] and [close] *)

Ltac default_auto ::= auto with lngen; tauto.
Ltac default_autorewrite ::= fail.

(* begin hide *)

Lemma close_tau_wrt_tau_rec_degree_tau_wrt_tau_mutual :
(forall tau1 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 `notin` ftv_tau tau1 ->
  close_tau_wrt_tau_rec n1 alpha1 tau1 = tau1).
Proof.
apply_mutual_ind tau_mutind;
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
pose proof close_tau_wrt_tau_rec_degree_tau_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_tau_wrt_tau_rec_degree_tau_wrt_tau : lngen.
#[export] Hint Rewrite close_tau_wrt_tau_rec_degree_tau_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_t_rec_degree_C_wrt_t_close_t_wrt_t_rec_degree_t_wrt_t_mutual :
(forall C1 x1 n1,
  degree_C_wrt_t n1 C1 ->
  x1 `notin` fv_C C1 ->
  close_C_wrt_t_rec n1 x1 C1 = C1) /\
(forall t1 x1 n1,
  degree_t_wrt_t n1 t1 ->
  x1 `notin` fv_t t1 ->
  close_t_wrt_t_rec n1 x1 t1 = t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_t_rec_degree_C_wrt_t :
forall C1 x1 n1,
  degree_C_wrt_t n1 C1 ->
  x1 `notin` fv_C C1 ->
  close_C_wrt_t_rec n1 x1 C1 = C1.
Proof.
pose proof close_C_wrt_t_rec_degree_C_wrt_t_close_t_wrt_t_rec_degree_t_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_C_wrt_t_rec_degree_C_wrt_t : lngen.
#[export] Hint Rewrite close_C_wrt_t_rec_degree_C_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_t_rec_degree_t_wrt_t :
forall t1 x1 n1,
  degree_t_wrt_t n1 t1 ->
  x1 `notin` fv_t t1 ->
  close_t_wrt_t_rec n1 x1 t1 = t1.
Proof.
pose proof close_C_wrt_t_rec_degree_C_wrt_t_close_t_wrt_t_rec_degree_t_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_t_wrt_t_rec_degree_t_wrt_t : lngen.
#[export] Hint Rewrite close_t_wrt_t_rec_degree_t_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_tau_rec_degree_C_wrt_tau_close_t_wrt_tau_rec_degree_t_wrt_tau_mutual :
(forall C1 alpha1 n1,
  degree_C_wrt_tau n1 C1 ->
  alpha1 `notin` ftv_C C1 ->
  close_C_wrt_tau_rec n1 alpha1 C1 = C1) /\
(forall t1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau_rec n1 alpha1 t1 = t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma close_C_wrt_tau_rec_degree_C_wrt_tau :
forall C1 alpha1 n1,
  degree_C_wrt_tau n1 C1 ->
  alpha1 `notin` ftv_C C1 ->
  close_C_wrt_tau_rec n1 alpha1 C1 = C1.
Proof.
pose proof close_C_wrt_tau_rec_degree_C_wrt_tau_close_t_wrt_tau_rec_degree_t_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_C_wrt_tau_rec_degree_C_wrt_tau : lngen.
#[export] Hint Rewrite close_C_wrt_tau_rec_degree_C_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma close_t_wrt_tau_rec_degree_t_wrt_tau :
forall t1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  alpha1 `notin` ftv_t t1 ->
  close_t_wrt_tau_rec n1 alpha1 t1 = t1.
Proof.
pose proof close_C_wrt_tau_rec_degree_C_wrt_tau_close_t_wrt_tau_rec_degree_t_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve close_t_wrt_tau_rec_degree_t_wrt_tau : lngen.
#[export] Hint Rewrite close_t_wrt_tau_rec_degree_t_wrt_tau using solve [auto] : lngen.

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

Lemma close_C_wrt_t_lc_C :
forall C1 x1,
  lc_C C1 ->
  x1 `notin` fv_C C1 ->
  close_C_wrt_t x1 C1 = C1.
Proof.
unfold close_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve close_C_wrt_t_lc_C : lngen.
#[export] Hint Rewrite close_C_wrt_t_lc_C using solve [auto] : lngen.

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

Lemma close_C_wrt_tau_lc_C :
forall C1 alpha1,
  lc_C C1 ->
  alpha1 `notin` ftv_C C1 ->
  close_C_wrt_tau alpha1 C1 = C1.
Proof.
unfold close_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve close_C_wrt_tau_lc_C : lngen.
#[export] Hint Rewrite close_C_wrt_tau_lc_C using solve [auto] : lngen.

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

(* begin hide *)

Lemma open_tau_wrt_tau_rec_degree_tau_wrt_tau_mutual :
(forall tau2 tau1 n1,
  degree_tau_wrt_tau n1 tau2 ->
  open_tau_wrt_tau_rec n1 tau1 tau2 = tau2).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_tau_wrt_tau_rec_degree_tau_wrt_tau :
forall tau2 tau1 n1,
  degree_tau_wrt_tau n1 tau2 ->
  open_tau_wrt_tau_rec n1 tau1 tau2 = tau2.
Proof.
pose proof open_tau_wrt_tau_rec_degree_tau_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_tau_wrt_tau_rec_degree_tau_wrt_tau : lngen.
#[export] Hint Rewrite open_tau_wrt_tau_rec_degree_tau_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_t_rec_degree_C_wrt_t_open_t_wrt_t_rec_degree_t_wrt_t_mutual :
(forall C1 t1 n1,
  degree_C_wrt_t n1 C1 ->
  open_C_wrt_t_rec n1 t1 C1 = C1) /\
(forall t2 t1 n1,
  degree_t_wrt_t n1 t2 ->
  open_t_wrt_t_rec n1 t1 t2 = t2).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_t_rec_degree_C_wrt_t :
forall C1 t1 n1,
  degree_C_wrt_t n1 C1 ->
  open_C_wrt_t_rec n1 t1 C1 = C1.
Proof.
pose proof open_C_wrt_t_rec_degree_C_wrt_t_open_t_wrt_t_rec_degree_t_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_C_wrt_t_rec_degree_C_wrt_t : lngen.
#[export] Hint Rewrite open_C_wrt_t_rec_degree_C_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_t_rec_degree_t_wrt_t :
forall t2 t1 n1,
  degree_t_wrt_t n1 t2 ->
  open_t_wrt_t_rec n1 t1 t2 = t2.
Proof.
pose proof open_C_wrt_t_rec_degree_C_wrt_t_open_t_wrt_t_rec_degree_t_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_t_wrt_t_rec_degree_t_wrt_t : lngen.
#[export] Hint Rewrite open_t_wrt_t_rec_degree_t_wrt_t using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_tau_rec_degree_C_wrt_tau_open_t_wrt_tau_rec_degree_t_wrt_tau_mutual :
(forall C1 tau1 n1,
  degree_C_wrt_tau n1 C1 ->
  open_C_wrt_tau_rec n1 tau1 C1 = C1) /\
(forall t1 tau1 n1,
  degree_t_wrt_tau n1 t1 ->
  open_t_wrt_tau_rec n1 tau1 t1 = t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma open_C_wrt_tau_rec_degree_C_wrt_tau :
forall C1 tau1 n1,
  degree_C_wrt_tau n1 C1 ->
  open_C_wrt_tau_rec n1 tau1 C1 = C1.
Proof.
pose proof open_C_wrt_tau_rec_degree_C_wrt_tau_open_t_wrt_tau_rec_degree_t_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_C_wrt_tau_rec_degree_C_wrt_tau : lngen.
#[export] Hint Rewrite open_C_wrt_tau_rec_degree_C_wrt_tau using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma open_t_wrt_tau_rec_degree_t_wrt_tau :
forall t1 tau1 n1,
  degree_t_wrt_tau n1 t1 ->
  open_t_wrt_tau_rec n1 tau1 t1 = t1.
Proof.
pose proof open_C_wrt_tau_rec_degree_C_wrt_tau_open_t_wrt_tau_rec_degree_t_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve open_t_wrt_tau_rec_degree_t_wrt_tau : lngen.
#[export] Hint Rewrite open_t_wrt_tau_rec_degree_t_wrt_tau using solve [auto] : lngen.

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

Lemma open_tau_wrt_tau_lc_tau :
forall tau2 tau1,
  lc_tau tau2 ->
  open_tau_wrt_tau tau2 tau1 = tau2.
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_tau_wrt_tau_lc_tau : lngen.
#[export] Hint Rewrite open_tau_wrt_tau_lc_tau using solve [auto] : lngen.

Lemma open_C_wrt_t_lc_C :
forall C1 t1,
  lc_C C1 ->
  open_C_wrt_t C1 t1 = C1.
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_C_wrt_t_lc_C : lngen.
#[export] Hint Rewrite open_C_wrt_t_lc_C using solve [auto] : lngen.

Lemma open_t_wrt_t_lc_t :
forall t2 t1,
  lc_t t2 ->
  open_t_wrt_t t2 t1 = t2.
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve open_t_wrt_t_lc_t : lngen.
#[export] Hint Rewrite open_t_wrt_t_lc_t using solve [auto] : lngen.

Lemma open_C_wrt_tau_lc_C :
forall C1 tau1,
  lc_C C1 ->
  open_C_wrt_tau C1 tau1 = C1.
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_C_wrt_tau_lc_C : lngen.
#[export] Hint Rewrite open_C_wrt_tau_lc_C using solve [auto] : lngen.

Lemma open_t_wrt_tau_lc_t :
forall t1 tau1,
  lc_t t1 ->
  open_t_wrt_tau t1 tau1 = t1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve open_t_wrt_tau_lc_t : lngen.
#[export] Hint Rewrite open_t_wrt_tau_lc_t using solve [auto] : lngen.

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


(* *********************************************************************** *)
(** * Theorems about [fv] *)

Ltac default_auto ::= auto with set lngen; tauto.
Ltac default_autorewrite ::= autorewrite with lngen.

(* begin hide *)

Lemma ftv_tau_close_tau_wrt_tau_rec_mutual :
(forall tau1 alpha1 n1,
  ftv_tau (close_tau_wrt_tau_rec n1 alpha1 tau1) [=] remove alpha1 (ftv_tau tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_tau_close_tau_wrt_tau_rec :
forall tau1 alpha1 n1,
  ftv_tau (close_tau_wrt_tau_rec n1 alpha1 tau1) [=] remove alpha1 (ftv_tau tau1).
Proof.
pose proof ftv_tau_close_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_close_tau_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_tau_close_tau_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_C_close_C_wrt_t_rec_fv_t_close_t_wrt_t_rec_mutual :
(forall C1 x1 n1,
  fv_C (close_C_wrt_t_rec n1 x1 C1) [=] remove x1 (fv_C C1)) /\
(forall t1 x1 n1,
  fv_t (close_t_wrt_t_rec n1 x1 t1) [=] remove x1 (fv_t t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_C_close_C_wrt_t_rec :
forall C1 x1 n1,
  fv_C (close_C_wrt_t_rec n1 x1 C1) [=] remove x1 (fv_C C1).
Proof.
pose proof fv_C_close_C_wrt_t_rec_fv_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_close_C_wrt_t_rec : lngen.
#[export] Hint Rewrite fv_C_close_C_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_close_t_wrt_t_rec :
forall t1 x1 n1,
  fv_t (close_t_wrt_t_rec n1 x1 t1) [=] remove x1 (fv_t t1).
Proof.
pose proof fv_C_close_C_wrt_t_rec_fv_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_close_t_wrt_t_rec : lngen.
#[export] Hint Rewrite fv_t_close_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_C_close_C_wrt_tau_rec_fv_t_close_t_wrt_tau_rec_mutual :
(forall C1 alpha1 n1,
  fv_C (close_C_wrt_tau_rec n1 alpha1 C1) [=] fv_C C1) /\
(forall t1 alpha1 n1,
  fv_t (close_t_wrt_tau_rec n1 alpha1 t1) [=] fv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_C_close_C_wrt_tau_rec :
forall C1 alpha1 n1,
  fv_C (close_C_wrt_tau_rec n1 alpha1 C1) [=] fv_C C1.
Proof.
pose proof fv_C_close_C_wrt_tau_rec_fv_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_close_C_wrt_tau_rec : lngen.
#[export] Hint Rewrite fv_C_close_C_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  fv_t (close_t_wrt_tau_rec n1 alpha1 t1) [=] fv_t t1.
Proof.
pose proof fv_C_close_C_wrt_tau_rec_fv_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_close_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite fv_t_close_t_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_C_close_C_wrt_t_rec_ftv_t_close_t_wrt_t_rec_mutual :
(forall C1 x1 n1,
  ftv_C (close_C_wrt_t_rec n1 x1 C1) [=] ftv_C C1) /\
(forall t1 x1 n1,
  ftv_t (close_t_wrt_t_rec n1 x1 t1) [=] ftv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_C_close_C_wrt_t_rec :
forall C1 x1 n1,
  ftv_C (close_C_wrt_t_rec n1 x1 C1) [=] ftv_C C1.
Proof.
pose proof ftv_C_close_C_wrt_t_rec_ftv_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_close_C_wrt_t_rec : lngen.
#[export] Hint Rewrite ftv_C_close_C_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_close_t_wrt_t_rec :
forall t1 x1 n1,
  ftv_t (close_t_wrt_t_rec n1 x1 t1) [=] ftv_t t1.
Proof.
pose proof ftv_C_close_C_wrt_t_rec_ftv_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_close_t_wrt_t_rec : lngen.
#[export] Hint Rewrite ftv_t_close_t_wrt_t_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_C_close_C_wrt_tau_rec_ftv_t_close_t_wrt_tau_rec_mutual :
(forall C1 alpha1 n1,
  ftv_C (close_C_wrt_tau_rec n1 alpha1 C1) [=] remove alpha1 (ftv_C C1)) /\
(forall t1 alpha1 n1,
  ftv_t (close_t_wrt_tau_rec n1 alpha1 t1) [=] remove alpha1 (ftv_t t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_C_close_C_wrt_tau_rec :
forall C1 alpha1 n1,
  ftv_C (close_C_wrt_tau_rec n1 alpha1 C1) [=] remove alpha1 (ftv_C C1).
Proof.
pose proof ftv_C_close_C_wrt_tau_rec_ftv_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_close_C_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_C_close_C_wrt_tau_rec using solve [auto] : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_close_t_wrt_tau_rec :
forall t1 alpha1 n1,
  ftv_t (close_t_wrt_tau_rec n1 alpha1 t1) [=] remove alpha1 (ftv_t t1).
Proof.
pose proof ftv_C_close_C_wrt_tau_rec_ftv_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_close_t_wrt_tau_rec : lngen.
#[export] Hint Rewrite ftv_t_close_t_wrt_tau_rec using solve [auto] : lngen.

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

Lemma ftv_tau_close_tau_wrt_tau :
forall tau1 alpha1,
  ftv_tau (close_tau_wrt_tau alpha1 tau1) [=] remove alpha1 (ftv_tau tau1).
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tau_close_tau_wrt_tau : lngen.
#[export] Hint Rewrite ftv_tau_close_tau_wrt_tau using solve [auto] : lngen.

Lemma fv_C_close_C_wrt_t :
forall C1 x1,
  fv_C (close_C_wrt_t x1 C1) [=] remove x1 (fv_C C1).
Proof.
unfold close_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_C_close_C_wrt_t : lngen.
#[export] Hint Rewrite fv_C_close_C_wrt_t using solve [auto] : lngen.

Lemma fv_t_close_t_wrt_t :
forall t1 x1,
  fv_t (close_t_wrt_t x1 t1) [=] remove x1 (fv_t t1).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_t_close_t_wrt_t : lngen.
#[export] Hint Rewrite fv_t_close_t_wrt_t using solve [auto] : lngen.

Lemma fv_C_close_C_wrt_tau :
forall C1 alpha1,
  fv_C (close_C_wrt_tau alpha1 C1) [=] fv_C C1.
Proof.
unfold close_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_C_close_C_wrt_tau : lngen.
#[export] Hint Rewrite fv_C_close_C_wrt_tau using solve [auto] : lngen.

Lemma fv_t_close_t_wrt_tau :
forall t1 alpha1,
  fv_t (close_t_wrt_tau alpha1 t1) [=] fv_t t1.
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_t_close_t_wrt_tau : lngen.
#[export] Hint Rewrite fv_t_close_t_wrt_tau using solve [auto] : lngen.

Lemma ftv_C_close_C_wrt_t :
forall C1 x1,
  ftv_C (close_C_wrt_t x1 C1) [=] ftv_C C1.
Proof.
unfold close_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_C_close_C_wrt_t : lngen.
#[export] Hint Rewrite ftv_C_close_C_wrt_t using solve [auto] : lngen.

Lemma ftv_t_close_t_wrt_t :
forall t1 x1,
  ftv_t (close_t_wrt_t x1 t1) [=] ftv_t t1.
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_t_close_t_wrt_t : lngen.
#[export] Hint Rewrite ftv_t_close_t_wrt_t using solve [auto] : lngen.

Lemma ftv_C_close_C_wrt_tau :
forall C1 alpha1,
  ftv_C (close_C_wrt_tau alpha1 C1) [=] remove alpha1 (ftv_C C1).
Proof.
unfold close_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_C_close_C_wrt_tau : lngen.
#[export] Hint Rewrite ftv_C_close_C_wrt_tau using solve [auto] : lngen.

Lemma ftv_t_close_t_wrt_tau :
forall t1 alpha1,
  ftv_t (close_t_wrt_tau alpha1 t1) [=] remove alpha1 (ftv_t t1).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_t_close_t_wrt_tau : lngen.
#[export] Hint Rewrite ftv_t_close_t_wrt_tau using solve [auto] : lngen.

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

(* begin hide *)

Lemma ftv_tau_open_tau_wrt_tau_rec_lower_mutual :
(forall tau1 tau2 n1,
  ftv_tau tau1 [<=] ftv_tau (open_tau_wrt_tau_rec n1 tau2 tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_tau_open_tau_wrt_tau_rec_lower :
forall tau1 tau2 n1,
  ftv_tau tau1 [<=] ftv_tau (open_tau_wrt_tau_rec n1 tau2 tau1).
Proof.
pose proof ftv_tau_open_tau_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_open_tau_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_C_open_C_wrt_t_rec_lower_fv_t_open_t_wrt_t_rec_lower_mutual :
(forall C1 t1 n1,
  fv_C C1 [<=] fv_C (open_C_wrt_t_rec n1 t1 C1)) /\
(forall t1 t2 n1,
  fv_t t1 [<=] fv_t (open_t_wrt_t_rec n1 t2 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_C_open_C_wrt_t_rec_lower :
forall C1 t1 n1,
  fv_C C1 [<=] fv_C (open_C_wrt_t_rec n1 t1 C1).
Proof.
pose proof fv_C_open_C_wrt_t_rec_lower_fv_t_open_t_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_open_C_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_t_rec_lower :
forall t1 t2 n1,
  fv_t t1 [<=] fv_t (open_t_wrt_t_rec n1 t2 t1).
Proof.
pose proof fv_C_open_C_wrt_t_rec_lower_fv_t_open_t_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_C_open_C_wrt_tau_rec_lower_fv_t_open_t_wrt_tau_rec_lower_mutual :
(forall C1 tau1 n1,
  fv_C C1 [<=] fv_C (open_C_wrt_tau_rec n1 tau1 C1)) /\
(forall t1 tau1 n1,
  fv_t t1 [<=] fv_t (open_t_wrt_tau_rec n1 tau1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_C_open_C_wrt_tau_rec_lower :
forall C1 tau1 n1,
  fv_C C1 [<=] fv_C (open_C_wrt_tau_rec n1 tau1 C1).
Proof.
pose proof fv_C_open_C_wrt_tau_rec_lower_fv_t_open_t_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_open_C_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_tau_rec_lower :
forall t1 tau1 n1,
  fv_t t1 [<=] fv_t (open_t_wrt_tau_rec n1 tau1 t1).
Proof.
pose proof fv_C_open_C_wrt_tau_rec_lower_fv_t_open_t_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_C_open_C_wrt_t_rec_lower_ftv_t_open_t_wrt_t_rec_lower_mutual :
(forall C1 t1 n1,
  ftv_C C1 [<=] ftv_C (open_C_wrt_t_rec n1 t1 C1)) /\
(forall t1 t2 n1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_t_rec n1 t2 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_C_open_C_wrt_t_rec_lower :
forall C1 t1 n1,
  ftv_C C1 [<=] ftv_C (open_C_wrt_t_rec n1 t1 C1).
Proof.
pose proof ftv_C_open_C_wrt_t_rec_lower_ftv_t_open_t_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_open_C_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_t_rec_lower :
forall t1 t2 n1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_t_rec n1 t2 t1).
Proof.
pose proof ftv_C_open_C_wrt_t_rec_lower_ftv_t_open_t_wrt_t_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_t_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_C_open_C_wrt_tau_rec_lower_ftv_t_open_t_wrt_tau_rec_lower_mutual :
(forall C1 tau1 n1,
  ftv_C C1 [<=] ftv_C (open_C_wrt_tau_rec n1 tau1 C1)) /\
(forall t1 tau1 n1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_tau_rec n1 tau1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_C_open_C_wrt_tau_rec_lower :
forall C1 tau1 n1,
  ftv_C C1 [<=] ftv_C (open_C_wrt_tau_rec n1 tau1 C1).
Proof.
pose proof ftv_C_open_C_wrt_tau_rec_lower_ftv_t_open_t_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_open_C_wrt_tau_rec_lower : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_tau_rec_lower :
forall t1 tau1 n1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_tau_rec n1 tau1 t1).
Proof.
pose proof ftv_C_open_C_wrt_tau_rec_lower_ftv_t_open_t_wrt_tau_rec_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_tau_rec_lower : lngen.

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

Lemma ftv_tau_open_tau_wrt_tau_lower :
forall tau1 tau2,
  ftv_tau tau1 [<=] ftv_tau (open_tau_wrt_tau tau1 tau2).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tau_open_tau_wrt_tau_lower : lngen.

Lemma fv_C_open_C_wrt_t_lower :
forall C1 t1,
  fv_C C1 [<=] fv_C (open_C_wrt_t C1 t1).
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_C_open_C_wrt_t_lower : lngen.

Lemma fv_t_open_t_wrt_t_lower :
forall t1 t2,
  fv_t t1 [<=] fv_t (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_t_lower : lngen.

Lemma fv_C_open_C_wrt_tau_lower :
forall C1 tau1,
  fv_C C1 [<=] fv_C (open_C_wrt_tau C1 tau1).
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_C_open_C_wrt_tau_lower : lngen.

Lemma fv_t_open_t_wrt_tau_lower :
forall t1 tau1,
  fv_t t1 [<=] fv_t (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_tau_lower : lngen.

Lemma ftv_C_open_C_wrt_t_lower :
forall C1 t1,
  ftv_C C1 [<=] ftv_C (open_C_wrt_t C1 t1).
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_C_open_C_wrt_t_lower : lngen.

Lemma ftv_t_open_t_wrt_t_lower :
forall t1 t2,
  ftv_t t1 [<=] ftv_t (open_t_wrt_t t1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_t_lower : lngen.

Lemma ftv_C_open_C_wrt_tau_lower :
forall C1 tau1,
  ftv_C C1 [<=] ftv_C (open_C_wrt_tau C1 tau1).
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_C_open_C_wrt_tau_lower : lngen.

Lemma ftv_t_open_t_wrt_tau_lower :
forall t1 tau1,
  ftv_t t1 [<=] ftv_t (open_t_wrt_tau t1 tau1).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_tau_lower : lngen.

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

(* begin hide *)

Lemma ftv_tau_open_tau_wrt_tau_rec_upper_mutual :
(forall tau1 tau2 n1,
  ftv_tau (open_tau_wrt_tau_rec n1 tau2 tau1) [<=] ftv_tau tau2 `union` ftv_tau tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_tau_open_tau_wrt_tau_rec_upper :
forall tau1 tau2 n1,
  ftv_tau (open_tau_wrt_tau_rec n1 tau2 tau1) [<=] ftv_tau tau2 `union` ftv_tau tau1.
Proof.
pose proof ftv_tau_open_tau_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_open_tau_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_C_open_C_wrt_t_rec_upper_fv_t_open_t_wrt_t_rec_upper_mutual :
(forall C1 t1 n1,
  fv_C (open_C_wrt_t_rec n1 t1 C1) [<=] fv_t t1 `union` fv_C C1) /\
(forall t1 t2 n1,
  fv_t (open_t_wrt_t_rec n1 t2 t1) [<=] fv_t t2 `union` fv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_C_open_C_wrt_t_rec_upper :
forall C1 t1 n1,
  fv_C (open_C_wrt_t_rec n1 t1 C1) [<=] fv_t t1 `union` fv_C C1.
Proof.
pose proof fv_C_open_C_wrt_t_rec_upper_fv_t_open_t_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_open_C_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_t_rec_upper :
forall t1 t2 n1,
  fv_t (open_t_wrt_t_rec n1 t2 t1) [<=] fv_t t2 `union` fv_t t1.
Proof.
pose proof fv_C_open_C_wrt_t_rec_upper_fv_t_open_t_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_C_open_C_wrt_tau_rec_upper_fv_t_open_t_wrt_tau_rec_upper_mutual :
(forall C1 tau1 n1,
  fv_C (open_C_wrt_tau_rec n1 tau1 C1) [<=] fv_C C1) /\
(forall t1 tau1 n1,
  fv_t (open_t_wrt_tau_rec n1 tau1 t1) [<=] fv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma fv_C_open_C_wrt_tau_rec_upper :
forall C1 tau1 n1,
  fv_C (open_C_wrt_tau_rec n1 tau1 C1) [<=] fv_C C1.
Proof.
pose proof fv_C_open_C_wrt_tau_rec_upper_fv_t_open_t_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_open_C_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma fv_t_open_t_wrt_tau_rec_upper :
forall t1 tau1 n1,
  fv_t (open_t_wrt_tau_rec n1 tau1 t1) [<=] fv_t t1.
Proof.
pose proof fv_C_open_C_wrt_tau_rec_upper_fv_t_open_t_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_C_open_C_wrt_t_rec_upper_ftv_t_open_t_wrt_t_rec_upper_mutual :
(forall C1 t1 n1,
  ftv_C (open_C_wrt_t_rec n1 t1 C1) [<=] ftv_t t1 `union` ftv_C C1) /\
(forall t1 t2 n1,
  ftv_t (open_t_wrt_t_rec n1 t2 t1) [<=] ftv_t t2 `union` ftv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_C_open_C_wrt_t_rec_upper :
forall C1 t1 n1,
  ftv_C (open_C_wrt_t_rec n1 t1 C1) [<=] ftv_t t1 `union` ftv_C C1.
Proof.
pose proof ftv_C_open_C_wrt_t_rec_upper_ftv_t_open_t_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_open_C_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_t_rec_upper :
forall t1 t2 n1,
  ftv_t (open_t_wrt_t_rec n1 t2 t1) [<=] ftv_t t2 `union` ftv_t t1.
Proof.
pose proof ftv_C_open_C_wrt_t_rec_upper_ftv_t_open_t_wrt_t_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_t_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_C_open_C_wrt_tau_rec_upper_ftv_t_open_t_wrt_tau_rec_upper_mutual :
(forall C1 tau1 n1,
  ftv_C (open_C_wrt_tau_rec n1 tau1 C1) [<=] ftv_tau tau1 `union` ftv_C C1) /\
(forall t1 tau1 n1,
  ftv_t (open_t_wrt_tau_rec n1 tau1 t1) [<=] ftv_tau tau1 `union` ftv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

(* begin hide *)

Lemma ftv_C_open_C_wrt_tau_rec_upper :
forall C1 tau1 n1,
  ftv_C (open_C_wrt_tau_rec n1 tau1 C1) [<=] ftv_tau tau1 `union` ftv_C C1.
Proof.
pose proof ftv_C_open_C_wrt_tau_rec_upper_ftv_t_open_t_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_open_C_wrt_tau_rec_upper : lngen.

(* end hide *)

(* begin hide *)

Lemma ftv_t_open_t_wrt_tau_rec_upper :
forall t1 tau1 n1,
  ftv_t (open_t_wrt_tau_rec n1 tau1 t1) [<=] ftv_tau tau1 `union` ftv_t t1.
Proof.
pose proof ftv_C_open_C_wrt_tau_rec_upper_ftv_t_open_t_wrt_tau_rec_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_tau_rec_upper : lngen.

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

Lemma ftv_tau_open_tau_wrt_tau_upper :
forall tau1 tau2,
  ftv_tau (open_tau_wrt_tau tau1 tau2) [<=] ftv_tau tau2 `union` ftv_tau tau1.
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_tau_open_tau_wrt_tau_upper : lngen.

Lemma fv_C_open_C_wrt_t_upper :
forall C1 t1,
  fv_C (open_C_wrt_t C1 t1) [<=] fv_t t1 `union` fv_C C1.
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_C_open_C_wrt_t_upper : lngen.

Lemma fv_t_open_t_wrt_t_upper :
forall t1 t2,
  fv_t (open_t_wrt_t t1 t2) [<=] fv_t t2 `union` fv_t t1.
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_t_upper : lngen.

Lemma fv_C_open_C_wrt_tau_upper :
forall C1 tau1,
  fv_C (open_C_wrt_tau C1 tau1) [<=] fv_C C1.
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_C_open_C_wrt_tau_upper : lngen.

Lemma fv_t_open_t_wrt_tau_upper :
forall t1 tau1,
  fv_t (open_t_wrt_tau t1 tau1) [<=] fv_t t1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve fv_t_open_t_wrt_tau_upper : lngen.

Lemma ftv_C_open_C_wrt_t_upper :
forall C1 t1,
  ftv_C (open_C_wrt_t C1 t1) [<=] ftv_t t1 `union` ftv_C C1.
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_C_open_C_wrt_t_upper : lngen.

Lemma ftv_t_open_t_wrt_t_upper :
forall t1 t2,
  ftv_t (open_t_wrt_t t1 t2) [<=] ftv_t t2 `union` ftv_t t1.
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_t_upper : lngen.

Lemma ftv_C_open_C_wrt_tau_upper :
forall C1 tau1,
  ftv_C (open_C_wrt_tau C1 tau1) [<=] ftv_tau tau1 `union` ftv_C C1.
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_C_open_C_wrt_tau_upper : lngen.

Lemma ftv_t_open_t_wrt_tau_upper :
forall t1 tau1,
  ftv_t (open_t_wrt_tau t1 tau1) [<=] ftv_tau tau1 `union` ftv_t t1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve ftv_t_open_t_wrt_tau_upper : lngen.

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

(* begin hide *)

Lemma ftv_tau_tysubst_tau_fresh_mutual :
(forall tau1 tau2 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  ftv_tau (tysubst_tau tau2 alpha1 tau1) [=] ftv_tau tau1).
Proof.
apply_mutual_ind tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_tau_tysubst_tau_fresh :
forall tau1 tau2 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  ftv_tau (tysubst_tau tau2 alpha1 tau1) [=] ftv_tau tau1.
Proof.
pose proof ftv_tau_tysubst_tau_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_tysubst_tau_fresh : lngen.
#[export] Hint Rewrite ftv_tau_tysubst_tau_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma fv_C_tsubst_C_fresh_fv_t_tsubst_t_fresh_mutual :
(forall C1 t1 x1,
  x1 `notin` fv_C C1 ->
  fv_C (tsubst_C t1 x1 C1) [=] fv_C C1) /\
(forall t1 t2 x1,
  x1 `notin` fv_t t1 ->
  fv_t (tsubst_t t2 x1 t1) [=] fv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_C_tsubst_C_fresh :
forall C1 t1 x1,
  x1 `notin` fv_C C1 ->
  fv_C (tsubst_C t1 x1 C1) [=] fv_C C1.
Proof.
pose proof fv_C_tsubst_C_fresh_fv_t_tsubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_tsubst_C_fresh : lngen.
#[export] Hint Rewrite fv_C_tsubst_C_fresh using solve [auto] : lngen.

Lemma fv_t_tsubst_t_fresh :
forall t1 t2 x1,
  x1 `notin` fv_t t1 ->
  fv_t (tsubst_t t2 x1 t1) [=] fv_t t1.
Proof.
pose proof fv_C_tsubst_C_fresh_fv_t_tsubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tsubst_t_fresh : lngen.
#[export] Hint Rewrite fv_t_tsubst_t_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_C_tsubst_C_fresh_ftv_t_tsubst_t_fresh_mutual :
(forall C1 tau1 alpha1,
  fv_C (tysubst_C tau1 alpha1 C1) [=] fv_C C1) /\
(forall t1 tau1 alpha1,
  fv_t (tysubst_t tau1 alpha1 t1) [=] fv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_C_tsubst_C_fresh :
forall C1 tau1 alpha1,
  fv_C (tysubst_C tau1 alpha1 C1) [=] fv_C C1.
Proof.
pose proof ftv_C_tsubst_C_fresh_ftv_t_tsubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_tsubst_C_fresh : lngen.
#[export] Hint Rewrite ftv_C_tsubst_C_fresh using solve [auto] : lngen.

Lemma ftv_t_tsubst_t_fresh :
forall t1 tau1 alpha1,
  fv_t (tysubst_t tau1 alpha1 t1) [=] fv_t t1.
Proof.
pose proof ftv_C_tsubst_C_fresh_ftv_t_tsubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tsubst_t_fresh : lngen.
#[export] Hint Rewrite ftv_t_tsubst_t_fresh using solve [auto] : lngen.

(* begin hide *)

Lemma ftv_C_tysubst_C_fresh_ftv_t_tysubst_t_fresh_mutual :
(forall C1 tau1 alpha1,
  alpha1 `notin` ftv_C C1 ->
  ftv_C (tysubst_C tau1 alpha1 C1) [=] ftv_C C1) /\
(forall t1 tau1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  ftv_t (tysubst_t tau1 alpha1 t1) [=] ftv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_C_tysubst_C_fresh :
forall C1 tau1 alpha1,
  alpha1 `notin` ftv_C C1 ->
  ftv_C (tysubst_C tau1 alpha1 C1) [=] ftv_C C1.
Proof.
pose proof ftv_C_tysubst_C_fresh_ftv_t_tysubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_tysubst_C_fresh : lngen.
#[export] Hint Rewrite ftv_C_tysubst_C_fresh using solve [auto] : lngen.

Lemma ftv_t_tysubst_t_fresh :
forall t1 tau1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  ftv_t (tysubst_t tau1 alpha1 t1) [=] ftv_t t1.
Proof.
pose proof ftv_C_tysubst_C_fresh_ftv_t_tysubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tysubst_t_fresh : lngen.
#[export] Hint Rewrite ftv_t_tysubst_t_fresh using solve [auto] : lngen.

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

Lemma ftv_tau_tysubst_tau_lower_mutual :
(forall tau1 tau2 alpha1,
  remove alpha1 (ftv_tau tau1) [<=] ftv_tau (tysubst_tau tau2 alpha1 tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_tau_tysubst_tau_lower :
forall tau1 tau2 alpha1,
  remove alpha1 (ftv_tau tau1) [<=] ftv_tau (tysubst_tau tau2 alpha1 tau1).
Proof.
pose proof ftv_tau_tysubst_tau_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_tysubst_tau_lower : lngen.

(* begin hide *)

Lemma fv_C_tsubst_C_lower_fv_t_tsubst_t_lower_mutual :
(forall C1 t1 x1,
  remove x1 (fv_C C1) [<=] fv_C (tsubst_C t1 x1 C1)) /\
(forall t1 t2 x1,
  remove x1 (fv_t t1) [<=] fv_t (tsubst_t t2 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_C_tsubst_C_lower :
forall C1 t1 x1,
  remove x1 (fv_C C1) [<=] fv_C (tsubst_C t1 x1 C1).
Proof.
pose proof fv_C_tsubst_C_lower_fv_t_tsubst_t_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_tsubst_C_lower : lngen.

Lemma fv_t_tsubst_t_lower :
forall t1 t2 x1,
  remove x1 (fv_t t1) [<=] fv_t (tsubst_t t2 x1 t1).
Proof.
pose proof fv_C_tsubst_C_lower_fv_t_tsubst_t_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tsubst_t_lower : lngen.

(* begin hide *)

Lemma fv_C_tysubst_C_lower_fv_t_tysubst_t_lower_mutual :
(forall C1 tau1 alpha1,
  fv_C C1 [<=] fv_C (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 alpha1,
  fv_t t1 [<=] fv_t (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_C_tysubst_C_lower :
forall C1 tau1 alpha1,
  fv_C C1 [<=] fv_C (tysubst_C tau1 alpha1 C1).
Proof.
pose proof fv_C_tysubst_C_lower_fv_t_tysubst_t_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_tysubst_C_lower : lngen.

Lemma fv_t_tysubst_t_lower :
forall t1 tau1 alpha1,
  fv_t t1 [<=] fv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof fv_C_tysubst_C_lower_fv_t_tysubst_t_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tysubst_t_lower : lngen.

(* begin hide *)

Lemma ftv_C_tsubst_C_lower_ftv_t_tsubst_t_lower_mutual :
(forall C1 t1 x1,
  ftv_C C1 [<=] ftv_C (tsubst_C t1 x1 C1)) /\
(forall t1 t2 x1,
  ftv_t t1 [<=] ftv_t (tsubst_t t2 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_C_tsubst_C_lower :
forall C1 t1 x1,
  ftv_C C1 [<=] ftv_C (tsubst_C t1 x1 C1).
Proof.
pose proof ftv_C_tsubst_C_lower_ftv_t_tsubst_t_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_tsubst_C_lower : lngen.

Lemma ftv_t_tsubst_t_lower :
forall t1 t2 x1,
  ftv_t t1 [<=] ftv_t (tsubst_t t2 x1 t1).
Proof.
pose proof ftv_C_tsubst_C_lower_ftv_t_tsubst_t_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tsubst_t_lower : lngen.

(* begin hide *)

Lemma ftv_C_tysubst_C_lower_ftv_t_tysubst_t_lower_mutual :
(forall C1 tau1 alpha1,
  remove alpha1 (ftv_C C1) [<=] ftv_C (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 alpha1,
  remove alpha1 (ftv_t t1) [<=] ftv_t (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_C_tysubst_C_lower :
forall C1 tau1 alpha1,
  remove alpha1 (ftv_C C1) [<=] ftv_C (tysubst_C tau1 alpha1 C1).
Proof.
pose proof ftv_C_tysubst_C_lower_ftv_t_tysubst_t_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_tysubst_C_lower : lngen.

Lemma ftv_t_tysubst_t_lower :
forall t1 tau1 alpha1,
  remove alpha1 (ftv_t t1) [<=] ftv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof ftv_C_tysubst_C_lower_ftv_t_tysubst_t_lower_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tysubst_t_lower : lngen.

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

Lemma ftv_tau_tysubst_tau_notin_mutual :
(forall tau1 tau2 alpha1 alpha2,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 `notin` ftv_tau (tysubst_tau tau2 alpha1 tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_tau_tysubst_tau_notin :
forall tau1 tau2 alpha1 alpha2,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 `notin` ftv_tau (tysubst_tau tau2 alpha1 tau1).
Proof.
pose proof ftv_tau_tysubst_tau_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_tysubst_tau_notin : lngen.

(* begin hide *)

Lemma fv_C_tsubst_C_notin_fv_t_tsubst_t_notin_mutual :
(forall C1 t1 x1 x2,
  x2 `notin` fv_C C1 ->
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_C (tsubst_C t1 x1 C1)) /\
(forall t1 t2 x1 x2,
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_t t2 ->
  x2 `notin` fv_t (tsubst_t t2 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_C_tsubst_C_notin :
forall C1 t1 x1 x2,
  x2 `notin` fv_C C1 ->
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_C (tsubst_C t1 x1 C1).
Proof.
pose proof fv_C_tsubst_C_notin_fv_t_tsubst_t_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_tsubst_C_notin : lngen.

Lemma fv_t_tsubst_t_notin :
forall t1 t2 x1 x2,
  x2 `notin` fv_t t1 ->
  x2 `notin` fv_t t2 ->
  x2 `notin` fv_t (tsubst_t t2 x1 t1).
Proof.
pose proof fv_C_tsubst_C_notin_fv_t_tsubst_t_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tsubst_t_notin : lngen.

(* begin hide *)

Lemma fv_C_tysubst_C_notin_fv_t_tysubst_t_notin_mutual :
(forall C1 tau1 alpha1 x1,
  x1 `notin` fv_C C1 ->
  x1 `notin` fv_C (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 alpha1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_C_tysubst_C_notin :
forall C1 tau1 alpha1 x1,
  x1 `notin` fv_C C1 ->
  x1 `notin` fv_C (tysubst_C tau1 alpha1 C1).
Proof.
pose proof fv_C_tysubst_C_notin_fv_t_tysubst_t_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_tysubst_C_notin : lngen.

Lemma fv_t_tysubst_t_notin :
forall t1 tau1 alpha1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof fv_C_tysubst_C_notin_fv_t_tysubst_t_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tysubst_t_notin : lngen.

(* begin hide *)

Lemma ftv_C_tsubst_C_notin_ftv_t_tsubst_t_notin_mutual :
(forall C1 t1 x1 alpha1,
  alpha1 `notin` ftv_C C1 ->
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_C (tsubst_C t1 x1 C1)) /\
(forall t1 t2 x1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t (tsubst_t t2 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_C_tsubst_C_notin :
forall C1 t1 x1 alpha1,
  alpha1 `notin` ftv_C C1 ->
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_C (tsubst_C t1 x1 C1).
Proof.
pose proof ftv_C_tsubst_C_notin_ftv_t_tsubst_t_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_tsubst_C_notin : lngen.

Lemma ftv_t_tsubst_t_notin :
forall t1 t2 x1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t (tsubst_t t2 x1 t1).
Proof.
pose proof ftv_C_tsubst_C_notin_ftv_t_tsubst_t_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tsubst_t_notin : lngen.

(* begin hide *)

Lemma ftv_C_tysubst_C_notin_ftv_t_tysubst_t_notin_mutual :
(forall C1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_C C1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_C (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_t t1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_t (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_C_tysubst_C_notin :
forall C1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_C C1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_C (tysubst_C tau1 alpha1 C1).
Proof.
pose proof ftv_C_tysubst_C_notin_ftv_t_tysubst_t_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_tysubst_C_notin : lngen.

Lemma ftv_t_tysubst_t_notin :
forall t1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_t t1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 `notin` ftv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof ftv_C_tysubst_C_notin_ftv_t_tysubst_t_notin_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tysubst_t_notin : lngen.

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

Lemma ftv_tau_tysubst_tau_upper_mutual :
(forall tau1 tau2 alpha1,
  ftv_tau (tysubst_tau tau2 alpha1 tau1) [<=] ftv_tau tau2 `union` remove alpha1 (ftv_tau tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_tau_tysubst_tau_upper :
forall tau1 tau2 alpha1,
  ftv_tau (tysubst_tau tau2 alpha1 tau1) [<=] ftv_tau tau2 `union` remove alpha1 (ftv_tau tau1).
Proof.
pose proof ftv_tau_tysubst_tau_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_tau_tysubst_tau_upper : lngen.

(* begin hide *)

Lemma fv_C_tsubst_C_upper_fv_t_tsubst_t_upper_mutual :
(forall C1 t1 x1,
  fv_C (tsubst_C t1 x1 C1) [<=] fv_t t1 `union` remove x1 (fv_C C1)) /\
(forall t1 t2 x1,
  fv_t (tsubst_t t2 x1 t1) [<=] fv_t t2 `union` remove x1 (fv_t t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_C_tsubst_C_upper :
forall C1 t1 x1,
  fv_C (tsubst_C t1 x1 C1) [<=] fv_t t1 `union` remove x1 (fv_C C1).
Proof.
pose proof fv_C_tsubst_C_upper_fv_t_tsubst_t_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_tsubst_C_upper : lngen.

Lemma fv_t_tsubst_t_upper :
forall t1 t2 x1,
  fv_t (tsubst_t t2 x1 t1) [<=] fv_t t2 `union` remove x1 (fv_t t1).
Proof.
pose proof fv_C_tsubst_C_upper_fv_t_tsubst_t_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tsubst_t_upper : lngen.

(* begin hide *)

Lemma fv_C_tysubst_C_upper_fv_t_tysubst_t_upper_mutual :
(forall C1 tau1 alpha1,
  fv_C (tysubst_C tau1 alpha1 C1) [<=] fv_C C1) /\
(forall t1 tau1 alpha1,
  fv_t (tysubst_t tau1 alpha1 t1) [<=] fv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma fv_C_tysubst_C_upper :
forall C1 tau1 alpha1,
  fv_C (tysubst_C tau1 alpha1 C1) [<=] fv_C C1.
Proof.
pose proof fv_C_tysubst_C_upper_fv_t_tysubst_t_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_C_tysubst_C_upper : lngen.

Lemma fv_t_tysubst_t_upper :
forall t1 tau1 alpha1,
  fv_t (tysubst_t tau1 alpha1 t1) [<=] fv_t t1.
Proof.
pose proof fv_C_tysubst_C_upper_fv_t_tysubst_t_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve fv_t_tysubst_t_upper : lngen.

(* begin hide *)

Lemma ftv_C_tsubst_C_upper_ftv_t_tsubst_t_upper_mutual :
(forall C1 t1 x1,
  ftv_C (tsubst_C t1 x1 C1) [<=] ftv_t t1 `union` ftv_C C1) /\
(forall t1 t2 x1,
  ftv_t (tsubst_t t2 x1 t1) [<=] ftv_t t2 `union` ftv_t t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_C_tsubst_C_upper :
forall C1 t1 x1,
  ftv_C (tsubst_C t1 x1 C1) [<=] ftv_t t1 `union` ftv_C C1.
Proof.
pose proof ftv_C_tsubst_C_upper_ftv_t_tsubst_t_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_tsubst_C_upper : lngen.

Lemma ftv_t_tsubst_t_upper :
forall t1 t2 x1,
  ftv_t (tsubst_t t2 x1 t1) [<=] ftv_t t2 `union` ftv_t t1.
Proof.
pose proof ftv_C_tsubst_C_upper_ftv_t_tsubst_t_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tsubst_t_upper : lngen.

(* begin hide *)

Lemma ftv_C_tysubst_C_upper_ftv_t_tysubst_t_upper_mutual :
(forall C1 tau1 alpha1,
  ftv_C (tysubst_C tau1 alpha1 C1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_C C1)) /\
(forall t1 tau1 alpha1,
  ftv_t (tysubst_t tau1 alpha1 t1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_t t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp; fsetdec.
Qed.

(* end hide *)

Lemma ftv_C_tysubst_C_upper :
forall C1 tau1 alpha1,
  ftv_C (tysubst_C tau1 alpha1 C1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_C C1).
Proof.
pose proof ftv_C_tysubst_C_upper_ftv_t_tysubst_t_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_C_tysubst_C_upper : lngen.

Lemma ftv_t_tysubst_t_upper :
forall t1 tau1 alpha1,
  ftv_t (tysubst_t tau1 alpha1 t1) [<=] ftv_tau tau1 `union` remove alpha1 (ftv_t t1).
Proof.
pose proof ftv_C_tysubst_C_upper_ftv_t_tysubst_t_upper_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve ftv_t_tysubst_t_upper : lngen.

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


(* *********************************************************************** *)
(** * Theorems about [subst] *)

Ltac default_auto ::= auto with lngen brute_force; tauto.
Ltac default_autorewrite ::= autorewrite with lngen.

(* begin hide *)

Lemma tysubst_tau_close_tau_wrt_tau_rec_mutual :
(forall tau2 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tau tau1 alpha1 (close_tau_wrt_tau_rec n1 alpha2 tau2) = close_tau_wrt_tau_rec n1 alpha2 (tysubst_tau tau1 alpha1 tau2)).
Proof.
apply_mutual_ind tau_mutind;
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
pose proof tysubst_tau_close_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_close_tau_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tsubst_C_close_C_wrt_t_rec_tsubst_t_close_t_wrt_t_rec_mutual :
(forall C1 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_C t1 x1 (close_C_wrt_t_rec n1 x2 C1) = close_C_wrt_t_rec n1 x2 (tsubst_C t1 x1 C1)) /\
(forall t2 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_t t1 x1 (close_t_wrt_t_rec n1 x2 t2) = close_t_wrt_t_rec n1 x2 (tsubst_t t1 x1 t2)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_close_C_wrt_t_rec :
forall C1 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_C t1 x1 (close_C_wrt_t_rec n1 x2 C1) = close_C_wrt_t_rec n1 x2 (tsubst_C t1 x1 C1).
Proof.
pose proof tsubst_C_close_C_wrt_t_rec_tsubst_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_close_C_wrt_t_rec : lngen.

Lemma tsubst_t_close_t_wrt_t_rec :
forall t2 t1 x1 x2 n1,
  degree_t_wrt_t n1 t1 ->
  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_t t1 x1 (close_t_wrt_t_rec n1 x2 t2) = close_t_wrt_t_rec n1 x2 (tsubst_t t1 x1 t2).
Proof.
pose proof tsubst_C_close_C_wrt_t_rec_tsubst_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_t_rec : lngen.

(* begin hide *)

Lemma tsubst_C_close_C_wrt_tau_rec_tsubst_t_close_t_wrt_tau_rec_mutual :
(forall C1 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_C t1 alpha1 (close_C_wrt_tau_rec n1 x1 C1) = close_C_wrt_tau_rec n1 x1 (tsubst_C t1 alpha1 C1)) /\
(forall t2 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_t t1 alpha1 (close_t_wrt_tau_rec n1 x1 t2) = close_t_wrt_tau_rec n1 x1 (tsubst_t t1 alpha1 t2)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_close_C_wrt_tau_rec :
forall C1 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_C t1 alpha1 (close_C_wrt_tau_rec n1 x1 C1) = close_C_wrt_tau_rec n1 x1 (tsubst_C t1 alpha1 C1).
Proof.
pose proof tsubst_C_close_C_wrt_tau_rec_tsubst_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_close_C_wrt_tau_rec : lngen.

Lemma tsubst_t_close_t_wrt_tau_rec :
forall t2 t1 alpha1 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  x1 `notin` ftv_t t1 ->
  tsubst_t t1 alpha1 (close_t_wrt_tau_rec n1 x1 t2) = close_t_wrt_tau_rec n1 x1 (tsubst_t t1 alpha1 t2).
Proof.
pose proof tsubst_C_close_C_wrt_tau_rec_tsubst_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_tau_rec : lngen.

(* begin hide *)

Lemma tysubst_C_close_C_wrt_t_rec_tysubst_t_close_t_wrt_t_rec_mutual :
(forall C1 tau1 x1 alpha1 n1,
  tysubst_C tau1 x1 (close_C_wrt_t_rec n1 alpha1 C1) = close_C_wrt_t_rec n1 alpha1 (tysubst_C tau1 x1 C1)) /\
(forall t1 tau1 x1 alpha1 n1,
  tysubst_t tau1 x1 (close_t_wrt_t_rec n1 alpha1 t1) = close_t_wrt_t_rec n1 alpha1 (tysubst_t tau1 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_close_C_wrt_t_rec :
forall C1 tau1 x1 alpha1 n1,
  tysubst_C tau1 x1 (close_C_wrt_t_rec n1 alpha1 C1) = close_C_wrt_t_rec n1 alpha1 (tysubst_C tau1 x1 C1).
Proof.
pose proof tysubst_C_close_C_wrt_t_rec_tysubst_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_close_C_wrt_t_rec : lngen.

Lemma tysubst_t_close_t_wrt_t_rec :
forall t1 tau1 x1 alpha1 n1,
  tysubst_t tau1 x1 (close_t_wrt_t_rec n1 alpha1 t1) = close_t_wrt_t_rec n1 alpha1 (tysubst_t tau1 x1 t1).
Proof.
pose proof tysubst_C_close_C_wrt_t_rec_tysubst_t_close_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_t_rec : lngen.

(* begin hide *)

Lemma tysubst_C_close_C_wrt_tau_rec_tysubst_t_close_t_wrt_tau_rec_mutual :
(forall C1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_C tau1 alpha1 (close_C_wrt_tau_rec n1 alpha2 C1) = close_C_wrt_tau_rec n1 alpha2 (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_t tau1 alpha1 (close_t_wrt_tau_rec n1 alpha2 t1) = close_t_wrt_tau_rec n1 alpha2 (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_close_C_wrt_tau_rec :
forall C1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_C tau1 alpha1 (close_C_wrt_tau_rec n1 alpha2 C1) = close_C_wrt_tau_rec n1 alpha2 (tysubst_C tau1 alpha1 C1).
Proof.
pose proof tysubst_C_close_C_wrt_tau_rec_tysubst_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_close_C_wrt_tau_rec : lngen.

Lemma tysubst_t_close_t_wrt_tau_rec :
forall t1 tau1 alpha1 alpha2 n1,
  degree_tau_wrt_tau n1 tau1 ->
  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_t tau1 alpha1 (close_t_wrt_tau_rec n1 alpha2 t1) = close_t_wrt_tau_rec n1 alpha2 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_C_close_C_wrt_tau_rec_tysubst_t_close_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_tau_rec : lngen.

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

Lemma tysubst_tau_close_tau_wrt_tau :
forall tau2 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_tau tau1 alpha1 (close_tau_wrt_tau alpha2 tau2) = close_tau_wrt_tau alpha2 (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold close_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_close_tau_wrt_tau : lngen.

Lemma tsubst_C_close_C_wrt_t :
forall C1 t1 x1 x2,
  lc_t t1 ->  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_C t1 x1 (close_C_wrt_t x2 C1) = close_C_wrt_t x2 (tsubst_C t1 x1 C1).
Proof.
unfold close_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_close_C_wrt_t : lngen.

Lemma tsubst_t_close_t_wrt_t :
forall t2 t1 x1 x2,
  lc_t t1 ->  x1 <> x2 ->
  x2 `notin` fv_t t1 ->
  tsubst_t t1 x1 (close_t_wrt_t x2 t2) = close_t_wrt_t x2 (tsubst_t t1 x1 t2).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_t : lngen.

Lemma tsubst_C_close_C_wrt_tau :
forall C1 t1 alpha1 x1,
  lc_t t1 ->  x1 `notin` ftv_t t1 ->
  tsubst_C t1 alpha1 (close_C_wrt_tau x1 C1) = close_C_wrt_tau x1 (tsubst_C t1 alpha1 C1).
Proof.
unfold close_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_close_C_wrt_tau : lngen.

Lemma tsubst_t_close_t_wrt_tau :
forall t2 t1 alpha1 x1,
  lc_t t1 ->  x1 `notin` ftv_t t1 ->
  tsubst_t t1 alpha1 (close_t_wrt_tau x1 t2) = close_t_wrt_tau x1 (tsubst_t t1 alpha1 t2).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_tau : lngen.

Lemma tysubst_C_close_C_wrt_t :
forall C1 tau1 x1 alpha1,
  lc_tau tau1 ->  tysubst_C tau1 x1 (close_C_wrt_t alpha1 C1) = close_C_wrt_t alpha1 (tysubst_C tau1 x1 C1).
Proof.
unfold close_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_close_C_wrt_t : lngen.

Lemma tysubst_t_close_t_wrt_t :
forall t1 tau1 x1 alpha1,
  lc_tau tau1 ->  tysubst_t tau1 x1 (close_t_wrt_t alpha1 t1) = close_t_wrt_t alpha1 (tysubst_t tau1 x1 t1).
Proof.
unfold close_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_t : lngen.

Lemma tysubst_C_close_C_wrt_tau :
forall C1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_C tau1 alpha1 (close_C_wrt_tau alpha2 C1) = close_C_wrt_tau alpha2 (tysubst_C tau1 alpha1 C1).
Proof.
unfold close_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_close_C_wrt_tau : lngen.

Lemma tysubst_t_close_t_wrt_tau :
forall t1 tau1 alpha1 alpha2,
  lc_tau tau1 ->  alpha1 <> alpha2 ->
  alpha2 `notin` ftv_tau tau1 ->
  tysubst_t tau1 alpha1 (close_t_wrt_tau alpha2 t1) = close_t_wrt_tau alpha2 (tysubst_t tau1 alpha1 t1).
Proof.
unfold close_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_tau : lngen.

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

(* begin hide *)

Lemma tysubst_tau_degree_tau_wrt_tau_mutual :
(forall tau1 tau2 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau n1 tau2 ->
  degree_tau_wrt_tau n1 (tysubst_tau tau2 alpha1 tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_degree_tau_wrt_tau :
forall tau1 tau2 alpha1 n1,
  degree_tau_wrt_tau n1 tau1 ->
  degree_tau_wrt_tau n1 tau2 ->
  degree_tau_wrt_tau n1 (tysubst_tau tau2 alpha1 tau1).
Proof.
pose proof tysubst_tau_degree_tau_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_degree_tau_wrt_tau : lngen.

(* begin hide *)

Lemma tsubst_C_degree_C_wrt_t_tsubst_t_degree_t_wrt_t_mutual :
(forall C1 t1 x1 n1,
  degree_C_wrt_t n1 C1 ->
  degree_t_wrt_t n1 t1 ->
  degree_C_wrt_t n1 (tsubst_C t1 x1 C1)) /\
(forall t1 t2 x1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 t2 ->
  degree_t_wrt_t n1 (tsubst_t t2 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_degree_C_wrt_t :
forall C1 t1 x1 n1,
  degree_C_wrt_t n1 C1 ->
  degree_t_wrt_t n1 t1 ->
  degree_C_wrt_t n1 (tsubst_C t1 x1 C1).
Proof.
pose proof tsubst_C_degree_C_wrt_t_tsubst_t_degree_t_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_degree_C_wrt_t : lngen.

Lemma tsubst_t_degree_t_wrt_t :
forall t1 t2 x1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 t2 ->
  degree_t_wrt_t n1 (tsubst_t t2 x1 t1).
Proof.
pose proof tsubst_C_degree_C_wrt_t_tsubst_t_degree_t_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_degree_t_wrt_t : lngen.

(* begin hide *)

Lemma tsubst_C_degree_C_wrt_tau_tsubst_t_degree_t_wrt_tau_mutual :
(forall C1 t1 x1 n1,
  degree_C_wrt_tau n1 C1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_C_wrt_tau n1 (tsubst_C t1 x1 C1)) /\
(forall t1 t2 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (tsubst_t t2 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_degree_C_wrt_tau :
forall C1 t1 x1 n1,
  degree_C_wrt_tau n1 C1 ->
  degree_t_wrt_tau n1 t1 ->
  degree_C_wrt_tau n1 (tsubst_C t1 x1 C1).
Proof.
pose proof tsubst_C_degree_C_wrt_tau_tsubst_t_degree_t_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_degree_C_wrt_tau : lngen.

Lemma tsubst_t_degree_t_wrt_tau :
forall t1 t2 x1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_t_wrt_tau n1 t2 ->
  degree_t_wrt_tau n1 (tsubst_t t2 x1 t1).
Proof.
pose proof tsubst_C_degree_C_wrt_tau_tsubst_t_degree_t_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_degree_t_wrt_tau : lngen.

(* begin hide *)

Lemma tysubst_C_degree_C_wrt_t_tysubst_t_degree_t_wrt_t_mutual :
(forall C1 tau1 alpha1 n1,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t n1 (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 alpha1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_degree_C_wrt_t :
forall C1 tau1 alpha1 n1,
  degree_C_wrt_t n1 C1 ->
  degree_C_wrt_t n1 (tysubst_C tau1 alpha1 C1).
Proof.
pose proof tysubst_C_degree_C_wrt_t_tysubst_t_degree_t_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_degree_C_wrt_t : lngen.

Lemma tysubst_t_degree_t_wrt_t :
forall t1 tau1 alpha1 n1,
  degree_t_wrt_t n1 t1 ->
  degree_t_wrt_t n1 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_C_degree_C_wrt_t_tysubst_t_degree_t_wrt_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_degree_t_wrt_t : lngen.

(* begin hide *)

Lemma tysubst_C_degree_C_wrt_tau_tysubst_t_degree_t_wrt_tau_mutual :
(forall C1 tau1 alpha1 n1,
  degree_C_wrt_tau n1 C1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_C_wrt_tau n1 (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_t_wrt_tau n1 (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_degree_C_wrt_tau :
forall C1 tau1 alpha1 n1,
  degree_C_wrt_tau n1 C1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_C_wrt_tau n1 (tysubst_C tau1 alpha1 C1).
Proof.
pose proof tysubst_C_degree_C_wrt_tau_tysubst_t_degree_t_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_degree_C_wrt_tau : lngen.

Lemma tysubst_t_degree_t_wrt_tau :
forall t1 tau1 alpha1 n1,
  degree_t_wrt_tau n1 t1 ->
  degree_tau_wrt_tau n1 tau1 ->
  degree_t_wrt_tau n1 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_C_degree_C_wrt_tau_tysubst_t_degree_t_wrt_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_degree_t_wrt_tau : lngen.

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

Lemma tysubst_tau_fresh_eq_mutual :
(forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau2 ->
  tysubst_tau tau1 alpha1 tau2 = tau2).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_fresh_eq :
forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau2 ->
  tysubst_tau tau1 alpha1 tau2 = tau2.
Proof.
pose proof tysubst_tau_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_tau_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tsubst_C_fresh_eq_tsubst_t_fresh_eq_mutual :
(forall C1 t1 x1,
  x1 `notin` fv_C C1 ->
  tsubst_C t1 x1 C1 = C1) /\
(forall t2 t1 x1,
  x1 `notin` fv_t t2 ->
  tsubst_t t1 x1 t2 = t2).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_fresh_eq :
forall C1 t1 x1,
  x1 `notin` fv_C C1 ->
  tsubst_C t1 x1 C1 = C1.
Proof.
pose proof tsubst_C_fresh_eq_tsubst_t_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_fresh_eq : lngen.
#[export] Hint Rewrite tsubst_C_fresh_eq using solve [auto] : lngen.

Lemma tsubst_t_fresh_eq :
forall t2 t1 x1,
  x1 `notin` fv_t t2 ->
  tsubst_t t1 x1 t2 = t2.
Proof.
pose proof tsubst_C_fresh_eq_tsubst_t_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_fresh_eq : lngen.
#[export] Hint Rewrite tsubst_t_fresh_eq using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_C_fresh_eq_tysubst_t_fresh_eq_mutual :
(forall C1 tau1 alpha1,
  alpha1 `notin` ftv_C C1 ->
  tysubst_C tau1 alpha1 C1 = C1) /\
(forall t1 tau1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  tysubst_t tau1 alpha1 t1 = t1).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_fresh_eq :
forall C1 tau1 alpha1,
  alpha1 `notin` ftv_C C1 ->
  tysubst_C tau1 alpha1 C1 = C1.
Proof.
pose proof tysubst_C_fresh_eq_tysubst_t_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_C_fresh_eq using solve [auto] : lngen.

Lemma tysubst_t_fresh_eq :
forall t1 tau1 alpha1,
  alpha1 `notin` ftv_t t1 ->
  tysubst_t tau1 alpha1 t1 = t1.
Proof.
pose proof tysubst_C_fresh_eq_tysubst_t_fresh_eq_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_fresh_eq : lngen.
#[export] Hint Rewrite tysubst_t_fresh_eq using solve [auto] : lngen.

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

Lemma tysubst_tau_fresh_same_mutual :
(forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tau (tysubst_tau tau1 alpha1 tau2)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_fresh_same :
forall tau2 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tau (tysubst_tau tau1 alpha1 tau2).
Proof.
pose proof tysubst_tau_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_fresh_same : lngen.

(* begin hide *)

Lemma tsubst_C_fresh_same_tsubst_t_fresh_same_mutual :
(forall C1 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_C (tsubst_C t1 x1 C1)) /\
(forall t2 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tsubst_t t1 x1 t2)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_fresh_same :
forall C1 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_C (tsubst_C t1 x1 C1).
Proof.
pose proof tsubst_C_fresh_same_tsubst_t_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_fresh_same : lngen.

Lemma tsubst_t_fresh_same :
forall t2 t1 x1,
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tsubst_t t1 x1 t2).
Proof.
pose proof tsubst_C_fresh_same_tsubst_t_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_fresh_same : lngen.

(* begin hide *)

Lemma tysubst_C_fresh_same_tysubst_t_fresh_same_mutual :
(forall C1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_C (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_t (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_fresh_same :
forall C1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_C (tysubst_C tau1 alpha1 C1).
Proof.
pose proof tysubst_C_fresh_same_tysubst_t_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_fresh_same : lngen.

Lemma tysubst_t_fresh_same :
forall t1 tau1 alpha1,
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_t (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_C_fresh_same_tysubst_t_fresh_same_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_fresh_same : lngen.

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

Lemma tysubst_tau_fresh_mutual :
(forall tau2 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_tau tau2 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tau (tysubst_tau tau1 alpha2 tau2)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_fresh :
forall tau2 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_tau tau2 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_tau (tysubst_tau tau1 alpha2 tau2).
Proof.
pose proof tysubst_tau_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_fresh : lngen.

(* begin hide *)

Lemma tsubst_C_fresh_tsubst_t_fresh_mutual :
(forall C1 t1 x1 x2,
  x1 `notin` fv_C C1 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_C (tsubst_C t1 x2 C1)) /\
(forall t2 t1 x1 x2,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tsubst_t t1 x2 t2)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_fresh :
forall C1 t1 x1 x2,
  x1 `notin` fv_C C1 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_C (tsubst_C t1 x2 C1).
Proof.
pose proof tsubst_C_fresh_tsubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_fresh : lngen.

Lemma tsubst_t_fresh :
forall t2 t1 x1 x2,
  x1 `notin` fv_t t2 ->
  x1 `notin` fv_t t1 ->
  x1 `notin` fv_t (tsubst_t t1 x2 t2).
Proof.
pose proof tsubst_C_fresh_tsubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_fresh : lngen.

(* begin hide *)

Lemma tysubst_C_fresh_tysubst_t_fresh_mutual :
(forall C1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_C C1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_C (tysubst_C tau1 alpha2 C1)) /\
(forall t1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_t (tysubst_t tau1 alpha2 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_fresh :
forall C1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_C C1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_C (tysubst_C tau1 alpha2 C1).
Proof.
pose proof tysubst_C_fresh_tysubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_fresh : lngen.

Lemma tysubst_t_fresh :
forall t1 tau1 alpha1 alpha2,
  alpha1 `notin` ftv_t t1 ->
  alpha1 `notin` ftv_tau tau1 ->
  alpha1 `notin` ftv_t (tysubst_t tau1 alpha2 t1).
Proof.
pose proof tysubst_C_fresh_tysubst_t_fresh_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_fresh : lngen.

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

Lemma tysubst_tau_lc_tau :
forall tau1 tau2 alpha1,
  lc_tau tau1 ->
  lc_tau tau2 ->
  lc_tau (tysubst_tau tau2 alpha1 tau1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_lc_tau : lngen.

Lemma tsubst_C_lc_C :
forall C1 t1 x1,
  lc_C C1 ->
  lc_t t1 ->
  lc_C (tsubst_C t1 x1 C1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_C_lc_C : lngen.

Lemma tsubst_t_lc_t :
forall t1 t2 x1,
  lc_t t1 ->
  lc_t t2 ->
  lc_t (tsubst_t t2 x1 t1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_t_lc_t : lngen.

Lemma tysubst_C_lc_C :
forall C1 tau1 alpha1,
  lc_C C1 ->
  lc_tau tau1 ->
  lc_C (tysubst_C tau1 alpha1 C1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_C_lc_C : lngen.

Lemma tysubst_t_lc_t :
forall t1 tau1 alpha1,
  lc_t t1 ->
  lc_tau tau1 ->
  lc_t (tysubst_t tau1 alpha1 t1).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_t_lc_t : lngen.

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

(* begin hide *)

Lemma tysubst_tau_open_tau_wrt_tau_rec_mutual :
(forall tau3 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_tau tau1 alpha1 (open_tau_wrt_tau_rec n1 tau2 tau3) = open_tau_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_tau tau1 alpha1 tau3)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_tau_open_tau_wrt_tau_rec :
forall tau3 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_tau tau1 alpha1 (open_tau_wrt_tau_rec n1 tau2 tau3) = open_tau_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_tau tau1 alpha1 tau3).
Proof.
pose proof tysubst_tau_open_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_open_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_open_C_wrt_t_rec_tsubst_t_open_t_wrt_t_rec_mutual :
(forall C1 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_C t1 x1 (open_C_wrt_t_rec n1 t2 C1) = open_C_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_C t1 x1 C1)) /\
(forall t3 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_t_rec n1 t2 t3) = open_t_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_t t1 x1 t3)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_open_C_wrt_t_rec :
forall C1 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_C t1 x1 (open_C_wrt_t_rec n1 t2 C1) = open_C_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_C t1 x1 C1).
Proof.
pose proof tsubst_C_open_C_wrt_t_rec_tsubst_t_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_open_C_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_open_t_wrt_t_rec :
forall t3 t1 t2 x1 n1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_t_rec n1 t2 t3) = open_t_wrt_t_rec n1 (tsubst_t t1 x1 t2) (tsubst_t t1 x1 t3).
Proof.
pose proof tsubst_C_open_C_wrt_t_rec_tsubst_t_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_open_C_wrt_tau_rec_tsubst_t_open_t_wrt_tau_rec_mutual :
(forall C1 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_C t1 x1 (open_C_wrt_tau_rec n1 tau1 C1) = open_C_wrt_tau_rec n1 tau1 (tsubst_C t1 x1 C1)) /\
(forall t2 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_tau_rec n1 tau1 t2) = open_t_wrt_tau_rec n1 tau1 (tsubst_t t1 x1 t2)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_open_C_wrt_tau_rec :
forall C1 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_C t1 x1 (open_C_wrt_tau_rec n1 tau1 C1) = open_C_wrt_tau_rec n1 tau1 (tsubst_C t1 x1 C1).
Proof.
pose proof tsubst_C_open_C_wrt_tau_rec_tsubst_t_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_open_C_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_open_t_wrt_tau_rec :
forall t2 t1 tau1 x1 n1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_tau_rec n1 tau1 t2) = open_t_wrt_tau_rec n1 tau1 (tsubst_t t1 x1 t2).
Proof.
pose proof tsubst_C_open_C_wrt_tau_rec_tsubst_t_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_open_C_wrt_t_rec_tysubst_t_open_t_wrt_t_rec_mutual :
(forall C1 tau1 t1 alpha1 n1,
  tysubst_C tau1 alpha1 (open_C_wrt_t_rec n1 t1 C1) = open_C_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_C tau1 alpha1 C1)) /\
(forall t2 tau1 t1 alpha1 n1,
  tysubst_t tau1 alpha1 (open_t_wrt_t_rec n1 t1 t2) = open_t_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_t tau1 alpha1 t2)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_open_C_wrt_t_rec :
forall C1 tau1 t1 alpha1 n1,
  tysubst_C tau1 alpha1 (open_C_wrt_t_rec n1 t1 C1) = open_C_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_C tau1 alpha1 C1).
Proof.
pose proof tysubst_C_open_C_wrt_t_rec_tysubst_t_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_open_C_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_open_t_wrt_t_rec :
forall t2 tau1 t1 alpha1 n1,
  tysubst_t tau1 alpha1 (open_t_wrt_t_rec n1 t1 t2) = open_t_wrt_t_rec n1 (tysubst_t tau1 alpha1 t1) (tysubst_t tau1 alpha1 t2).
Proof.
pose proof tysubst_C_open_C_wrt_t_rec_tysubst_t_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_open_C_wrt_tau_rec_tysubst_t_open_t_wrt_tau_rec_mutual :
(forall C1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_C tau1 alpha1 (open_C_wrt_tau_rec n1 tau2 C1) = open_C_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 tau2 t1) = open_t_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_open_C_wrt_tau_rec :
forall C1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_C tau1 alpha1 (open_C_wrt_tau_rec n1 tau2 C1) = open_C_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_C tau1 alpha1 C1).
Proof.
pose proof tysubst_C_open_C_wrt_tau_rec_tysubst_t_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_open_C_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_open_t_wrt_tau_rec :
forall t1 tau1 tau2 alpha1 n1,
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 tau2 t1) = open_t_wrt_tau_rec n1 (tysubst_tau tau1 alpha1 tau2) (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_C_open_C_wrt_tau_rec_tysubst_t_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_tau_rec : lngen.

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

Lemma tysubst_tau_open_tau_wrt_tau :
forall tau3 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_tau tau1 alpha1 (open_tau_wrt_tau tau3 tau2) = open_tau_wrt_tau (tysubst_tau tau1 alpha1 tau3) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_open_tau_wrt_tau : lngen.

Lemma tsubst_C_open_C_wrt_t :
forall C1 t1 t2 x1,
  lc_t t1 ->
  tsubst_C t1 x1 (open_C_wrt_t C1 t2) = open_C_wrt_t (tsubst_C t1 x1 C1) (tsubst_t t1 x1 t2).
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_open_C_wrt_t : lngen.

Lemma tsubst_t_open_t_wrt_t :
forall t3 t1 t2 x1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_t t3 t2) = open_t_wrt_t (tsubst_t t1 x1 t3) (tsubst_t t1 x1 t2).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_t : lngen.

Lemma tsubst_C_open_C_wrt_tau :
forall C1 t1 tau1 x1,
  lc_t t1 ->
  tsubst_C t1 x1 (open_C_wrt_tau C1 tau1) = open_C_wrt_tau (tsubst_C t1 x1 C1) tau1.
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_open_C_wrt_tau : lngen.

Lemma tsubst_t_open_t_wrt_tau :
forall t2 t1 tau1 x1,
  lc_t t1 ->
  tsubst_t t1 x1 (open_t_wrt_tau t2 tau1) = open_t_wrt_tau (tsubst_t t1 x1 t2) tau1.
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_tau : lngen.

Lemma tysubst_C_open_C_wrt_t :
forall C1 tau1 t1 alpha1,
  tysubst_C tau1 alpha1 (open_C_wrt_t C1 t1) = open_C_wrt_t (tysubst_C tau1 alpha1 C1) (tysubst_t tau1 alpha1 t1).
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_open_C_wrt_t : lngen.

Lemma tysubst_t_open_t_wrt_t :
forall t2 tau1 t1 alpha1,
  tysubst_t tau1 alpha1 (open_t_wrt_t t2 t1) = open_t_wrt_t (tysubst_t tau1 alpha1 t2) (tysubst_t tau1 alpha1 t1).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_t : lngen.

Lemma tysubst_C_open_C_wrt_tau :
forall C1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_C tau1 alpha1 (open_C_wrt_tau C1 tau2) = open_C_wrt_tau (tysubst_C tau1 alpha1 C1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_open_C_wrt_tau : lngen.

Lemma tysubst_t_open_t_wrt_tau :
forall t1 tau1 tau2 alpha1,
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 (open_t_wrt_tau t1 tau2) = open_t_wrt_tau (tysubst_t tau1 alpha1 t1) (tysubst_tau tau1 alpha1 tau2).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_tau : lngen.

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

Lemma tysubst_tau_open_tau_wrt_tau_var :
forall tau2 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_tau_wrt_tau (tysubst_tau tau1 alpha1 tau2) (tau_var_f alpha2) = tysubst_tau tau1 alpha1 (open_tau_wrt_tau tau2 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_tau_open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_open_tau_wrt_tau_var : lngen.

Lemma tsubst_C_open_C_wrt_t_var :
forall C1 t1 x1 x2,
  x1 <> x2 ->
  lc_t t1 ->
  open_C_wrt_t (tsubst_C t1 x1 C1) (t_var_f x2) = tsubst_C t1 x1 (open_C_wrt_t C1 (t_var_f x2)).
Proof.
intros; rewrite tsubst_C_open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_open_C_wrt_t_var : lngen.

Lemma tsubst_t_open_t_wrt_t_var :
forall t2 t1 x1 x2,
  x1 <> x2 ->
  lc_t t1 ->
  open_t_wrt_t (tsubst_t t1 x1 t2) (t_var_f x2) = tsubst_t t1 x1 (open_t_wrt_t t2 (t_var_f x2)).
Proof.
intros; rewrite tsubst_t_open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_t_var : lngen.

Lemma tsubst_C_open_C_wrt_tau_var :
forall C1 t1 x1 alpha1,
  lc_t t1 ->
  open_C_wrt_tau (tsubst_C t1 x1 C1) (tau_var_f alpha1) = tsubst_C t1 x1 (open_C_wrt_tau C1 (tau_var_f alpha1)).
Proof.
intros; rewrite tsubst_C_open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_open_C_wrt_tau_var : lngen.

Lemma tsubst_t_open_t_wrt_tau_var :
forall t2 t1 x1 alpha1,
  lc_t t1 ->
  open_t_wrt_tau (tsubst_t t1 x1 t2) (tau_var_f alpha1) = tsubst_t t1 x1 (open_t_wrt_tau t2 (tau_var_f alpha1)).
Proof.
intros; rewrite tsubst_t_open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_open_t_wrt_tau_var : lngen.

Lemma tysubst_C_open_C_wrt_t_var :
forall C1 tau1 alpha1 x1,
  open_C_wrt_t (tysubst_C tau1 alpha1 C1) (t_var_f x1) = tysubst_C tau1 alpha1 (open_C_wrt_t C1 (t_var_f x1)).
Proof.
intros; rewrite tysubst_C_open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_open_C_wrt_t_var : lngen.

Lemma tysubst_t_open_t_wrt_t_var :
forall t1 tau1 alpha1 x1,
  open_t_wrt_t (tysubst_t tau1 alpha1 t1) (t_var_f x1) = tysubst_t tau1 alpha1 (open_t_wrt_t t1 (t_var_f x1)).
Proof.
intros; rewrite tysubst_t_open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_t_var : lngen.

Lemma tysubst_C_open_C_wrt_tau_var :
forall C1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_C_wrt_tau (tysubst_C tau1 alpha1 C1) (tau_var_f alpha2) = tysubst_C tau1 alpha1 (open_C_wrt_tau C1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_C_open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_open_C_wrt_tau_var : lngen.

Lemma tysubst_t_open_t_wrt_tau_var :
forall t1 tau1 alpha1 alpha2,
  alpha1 <> alpha2 ->
  lc_tau tau1 ->
  open_t_wrt_tau (tysubst_t tau1 alpha1 t1) (tau_var_f alpha2) = tysubst_t tau1 alpha1 (open_t_wrt_tau t1 (tau_var_f alpha2)).
Proof.
intros; rewrite tysubst_t_open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_open_t_wrt_tau_var : lngen.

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

(* begin hide *)

Lemma tysubst_tau_spec_rec_mutual :
(forall tau1 tau2 alpha1 n1,
  tysubst_tau tau2 alpha1 tau1 = open_tau_wrt_tau_rec n1 tau2 (close_tau_wrt_tau_rec n1 alpha1 tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_tau_spec_rec :
forall tau1 tau2 alpha1 n1,
  tysubst_tau tau2 alpha1 tau1 = open_tau_wrt_tau_rec n1 tau2 (close_tau_wrt_tau_rec n1 alpha1 tau1).
Proof.
pose proof tysubst_tau_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_spec_rec_tsubst_t_spec_rec_mutual :
(forall C1 t1 x1 n1,
  tsubst_C t1 x1 C1 = open_C_wrt_t_rec n1 t1 (close_C_wrt_t_rec n1 x1 C1)) /\
(forall t1 t2 x1 n1,
  tsubst_t t2 x1 t1 = open_t_wrt_t_rec n1 t2 (close_t_wrt_t_rec n1 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_spec_rec :
forall C1 t1 x1 n1,
  tsubst_C t1 x1 C1 = open_C_wrt_t_rec n1 t1 (close_C_wrt_t_rec n1 x1 C1).
Proof.
pose proof tsubst_C_spec_rec_tsubst_t_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_spec_rec :
forall t1 t2 x1 n1,
  tsubst_t t2 x1 t1 = open_t_wrt_t_rec n1 t2 (close_t_wrt_t_rec n1 x1 t1).
Proof.
pose proof tsubst_C_spec_rec_tsubst_t_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_spec_rec_tysubst_t_spec_rec_mutual :
(forall C1 tau1 alpha1 n1,
  tysubst_C tau1 alpha1 C1 = open_C_wrt_tau_rec n1 tau1 (close_C_wrt_tau_rec n1 alpha1 C1)) /\
(forall t1 tau1 alpha1 n1,
  tysubst_t tau1 alpha1 t1 = open_t_wrt_tau_rec n1 tau1 (close_t_wrt_tau_rec n1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_spec_rec :
forall C1 tau1 alpha1 n1,
  tysubst_C tau1 alpha1 C1 = open_C_wrt_tau_rec n1 tau1 (close_C_wrt_tau_rec n1 alpha1 C1).
Proof.
pose proof tysubst_C_spec_rec_tysubst_t_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_spec_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_spec_rec :
forall t1 tau1 alpha1 n1,
  tysubst_t tau1 alpha1 t1 = open_t_wrt_tau_rec n1 tau1 (close_t_wrt_tau_rec n1 alpha1 t1).
Proof.
pose proof tysubst_C_spec_rec_tysubst_t_spec_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_spec_rec : lngen.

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

Lemma tysubst_tau_spec :
forall tau1 tau2 alpha1,
  tysubst_tau tau2 alpha1 tau1 = open_tau_wrt_tau (close_tau_wrt_tau alpha1 tau1) tau2.
Proof.
unfold close_tau_wrt_tau; unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_spec : lngen.

Lemma tsubst_C_spec :
forall C1 t1 x1,
  tsubst_C t1 x1 C1 = open_C_wrt_t (close_C_wrt_t x1 C1) t1.
Proof.
unfold close_C_wrt_t; unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_spec : lngen.

Lemma tsubst_t_spec :
forall t1 t2 x1,
  tsubst_t t2 x1 t1 = open_t_wrt_t (close_t_wrt_t x1 t1) t2.
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_spec : lngen.

Lemma tysubst_C_spec :
forall C1 tau1 alpha1,
  tysubst_C tau1 alpha1 C1 = open_C_wrt_tau (close_C_wrt_tau alpha1 C1) tau1.
Proof.
unfold close_C_wrt_tau; unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_spec : lngen.

Lemma tysubst_t_spec :
forall t1 tau1 alpha1,
  tysubst_t tau1 alpha1 t1 = open_t_wrt_tau (close_t_wrt_tau alpha1 t1) tau1.
Proof.
unfold close_t_wrt_tau; unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_spec : lngen.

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

(* begin hide *)

Lemma tysubst_tau_tysubst_tau_mutual :
(forall tau1 tau2 tau3 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 <> alpha1 ->
  tysubst_tau tau2 alpha1 (tysubst_tau tau3 alpha2 tau1) = tysubst_tau (tysubst_tau tau2 alpha1 tau3) alpha2 (tysubst_tau tau2 alpha1 tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_tysubst_tau :
forall tau1 tau2 tau3 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 <> alpha1 ->
  tysubst_tau tau2 alpha1 (tysubst_tau tau3 alpha2 tau1) = tysubst_tau (tysubst_tau tau2 alpha1 tau3) alpha2 (tysubst_tau tau2 alpha1 tau1).
Proof.
pose proof tysubst_tau_tysubst_tau_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_tysubst_tau : lngen.

(* begin hide *)

Lemma tsubst_C_tsubst_C_tsubst_t_tsubst_t_mutual :
(forall C1 t1 t2 x2 x1,
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  tsubst_C t1 x1 (tsubst_C t2 x2 C1) = tsubst_C (tsubst_t t1 x1 t2) x2 (tsubst_C t1 x1 C1)) /\
(forall t1 t2 t3 x2 x1,
  x2 `notin` fv_t t2 ->
  x2 <> x1 ->
  tsubst_t t2 x1 (tsubst_t t3 x2 t1) = tsubst_t (tsubst_t t2 x1 t3) x2 (tsubst_t t2 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_tsubst_C :
forall C1 t1 t2 x2 x1,
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  tsubst_C t1 x1 (tsubst_C t2 x2 C1) = tsubst_C (tsubst_t t1 x1 t2) x2 (tsubst_C t1 x1 C1).
Proof.
pose proof tsubst_C_tsubst_C_tsubst_t_tsubst_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_tsubst_C : lngen.

Lemma tsubst_t_tsubst_t :
forall t1 t2 t3 x2 x1,
  x2 `notin` fv_t t2 ->
  x2 <> x1 ->
  tsubst_t t2 x1 (tsubst_t t3 x2 t1) = tsubst_t (tsubst_t t2 x1 t3) x2 (tsubst_t t2 x1 t1).
Proof.
pose proof tsubst_C_tsubst_C_tsubst_t_tsubst_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_tsubst_t : lngen.

(* begin hide *)

Lemma tsubst_C_tysubst_C_tsubst_t_tysubst_t_mutual :
(forall C1 t1 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t1 ->
  tsubst_C t1 x1 (tysubst_C tau1 alpha1 C1) = tysubst_C tau1 alpha1 (tsubst_C t1 x1 C1)) /\
(forall t1 t2 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t2 ->
  tsubst_t t2 x1 (tysubst_t tau1 alpha1 t1) = tysubst_t tau1 alpha1 (tsubst_t t2 x1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_tysubst_C :
forall C1 t1 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t1 ->
  tsubst_C t1 x1 (tysubst_C tau1 alpha1 C1) = tysubst_C tau1 alpha1 (tsubst_C t1 x1 C1).
Proof.
pose proof tsubst_C_tysubst_C_tsubst_t_tysubst_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_tysubst_C : lngen.

Lemma tsubst_t_tysubst_t :
forall t1 t2 tau1 alpha1 x1,
  alpha1 `notin` ftv_t t2 ->
  tsubst_t t2 x1 (tysubst_t tau1 alpha1 t1) = tysubst_t tau1 alpha1 (tsubst_t t2 x1 t1).
Proof.
pose proof tsubst_C_tysubst_C_tsubst_t_tysubst_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_tysubst_t : lngen.

(* begin hide *)

Lemma tysubst_C_tsubst_C_tysubst_t_tsubst_t_mutual :
(forall C1 tau1 t1 x1 alpha1,
  tysubst_C tau1 alpha1 (tsubst_C t1 x1 C1) = tsubst_C (tysubst_t tau1 alpha1 t1) x1 (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 t2 x1 alpha1,
  tysubst_t tau1 alpha1 (tsubst_t t2 x1 t1) = tsubst_t (tysubst_t tau1 alpha1 t2) x1 (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_tsubst_C :
forall C1 tau1 t1 x1 alpha1,
  tysubst_C tau1 alpha1 (tsubst_C t1 x1 C1) = tsubst_C (tysubst_t tau1 alpha1 t1) x1 (tysubst_C tau1 alpha1 C1).
Proof.
pose proof tysubst_C_tsubst_C_tysubst_t_tsubst_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_tsubst_C : lngen.

Lemma tysubst_t_tsubst_t :
forall t1 tau1 t2 x1 alpha1,
  tysubst_t tau1 alpha1 (tsubst_t t2 x1 t1) = tsubst_t (tysubst_t tau1 alpha1 t2) x1 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_C_tsubst_C_tysubst_t_tsubst_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_tsubst_t : lngen.

(* begin hide *)

Lemma tysubst_C_tysubst_C_tysubst_t_tysubst_t_mutual :
(forall C1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_C tau1 alpha1 (tysubst_C tau2 alpha2 C1) = tysubst_C (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_C tau1 alpha1 C1)) /\
(forall t1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_t tau1 alpha1 (tysubst_t tau2 alpha2 t1) = tysubst_t (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_t tau1 alpha1 t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_tysubst_C :
forall C1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_C tau1 alpha1 (tysubst_C tau2 alpha2 C1) = tysubst_C (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_C tau1 alpha1 C1).
Proof.
pose proof tysubst_C_tysubst_C_tysubst_t_tysubst_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_tysubst_C : lngen.

Lemma tysubst_t_tysubst_t :
forall t1 tau1 tau2 alpha2 alpha1,
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  tysubst_t tau1 alpha1 (tysubst_t tau2 alpha2 t1) = tysubst_t (tysubst_tau tau1 alpha1 tau2) alpha2 (tysubst_t tau1 alpha1 t1).
Proof.
pose proof tysubst_C_tysubst_C_tysubst_t_tysubst_t_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_tysubst_t : lngen.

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

Lemma tysubst_tau_close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_mutual :
(forall tau2 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_tau tau2 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_tau tau1 alpha1 tau2 = close_tau_wrt_tau_rec n1 alpha2 (tysubst_tau tau1 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha2) tau2))).
Proof.
apply_mutual_ind tau_mutrec;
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
pose proof tysubst_tau_close_tau_wrt_tau_rec_open_tau_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_close_tau_wrt_tau_rec_open_tau_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec_tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual :
(forall C1 t1 x1 x2 n1,
  x2 `notin` fv_C C1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_C t1 x1 C1 = close_C_wrt_t_rec n1 x2 (tsubst_C t1 x1 (open_C_wrt_t_rec n1 (t_var_f x2) C1))) *
(forall t2 t1 x1 x2 n1,
  x2 `notin` fv_t t2 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_t_rec n1 x2 (tsubst_t t1 x1 (open_t_wrt_t_rec n1 (t_var_f x2) t2))).
Proof.
apply_mutual_ind C_t_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec :
forall C1 t1 x1 x2 n1,
  x2 `notin` fv_C C1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  degree_t_wrt_t n1 t1 ->
  tsubst_C t1 x1 C1 = close_C_wrt_t_rec n1 x2 (tsubst_C t1 x1 (open_C_wrt_t_rec n1 (t_var_f x2) C1)).
Proof.
pose proof tsubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec_tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec : lngen.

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
pose proof tsubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec_tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec_tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual :
(forall C1 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_C C1 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_C t1 x1 C1 = close_C_wrt_tau_rec n1 alpha1 (tsubst_C t1 x1 (open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1))) *
(forall t2 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_tau_rec n1 alpha1 (tsubst_t t1 x1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t2))).
Proof.
apply_mutual_ind C_t_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tsubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec :
forall C1 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_C C1 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_C t1 x1 C1 = close_C_wrt_tau_rec n1 alpha1 (tsubst_C t1 x1 (open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1)).
Proof.
pose proof tsubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec_tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec :
forall t2 t1 x1 alpha1 n1,
  alpha1 `notin` ftv_t t2 ->
  alpha1 `notin` ftv_t t1 ->
  degree_t_wrt_tau n1 t1 ->
  tsubst_t t1 x1 t2 = close_t_wrt_tau_rec n1 alpha1 (tsubst_t t1 x1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t2)).
Proof.
pose proof tsubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec_tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec_tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual :
(forall C1 tau1 alpha1 x1 n1,
  x1 `notin` fv_C C1 ->
  tysubst_C tau1 alpha1 C1 = close_C_wrt_t_rec n1 x1 (tysubst_C tau1 alpha1 (open_C_wrt_t_rec n1 (t_var_f x1) C1))) *
(forall t1 tau1 alpha1 x1 n1,
  x1 `notin` fv_t t1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_t_rec n1 x1 (tysubst_t tau1 alpha1 (open_t_wrt_t_rec n1 (t_var_f x1) t1))).
Proof.
apply_mutual_ind C_t_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec :
forall C1 tau1 alpha1 x1 n1,
  x1 `notin` fv_C C1 ->
  tysubst_C tau1 alpha1 C1 = close_C_wrt_t_rec n1 x1 (tysubst_C tau1 alpha1 (open_C_wrt_t_rec n1 (t_var_f x1) C1)).
Proof.
pose proof tysubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec_tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec :
forall t1 tau1 alpha1 x1 n1,
  x1 `notin` fv_t t1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_t_rec n1 x1 (tysubst_t tau1 alpha1 (open_t_wrt_t_rec n1 (t_var_f x1) t1)).
Proof.
pose proof tysubst_C_close_C_wrt_t_rec_open_C_wrt_t_rec_tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_t_rec_open_t_wrt_t_rec : lngen.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec_tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual :
(forall C1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_C C1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_C tau1 alpha1 C1 = close_C_wrt_tau_rec n1 alpha2 (tysubst_C tau1 alpha1 (open_C_wrt_tau_rec n1 (tau_var_f alpha2) C1))) *
(forall t1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_t t1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_tau_rec n1 alpha2 (tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha2) t1))).
Proof.
apply_mutual_ind C_t_mutrec;
default_simp.
Qed.

(* end hide *)

(* begin hide *)

Lemma tysubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec :
forall C1 tau1 alpha1 alpha2 n1,
  alpha2 `notin` ftv_C C1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  degree_tau_wrt_tau n1 tau1 ->
  tysubst_C tau1 alpha1 C1 = close_C_wrt_tau_rec n1 alpha2 (tysubst_C tau1 alpha1 (open_C_wrt_tau_rec n1 (tau_var_f alpha2) C1)).
Proof.
pose proof tysubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec_tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec : lngen.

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
pose proof tysubst_C_close_C_wrt_tau_rec_open_C_wrt_tau_rec_tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_tau_rec_open_t_wrt_tau_rec : lngen.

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

Lemma tsubst_C_close_C_wrt_t_open_C_wrt_t :
forall C1 t1 x1 x2,
  x2 `notin` fv_C C1 ->
  x2 `notin` fv_t t1 ->
  x2 <> x1 ->
  lc_t t1 ->
  tsubst_C t1 x1 C1 = close_C_wrt_t x2 (tsubst_C t1 x1 (open_C_wrt_t C1 (t_var_f x2))).
Proof.
unfold close_C_wrt_t; unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_close_C_wrt_t_open_C_wrt_t : lngen.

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

Lemma tsubst_C_close_C_wrt_tau_open_C_wrt_tau :
forall C1 t1 x1 alpha1,
  alpha1 `notin` ftv_C C1 ->
  alpha1 `notin` ftv_t t1 ->
  lc_t t1 ->
  tsubst_C t1 x1 C1 = close_C_wrt_tau alpha1 (tsubst_C t1 x1 (open_C_wrt_tau C1 (tau_var_f alpha1))).
Proof.
unfold close_C_wrt_tau; unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_close_C_wrt_tau_open_C_wrt_tau : lngen.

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

Lemma tysubst_C_close_C_wrt_t_open_C_wrt_t :
forall C1 tau1 alpha1 x1,
  x1 `notin` fv_C C1 ->
  lc_tau tau1 ->
  tysubst_C tau1 alpha1 C1 = close_C_wrt_t x1 (tysubst_C tau1 alpha1 (open_C_wrt_t C1 (t_var_f x1))).
Proof.
unfold close_C_wrt_t; unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_close_C_wrt_t_open_C_wrt_t : lngen.

Lemma tysubst_t_close_t_wrt_t_open_t_wrt_t :
forall t1 tau1 alpha1 x1,
  x1 `notin` fv_t t1 ->
  lc_tau tau1 ->
  tysubst_t tau1 alpha1 t1 = close_t_wrt_t x1 (tysubst_t tau1 alpha1 (open_t_wrt_t t1 (t_var_f x1))).
Proof.
unfold close_t_wrt_t; unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_close_t_wrt_t_open_t_wrt_t : lngen.

Lemma tysubst_C_close_C_wrt_tau_open_C_wrt_tau :
forall C1 tau1 alpha1 alpha2,
  alpha2 `notin` ftv_C C1 ->
  alpha2 `notin` ftv_tau tau1 ->
  alpha2 <> alpha1 ->
  lc_tau tau1 ->
  tysubst_C tau1 alpha1 C1 = close_C_wrt_tau alpha2 (tysubst_C tau1 alpha1 (open_C_wrt_tau C1 (tau_var_f alpha2))).
Proof.
unfold close_C_wrt_tau; unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_close_C_wrt_tau_open_C_wrt_tau : lngen.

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

Lemma tysubst_tau_tau_fix :
forall alpha2 tau2 tau1 alpha1,
  lc_tau tau1 ->
  alpha2 `notin` ftv_tau tau1 `union` ftv_tau tau2 `union` singleton alpha1 ->
  tysubst_tau tau1 alpha1 (tau_fix tau2) = tau_fix (close_tau_wrt_tau alpha2 (tysubst_tau tau1 alpha1 (open_tau_wrt_tau tau2 (tau_var_f alpha2)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_tau_fix : lngen.

Lemma tsubst_t_t_function :
forall x2 t2 t1 x1,
  lc_t t1 ->
  x2 `notin` fv_t t1 `union` fv_t t2 `union` singleton x1 ->
  tsubst_t t1 x1 (t_function t2) = t_function (close_t_wrt_t x2 (tsubst_t t1 x1 (open_t_wrt_t t2 (t_var_f x2)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_t_t_function : lngen.

Lemma tsubst_t_t_recursive_defn :
forall f1 t2 t1 x1,
  lc_t t1 ->
  f1 `notin` fv_t t1 `union` fv_t t2 `union` singleton x1 ->
  tsubst_t t1 x1 (t_recursive_defn t2) = t_recursive_defn (close_t_wrt_t f1 (tsubst_t t1 x1 (open_t_wrt_t t2 (t_var_f f1)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tsubst_t_t_recursive_defn : lngen.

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

Lemma tysubst_t_t_recursive_defn :
forall f1 t1 tau1 alpha1,
  lc_tau tau1 ->
  f1 `notin` fv_t t1 ->
  tysubst_t tau1 alpha1 (t_recursive_defn t1) = t_recursive_defn (close_t_wrt_t f1 (tysubst_t tau1 alpha1 (open_t_wrt_t t1 (t_var_f f1)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_t_t_recursive_defn : lngen.

Lemma tysubst_t_t_let :
forall x1 t1 t2 tau1 alpha1,
  lc_tau tau1 ->
  x1 `notin` fv_t t2 ->
  tysubst_t tau1 alpha1 (t_let t1 t2) = t_let (tysubst_t tau1 alpha1 t1) (close_t_wrt_t x1 (tysubst_t tau1 alpha1 (open_t_wrt_t t2 (t_var_f x1)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_t_t_let : lngen.

Lemma tysubst_TS_TS_polytype :
forall alpha2 sigma1 tau1 alpha1,
  lc_tau tau1 ->
  alpha2 `notin` ftv_tau tau1 `union` ftv_TS sigma1 `union` singleton alpha1 ->
  tysubst_TS tau1 alpha1 (TS_polytype sigma1) = TS_polytype (close_TS_wrt_tau alpha2 (tysubst_TS tau1 alpha1 (open_TS_wrt_tau sigma1 (tau_var_f alpha2)))).
Proof.
default_simp.
Qed.

#[export] Hint Resolve tysubst_TS_TS_polytype : lngen.

(* begin hide *)

Lemma tysubst_tau_intro_rec_mutual :
(forall tau1 alpha1 tau2 n1,
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau_rec n1 tau2 tau1 = tysubst_tau tau2 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1)).
Proof.
apply_mutual_ind tau_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_tau_intro_rec :
forall tau1 alpha1 tau2 n1,
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau_rec n1 tau2 tau1 = tysubst_tau tau2 alpha1 (open_tau_wrt_tau_rec n1 (tau_var_f alpha1) tau1).
Proof.
pose proof tysubst_tau_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_tau_intro_rec : lngen.
#[export] Hint Rewrite tysubst_tau_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tsubst_C_intro_rec_tsubst_t_intro_rec_mutual :
(forall C1 x1 t1 n1,
  x1 `notin` fv_C C1 ->
  open_C_wrt_t_rec n1 t1 C1 = tsubst_C t1 x1 (open_C_wrt_t_rec n1 (t_var_f x1) C1)) /\
(forall t1 x1 t2 n1,
  x1 `notin` fv_t t1 ->
  open_t_wrt_t_rec n1 t2 t1 = tsubst_t t2 x1 (open_t_wrt_t_rec n1 (t_var_f x1) t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tsubst_C_intro_rec :
forall C1 x1 t1 n1,
  x1 `notin` fv_C C1 ->
  open_C_wrt_t_rec n1 t1 C1 = tsubst_C t1 x1 (open_C_wrt_t_rec n1 (t_var_f x1) C1).
Proof.
pose proof tsubst_C_intro_rec_tsubst_t_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_C_intro_rec : lngen.
#[export] Hint Rewrite tsubst_C_intro_rec using solve [auto] : lngen.

Lemma tsubst_t_intro_rec :
forall t1 x1 t2 n1,
  x1 `notin` fv_t t1 ->
  open_t_wrt_t_rec n1 t2 t1 = tsubst_t t2 x1 (open_t_wrt_t_rec n1 (t_var_f x1) t1).
Proof.
pose proof tsubst_C_intro_rec_tsubst_t_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tsubst_t_intro_rec : lngen.
#[export] Hint Rewrite tsubst_t_intro_rec using solve [auto] : lngen.

(* begin hide *)

Lemma tysubst_C_intro_rec_tysubst_t_intro_rec_mutual :
(forall C1 alpha1 tau1 n1,
  alpha1 `notin` ftv_C C1 ->
  open_C_wrt_tau_rec n1 tau1 C1 = tysubst_C tau1 alpha1 (open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1)) /\
(forall t1 alpha1 tau1 n1,
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau_rec n1 tau1 t1 = tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1)).
Proof.
apply_mutual_ind C_t_mutind;
default_simp.
Qed.

(* end hide *)

Lemma tysubst_C_intro_rec :
forall C1 alpha1 tau1 n1,
  alpha1 `notin` ftv_C C1 ->
  open_C_wrt_tau_rec n1 tau1 C1 = tysubst_C tau1 alpha1 (open_C_wrt_tau_rec n1 (tau_var_f alpha1) C1).
Proof.
pose proof tysubst_C_intro_rec_tysubst_t_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_C_intro_rec : lngen.
#[export] Hint Rewrite tysubst_C_intro_rec using solve [auto] : lngen.

Lemma tysubst_t_intro_rec :
forall t1 alpha1 tau1 n1,
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau_rec n1 tau1 t1 = tysubst_t tau1 alpha1 (open_t_wrt_tau_rec n1 (tau_var_f alpha1) t1).
Proof.
pose proof tysubst_C_intro_rec_tysubst_t_intro_rec_mutual as H; intuition eauto.
Qed.

#[export] Hint Resolve tysubst_t_intro_rec : lngen.
#[export] Hint Rewrite tysubst_t_intro_rec using solve [auto] : lngen.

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

Lemma tysubst_tau_intro :
forall alpha1 tau1 tau2,
  alpha1 `notin` ftv_tau tau1 ->
  open_tau_wrt_tau tau1 tau2 = tysubst_tau tau2 alpha1 (open_tau_wrt_tau tau1 (tau_var_f alpha1)).
Proof.
unfold open_tau_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_tau_intro : lngen.

Lemma tsubst_C_intro :
forall x1 C1 t1,
  x1 `notin` fv_C C1 ->
  open_C_wrt_t C1 t1 = tsubst_C t1 x1 (open_C_wrt_t C1 (t_var_f x1)).
Proof.
unfold open_C_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_C_intro : lngen.

Lemma tsubst_t_intro :
forall x1 t1 t2,
  x1 `notin` fv_t t1 ->
  open_t_wrt_t t1 t2 = tsubst_t t2 x1 (open_t_wrt_t t1 (t_var_f x1)).
Proof.
unfold open_t_wrt_t; default_simp.
Qed.

#[export] Hint Resolve tsubst_t_intro : lngen.

Lemma tysubst_C_intro :
forall alpha1 C1 tau1,
  alpha1 `notin` ftv_C C1 ->
  open_C_wrt_tau C1 tau1 = tysubst_C tau1 alpha1 (open_C_wrt_tau C1 (tau_var_f alpha1)).
Proof.
unfold open_C_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_C_intro : lngen.

Lemma tysubst_t_intro :
forall alpha1 t1 tau1,
  alpha1 `notin` ftv_t t1 ->
  open_t_wrt_tau t1 tau1 = tysubst_t tau1 alpha1 (open_t_wrt_tau t1 (tau_var_f alpha1)).
Proof.
unfold open_t_wrt_tau; default_simp.
Qed.

#[export] Hint Resolve tysubst_t_intro : lngen.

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


(* *********************************************************************** *)
(** * "Restore" tactics *)

Ltac default_auto ::= auto; tauto.
Ltac default_autorewrite ::= fail.
