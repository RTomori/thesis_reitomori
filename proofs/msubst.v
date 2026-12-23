Require Import Metalib.Metatheory.
Require Import out_pre out.

Definition lc_sub (sub : list (typevar * tau)) := forall a u, In (a, u) sub -> lc_tau u.

Lemma list_assoc_in : forall sub (a : typevar) (u : tau),
  list_assoc eq_typevar a sub = Some u -> In (a, u) sub.
Proof.
  induction sub as [|[b w] sub IH]; simpl; intros a u E; [discriminate|].
  destruct (eq_typevar b a); [injection E; intros; subst; auto | auto].
Qed.

Lemma mtysubst_single_mut : forall a u,
  (forall T, mtysubst_tau ((a,u)::nil) T = tysubst_tau u a T) /\
  (forall r, mtysubst_tyrcd ((a,u)::nil) r = tysubst_tyrcd u a r).
Proof.
  intros a u. apply tau_tyrcd_mutind; simpl; intros; f_equal; auto.
  destruct (eq_typevar a alpha); destruct (alpha == a); congruence.
Qed.

Lemma mtysubst_open_mut : forall sub, lc_sub sub ->
  (forall T n U, mtysubst_tau sub (open_tau_wrt_tau_rec n U T) =
     open_tau_wrt_tau_rec n (mtysubst_tau sub U) (mtysubst_tau sub T)) /\
  (forall r n U, mtysubst_tyrcd sub (open_tyrcd_wrt_tau_rec n U r) =
     open_tyrcd_wrt_tau_rec n (mtysubst_tau sub U) (mtysubst_tyrcd sub r)).
Proof.
  intros sub L. apply tau_tyrcd_mutind; simpl; intros; try solve [f_equal; auto].
  - destruct (lt_eq_lt_dec _ _) as [[?|?]|?]; reflexivity.
  - destruct (list_assoc eq_typevar alpha sub) eqn:E; [|reflexivity].
    symmetry. apply open_tau_wrt_tau_rec_degree_tau_wrt_tau.
    apply degree_tau_wrt_tau_O. apply degree_tau_wrt_tau_of_lc_tau.
    eapply L, list_assoc_in, E.
Qed.
Print Assumptions mtysubst_single_mut.
Print Assumptions mtysubst_open_mut.
