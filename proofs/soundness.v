Require Import Metalib.Metatheory.
Require Import out_pre out.


Lemma eval_abs_open : forall t1 v2, Is_true (is_v_of_t v2) -> lc_t (t_function t1) -> lc_t v2 -> eval (t_apply (t_function t1) v2) (open_t_wrt_t t1 v2).
Proof.
intros.
pick fresh x for (fv_t t1).
rewrite (tsubst_t_intro x) by auto.
apply Ev_beta with (L := fv_t t1); auto.
Qed.

Lemma eval_fix_open : forall t, lc_t (t_genrec t) -> eval (t_genrec t) (open_t_wrt_t t (t_genrec t)).
Proof.
intros.
pick fresh f for (fv_t t).
rewrite (tsubst_t_intro f) by auto.
apply Ev_fix with (L := fv_t t); auto.
Qed.
