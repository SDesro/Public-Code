From Stdlib Require Export List.
From Stdlib Require Export Setoid.
From Stdlib Require Export SetoidPermutation.
From Stdlib Require Export Relation_Definitions.
From Stdlib Require Import Arith.
From Stdlib Require Import ZArith.
From Stdlib Require Export BinNums.
From Stdlib Require Import BinPos BinNat Nat.
From Stdlib Require Import Logic.
From Stdlib Require Import QArith QArith_base Qabs Qpower Qreduction Qring Qfield.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
Require Import Facts.




(** TABLE OF CONTENTS

PART A - Tactics for Q

A.1 - Cancellation and Qsimpl

A.2 - Equivalent (in)equalities for addition

A.3 - Equivalent (in)equalities for subtraction

A.4 - Equivalent (in)equalities for multiplication

A.5 - Equivalent (in)equalities for division

A.6 - Equivalent (in)equalities for negation

A.7 - Example applications



Part B - Coherence between naturals and rationals

B.1 - Converting a natural number to a rational number

B.2 - Properties of nat_to_Q

B.3 - Multiplying a rational number by a natural number



Part C - Floor and ceiling functions

C.1 - Preliminaries and definition for ceiling function

C.2 - Fundamental properties of the ceiling function

C.3 - Some corollaries of the ceiling property

**)



(** SECTION A.1 - Cancellation and Qsimpl **)

(* Cancellation facts for Q. *)

Proposition Q_plus_l_cancel : forall (a b : Q), (a + b) - a == b.
Proof. intros a b. field. Qed.

Proposition Q_plus_r_cancel : forall (a b : Q), (a + b) - b == a.
Proof. intros a b. field. Qed.

Proposition Q_minus_cancel_l : forall (a b : Q), b + (a - b) == a.
Proof. intros a b. field. Qed.

Proposition Q_minus_cancel_r : forall (a b : Q), (a - b) + b == a.
Proof. intros a b. field. Qed.

Proposition Q_mult_l_cancel : forall (a b : Q), (a > 0) -> (a * b) / a == b.
Proof. intros a b H. field. lra. Qed.

Proposition Q_mult_r_cancel : forall (a b : Q), (b > 0) -> (a * b) / b == a.
Proof. intros a b H. field. lra. Qed.

Proposition Q_div_cancel_l : forall (a b : Q), (b > 0) -> b * (a / b) == a.
Proof. intros a b H. field. lra. Qed.

Proposition Q_div_cancel_r : forall (a b : Q), (b > 0) -> (a / b) * b == a.
Proof. intros a b H. field. lra. Qed.

(* Operations with 0 or 1 in Q *)

Proposition Q_minus_0 : forall (a : Q), a - 0 == a.
Proof. intros a. field. Qed.

Proposition Q_div_1 : forall (a : Q), a / 1 == a.
Proof. intros a. field. Qed.

Proposition Q_0_div : forall (a : Q), 0 / a == 0.
Proof. intros a. unfold Qdiv. apply Qmult_0_l. Qed.

Proposition Q_add_inverse : forall (a : Q), a - a == 0.
Proof. intros a. field. Qed.

Proposition Q_mult_inverse : forall (a : Q), (a > 0) -> a / a == 1.
Proof. intros a H. field. lra. Qed.

(* Distributivity. *)

Proposition Qmult_minus_distr_l : forall (a b c : Q), a*(b-c) == a*b - a*c.
Proof. intros a b c. field. Qed.

Proposition Qmult_minus_distr_r : forall (a b c : Q), (b-c)*a == b*a - c*a.
Proof. intros a b c. field. Qed.

Proposition Qdiv_plus_distr : forall (a b c : Q), (c > 0) -> (a+b)/c == a/c + b/c.
Proof. intros a b c Hc. field. lra. Qed.

Proposition Qdiv_minus_distr : forall (a b c : Q), (c > 0) -> (a-b)/c == a/c - b/c.
Proof. intros a b c Hc. field. lra. Qed.

(* The following tactics help us simplify a rational expression. *)

Ltac Qsimpl_tac :=
  (* Cancellation *)
  try rewrite Q_plus_l_cancel;
  try rewrite Q_plus_r_cancel;
  try rewrite Q_minus_cancel_l;
  try rewrite Q_minus_cancel_r;
  try (rewrite Q_mult_l_cancel; [|lra]);
  try (rewrite Q_mult_r_cancel; [|lra]);
  try (rewrite Q_div_cancel_l; [|lra]);
  try (rewrite Q_div_cancel_r; [|lra]);
  (* Operations with 0 or 1 *)
  try rewrite Qplus_0_r;
  try rewrite Qplus_0_l;
  try rewrite Q_minus_0;
  try rewrite Qmult_1_r;
  try rewrite Qmult_1_l;
  try rewrite Qmult_0_r;
  try rewrite Qmult_0_l;
  try rewrite Q_div_1;
  try rewrite Q_0_div;
  try rewrite Q_add_inverse;
  try (rewrite Q_mult_inverse; [|lra]);
  (* Distributivity *)
  try rewrite Qmult_plus_distr_r;
  try rewrite Qmult_plus_distr_l;
  try rewrite Qmult_minus_distr_r;
  try rewrite Qmult_minus_distr_l;
  try (rewrite Qdiv_plus_distr; [|lra]);
  try (rewrite Qdiv_minus_distr; [|lra]).

Tactic Notation "Qsimpl" := Qsimpl_tac.

Ltac Qsimpl_in_tac H :=
  (* Cancellation *)
  try rewrite Q_plus_l_cancel in H;
  try rewrite Q_plus_r_cancel in H;
  try rewrite Q_minus_cancel_l in H;
  try rewrite Q_minus_cancel_r in H;
  try (rewrite Q_mult_l_cancel in H; [|lra]);
  try (rewrite Q_mult_r_cancel in H; [|lra]);
  try (rewrite Q_div_cancel_l in H; [|lra]);
  try (rewrite Q_div_cancel_r in H; [|lra]);
  (* Operations with 0 or 1 *)
  try rewrite Qplus_0_r in H;
  try rewrite Qplus_0_l in H;
  try rewrite Q_minus_0 in H;
  try rewrite Qmult_1_r in H;
  try rewrite Qmult_1_l in H;
  try rewrite Qmult_0_r in H;
  try rewrite Qmult_0_l in H;
  try rewrite Q_div_1 in H;
  try rewrite Q_0_div in H;
  try rewrite Q_add_inverse in H;
  try (rewrite Q_mult_inverse in H; [|lra]);
  (* Distributivity *)
  try rewrite Qmult_plus_distr_r in H;
  try rewrite Qmult_plus_distr_l in H;
  try rewrite Qmult_minus_distr_r in H;
  try rewrite Qmult_minus_distr_l in H;
  try (rewrite Qdiv_plus_distr in H; [|lra]);
  try (rewrite Qdiv_minus_distr in H; [|lra]).

Tactic Notation "Qsimpl" "in" hyp(H) := Qsimpl_in_tac H.





(* Example use *)
(*
Lemma nonsense : forall (a b c d e : Q), (c > 0) ->
  ((a/c + b)*c - b*c == d) ->
  ((1 * (a * c) / c + e) - e) == d.
Proof.
  intros a b c d e H1 H2.
  Qsimpl. Qsimpl. Qsimpl in H2. Qsimpl in H2. apply H2.
Qed.
*)





(** SECTION A.2 - Equivalent (in)equalities for addition **)

(* Equality in goal *)

Ltac Qeq_add_r_tac c := rewrite <- (Qplus_inj_r _ _ c).
Ltac Qeq_add_l_tac c := rewrite <- (Qplus_inj_l _ _ c).

Tactic Notation "Qeq_add" constr(c) := Qeq_add_r_tac c.
Tactic Notation "Qeq_add_r" constr(c) := Qeq_add_r_tac c.
Tactic Notation "Qeq_add_l" constr(c) := Qeq_add_l_tac c.

(* Equality in hypothesis *)

Ltac Qeq_add_r_in_tac c H := rewrite <- (Qplus_inj_r _ _ c) in H.
Ltac Qeq_add_l_in_tac c H := rewrite <- (Qplus_inj_l _ _ c) in H.

Tactic Notation "Qeq_add" constr(c) "in" hyp(H) := Qeq_add_r_in_tac c H.
Tactic Notation "Qeq_add_r" constr(c) "in" hyp(H) := Qeq_add_r_in_tac c H.
Tactic Notation "Qeq_add_l" constr(c) "in" hyp(H) := Qeq_add_l_in_tac c H.

(* Inequality in goal *)

Ltac Qle_add_r_tac c := rewrite <- (Qplus_le_l _ _ c).
Ltac Qle_add_l_tac c := rewrite <- (Qplus_le_r _ _ c).

Tactic Notation "Qle_add" constr(c) := Qle_add_r_tac c.
Tactic Notation "Qle_add_r" constr(c) := Qle_add_r_tac c.
Tactic Notation "Qle_add_l" constr(c) := Qle_add_l_tac c.

(* Inequality in hypothesis *)

Ltac Qle_add_r_in_tac c H := rewrite <- (Qplus_le_l _ _ c) in H.
Ltac Qle_add_l_in_tac c H := rewrite <- (Qplus_le_r _ _ c) in H.

Tactic Notation "Qle_add" constr(c) "in" hyp(H) := Qle_add_r_in_tac c H.
Tactic Notation "Qle_add_r" constr(c) "in" hyp(H) := Qle_add_r_in_tac c H.
Tactic Notation "Qle_add_l" constr(c) "in" hyp(H) := Qle_add_l_in_tac c H.

(* Strict inequality in goal *)

Ltac Qlt_add_r_tac c := rewrite <- (Qplus_lt_l _ _ c).
Ltac Qlt_add_l_tac c := rewrite <- (Qplus_lt_r _ _ c).

Tactic Notation "Qlt_add" constr(c) := Qlt_add_r_tac c.
Tactic Notation "Qlt_add_r" constr(c) := Qlt_add_r_tac c.
Tactic Notation "Qlt_add_l" constr(c) := Qlt_add_l_tac c.

(* Strict inequality in hypothesis *)

Ltac Qlt_add_r_in_tac c H := rewrite <- (Qplus_lt_l _ _ c) in H.
Ltac Qlt_add_l_in_tac c H := rewrite <- (Qplus_lt_r _ _ c) in H.

Tactic Notation "Qlt_add" constr(c) "in" hyp(H) := Qlt_add_r_in_tac c H.
Tactic Notation "Qlt_add_r" constr(c) "in" hyp(H) := Qlt_add_r_in_tac c H.
Tactic Notation "Qlt_add_l" constr(c) "in" hyp(H) := Qlt_add_l_in_tac c H.

(* Example application *)
(*
Lemma nonsense : forall (a b c d : Q), (a + c < b + c) -> (a + d < b + d).
Proof.
  intros a b c d H. Qlt_add c. Qlt_add d in H. rewrite <- Qplus_assoc.
  rewrite (Qplus_comm d c). rewrite Qplus_assoc. lra.
Qed.
*)





(** SECTION A.3 - Equivalent (in)equalities for subtraction **)

(* Lemmas *)

Lemma Qminus_inj_l : forall (x y z : Q), (x - z == y - z) <-> (x == y).
Proof.
  intros x y z. split; intros H.
  - Qeq_add z in H. repeat Qsimpl in H. apply H.
  - rewrite H. field.
Qed.

Lemma Qminus_le_l : forall (x y z : Q), (x - z <= y - z) <-> (x <= y).
Proof. intros x y z. split; intros H; lra. Qed.

Lemma Qminus_lt_l : forall (x y z : Q), (x - z < y - z) <-> (x < y).
Proof. intros x y z. split; intros H; lra. Qed.



(* Equality in goal *)

Ltac Qeq_sub_tac c := rewrite <- (Qminus_inj_l _ _ c).
Tactic Notation "Qeq_sub" constr(c) := Qeq_sub_tac c.

(* Equality in hypothesis *)

Ltac Qeq_sub_in_tac c H := rewrite <- (Qminus_inj_l _ _ c) in H.
Tactic Notation "Qeq_sub" constr(c) "in" hyp(H) := Qeq_sub_in_tac c H.

(* Inequality in goal *)

Ltac Qle_sub_tac c := rewrite <- (Qminus_le_l _ _ c).
Tactic Notation "Qle_sub" constr(c) := Qle_sub_tac c.

(* Inequality in hypothesis *)

Ltac Qle_sub_in_tac c H := rewrite <- (Qminus_le_l _ _ c) in H.
Tactic Notation "Qle_sub" constr(c) "in" hyp(H) := Qle_sub_in_tac c H.

(* Strict inequality in goal *)

Ltac Qlt_sub_tac c := rewrite <- (Qminus_lt_l _ _ c).
Tactic Notation "Qlt_sub" constr(c) := Qlt_sub_tac c.

(* Strict inequality in hypothesis *)

Ltac Qlt_sub_in_tac c H := rewrite <- (Qminus_lt_l _ _ c) in H.
Tactic Notation "Qlt_sub" constr(c) "in" hyp(H) := Qlt_sub_in_tac c H.

(* Example application *)
(*
Lemma nonsense : forall (a b c d : Q), (a + c <= b + c) -> (a + d <= b + d).
Proof.
  intros a b c d H. Qle_sub d. Qle_sub c in H.
  repeat Qsimpl. repeat Qsimpl in H. apply H.
Qed.
*)





(** SECTION A.4 - Equivalent (in)equalities for multiplication **)

(* Lemmas *)

Lemma Qmult_le_compat_l : forall (x y z : Q), (x <= y) -> (0 <= z) -> (z * x <= z * y).
Proof.
  intros x y z Hxy Hz. repeat rewrite (Qmult_comm z). apply Qmult_le_compat_r; trivial.
Qed.

Lemma Qmult_lt_compat_l : forall (x y z : Q), (x < y) -> (0 < z) -> (z * x < z * y).
Proof.
  intros x y z Hxy Hz. repeat rewrite (Qmult_comm z). apply Qmult_lt_compat_r; trivial.
Qed.



(* Equality in goal (needs assmption c <> 0) *)

Ltac Qeq_mult_r_tac c := rewrite <- (Qmult_inj_r _ _ c); [|lra].
Ltac Qeq_mult_l_tac c := rewrite <- (Qmult_inj_l _ _ c); [|lra].

Tactic Notation "Qeq_mult" constr(c) := Qeq_mult_r_tac c.
Tactic Notation "Qeq_mult_r" constr(c) := Qeq_mult_r_tac c.
Tactic Notation "Qeq_mult_l" constr(c) := Qeq_mult_l_tac c.

(* Equality in hypothesis *)

Ltac Qeq_mult_r_in_tac c H := apply (Qeq_mul_compat_l _ _ c) in H.
Ltac Qeq_mult_l_in_tac c H := apply (Qeq_mul_compat_r _ _ c) in H.

Tactic Notation "Qeq_mult" constr(c) "in" hyp(H) := Qeq_mult_r_in_tac c H.
Tactic Notation "Qeq_mult_r" constr(c) "in" hyp(H) := Qeq_mult_r_in_tac c H.
Tactic Notation "Qeq_mult_l" constr(c) "in" hyp(H) := Qeq_mult_l_in_tac c H.

(* Inequality in goal (needs assumption c>0) *)

Ltac Qle_mult_r_tac c := rewrite <- (Qmult_le_r _ _ c); [|lra].
Ltac Qle_mult_l_tac c := rewrite <- (Qmult_le_l _ _ c); [|lra].

Tactic Notation "Qle_mult" constr(c) := Qle_mult_r_tac c.
Tactic Notation "Qle_mult_r" constr(c) := Qle_mult_r_tac c.
Tactic Notation "Qle_mult_l" constr(c) := Qle_mult_l_tac c.

(* Inequality in hypothesis (needs assumption c>=0) *)

Ltac Qle_mult_r_in_tac c H := apply (Qmult_le_compat_r _ _ c) in H; [|lra].
Ltac Qle_mult_l_in_tac c H := apply (Qmult_le_compat_l _ _ c) in H; [|lra].

Tactic Notation "Qle_mult" constr(c) "in" hyp(H) := Qle_mult_r_in_tac c H.
Tactic Notation "Qle_mult_r" constr(c) "in" hyp(H) := Qle_mult_r_in_tac c H.
Tactic Notation "Qle_mult_l" constr(c) "in" hyp(H) := Qle_mult_l_in_tac c H.

(* Strict inequality in goal (needs assumption c>0) *)

Ltac Qlt_mult_r_tac c := rewrite <- (Qmult_lt_r _ _ c); [|lra].
Ltac Qlt_mult_l_tac c := rewrite <- (Qmult_lt_l _ _ c); [|lra].

Tactic Notation "Qlt_mult" constr(c) := Qlt_mult_r_tac c.
Tactic Notation "Qlt_mult_r" constr(c) := Qlt_mult_r_tac c.
Tactic Notation "Qlt_mult_l" constr(c) := Qlt_mult_l_tac c.

(* Strict inequality in hypothesis (needs assumption c>0) *)

Ltac Qlt_mult_r_in_tac c H := apply (Qmult_lt_compat_r _ _ c) in H; [|lra].
Ltac Qlt_mult_l_in_tac c H := apply (Qmult_lt_compat_l _ _ c) in H; [|lra].

Tactic Notation "Qlt_mult" constr(c) "in" hyp(H) := Qlt_mult_r_in_tac c H.
Tactic Notation "Qlt_mult_r" constr(c) "in" hyp(H) := Qlt_mult_r_in_tac c H.
Tactic Notation "Qlt_mult_l" constr(c) "in" hyp(H) := Qlt_mult_l_in_tac c H.

(* Example application *)
(*
Lemma nonsense : forall (a b c d : Q), (c > 0) -> (d > 0) ->
  (a / c == b / c) -> (a / d == b / d).
Proof.
  intros a b c d Hc Hd H. Qeq_mult d. Qeq_mult c in H.
  repeat Qsimpl. repeat Qsimpl in H. apply H.
Qed.
*)





(** SECTION A.5 - Equivalent (in)equalities for division **)

(* Lemmas *)

Lemma Qdiv_inj_l : forall (a b c : Q), (0<c) -> ((a/c == b/c) <-> (a == b)).
Proof.
  intros a b c Hc. split; intros H.
  - Qeq_mult c in H. repeat Qsimpl in H. apply H.
  - rewrite H. field. lra.
Qed.

Lemma Qdiv_le_l : forall (x y z : Q), (z > 0) -> ((x / z <= y / z) <-> (x <= y)).
Proof.
  intros x y z Hz. split; intros Hxy.
  - Qle_mult z in Hxy. repeat Qsimpl in Hxy. apply Hxy.
  - Qle_mult z. repeat Qsimpl. apply Hxy.
Qed.

Lemma Qdiv_lt_l : forall (x y z : Q), (z > 0) -> ((x / z < y / z) <-> (x < y)).
Proof.
  intros x y z Hz. split; intros Hxy.
  - Qlt_mult z in Hxy. repeat Qsimpl in Hxy. apply Hxy.
  - Qlt_mult z. repeat Qsimpl. apply Hxy.
Qed.



(* Equality in goal *)

Ltac Qeq_div_tac c := rewrite <- (Qdiv_inj_l _ _ c); [|lra].
Tactic Notation "Qeq_div" constr(c) := Qeq_div_tac c.

(* Equality in hypothesis *)

Ltac Qeq_div_in_tac c H := rewrite <- (Qdiv_inj_l _ _ c) in H; [|lra].
Tactic Notation "Qeq_div" constr(c) "in" hyp(H) := Qeq_div_in_tac c H.

(* Inequality in goal *)

Ltac Qle_div_tac c := rewrite <- (Qdiv_le_l _ _ c); [|lra].
Tactic Notation "Qle_div" constr(c) := Qle_div_tac c.

(* Inequality in hypothesis *)

Ltac Qle_div_in_tac c H := rewrite <- (Qdiv_le_l _ _ c) in H; [|lra].
Tactic Notation "Qle_div" constr(c) "in" hyp(H) := Qle_div_in_tac c H.

(* Strict inequality in goal *)

Ltac Qlt_div_tac c := rewrite <- (Qdiv_lt_l _ _ c); [|lra].
Tactic Notation "Qlt_div" constr(c) := Qlt_div_tac c.

(* Strict inequality in hypothesis *)

Ltac Qlt_div_in_tac c H := rewrite <- (Qdiv_lt_l _ _ c) in H; [|lra].
Tactic Notation "Qlt_div" constr(c) "in" hyp(H) := Qlt_div_in_tac c H.





(** SECTION A.6 - Equivalent (in)equalities for negation **)

(* Lemmas *)

Lemma Qeq_opp : forall (a b : Q), (a == b) <-> (- a == - b).
Proof.
  intros a b. split; intros H.
  - rewrite H. field.
  - rewrite <- (Qopp_opp a). rewrite H. field.
Qed.

Lemma Qle_opp : forall (a b : Q), (a <= b) <-> (- b <= - a).
Proof.
  intros a b. split; intros H.
  - apply Qopp_le_compat. apply H.
  - rewrite <- (Qopp_opp a). rewrite <- (Qopp_opp b). apply Qopp_le_compat. apply H.
Qed.

Lemma Qlt_opp : forall (a b : Q), (a < b) <-> (- b < - a).
Proof.
  intros a b. split; intros H.
  - apply Qopp_lt_compat. apply H.
  - rewrite <- (Qopp_opp a). rewrite <- (Qopp_opp b). apply Qopp_lt_compat. apply H.
Qed.



(* Equality in goal *)

Ltac Qeq_neg_tac := rewrite Qeq_opp.
Tactic Notation "Qeq_neg" := Qeq_neg_tac.

(* Equality in hypothesis *)

Ltac Qeq_neg_in_tac H := rewrite Qeq_opp in H.
Tactic Notation "Qeq_neg" "in" hyp(H) := Qeq_neg_in_tac H.

(* Inequality in goal *)

Ltac Qle_neg_tac := rewrite Qle_opp.
Tactic Notation "Qle_neg" := Qle_neg_tac.

(* Inequality in hypothesis *)

Ltac Qle_neg_in_tac H := rewrite Qle_opp in H.
Tactic Notation "Qle_neg" "in" hyp(H) := Qle_neg_in_tac H.

(* Strict inequality in goal *)

Ltac Qlt_neg_tac := rewrite Qlt_opp.
Tactic Notation "Qlt_neg" := Qlt_neg_tac.

(* Strict inequality in hypothesis *)

Ltac Qlt_neg_in_tac H := rewrite Qlt_opp in H.
Tactic Notation "Qlt_neg" "in" hyp(H) := Qlt_neg_in_tac H.

(* Example application *)
(*
Lemma nonsense : forall (a b : Q), (a < b) -> (a < b).
Proof.
  intros a b H. Qlt_neg. Qlt_neg in H. apply H.
Qed.
*)





(** SECTION A.7 - Example applications **)

Lemma Q_div_le : forall (a b c : Q), (b > 0) -> (a / b <= c) -> (a <= c * b).
Proof. intros a b c Hb H. Qle_mult b in H. Qsimpl in H. apply H. Qed.

Lemma Q_lt_div : forall (a b c : Q), (b > 0) -> (a < c / b) -> (a * b < c).
Proof. intros a b c Hb H. Qlt_mult b in H. Qsimpl in H. apply H. Qed.

Lemma Q_minus_le : forall (a b c : Q), (a - b <= c) -> (a <= b + c).
Proof. intros a b c H. Qle_add b in H. Qsimpl in H. lra. Qed.

Lemma Q_lt_minus : forall (a b c : Q), (a < b - c) -> (a + c < b).
Proof. intros a b c H. Qlt_add c in H. Qsimpl in H. apply H. Qed.







(** SECTION B.1 - Converting a natural number to a rational number **)

(* The simplest definition is by induction. *)

Fixpoint nat_to_Q (n : nat) : Q :=
  match n with
  | O => 0
  | S n' => 1 + (nat_to_Q n')
  end.

(* Alternatively, we can use the pre-defined inclusion maps.
   We show this is equivalent. *)

Definition nat_to_Q_alt (n : nat) := inject_Z (Z.of_nat n).

Proposition nat_to_Q_alt_0 : nat_to_Q_alt 0%nat == 0.
Proof. unfold nat_to_Q_alt. unfold inject_Z. unfold Z.of_nat. apply Qeq_refl. Qed.

Proposition nat_to_Q_alt_S : forall (n : nat), nat_to_Q_alt (S n) == 1 + (nat_to_Q_alt n).
Proof.
  intros n. unfold nat_to_Q_alt. unfold inject_Z. rewrite Nat2Z.inj_succ.
  rewrite <- Z.add_1_l. rewrite Qinv_plus_distr. apply Qeq_refl.
Qed.

Theorem nat_to_Q_equiv : forall (n : nat), nat_to_Q n == nat_to_Q_alt n.
Proof.
  intros n. induction n as [| n IH].
  - rewrite nat_to_Q_alt_0. apply Qeq_refl.
  - rewrite nat_to_Q_alt_S. simpl. Qeq_add_l 1 in IH. apply IH.
Qed.



(** SECTION B.2 - Properties of nat_to_Q **)

(* Preserving basics *)

Proposition nat_to_Q_0 : nat_to_Q 0%nat == 0.
Proof. reflexivity. Qed.

Proposition nat_to_Q_S : forall (n : nat), nat_to_Q (S n) == 1 + (nat_to_Q n).
Proof. reflexivity. Qed.

Proposition nat_to_Q_1 : nat_to_Q 1%nat == 1.
Proof. reflexivity. Qed.



(* Preserving basic operations *)

Proposition nat_to_Q_plus : forall (m n : nat),
  nat_to_Q (m + n) == (nat_to_Q m) + (nat_to_Q n).
Proof.
  intros m n. induction m as [| m IH].
  - simpl. field.
  - simpl. rewrite IH. field.
Qed.

Proposition nat_to_Q_mult : forall (m n : nat),
  nat_to_Q (m * n) == (nat_to_Q m) * (nat_to_Q n).
Proof.
  intros m n. induction m as [| m IH].
  - simpl. field.
  - simpl. rewrite nat_to_Q_plus. rewrite IH. field.
Qed.

Proposition nat_to_Q_minus : forall (m n : nat), (m <= n)%nat ->
  nat_to_Q (n - m) == nat_to_Q n - nat_to_Q m.
Proof.
  intros m n Hmn. apply Arith_base.le_plus_minus_stt in Hmn.
  remember (n-m)%nat as k. rewrite Hmn.
  rewrite nat_to_Q_plus. field.
Qed.



(* Preserving inequalities. *)

Proposition nat_to_Q_ge_0 : forall (m : nat), (nat_to_Q m) >= 0.
Proof.
  intros m. induction m as [| m IH].
  - simpl. apply Qle_refl.
  - simpl. lra.
Qed.

Proposition nat_to_Q_le : forall (m n : nat),
  (m <= n)%nat <-> (nat_to_Q m) <= (nat_to_Q n).
Proof.
  intros m n. repeat rewrite nat_to_Q_equiv.
  unfold nat_to_Q_alt. rewrite <- Zle_Qle. apply Nat2Z.inj_le.
Qed.

Proposition nat_to_Q_lt : forall (m n : nat),
  (m < n)%nat <-> (nat_to_Q m) < (nat_to_Q n).
Proof.
  intros m n. repeat rewrite nat_to_Q_equiv.
  unfold nat_to_Q_alt. rewrite <- Zlt_Qlt. apply Nat2Z.inj_lt. 
Qed.



(* Division *)

Proposition nat_to_Q_div_ineq_l : forall (m n : nat), (n > 0)%nat ->
  (nat_to_Q m) / (nat_to_Q n) < nat_to_Q (m / n) + 1.
Proof.
  intros m n Hn. apply nat_to_Q_lt in Hn as Hn'. rewrite nat_to_Q_0 in Hn'.
  rewrite (Nat.Div0.div_mod m n). rewrite nat_to_Q_plus. rewrite <- Nat.Div0.div_mod.
  rewrite nat_to_Q_mult.
  assert (HQ : forall a b c, a>0 -> (a*b + c)/a == b + c/a). { intros a b c H. field. lra. }
  rewrite HQ; [| trivial]. apply Qplus_lt_r. assert (Hn'' : n <> 0%nat). { lia. }
  specialize (Nat.mod_upper_bound m n Hn'') as Hmod. apply nat_to_Q_lt in Hmod.
  assert (HQ' : forall a b, b > 0 -> a < b -> a/b < 1).
  { intros a b Hb H. Qlt_div b in H. Qsimpl in H. apply H. }
  apply HQ'; trivial.
Qed.

Proposition nat_to_Q_div_ineq_r : forall (m n : nat), (n > 0)%nat ->
  nat_to_Q (m / n) <= (nat_to_Q m) / (nat_to_Q n).
Proof.
  intros m n Hn. apply nat_to_Q_lt in Hn as Hn'. rewrite nat_to_Q_0 in Hn'.
  rewrite (Nat.Div0.div_mod m n). rewrite nat_to_Q_plus. rewrite <- Nat.Div0.div_mod.
  rewrite nat_to_Q_mult.
  assert (HQ : forall a b c, a>0 -> (a*b + c)/a == b + c/a). { intros a b c H. field. lra. }
  rewrite HQ; [| trivial]. rewrite <- (Qplus_0_r (nat_to_Q (m/n))).
  rewrite <- Qplus_assoc. apply Qplus_le_r. rewrite Qplus_0_l.
  assert (HQ' : 0 == 0 / nat_to_Q n). { field. lra. } rewrite HQ'.
  apply Qdiv_le_l; [trivial |]. rewrite <- nat_to_Q_0.
  apply nat_to_Q_le. apply Nat.le_0_l.
Qed.

Proposition nat_to_Q_div_evenly : forall (m n : nat), (n > 0)%nat ->
  (m mod n = 0%nat) -> nat_to_Q (m / n) == (nat_to_Q m) / (nat_to_Q n).
Proof.
  intros m n Hn Hmod. apply Nat.Div0.mod_divides in Hmod.
  destruct Hmod as [c Hc]. rewrite Hc. rewrite Nat.mul_comm. rewrite Nat.div_mul; [|lia].
  rewrite nat_to_Q_mult. field. apply nat_to_Q_lt in Hn. rewrite nat_to_Q_0 in Hn. lra.
Qed.

Proposition nat_to_Q_div_unevenly_ineq_r : forall (m n : nat), (n > 0)%nat ->
  (m mod n > 0)%nat -> nat_to_Q (m / n) < (nat_to_Q m) / (nat_to_Q n).
Proof.
  intros m n Hn Hmod.
  rewrite (Nat.Div0.div_mod m n). rewrite nat_to_Q_plus. rewrite <- Nat.Div0.div_mod.
  rewrite nat_to_Q_mult. apply nat_to_Q_lt in Hn as HQn. rewrite nat_to_Q_0 in HQn.
  assert (HQ1 : forall a b c, (a>0) -> (a*b+c)/a == b + c/a). { intros a b c H. field. lra. }
  rewrite HQ1; [| apply HQn].
  assert (HQ2 : forall a b, 0 < b -> a<a+b). { intros a b c. lra. } apply HQ2.
  apply nat_to_Q_lt in Hmod. rewrite nat_to_Q_0 in Hmod.
  assert (HQ3 : forall a b, (a>0) -> (b>0) -> 0 < a/b).
  { intros a b Ha Hb. Qlt_div b in Ha. Qsimpl in Ha. apply Ha. }
  apply HQ3; trivial.
Qed.





(** SECTION B.3 - Multiplying a rational number by a natural number **)

(* The following function lets us do the multiplication inductively. *)

Fixpoint nat_mult_Q (n : nat) (q : Q) : Q :=
  match n with
  | O => 0
  | S n' => q + (nat_mult_Q n' q)
  end.

(* We show that this is equivalent to regular multiplication in Q. *)

Proposition nat_mult_Q_equiv : forall (n : nat) (q : Q),
  nat_mult_Q n q == (nat_to_Q n) * q.
Proof.
  induction n as [| n IH].
  - intros q. rewrite nat_to_Q_0. simpl. field.
  - intros q. simpl. rewrite IH. field.
Qed.









(** SECTION C.1 - Preliminaries and definition for ceiling function **)

(* Note : the denominator of a rational number must be positive, so this gives
   the right natural number. *)

Definition Q_denom_nat (q : Q) : nat :=
  match q with
  | Qmake num den => Pos.to_nat den
  end.

(* Note : the numerator of a rational number may be negative, in which case
   the result of the function below is just zero. *)

Definition Q_num_nat (q : Q) : nat :=
  match q with
  | Qmake num den => Z.to_nat num
  end.

(* The following function divides two natural numbers and returns the result, rounded up. *)

Definition div_round_up (a b : nat) :=
  if (a mod b =? 0)%nat
  then (a / b)%nat
  else (a / b + 1)%nat.

Lemma div_round_up_evenly_to_Q : forall (a b : nat), (b > 0)%nat -> (a mod b = 0%nat) ->
  nat_to_Q (div_round_up a b) == (nat_to_Q a) / (nat_to_Q b).
Proof.
  intros a b H1 H2. unfold div_round_up. apply Nat.eqb_eq in H2 as H2'. rewrite H2'.
  rewrite nat_to_Q_div_evenly; [| trivial | trivial]. apply Qeq_refl.
Qed.

Lemma div_round_up_to_Q_ineq_l : forall (a b : nat), (b > 0)%nat ->
  (nat_to_Q a) / (nat_to_Q b) <= nat_to_Q (div_round_up a b).
Proof.
  (* Split into cases on whether b divides a. *)
  intros a b H. destruct (a mod b =? 0)%nat eqn:Hmod.
  - (* If b divides a, we can use the previous result. *)
    apply Nat.eqb_eq in Hmod. rewrite div_round_up_evenly_to_Q; try trivial. lra.
  - (* Otherwise, we need to show an inequality. *)
    unfold div_round_up. rewrite Hmod. rewrite nat_to_Q_plus. rewrite nat_to_Q_1.
    (* Using nat_to_Q_div_ineq_l, it is sufficient to show Qa / Qb <= Q(a / b). *)
    apply (Qle_trans _ (nat_to_Q a / nat_to_Q b)). lra. apply Qlt_le_weak. 
    apply nat_to_Q_div_ineq_l. apply H.
Qed.

Lemma div_round_up_to_Q_ineq_r : forall (a b : nat), (b > 0)%nat ->
  nat_to_Q (div_round_up a b) < (nat_to_Q a) / (nat_to_Q b) + 1.
Proof.
  (* Split into cases on whether b divides a. *)
  intros a b H. destruct (a mod b =? 0)%nat eqn:Hmod.
  - (* If b divides a, we can use the previous result. *)
    apply Nat.eqb_eq in Hmod. rewrite div_round_up_evenly_to_Q; try trivial. lra.
  - (* Otherwise, we need to show an inequality. *)
    unfold div_round_up. rewrite Hmod. rewrite nat_to_Q_plus. rewrite nat_to_Q_1.
    apply Qplus_lt_l. apply nat_to_Q_div_unevenly_ineq_r. apply H.
    rewrite Nat.eqb_neq in Hmod. apply Nat.neq_0_lt_0. apply Hmod.
Qed.

(* A simple proposition we'll use a few times. *)

Proposition zeroQ_is_inject_zeroZ : 0 == inject_Z 0%Z.
Proof. unfold inject_Z. field. Qed.

(* The following function returns the ceiling of q, as a natural number, as long as
   q >= 0. For q<0, it just returns 0. *)

Definition ceiling_nat (q : Q) : nat := div_round_up (Q_num_nat q) (Q_denom_nat q).






(** SECTION C.2 - Fundamental properties of the ceiling function **)

(* The adjoint properties of the ceiling_nat function.
   (It is right adjoint to nat_to_Q.) *)

Proposition ceiling_nat_greater : forall (q : Q), q <= nat_to_Q (ceiling_nat q).
Proof.
  (* First, get the interesting information about q. *)
  intros q. destruct q as [a b]. unfold ceiling_nat. simpl.
  remember (Z.to_nat a) as a'. remember (Pos.to_nat b) as b'.
  (* Apply transitivity with proposition div_round_up_to_Q_ineq_l. *)
  apply (Qle_trans _ (nat_to_Q a' / nat_to_Q b'));
    [| apply div_round_up_to_Q_ineq_l; lia].
  (* Now, we just need to cancel the denominators,
     and establish the inequality in the numerator. *)
  repeat rewrite nat_to_Q_equiv. unfold nat_to_Q_alt.
  rewrite Heqb'. rewrite positive_nat_Z. rewrite Qmake_Qdiv.
  apply Qdiv_le_l.
  - rewrite zeroQ_is_inject_zeroZ. rewrite <- Zlt_Qlt. lia.
  - unfold nat_to_Q. rewrite <- Zle_Qle. lia.
Qed.


Proposition ceiling_nat_least_greater_nat : forall (q : Q) (n : nat),
  (q <= nat_to_Q n) -> (ceiling_nat q <= n)%nat.
Proof.
  (* First, get the interesting information about q. *)
  intros q n Hineq. destruct q as [a b]. unfold ceiling_nat. simpl.
  remember (Z.to_nat a) as a'. remember (Pos.to_nat b) as b'.
  (* We claim that Qa' / Qb' <= nat_to_Q n. *)
  assert (Hineq' : (nat_to_Q a' / nat_to_Q b') <= nat_to_Q n).
  { (* To show this, we go by cases on whether a is positive. *)
    destruct a eqn:Ha.
    - (* a = 0 *) rewrite Heqa'. simpl. Qsimpl. apply nat_to_Q_ge_0.
    - (* a > 0 *)
      rewrite Qmake_Qdiv in Hineq. repeat rewrite nat_to_Q_equiv.
      rewrite nat_to_Q_equiv in Hineq. unfold nat_to_Q_alt in *.
      rewrite Heqa'. rewrite Z2Nat.id; [| lia].
      rewrite Heqb'. rewrite positive_nat_Z. apply Hineq.
    - (* a < 0 *) rewrite Heqa'. simpl. Qsimpl. apply nat_to_Q_ge_0.
  }
  assert (Hb' : (b' > 0)%nat). { lia. } clear Heqb' Heqa' Hineq a b.
  (* Use the inequality for div_round_up. *)
  specialize (div_round_up_to_Q_ineq_r a' b' Hb') as Hroundup.
  Qle_add 1 in Hineq'. specialize (Qlt_le_trans _ _ _ Hroundup Hineq') as H.
  (* Now, H is an inequality between natural numbers, so we can convert back to nat. *)
  rewrite <- nat_to_Q_1 in H. rewrite <- nat_to_Q_plus in H.
  rewrite <- nat_to_Q_lt in H. lia.
Qed.



(* The ceiling function is preserved by equality. *)

Proposition ceiling_nat_eq : forall (q1 q2 : Q),
  (q1 == q2) -> (ceiling_nat q1 = ceiling_nat q2).
Proof.
  intros q1 q2 Heq.
  specialize (ceiling_nat_greater q1) as Hq1. specialize (ceiling_nat_greater q2) as Hq2.
  set (ceiling_nat q1) as c1. set (ceiling_nat q2) as c2.
  fold c1 c2 in Hq1, Hq2. rewrite Heq in Hq1. rewrite <- Heq in Hq2. unfold c1, c2 in *.
  apply ceiling_nat_least_greater_nat in Hq1. apply ceiling_nat_least_greater_nat in Hq2.
  apply Nat.le_antisymm; [apply Hq2 | apply Hq1].
Qed.

(* This allows us to rewrite things inside of ceiling_nat. *)

#[global]
Instance ceiling_nat_comp : Proper (Qeq==>eq) ceiling_nat.
Proof.
  unfold Qeq. intros x y H. apply ceiling_nat_eq in H. apply H.
Qed.





(** SECTION C.3 - Some corollaries of the ceiling property **)

Corollary ceiling_nat_left_inv : forall (n : nat), ceiling_nat (nat_to_Q n) = n.
Proof.
  intros n. apply Nat.le_antisymm.
  - apply ceiling_nat_least_greater_nat. apply Qle_refl.
  - apply nat_to_Q_le. apply ceiling_nat_greater.
Qed.

Corollary ceiling_nat_0 : ceiling_nat 0 = 0%nat.
Proof. rewrite <- nat_to_Q_0. apply ceiling_nat_left_inv. Qed.
Corollary ceiling_nat_1 : ceiling_nat 1 = 1%nat.
Proof. rewrite <- nat_to_Q_1. apply ceiling_nat_left_inv. Qed.

Corollary ceiling_nat_is_zero : forall (q : Q), (q <= 0) -> (ceiling_nat q = 0)%nat.
Proof.
  intros q H. rewrite <- nat_to_Q_0 in H. apply ceiling_nat_least_greater_nat in H.
  apply Nat.le_0_r in H. apply H.
Qed.

Corollary ceiling_nat_least_greater_nat_contrapositive : forall (q : Q) (n : nat),
  (n < ceiling_nat q)%nat -> (nat_to_Q n < q).
Proof.
  intros q n H. apply Qnot_le_lt. apply Nat.lt_nge in H.
  intros H'. apply ceiling_nat_least_greater_nat in H'. apply H. apply H'.
Qed.

Corollary ceiling_pos_implies_value_pos : forall (q : Q),
  (ceiling_nat q > 0)%nat -> (q > 0).
Proof.
  intros q Hceil. rewrite <- nat_to_Q_0.
  apply ceiling_nat_least_greater_nat_contrapositive. apply Hceil.
Qed.

Corollary ceiling_nat_gt : forall (n : nat) (q : Q),
  (nat_to_Q n < q) -> (n < ceiling_nat q)%nat.
Proof.
  intros n q H1. specialize (ceiling_nat_greater q) as H2.
  specialize (Qlt_le_trans _ _ _ H1 H2) as H3. apply nat_to_Q_lt in H3. apply H3.
Qed.

Corollary ceiling_nat_ge : forall (n : nat) (q : Q),
  (nat_to_Q n <= q) -> (n <= ceiling_nat q)%nat.
Proof.
  intros n q H1. specialize (ceiling_nat_greater q) as H2.
  specialize (Qle_trans _ _ _ H1 H2) as H3. apply nat_to_Q_le in H3. apply H3.
Qed.

Corollary ceiling_nat_subadditive : forall (q1 q2 : Q),
  (ceiling_nat (q1 + q2) <= ceiling_nat q1 + ceiling_nat q2)%nat.
Proof.
  intros q1 q2. apply ceiling_nat_least_greater_nat. rewrite nat_to_Q_plus.
  specialize (ceiling_nat_greater q1) as H1. specialize (ceiling_nat_greater q2) as H2.
  lra.
Qed.

Corollary ceiling_nat_monotone : forall (q1 q2 : Q), (q1 <= q2) ->
  (ceiling_nat q1 <= ceiling_nat q2)%nat.
Proof.
  intros q1 q2 H. Qle_sub q2 in H. Qsimpl in H. apply ceiling_nat_is_zero in H.
  specialize (ceiling_nat_subadditive q2 (q1-q2)) as H'. rewrite H in H'.
  rewrite Nat.add_0_r in H'. rewrite Q_minus_cancel_l in H'. apply H'.
Qed.

Corollary ceiling_nat_monotone_strict : forall (q : Q),
  (q > -1) -> (ceiling_nat q < ceiling_nat (q+1))%nat.
Proof.
  intros q Hq. assert (Hpos : q+1 > 0). { lra. }
  rewrite <- nat_to_Q_0 in Hpos. apply ceiling_nat_gt in Hpos.
  rewrite <- Nat.le_succ_l in Hpos.
  specialize (ceiling_nat_least_greater_nat q (ceiling_nat (q+1) - 1)) as H.
  assert (H' : q <= nat_to_Q (ceiling_nat (q+1) - 1)).
  { rewrite (nat_to_Q_minus _ _ Hpos). specialize (ceiling_nat_greater (q+1)) as H'.
    rewrite nat_to_Q_1. lra. }
  specialize (H H'). apply (Nat.le_lt_trans _ _ _ H). lia.
Qed.


Corollary ceiling_nat_monotone_strict_m : forall (q : Q) (m : nat),
  (q > - nat_to_Q (S m)) ->
  (ceiling_nat q < ceiling_nat (q + nat_to_Q (S m)))%nat.
Proof.
  intros q m. generalize dependent q. induction m as [| m IH].
  - intros q H. unfold nat_to_Q. simpl. apply ceiling_nat_monotone_strict. apply H.
  - intros q Hq. rewrite nat_to_Q_S in Hq.
    assert (Htemp : -nat_to_Q (S m) < q+1). { lra. }
    specialize (IH (q+1) Htemp). apply (Nat.le_lt_trans _ (ceiling_nat (q+1))).
    + apply ceiling_nat_monotone. lra.
    + rewrite nat_to_Q_S. rewrite Qplus_assoc. apply IH.
Qed.


Corollary ceiling_nat_plus_1 : forall (q : Q), (q > -1) ->
  ceiling_nat (q+1) = S (ceiling_nat q).
Proof.
  intros q Hq. apply Nat.le_antisymm.
  - specialize (ceiling_nat_subadditive q 1) as H. rewrite Nat.add_comm in H.
    rewrite ceiling_nat_1 in H. apply H.
  - apply ceiling_nat_monotone_strict. apply Hq.
Qed.

Corollary ceiling_nat_is_S : forall (q : Q), (q > 0) ->
  ceiling_nat q = S (ceiling_nat (q-1)).
Proof.
  intros q Hq. remember (q-1) as r. assert (Hr : q == r+1). { rewrite Heqr. field. }
  rewrite Hr in Hq. rewrite Hr. apply ceiling_nat_plus_1. lra.
Qed.

Corollary ceiling_nat_additive : forall (q : Q) (m : nat), (q > -1) ->
  (ceiling_nat (q + (nat_to_Q m)) = m + ceiling_nat q)%nat.
Proof.
  intros q m Hq. induction m as [| m IH].
  - rewrite nat_to_Q_0. rewrite Qplus_0_r. reflexivity.
  - simpl. rewrite (Qplus_comm 1). rewrite Qplus_assoc.
    rewrite ceiling_nat_plus_1. f_equal. apply IH.
    specialize (nat_to_Q_ge_0 m) as Hm. lra.
Qed.



Corollary ceiling_nat_lt : forall (q : Q), (q > -1) ->
  nat_to_Q (ceiling_nat q) < q+1.
Proof.
  intros q Hq. apply ceiling_nat_least_greater_nat_contrapositive.
  apply ceiling_nat_monotone_strict. apply Hq.
Qed.






