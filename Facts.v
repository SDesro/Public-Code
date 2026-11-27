From Stdlib Require Export List.
From Stdlib Require Import Nat.
From Stdlib Require Import QArith QArith_base Qabs Qpower Qreduction Qring Qfield.
Import ListNotations.
From Stdlib Require Export Lists.List.
From Stdlib Require Import Sorting.






(**

  TABLE OF CONTENTS

  SECTION 1 - BOOLEANS

  SECTION 2 - NATURAL NUMBERS

  SECTION 3 - RATIONAL NUMBERS

    SECTION 3.1 - BOOLEAN INEQUALITIES

    SECTION 3.2 - TRIVIAL FACTS

    SECTION 3.3 - RATIONAL EQUALITY PRESERVES OPERATIONS

    SECTION 3.4 - MISC BASIC FACTS ABOUT RATIONAL NUMBERS

    SECTION 3.5 - COMBINING INEQUALITIES WITH ARITHMETIC

  SECTION 4 - LIST FACTS

    SECTION 4.1 - A FEW BASICS

    SECTION 4.2 - SORTED LISTS

    SECTION 4.3 - REMOVING THE FIRST FEW ELEMENTS FROM A LIST

    SECTION 4.4 - REPEATING SEQUENCES

    SECTION 4.5 - ELABORATING ON THE FIND FUNCTION

**)





(** SECTION 1 - BOOLEANS **)

(* Trivial facts about "if" statements. While these may seem trivial, they can be useful
   for isolating what remains to be proved.
   For example, in the Neuron.v file, the command "rewrite if_false_r" is used to
   transform a conclusion "if A then B else C = D" into two goals, "A = false"
   and "C = D". *)

Lemma if_equal : forall A (b1 b2 : bool) (a1 a2 a3 a4 : A),
    b1 = b2 ->
    a1 = a2 ->
    a3 = a4 ->
    (if b1 then a1 else a3) = (if b2 then a2 else a4).
Proof.
  intros A b1 b2 a1 a2 a3 a4 H H0 H1. now subst.
Qed.

Lemma if_true_l : forall A (b : bool) (a1 a2 : A),
    b = true ->
    (if b then a1 else a2) = a1.
Proof.
  intros A b a1 a2 H0. now subst.
Qed.

Lemma if_false_r : forall A (b : bool) (a1 a2 : A),
    b = false ->
    (if b then a1 else a2) = a2.
Proof.
  intros A b a1 a2 H0. now subst.
Qed.










(** SECTION 2 - NATURAL NUMBERS **)

(* This lemma performs a version of euclidean division.
   Note that we use a boolean check to ensure that the divisor
   is nonzero; this makes it easier to apply with particular values, since we can
   just use "eq_refl" for this argument. *)

Lemma division_with_remainder : forall (n d : nat),
  (d =? 0 = false)%nat ->
  exists q r, (n = d * q + r /\ r < d)%nat.
Proof.
  intros n d Hd. rewrite PeanoNat.Nat.eqb_neq in Hd.
  specialize (PeanoNat.Nat.div_mod n d Hd) as H.
  exists (n / d)%nat, (n mod d). split. apply H.
  apply PeanoNat.Nat.mod_upper_bound. apply Hd.
Qed.

(* Example application. *)

Lemma example_division_with_remainder : forall n, exists q r,
  (n = 4 * q + r /\ r < 4)%nat.
Proof. intros n. apply (division_with_remainder n 4 eq_refl). Qed.



(* This lemma makes a few things easier. *)

Lemma nat_lt_S_non_eq_n : forall n m,
    (n < S m)%nat ->
    n <> m ->
    (n < m)%nat.
Proof.
  intros n m H H0.
  apply PeanoNat.lt_n_Sm_le in H.
  apply PeanoNat.Nat.le_neq.
  now split.
Qed.












(** SECTION 3 - RATIONAL NUMBERS **)




(** SECTION 3.1 - BOOLEAN INEQUALITIES **)

(* Notation for boolean comparison of rational numbers. *)

Notation "a '<=b' b" := (Qle_bool a b = true) (at level 70, no associativity).
Notation "a '<=?' b" := (Qle_bool a b) (at level 70, no associativity).
Notation "a '=b' b" := (Qeq_bool a b = true) (at level 70, no associativity).
Notation "a '=?' b" := (Qeq_bool a b) (at level 70, no associativity).

(* Complementing the theorem "Qle_bool_iff" from the standard library. *)

Lemma Qleb_lt : forall a b,
    a <=? b = false <-> b < a.
Proof.
  intros a b; split; intros H.
  - apply Qnot_le_lt. intros H0. apply not_true_iff_false in H. destruct H.
    now apply Qle_bool_iff.
  - apply not_true_iff_false. intros H0. apply Qle_bool_iff in H0. apply Qle_not_lt in H0.
    now destruct H0.
Qed.



(* Definition and notation for strict boolean inequality of rational numbers. *)

Definition Qltb (a b: Q): bool := negb (b <=? a).

Notation "a '<b' b" := (Qltb a b = true) (at level 70, no associativity).
Notation "a '<?' b" := (Qltb a b) (at level 70, no associativity).

(* Analogues of Qle_bool_iff and Qle_bool_false_iff. *)

Lemma Qltb_lt : forall a b,
    a <b b <-> a < b.
Proof.
  intros a b. unfold Qltb. rewrite negb_true_iff. apply Qleb_lt.
Qed.

Lemma Qltb_ge : forall a b,
    a <? b = false <-> b <= a.
Proof.
  intros a b. unfold Qltb. rewrite negb_false_iff. apply Qle_bool_iff.
Qed.









(** SECTION 3.2 - TRIVIAL FACTS **)

(* In this section, we present some trivial facts about rational numbers that are
   used to define some neurons with concrete values. *)

Lemma interval_0_1_0 : 0 <= 0 <= 1.
Proof. repeat rewrite <- Qle_bool_iff. split; reflexivity. Qed.

Lemma interval_0_1_1 : 0 <= 1 <= 1.
Proof. repeat rewrite <- Qle_bool_iff. split; reflexivity. Qed.

Lemma interval_m_1_1_0 : - (1) <=  0 <= 1.
Proof. repeat rewrite <- Qle_bool_iff. split; reflexivity. Qed.

Lemma interval_m_1_1_1 : - (1) <= 1 <= 1.
Proof. repeat rewrite <- Qle_bool_iff. split; reflexivity. Qed.

Lemma Qlt_0_1 : 0 < 1.
Proof. rewrite <- Qltb_lt. reflexivity. Qed.

Lemma interval_m_1_1_fun_0 : forall x,
    - (1) <= (fun y :nat => 0) x <= 1.
Proof. intros x. simpl. repeat rewrite <- Qle_bool_iff. split; reflexivity. Qed.

Lemma fun_0_Qeq_0 : forall x, 
    (fun x : nat => 0) x == 0.
Proof. intros x. apply Qeq_refl. Qed.

Lemma plusQ_0 : 0 + 0 = 0. 
Proof. trivial. Qed.









(** SECTION 3.3 - RATIONAL EQUALITY PRESERVES OPERATIONS **)

(* In this section, we show how equality of rational numbers preserves many operations
   and comparison operators.
   While mostly trivial, they are still useful for the same reason as the boolean facts:
   they are helpful when trying to isolate what remains to be proved. *)

(* Addition *)

Lemma Qeq_plus_compat : forall x1 x2 y1 y2,
    x1 == x2 -> y1 == y2 -> x1 + y1 == x2 + y2.
Proof.
  intros x1 x2 y1 y2 Hx Hy. rewrite Hx, Hy. apply Qeq_refl.
Qed.

(* Multiplication *)

Lemma Qeq_mul_compat_l : forall x1 x2 y,
    x1 == x2 -> x1 * y == x2 * y.
Proof.
  intros x y1 y2 H. rewrite H. apply Qeq_refl.
Qed.

Lemma Qeq_mul_compat_r : forall x y1 y2,
    y1 == y2 -> x * y1 == x * y2.
Proof.
  intros x y1 y2 H. rewrite H. apply Qeq_refl.
Qed.

Lemma Qeq_mul_compat : forall x1 x2 y1 y2,
    x1 == x2 -> y1 == y2 -> x1 * y1 == x2 * y2.
Proof.
  intros x1 x2 y1 y2 Hx Hy. rewrite Hx, Hy. apply Qeq_refl.
Qed.

(* Inequality *)

Lemma Qle_eq_l : forall a b c,
    a <= b -> a == c -> c <= b.
Proof.
  intros a b c Hleq Heq. rewrite Heq in Hleq. apply Hleq.
Qed.

Lemma Qle_eq_r : forall a b c,
    a <= b -> b == c -> a <= c.
Proof.
  intros a b c Hleq Heq. rewrite Heq in Hleq. apply Hleq.
Qed.

(* Strict inequality *)

Lemma Qlt_eq_l : forall a b c,
    a < b -> a == c -> c < b.
Proof.
  intros a b c Hleq Heq. rewrite Heq in Hleq. apply Hleq.
Qed.

Lemma Qlt_eq_r : forall a b c,
    a < b -> b == c -> a < c.
Proof.
  intros a b c Hleq Heq. rewrite Heq in Hleq. apply Hleq.
Qed.

(* Boolean inequality *)

Lemma Qeq_bool_equiv_r : forall a b c,
    b == c -> (a <=? b) = (a <=? c).
Proof.
  intros a b c H. rewrite H. reflexivity.
Qed.

Lemma Qeq_bool_equiv_l : forall a b c,
    a == b -> (a <=? c) = (b <=? c).
Proof.
  intros a b c H. rewrite H. reflexivity.
Qed.

Lemma Qeq_bool_equiv : forall a b c d,
    a == b -> c == d -> (a <=? c) = (b <=? d).
Proof.
  intros a b c d H H0. rewrite H, H0. reflexivity.
Qed.

(* If-then-else *)
(* Note that "if-then-else" does not permit setoid rewriting directly, so
   this lemma really is necessary. *)

Lemma if_equal_Q : forall (b1 b2 : bool) a1 a2 a3 a4,
    b1 = b2 ->
    a1 == a2 ->
    a3 == a4 ->
    (if b1 then a1 else a3) == (if b2 then a2 else a4).
Proof.
  intros b1 b2 a1 a2 a3 a4 H H0 H1.
  subst. now destruct b2.
Qed.








(** SECTION 3.4 - MISC BASIC FACTS ABOUT RATIONAL NUMBERS **)

(* Slight improvement over "Qmult_integral". *)

Lemma mul_0_iff : forall x y,
    x * y == 0 <-> x == 0 \/ y == 0.
Proof.
  intros x y. split.
  - apply Qmult_integral.
  - intros [H | H]; rewrite H. apply Qmult_0_l. apply Qmult_0_r.
Qed.

(* Adding zero doesn't affect equality. *)

Lemma Qeq_plus_0_l_eq : forall x y,
    x + 0 == y <-> x == y.
Proof.
  intros x y. rewrite Qplus_0_r. apply iff_refl.
Qed.

Lemma Qeq_plus_0_r_eq : forall x y,
    0 + x == y <-> x == y.
Proof.
  intros x y. rewrite Qplus_0_l. apply iff_refl.
Qed.

(* Transitivity of leb. *)


Lemma Qleb_trans : forall a b c,
    a <=b b -> b <=b c -> a <=b c.
Proof.
  intros a b c. repeat rewrite Qle_bool_iff. apply Qle_trans.
Qed.







(** SECTION 3.5 - COMBINING INEQUALITIES WITH ARITHMETIC **)

(* First, we prove some versions of the fact that adding zero doesn't affect inequalities. *)

Lemma Qle_plus_0_l_l : forall a b,
    a < b -> 0 + a < b.
Proof.
  intros a b H. rewrite Qplus_0_l. apply H.
Qed.

Lemma Qle_plus_0_l_r : forall a b,
    a < b -> a + 0 < b.
Proof.
  intros a b H. rewrite Qplus_0_r. apply H.
Qed.

Lemma Qeq_bool_equiv_0_r : forall a b,
    a <=? b + 0 = (a <=? b).
Proof.
  intros a b. rewrite Qplus_0_r. reflexivity.
Qed.



(* Next, there are three theorems that allow us to add two inequalities of rational
   numbers: "Qplus_le_compat", "Qplus_lt_compat", and "Qplus_lt_le_compat". Below,
   we give some special cases of these theorems (obtained by setting one of the values
   equal to 0) and give boolean analogues. *)

(* A symmetrical version of Qplus_lt_le_compat for convenience. *)

Lemma Qplus_le_lt_compat : forall x y z t,
    x <= y -> z < t -> x + z < y + t.
Proof.
  intros x y z t H1 H2. rewrite (Qplus_comm x z). rewrite (Qplus_comm y t).
  now apply Qplus_lt_le_compat.
Qed.



(* Qplus_le_compat with a parameter equal to 0. *)

Lemma Qle_plus_pos_r : forall a b c,
    a <= b -> 0 <= c -> a <= b + c.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_r a). now apply Qplus_le_compat.
Qed.

Lemma Qle_plus_pos_l : forall a b c,
    a <= b -> 0 <= c -> a <= c + b.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_l a). now apply Qplus_le_compat.
Qed.

Lemma Qle_inf_0_trans_l : forall a b c,
    a <= 0 -> b <= c -> a + b <= c.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_l c). now apply Qplus_le_compat.
Qed.

Lemma Qle_inf_0_trans_r : forall a b c,
    b <= 0 -> a <= c -> a + b <= c.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_r c). now apply Qplus_le_compat.
Qed.



(* Boolean version of Qplus_le_compat. *)

Lemma Qleb_plus_compat : forall a b c d,
    a <=b b -> c <=b d -> a + c <=b b + d.
Proof.
  intros a b c d. repeat rewrite Qle_bool_iff. apply Qplus_le_compat.
Qed.

(* Boolean versions of Qplus_le_compat with a parameter equal to 0. *)

Lemma Qleb_plus_pos_r : forall a b c,
    a <=b b -> 0 <=b c -> a <=b b + c.
Proof.
  intros a b c. repeat rewrite Qle_bool_iff. apply Qle_plus_pos_r.
Qed.

Lemma Qleb_plus_pos_l : forall a b c,
    a <=b b -> 0 <=b c -> a <=b c + b.
Proof.
  intros a b c. repeat rewrite Qle_bool_iff. apply Qle_plus_pos_l.
Qed.



(* Qplus_lt_le_compat with a parameter equal to 0. *)

Lemma Qlt_plus_pos_l : forall a b c,
    a < b -> 0 <= c -> a < c + b.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_l a). now apply Qplus_le_lt_compat.
Qed.

Lemma Qlt_plus_pos_r : forall a b c,
    a < b -> 0 <= c -> a < b + c.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_r a). now apply Qplus_lt_le_compat.
Qed.

Lemma Qlt_plus_pos_l_2 : forall a b c,
    a <= b -> 0 < c -> a < c + b.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_l a). now apply Qplus_lt_le_compat.
Qed.

Lemma Qlt_plus_pos_r_2 : forall a b c,
    a <= b -> 0 < c -> a < b + c.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_r a). now apply Qplus_le_lt_compat.
Qed.

Lemma Qlt_inf_0_trans_l : forall a b c,
    a <= 0 -> b < c -> a + b < c.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_l c). now apply Qplus_le_lt_compat.
Qed.

Lemma Qlt_inf_0_trans_r : forall a b c,
    b <= 0 -> a < c -> a + b < c.
Proof.
  intros a b c H H0. rewrite <- (Qplus_0_r c). now apply Qplus_lt_le_compat.
Qed.



(* Finally, we have a few lemmas that are more specific. *)

Lemma Qmul_0_1_le : forall a b,
    0 < b -> 0 <= a <= 1 -> a * b <= b.
Proof.
  intros a b H H0.
  apply (Qle_eq_r _ (1 * b)); [|apply Qmult_1_l].
  apply Qmult_le_r; trivial. apply H0.
Qed.

Lemma Qmul_0_1_lt : forall a b c,
    b < c -> 0 <= a <= 1 -> 0 < c -> a * b < c.
Proof.
  intros a b c H [Ha0 Ha1] H1.
  apply Qle_lteq in Ha0. destruct Ha0 as [H2 | H2].
  (* Case a > 0 *)
  - apply (Qlt_le_trans _ (a * c)).
    apply (fun H => Qlt_eq_l _ _ _ H (Qmult_comm _ _)); trivial.
    apply (fun H => Qlt_eq_r _ _ _ H (Qmult_comm _ _)); trivial.
    apply Qmult_lt_compat_r; trivial.
    apply Qmul_0_1_le. apply H1. split. apply Qlt_le_weak. apply H2. apply Ha1.
  (* Case a = 0 *)
  - apply (Qlt_eq_l 0); trivial.
    apply Qeq_sym. apply mul_0_iff. now left.
Qed.

Lemma Qmul_more_1_le : forall q1 q2 q3,
    0 <= q1 -> 
    0 <= q2 -> 
    (1 + q1) * q2 < q3 ->
    q2 < q3.
Proof.
  intros q1 q2 q3 Hq1 Hq2 H0.
  apply Qle_lt_or_eq in Hq2 as [Hq2|Hq2].
  - apply (fun H => Qle_lt_trans _ _ _ H H0).
    apply (fun H => Qle_eq_l _ _ _ H (Qmult_1_l _ )).
    apply Qmult_le_r; trivial.
    apply Qle_plus_pos_r; trivial.
    apply Qle_refl.
  - apply (fun H => Qlt_eq_l _ _ _ H Hq2).
    apply (Qlt_eq_l _ _ 0) in H0; trivial.
    apply mul_0_iff.
    right; now apply Qeq_sym.
Qed.










(** SECTION 4 - LIST FACTS **)

(** SECTION 4.1 - A FEW BASICS **)

(* An extension of "map_eq_app" that also uses "map_eq_cons". *)

Lemma map_list_app_inj : forall A B (f : A -> B) x (l : list A) (l1 l2 : list B),
    map f l = l1 ++ x :: l2 ->
    exists x' l1' l2',
      l = l1' ++ x' :: l2'
      /\ map f l1' = l1 
      /\ map f l2' = l2 
      /\ f x' = x.
Proof.
  intros A B f x l l1 l2 H.
  apply map_eq_app in H as [l1' [l2' [Hl [Hmap1 Hmap2]]]].
  apply map_eq_cons in Hmap2 as [x' [l2'' [Hl2' [Hmapx Hmap2]]]].
  exists x', l1', l2''. split; [| split; [| split]]; trivial.
  rewrite <- Hl2'. apply Hl.
Qed.

(* A singleton list cannot have two elements. *)

Lemma one_elt_list_not_two : forall A (a1 a2 a3 : A) l1 l2,
    [a3] <> l1 ++ a1 :: a2 :: l2.
Proof.
  intros A a1 a2 a3 [|a4 [|a5 tl1]] l2; discriminate.
Qed.

(* If two lists are equal, then their last elements are equal. *)

Lemma last_elt_list_eq : forall A (l1 : list A) l2 a1 a2,
    l1 ++ a1 :: nil = l2 ++ a2 :: nil -> a1 = a2.
Proof.
  intros A l1 l2 a1 a2 H.
  revert l2 H.
  induction l1 as [|hd1 tl1 IH]; intros l2 H.
  - simpl in H.
    destruct l2 as [|hd2 tl2].
    now inversion H.
    inversion H.
    now destruct (app_cons_not_nil tl2 nil a2).
  - destruct l2 as [|hd2 tl2]; inversion H.
    now destruct (app_cons_not_nil tl1 nil a1).
    now apply (IH tl2).
Qed.

(* Decomposing lists with nonzero length. *)

Lemma length_S_fst_elt : forall A (l : list A) n,
    length l = S n ->
    exists x l', l = [x] ++ l' /\ length l' = n.
Proof.
  intros A l n H.
  destruct l as [|hd tl].
  - inversion H.
  - exists hd, tl; split; trivial. now inversion H.
Qed.

Lemma length_S_last_elt : forall A (l : list A) n,
    length l = S n ->
    exists x l', l = l' ++ [x] /\ length l' = n.
Proof.
  intros A l n H.
  rewrite <- length_rev in H.
  apply length_S_fst_elt in H as [x [l' [H H0]]].
  rewrite <- (rev_involutive l).
  rewrite H.
  exists x, (rev l'); split; trivial.
  now rewrite length_rev.
Qed.

(* Getting the head of a list of the form l1 ++ [a2] ++ l2. *)

Lemma hd_app : forall A a1 a2 (l1 l2 : list A),
    hd a1 (l1 ++ [a2] ++ l2) = hd a1 (l1 ++ [a2]).
Proof.
  intros A a1 a2 l1 l2.
  induction l1 as [|hd1 tl1]; trivial.
Qed.

Lemma hd_app_alt : forall A a1 a2 (l1 l2 : list A),
    hd a1 (l1 ++ a2 :: l2) = hd a1 (l1 ++ [a2]).
Proof.
  intros A a1 a2 l1 l2.
  induction l1 as [|hd1 tl1]; trivial.
Qed.

(* A converse of "length_app". *)

Lemma list_app_length : forall A (l : list A) n1 n2,
    length l = (n1 + n2)%nat ->
    exists l1 l2,
      l = l1 ++ l2 /\ length l1 = n1 /\ length l2 = n2.
Proof.
  intros A l n1 n2 H.
  revert l H; induction n1 as [|n1 IH]; intros l H.
  exists [], l; now repeat split.
  rewrite plus_Sn_m in H.
  apply length_S_fst_elt in H as [x [l' [H H0]]].
  apply IH in H0 as [l1 [l2 [H0 [H1 H2]]]].
  subst.
  exists (x :: l1), l2; now repeat split.
Qed.





(** SECTION 4.2 - SORTED LISTS **)

(* If a concatenation of lists is sorted, then each component is sorted too. *)

Lemma Sorted_app1 : forall (A : Type) (R : A -> A -> Prop) (l1 l2 : list A),
    Sorted R (l1 ++ l2) -> Sorted R l1.
Proof.
  intros A R l1 l2 H.
  induction l1 as [|hd tl IH]; trivial.
  destruct tl.
  - apply Sorted_cons.
    apply Sorted_nil.
    apply HdRel_nil.
  - simpl in *.
    apply Sorted_inv in H as [H H0].
    apply Sorted_cons.
    now apply IH.
    apply HdRel_cons.
    now apply HdRel_inv in H0.
Qed.

Lemma Sorted_app2 : forall (A : Type) (R : A -> A -> Prop) (l1 l2 : list A),
    Sorted R (l1 ++ l2) -> Sorted R l2.
Proof.
  intros A R l1 l2 H.
  induction l1 as [|hd tl IH]; trivial.
  apply Sorted_inv in H as [H _].
  now apply IH.
Qed.







(** SECTION 4.3 - REMOVING THE FIRST FEW ELEMENTS FROM A LIST **)

(* The function "afternlist" removes the first n elements of a list l. *)

Fixpoint afternlist A n (l : list A) :=
  match n with
  | O => l
  | S m => afternlist A m (tl l)
  end.

(* Alternate form of the recurrence defining afternlist. *)

Lemma afternlist_tl : forall A n (l: list A),
    afternlist A n (tl l) = tl (afternlist A n l).
Proof.
  intros A n.
  induction n as [|m IH]; intros l; trivial.
  simpl.
  now rewrite IH.
Qed.

(* Applying afternlist with n = length l gives an empty list. *)

Lemma afternlist_nil : forall A (l : list A),
    afternlist A (length l) l = [].
Proof.
  intros A l.
  induction l as [|hd tl IH]; trivial.
Qed.

(* Applying afternlist to a concatenation. *)

Lemma afternlist_tl_app : forall A n (l l': list A),
    (n < length l)%nat ->
    tl (afternlist A n l ++ l') = tl (afternlist A n l) ++ l'.
Proof.
  intros A n.
  induction n as [|m IH]; intros l l' Hlen; trivial.
  - destruct l as [|hd tl]; simpl; trivial.
    inversion Hlen.
  - simpl.
    rewrite IH; trivial.
    destruct l.
    now apply PeanoNat.Nat.lt_succ_l.
    now apply PeanoNat.lt_S_n.
Qed.

Lemma afternlist_spec : forall A (l1 l2 : list A),
    afternlist A (length l1) (l1 ++ l2) = l2.
Proof.
  intros A l1 l2.
  induction l1 as [|hd tl IH]; trivial.
Qed.








(** SECTION 4.4 - REPEATING SEQUENCES **)

(* The following function takes a list "l" and a natural number "n". It outputs a list of
   length "n" which is obtained by repeating the elements of "l" in reverse order
   until we reach "n" elements. (If l = [], just output []. )
   For example, "repeat_seq A [a ; b ; c ; d] 7" yields "[c ; b ; a ; d ; c ; b ; a]". *)

Fixpoint repeat_seq A (l : list A) n :=
  match l with
  | [] => []
  | hd :: tl =>
      match n with
      | O => []
      | S m => repeat_seq A (tl++[hd]) m ++ [hd]
      end
  end.

(* We now prove a few results about this function. *)



(* First, for singletons lists, the output is the same as the "repeat" function of the
   standard library. To show this, we need a lemma about "repeat". *)

Lemma repeat_cons_same : forall A (a : A) n,
    a :: repeat a n = repeat a n ++ [a]. 
Proof.
  intros A a n.
  induction n as [|m IH]; trivial.
  simpl. now rewrite IH.
Qed.

Lemma repeat_seq_one : forall A a n,
    repeat_seq A [a] n = repeat a n.
Proof.
  intros A a n.
  induction n as [|m IH]; trivial.
  simpl. rewrite IH. symmetry. apply repeat_cons_same.
Qed.



(* Next, we consider the case of repeating a list with two elements. *)

Lemma repeat_seq_2_unfold : forall A (a1 a2 : A) n,
    (repeat_seq A [a1; a2] n) ++ [a2] =
      repeat_seq A [a2; a1] (S n).
Proof.
  intros A a1 a2 n; trivial.
Qed.

Lemma repeat_seq_S_unfold : forall A (a a1 a2 : A) n,
    hd a (repeat_seq A [a1; a2] (S n)) :: (repeat_seq A [a1; a2] n) =
    repeat_seq A [a1; a2] (S n).
Proof.
  intros A a a1 a2 n.
  revert a1 a2.
  induction n as [|n IH]; intros a1 a2; trivial.
  simpl. rewrite app_comm_cons. f_equal.
  simpl in IH. rewrite <- app_assoc. rewrite hd_app. apply IH.
Qed.

Lemma repeat_seq_2 : forall A (a a1 a2 : A) n1 n2,
    hd a (repeat_seq A [a1; a2] n1 ++ repeat a2 (n2 + 2)) =
    hd a (repeat_seq A [a1; a2] (n1 + 2)).
Proof.
  intros A a a1 a2 n1 n2.
  revert a1 a2.
  rewrite <- PeanoNat.Nat.add_1_r.
  rewrite PeanoNat.Nat.add_assoc.
  rewrite PeanoNat.Nat.add_1_r.
  induction n1 as [|m IH]; intros a1 a2; trivial.
  simpl (repeat_seq _ _ (S m)).
  rewrite <- app_assoc.
  rewrite hd_app.
  rewrite PeanoNat.Nat.add_assoc.
  rewrite ! PeanoNat.Nat.add_1_r.
  simpl.
  rewrite <- ! app_assoc.
  now rewrite hd_app.
Qed.



(* We also have a result for lists of length 4. *)

Lemma repeat_seq_S_4_unfold : forall A (a a1 a2 a3 a4 : A) n,
    hd a (repeat_seq A [a1; a2; a3; a4] (S n)) :: (repeat_seq A [a1; a2; a3; a4] n) = repeat_seq A [a1; a2; a3; a4] (S n).
Proof.
  intros A a a1 a2 a3 a4 n.
  revert a1 a2 a3 a4.
  induction n as [|n IH]; intros a1 a2 a3 a4; trivial.
  simpl.
  rewrite app_comm_cons.
  f_equal.
  simpl in IH.
  rewrite <- app_assoc.
  rewrite hd_app.
  apply IH.
Qed.



(* Finally, we have two general results which tell us about the structure of "repeat_seq". *)

Lemma repeat_decompose : forall A (l1 l2 : list A) n1 n2,
    length l1 = n1 ->
    repeat_seq A (l1 ++ l2) (n1 + n2)%nat =
    repeat_seq A (l2 ++ l1) n2 ++ repeat_seq A (l1 ++ l2) n1.
Proof.
  intros A l1 l2 n1.
  revert l1 l2. induction n1 as [|n1 IH]; intros l1 l2 n2 Hlen.
  - apply length_zero_iff_nil in Hlen.
    subst.
    destruct l2; simpl; now rewrite ! app_nil_r.
  - apply length_S_fst_elt in Hlen as [x [l3 [Hlen1 Hlen2]]].
    subst.
    simpl.
    rewrite <- app_assoc.
    rewrite (IH l3 (l2 ++ [x]) n2); trivial.
    now rewrite <- ! app_assoc.
   Qed.

Lemma repeat_decompose2 : forall A (l : list A) q n1 n2,
    length l = n1 ->
    repeat_seq A l (n1 * q + n2)%nat =
    repeat_seq A l n2 ++ repeat_seq A l (n1 * q).
Proof.
  intros A l q n1 n2 H.
  induction q as [|q IH].
  - simpl.
    rewrite PeanoNat.Nat.mul_0_r.
    destruct l; simpl; now rewrite ! app_nil_r.
  - rewrite PeanoNat.Nat.mul_succ_r.
    rewrite PeanoNat.Nat.add_comm, PeanoNat.Nat.add_assoc, PeanoNat.Nat.add_comm.
    assert (H0 := repeat_decompose _ l [] n1 (n2 + n1 * q)%nat H).
    rewrite app_nil_r in H0.
    rewrite H0.
    simpl.
    rewrite PeanoNat.Nat.add_comm.
    rewrite IH.
    rewrite <- app_assoc.
    f_equal.
    symmetry.
    rewrite PeanoNat.Nat.add_comm.
    clear H0.
    assert (H0 := repeat_decompose _ l [] n1 (n1 * q)%nat H).
    now rewrite app_nil_r in H0.
Qed.








(** SECTION 4.5 - ELABORATING ON THE FIND FUNCTION **)

(* The 'find' function has only two results about it in the standard library:
   find_none and find_some. There are some other very simple results we can
   prove about it. *)

(* A converse to find_none *)

Proposition find_none_converse : forall [A : Type] (f : A -> bool) (l : list A),
  (forall (x : A), In x l -> f x = false) -> find f l = None.
Proof.
  intros A f l H. induction l as [| a l IH].
  - reflexivity.
  - simpl. simpl in H. rewrite H.
    + apply IH. intros x H'. apply H. right. apply H'.
    + left. reflexivity.
Qed.

Proposition find_none_iff : forall [A : Type] (f : A -> bool) (l : list A),
  (find f l = None) <-> (forall (x : A), In x l -> f x = false).
Proof.
  intros A f l. split. apply find_none. apply find_none_converse.
Qed.

(* A weak converse to find_some *)

Proposition find_some_converse : forall [A : Type] (f : A -> bool) (l : list A) (x : A),
  (In x l /\ f x = true) -> (exists (y : A), find f l = Some y).
Proof.
  intros A f l x H. induction l as [| a l IH].
  - destruct H as [[] _].
  - destruct H as [[H1 | H1'] H2].
    + rewrite <- H1 in H2. exists a. simpl. rewrite H2. reflexivity.
    + simpl. destruct (f a) eqn: Hfa.
      * exists a. reflexivity.
      * apply IH. split. apply H1'. apply H2.
Qed.

Proposition find_some_iff : forall [A : Type] (f : A -> bool) (l : list A),
  (exists (x : A), In x l /\ f x = true) <->
  (exists (y : A), find f l = Some y).
Proof.
  intros A f l. split.
  - intros [x H]. revert H. apply find_some_converse.
  - intros [y H]. exists y. apply find_some. apply H.
Qed.






