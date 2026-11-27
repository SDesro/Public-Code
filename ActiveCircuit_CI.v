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
Import ListNotations.
From Stdlib Require Export Lists.List.
From Stdlib Require Import Sorting.
From Stdlib Require Import Streams.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
Require Import Facts Neuron SortList Circuit Archetype.
Require Import ActiveCircuit_Prelims ActiveCircuit.
Require Import Qhelp.



(** The diagram below illustrates the basic 'Contralateral Inhibition' archetype.

-----------------------------------------------------------
|                                                         |
|                       ------                            |
|          N2-----------| N0 |----\------->               |
|              W_0(2)   --O---     |                      |
|                          \      / W_1(0) < 0            |
|                           \   /                         |
|                            \/                           |
|                           / \                           |
|                         /    \                          |
|                        /      \                         |
|                       |        \ W_0(1) < 0             |
|              W_1(3)   O-----    \                       |
|          N3-----------| N1 |----/------->               |
|                       ------                            |
|                                                         |
-----------------------------------------------------------

    The goal of this document is to give a complete account of the behaviour of
    such a circuit, focused notably on whether this circuit exhibits
    'winner-takes-all' behavior.
**)





(** TABLE OF CONTENTS

  PART 0 - TACTICS

  PART 1 - CONSTANTS

    SECTION 1.1 - Firing cycle constants

    SECTION 1.2 - Constants for change in current potential

    SECTION 1.3 - Edge case constants

    SECTION 1.4 - Constants are invariant over time


  PART 2 - EXPRESSING WHEN NEURONS FIRE

    SECTION 2.1 - Whether a neuron fires in the next T steps

    SECTION 2.2 - Basic results about firing before/within

    SECTION 2.3 - Firing (or not) as a boolean

    SECTION 2.4 - Which neuron fires first/next, and when

    SECTION 2.5 - The first time a given neuron fires

    SECTION 2.6 - Firing eventually and firing next


  PART 3 - BASIC RESULTS ABOUT CI CIRCUITS

    SECTION 3.1 - Single step advancements

    SECTION 3.2 - Moving forward several steps without firing

    SECTION 3.3 - Bounding the current potential after a number of steps

    SECTION 3.4 - Using an inequality to show that a neuron doesn't fire


  PART 4 - FIRING CYCLES

    SECTION 4.1 - Basic firing cycle behavior

    SECTION 4.2 - Firing cycles with positive delta

    SECTION 4.3 - Firing cycles with negative delta


  PART 5 - FIRING SIMULTANEOUSLY

    SECTION 5.1 - Firing from a total reset state

    SECTION 5.2 - After firing simultaneously

    SECTION 5.3 - Firing simultaneously forever

    SECTION 5.4 - Delta inequalities imply inequalities for S0, S1

    SECTION 5.5 - Edge case conditions


  PART 6 - CONCLUSIONS

    SECTION 6.1 - Possible outcomes

    SECTION 6.2 - Conclusions for each case

**)






(** ---------------- **)
(** PART 0 - TACTICS **)
(** ---------------- **)



(* Tactics for dealing with 'let' statements *)

Ltac unfold_top_let_in H :=
  match type of H with
  | let x := ?v in ?P => 
      change ( (fun x => P) v ) in H; 
      cbv beta in H
  end.

Ltac unfold_all_let_in H := cbv zeta in H.
Ltac unfold_all_let := cbv zeta.

Ltac simplify_top_let_in H :=
  match type of H with
  | let var := ?expr in ?H1 => set (var := expr); fold var in H; unfold_top_let_in H
  end.

Ltac simplify_all_let_in H := repeat simplify_top_let_in H.

Ltac simplify_top_let_in_as H v :=
  match type of H with
  | let var := ?expr in ?H1 => set (v := expr); fold v in H; unfold_top_let_in H
  end.



(* Tactic to conclude a proof if you have two hypotheses a=true and a=false. *)

Ltac bool_contradiction :=
  match goal with
  | [ H1 : ?a = true |- _ ] =>
    match goal with
    | [ H2 : ?a = false |- _ ] => rewrite H2 in H1; discriminate H1
    end
  end.



(* Tactics for unpacking hypotheses *)

(* We base ourselves on the 'Contrainhib nc' hypothesis a lot. But with our use of
   'get_neuron', it's not as easy to deal with. So, we'll use the following
   alternative in proofs.
   Note that this proposition also includes the fact that the weight of the neurons
   N0 and N1 with themselves is 0. This is not one of the CI hypotheses - it's a
   hypothesis of circuits. But, we include it here to make our lives easier. *)

Proposition CI_to_CI_alt : forall (nc : NeuroCircuit), ContraInhib nc ->
  SupplInput nc = 2%nat /\
  length (ListNeuro nc) = 2%nat /\
  Weights (get_neuron nc 0%nat) 0%nat == 0 /\
  Weights (get_neuron nc 0%nat) 1%nat < 0 /\
  0 < Weights (get_neuron nc 0%nat) 2%nat /\
  Weights (get_neuron nc 0%nat) 3%nat == 0 /\
  Weights (get_neuron nc 1%nat) 0%nat < 0 /\
  Weights (get_neuron nc 1%nat) 1%nat == 0 /\
  Weights (get_neuron nc 1%nat) 2%nat == 0 /\
  0 < Weights (get_neuron nc 1%nat) 3%nat.
Proof.
  intros nc HCI.
  specialize (CI_get_neuron_weights_0 _ HCI) as [Hw01 [Hw02 Hw03]].
  specialize (CI_get_neuron_weights_1 _ HCI) as [Hw10 [Hw12 Hw13]].
  destruct HCI. clear FirstNeuronCI SecondNeuroCI.
  assert (Hw00 : Weights (get_neuron nc 0%nat) 0%nat == 0).
  { apply get_neuron_weights. rewrite TwoNeuronCI. apply Nat.lt_0_2. }
  assert (Hw11 : Weights (get_neuron nc 1%nat) 1%nat == 0).
  { apply get_neuron_weights. rewrite TwoNeuronCI. apply Nat.lt_1_2. }
  repeat (split; try trivial).
Qed.

(* We include a tactic for applying this with canonical names. *)

Ltac unpack_HCI :=
  match goal with
  | [ HCI : ContraInhib _ |- _ ] => apply CI_to_CI_alt in HCI as HCI';
    destruct HCI' as [TwoSupplementCI [TwoNeuronCI
    [Hw00 [Hw01 [Hw02 [Hw03 [Hw10 [Hw11 [Hw12 Hw13]]]]]]]]]
  end.



(* Similarly, we have a helpful proposition for unpacking leak factors. *)

Proposition CI_no_leakage_0_1 : forall (nc : NeuroCircuit),
  ContraInhib nc -> no_leakage nc ->
    Leak_Factor (get_neuron nc 0) == 1 /\
    Leak_Factor (get_neuron nc 1) == 1.
Proof.
  intros nc HCI Hleak. destruct HCI.
  rewrite no_leakage_equiv in Hleak. rewrite TwoNeuronCI in Hleak.
  specialize (Hleak 0%nat Nat.lt_0_2) as Hleak0.
  specialize (Hleak 1%nat Nat.lt_1_2) as Hleak1.
  split; trivial.
Qed.

Ltac unpack_CI_Hleak :=
  match goal with
  | [ HCI : ContraInhib _ |- _] =>
    match goal with
    | [ Hleak : no_leakage _ |- _] =>
      specialize (CI_no_leakage_0_1 _ HCI Hleak) as [Hleak0 Hleak1]
    end
  end.











(** ------------------ **)
(** PART 1 - CONSTANTS **)
(** ------------------ **)



(** SECTION 1.1 - Firing cycle constants **)

(* The following constants tell us the length of a cycle for N0 and N1.
   In the paper, these are referred to as K0 and K1. *)

Definition CI_N0_cycle_length (nc : NeuroCircuit) := ceiling_nat
  (Tau (get_neuron nc 0) / Weights (get_neuron nc 0) 2).
Definition CI_N1_cycle_length (nc : NeuroCircuit) := ceiling_nat
  (Tau (get_neuron nc 1) / Weights (get_neuron nc 1) 3).



(* The following constants tell us the number of steps from a "partial reset"
   to firing for N0 and N1. A partial reset for a neuron is the timestep
   right after they fire.
   We refer to these as K0- and K1-. *)

Definition CI_N0_reset_to_firing (nc : NeuroCircuit) := ceiling_nat
  (Tau (get_neuron nc 0) / Weights (get_neuron nc 0) 2 - 1).
Definition CI_N1_reset_to_firing (nc : NeuroCircuit) := ceiling_nat
  (Tau (get_neuron nc 1) / Weights (get_neuron nc 1) 3 - 1).



(* The key here is that the firing cycle lengths are one more than the above
   constants. *)

Remark CI_N0_cycle_length_S : forall (nc : NeuroCircuit), ContraInhib nc ->
  CI_N0_cycle_length nc = S (CI_N0_reset_to_firing nc).
Proof.
  intros nc HCI. unfold CI_N0_cycle_length. unfold CI_N0_reset_to_firing.
  apply ceiling_nat_is_S. unpack_HCI.
  Qlt_mult (Weights (get_neuron nc 0) 2). Qsimpl. apply PosTau.
Qed.

Remark CI_N1_cycle_length_S : forall (nc : NeuroCircuit), ContraInhib nc ->
  CI_N1_cycle_length nc = S (CI_N1_reset_to_firing nc).
Proof.
  intros nc HCI. unfold CI_N1_cycle_length. unfold CI_N1_reset_to_firing.
  apply ceiling_nat_is_S. unpack_HCI.
  Qlt_mult (Weights (get_neuron nc 1) 3). Qsimpl. apply PosTau.
Qed.



(* The firing cycle constants are defined in terms of the ceiling function.
   The following propositions specialize the properties of the ceiling function to make
   these constants easier to work with. *)

(* Propositions for K0 *)

Proposition CI_N0_cycle_length_lt : forall (nc : NeuroCircuit) (t : nat),
  ContraInhib nc ->
  (t < CI_N0_cycle_length nc)%nat ->
  nat_mult_Q t (Weights (get_neuron nc 0) 2) < Tau (get_neuron nc 0).
Proof.
  intros nc t HCI Ht. unfold CI_N0_cycle_length in Ht.
  apply ceiling_nat_least_greater_nat_contrapositive in Ht.
  (* Arithmetic *)
  unpack_HCI. Qlt_mult (Weights (get_neuron nc 0) 2) in Ht. Qsimpl in Ht.
  rewrite nat_mult_Q_equiv. apply Ht.
Qed.

Proposition CI_N0_cycle_length_ge : forall (nc : NeuroCircuit),
  ContraInhib nc ->
  let K := CI_N0_cycle_length nc in
  Tau (get_neuron nc 0) <= nat_mult_Q K (Weights (get_neuron nc 0) 2).
Proof.
  intros nc HCI. remember (CI_N0_cycle_length nc) as K. simpl.
  specialize (ceiling_nat_greater (Tau (get_neuron nc 0) / Weights (get_neuron nc 0) 2))
    as HK. unfold CI_N0_cycle_length in HeqK. rewrite <- HeqK in HK. clear HeqK.
  (* Arithmetic *)
  unpack_HCI. Qle_mult (Weights (get_neuron nc 0) 2) in HK. Qsimpl in HK.
  rewrite nat_mult_Q_equiv. apply HK.
Qed.

(* Propositions for K0- *)

Proposition CI_N0_reset_to_firing_lt : forall (nc : NeuroCircuit) (t : nat),
  ContraInhib nc ->
  (t < CI_N0_reset_to_firing nc)%nat ->
  nat_mult_Q (S t) (Weights (get_neuron nc 0) 2) < Tau (get_neuron nc 0).
Proof.
  intros nc t HCI Ht. apply CI_N0_cycle_length_lt. apply HCI.
  rewrite CI_N0_cycle_length_S. rewrite <- Nat.succ_lt_mono. apply Ht. apply HCI.
Qed.

Proposition CI_N0_reset_to_firing_ge : forall (nc : NeuroCircuit),
  ContraInhib nc ->
  let K := CI_N0_reset_to_firing nc in
  Tau (get_neuron nc 0) <= nat_mult_Q (S K) (Weights (get_neuron nc 0) 2).
Proof.
  intros nc HCI. unfold_all_let. rewrite <- CI_N0_cycle_length_S.
  apply CI_N0_cycle_length_ge. apply HCI. apply HCI.
Qed.

(* Propositions for K1 *)

Proposition CI_N1_cycle_length_lt : forall (nc : NeuroCircuit) (t : nat),
  ContraInhib nc ->
  (t < CI_N1_cycle_length nc)%nat ->
  nat_mult_Q t (Weights (get_neuron nc 1) 3) < Tau (get_neuron nc 1).
Proof.
  intros nc t HCI Ht. unfold CI_N1_cycle_length in Ht.
  apply ceiling_nat_least_greater_nat_contrapositive in Ht.
  (* Arithmetic *)
  unpack_HCI. Qlt_mult (Weights (get_neuron nc 1) 3) in Ht. Qsimpl in Ht.
  rewrite nat_mult_Q_equiv. apply Ht.
Qed.

Proposition CI_N1_cycle_length_ge : forall (nc : NeuroCircuit),
  ContraInhib nc ->
  let K := CI_N1_cycle_length nc in
  Tau (get_neuron nc 1) <= nat_mult_Q K (Weights (get_neuron nc 1) 3).
Proof.
  intros nc HCI. remember (CI_N1_cycle_length nc) as K. simpl.
  specialize (ceiling_nat_greater (Tau (get_neuron nc 1) / Weights (get_neuron nc 1) 3))
    as HK. unfold CI_N1_cycle_length in HeqK. rewrite <- HeqK in HK. clear HeqK.
  (* Arithmetic *)
  unpack_HCI. Qle_mult (Weights (get_neuron nc 1) 3) in HK. Qsimpl in HK.
  rewrite nat_mult_Q_equiv. apply HK.
Qed.

(* Propositions for K1- *)

Proposition CI_N1_reset_to_firing_lt : forall (nc : NeuroCircuit) (t : nat),
  ContraInhib nc ->
  (t < CI_N1_reset_to_firing nc)%nat ->
  nat_mult_Q (S t) (Weights (get_neuron nc 1) 3) < Tau (get_neuron nc 1).
Proof.
  intros nc t HCI Ht. apply CI_N1_cycle_length_lt. apply HCI.
  rewrite CI_N1_cycle_length_S. rewrite <- Nat.succ_lt_mono. apply Ht. apply HCI.
Qed.

Proposition CI_N1_reset_to_firing_ge : forall (nc : NeuroCircuit),
  ContraInhib nc ->
  let K := CI_N1_reset_to_firing nc in
  Tau (get_neuron nc 1) <= nat_mult_Q (S K) (Weights (get_neuron nc 1) 3).
Proof.
  intros nc HCI. unfold_all_let. rewrite <- CI_N1_cycle_length_S.
  apply CI_N1_cycle_length_ge. apply HCI. apply HCI.
Qed.







(** SECTION 1.2 - Constants for change in current potential **)

(* The following propositions tell us whether a circuit is in a "partial reset"
   for N0 or N1. *)

Definition CI_N0_reset_state (nc : NeuroCircuit) :=
  CurPot (get_neuron nc 0) == Weights (get_neuron nc 0) 2.
Definition CI_N1_reset_state (nc : NeuroCircuit) :=
  CurPot (get_neuron nc 1) == Weights (get_neuron nc 1) 3.



(* Next, the following constants tell us how the current potential of a neuron changes
   while its partner goes through a cycle.
   In the paper, these are referred to as Delta0 and Delta1. *)

Definition CI_N0_curpot_change_during_N1_cycle (nc : NeuroCircuit) :=
  (nat_to_Q (CI_N1_cycle_length nc)) * (Weights (get_neuron nc 0) 2)
  + Weights (get_neuron nc 0) 1.
Definition CI_N1_curpot_change_during_N0_cycle (nc : NeuroCircuit) :=
  (nat_to_Q (CI_N0_cycle_length nc)) * (Weights (get_neuron nc 1) 3)
  + Weights (get_neuron nc 1) 0.



(* The following inequalities are the key to observing different outcomes
   of a CI circuit. Briefly, we are saying whether Delta0 and Delta1 are
   positive or negative. *)

Definition CI_Delta0_neg (nc : NeuroCircuit) :=
  CI_N0_curpot_change_during_N1_cycle nc <= 0.
Definition CI_Delta0_pos (nc : NeuroCircuit) :=
  CI_N0_curpot_change_during_N1_cycle nc > 0.
Definition CI_Delta1_neg (nc : NeuroCircuit) :=
  CI_N1_curpot_change_during_N0_cycle nc <= 0.
Definition CI_Delta1_pos (nc : NeuroCircuit) :=
  CI_N1_curpot_change_during_N0_cycle nc > 0.

(* We remark that the values of Delta0 and Delta1 must be either positive or negative. *)

Remark CI_Delta0_neg_or_pos : forall (nc : NeuroCircuit),
  CI_Delta0_neg nc \/ CI_Delta0_pos nc.
Proof. intros nc. unfold CI_Delta0_neg. unfold CI_Delta0_pos. lra. Qed.
Remark CI_Delta1_neg_or_pos : forall (nc : NeuroCircuit),
  CI_Delta1_neg nc \/ CI_Delta1_pos nc.
Proof. intros nc. unfold CI_Delta1_neg. unfold CI_Delta1_pos. lra. Qed.







(** SECTION 1.3 - Edge case constants **)

(* The following values and inequalities tell us about what happens in a
   circuit after both neurons fire at the same time.
   In the paper, these are denoted S0 and S1 *)

Definition CI_N0_steps_to_fire_from_sim (nc : NeuroCircuit) := ceiling_nat
  ((Tau (get_neuron nc 0) - Weights (get_neuron nc 0) 1) /
   Weights (get_neuron nc 0) 2).
Definition CI_N1_steps_to_fire_from_sim (nc : NeuroCircuit) := ceiling_nat
  ((Tau (get_neuron nc 1) - Weights (get_neuron nc 1) 0) /
   Weights (get_neuron nc 1) 3).



(* It is important to know which one of these is bigger. The following definition
   lets us split into three cases (S0 < S1, S0 > S1, or S0 = S1). *)

Definition CI_simtoN0 (nc : NeuroCircuit) :=
  (CI_N0_steps_to_fire_from_sim nc < CI_N1_steps_to_fire_from_sim nc)%nat.
Definition CI_simtoN1 (nc : NeuroCircuit) :=
  (CI_N1_steps_to_fire_from_sim nc < CI_N0_steps_to_fire_from_sim nc)%nat.
Definition CI_simrep (nc : NeuroCircuit) :=
  CI_N0_steps_to_fire_from_sim nc = CI_N1_steps_to_fire_from_sim nc.

Remark CI_simtoN0_or_simtoN1_or_simrep : forall (nc : NeuroCircuit),
  CI_simtoN0 nc \/ CI_simtoN1 nc \/ CI_simrep nc.
Proof. intros nc. unfold CI_simtoN0, CI_simtoN1, CI_simrep. lia. Qed.



(* The following constants tell us the number of steps from a "total reset"
   to firing for N0 or N1. A total reset for a neuron is the timestep
   right after they fire simultaneously.
   We refer to these as S0- and S1-. *)

Definition CI_N0_steps_to_fire_from_total_reset (nc : NeuroCircuit) := ceiling_nat
  ((Tau (get_neuron nc 0) - Weights (get_neuron nc 0) 1) /
   Weights (get_neuron nc 0) 2 - 1).
Definition CI_N1_steps_to_fire_from_total_reset (nc : NeuroCircuit) := ceiling_nat
  ((Tau (get_neuron nc 1) - Weights (get_neuron nc 1) 0) /
   Weights (get_neuron nc 1) 3 - 1).



(* We include a condition to say whether a circuit is in a total reset state. *)

Definition CI_total_reset_state (nc : NeuroCircuit) :=
  CurPot (get_neuron nc 0) == Weights (get_neuron nc 0) 2 + Weights (get_neuron nc 0) 1 /\
  CurPot (get_neuron nc 1) == Weights (get_neuron nc 1) 3 + Weights (get_neuron nc 1) 0.



(* The key here is that the constants S0, S1 are one more than S0-, S1-. *)

Remark CI_N0_steps_to_fire_from_sim_S : forall (nc : NeuroCircuit), (ContraInhib nc) ->
  CI_N0_steps_to_fire_from_sim nc = S (CI_N0_steps_to_fire_from_total_reset nc).
Proof.
  intros nc HCI.
  unfold CI_N0_steps_to_fire_from_sim. unfold CI_N0_steps_to_fire_from_total_reset.
  apply ceiling_nat_is_S. unpack_HCI.
  Qlt_mult (Weights (get_neuron nc 0) 2). Qsimpl.
  specialize (PosTau (get_neuron nc 0)) as Hpos. lra.
Qed.

Remark CI_N1_steps_to_fire_from_sim_S : forall (nc : NeuroCircuit), (ContraInhib nc) ->
  CI_N1_steps_to_fire_from_sim nc = S (CI_N1_steps_to_fire_from_total_reset nc).
Proof.
  intros nc HCI.
  unfold CI_N1_steps_to_fire_from_sim. unfold CI_N1_steps_to_fire_from_total_reset.
  apply ceiling_nat_is_S. unpack_HCI.
  Qlt_mult (Weights (get_neuron nc 1) 3). Qsimpl.
  specialize (PosTau (get_neuron nc 1)) as Hpos. lra.
Qed.



(* Since S0 = 1 + S0- and S1 = 1 + S1-, the inequalities between S0 and S1 are equivalent
   to inequalities between S0- and S1-. *)

Proposition CI_simtoN0_equiv : forall (nc : NeuroCircuit), (ContraInhib nc) ->
  (CI_simtoN0 nc <->
   CI_N0_steps_to_fire_from_total_reset nc < CI_N1_steps_to_fire_from_total_reset nc)%nat.
Proof.
  intros nc HCI. unfold CI_simtoN0. rewrite CI_N0_steps_to_fire_from_sim_S; try trivial.
  rewrite CI_N1_steps_to_fire_from_sim_S; try trivial.
  symmetry. apply Nat.succ_lt_mono.
Qed.

Proposition CI_simtoN1_equiv : forall (nc : NeuroCircuit), (ContraInhib nc) ->
  (CI_simtoN1 nc <->
   CI_N1_steps_to_fire_from_total_reset nc < CI_N0_steps_to_fire_from_total_reset nc)%nat.
Proof.
  intros nc HCI. unfold CI_simtoN1. rewrite CI_N0_steps_to_fire_from_sim_S; try trivial.
  rewrite CI_N1_steps_to_fire_from_sim_S; try trivial.
  symmetry. apply Nat.succ_lt_mono.
Qed.

Proposition CI_simrep_equiv : forall (nc : NeuroCircuit), (ContraInhib nc) ->
  (CI_simrep nc <->
   CI_N0_steps_to_fire_from_total_reset nc = CI_N1_steps_to_fire_from_total_reset nc)%nat.
Proof.
  intros nc HCI. unfold CI_simrep. rewrite CI_N0_steps_to_fire_from_sim_S; try trivial.
  rewrite CI_N1_steps_to_fire_from_sim_S; try trivial. apply Nat.succ_inj_wd.
Qed.



(* We also show ceiling function properties, similar to K0, K1, K0-, K1-. *)

(* Inequalities for S0- *)

Proposition CI_N0_steps_to_fire_from_total_reset_lt : forall (nc : NeuroCircuit) (t : nat),
  ContraInhib nc ->
  (t < CI_N0_steps_to_fire_from_total_reset nc)%nat ->
  let N0 := (get_neuron nc 0) in
  nat_mult_Q t (Weights N0 2) + Weights N0 2 + Weights N0 1 < Tau N0.
Proof.
  intros nc t HCI Ht N0. unfold CI_N0_steps_to_fire_from_total_reset in Ht. fold N0 in Ht.
  apply ceiling_nat_least_greater_nat_contrapositive in Ht.
  (* Arithmetic *)
  unpack_HCI. clear TwoSupplementCI TwoNeuronCI Hw00 Hw01 Hw03 Hw10 Hw11 Hw12 Hw13.
  fold N0 in Hw02. Qlt_add 1 in Ht. Qsimpl in Ht.
  Qlt_mult (Weights N0 2) in Ht. Qsimpl in Ht. Qsimpl in Ht. Qsimpl in Ht.
  Qlt_add (Weights N0 1) in Ht. Qsimpl in Ht.
  rewrite nat_mult_Q_equiv. apply Ht.
Qed.

Proposition CI_N0_steps_to_fire_from_total_reset_ge : forall (nc : NeuroCircuit),
  ContraInhib nc ->
  let N0 := (get_neuron nc 0) in
  let S := CI_N0_steps_to_fire_from_total_reset nc in
  Tau N0 <= nat_mult_Q S (Weights N0 2) + Weights N0 2 + Weights N0 1.
Proof.
  intros nc HCI N0. remember (CI_N0_steps_to_fire_from_total_reset nc) as S. simpl.
  set ((Tau N0 - Weights N0 1) / Weights N0 2 - 1) as q.
  specialize (ceiling_nat_greater q) as Hq. unfold q in Hq. unfold N0 in Hq. clear q.
  unfold CI_N0_steps_to_fire_from_total_reset in HeqS. rewrite <- HeqS in Hq. clear HeqS.
  (* Arithmetic *)
  unpack_HCI. clear TwoSupplementCI TwoNeuronCI Hw00 Hw01 Hw03 Hw10 Hw11 Hw12 Hw13.
  fold N0 in Hq, Hw02. Qle_mult (Weights N0 2) in Hq.
  Qsimpl in Hq. Qsimpl in Hq. Qsimpl in Hq. Qsimpl in Hq.
  rewrite nat_mult_Q_equiv. lra.
Qed.

(* Inequalities for S1- *)

Proposition CI_N1_steps_to_fire_from_total_reset_lt : forall (nc : NeuroCircuit) (t : nat),
  ContraInhib nc ->
  (t < CI_N1_steps_to_fire_from_total_reset nc)%nat ->
  let N1 := (get_neuron nc 1) in
  nat_mult_Q t (Weights N1 3) + Weights N1 3 + Weights N1 0 < Tau N1.
Proof.
  intros nc t HCI Ht N1. unfold CI_N1_steps_to_fire_from_total_reset in Ht. fold N1 in Ht.
  apply ceiling_nat_least_greater_nat_contrapositive in Ht.
  (* Arithmetic *)
  unpack_HCI. clear TwoSupplementCI TwoNeuronCI Hw00 Hw01 Hw02 Hw03 Hw10 Hw11 Hw12.
  fold N1 in Hw13. Qlt_add 1 in Ht. Qsimpl in Ht.
  Qlt_mult (Weights N1 3) in Ht. Qsimpl in Ht. Qsimpl in Ht. Qsimpl in Ht.
  Qlt_add (Weights N1 0) in Ht. Qsimpl in Ht.
  rewrite nat_mult_Q_equiv. apply Ht.
Qed.

Proposition CI_N1_steps_to_fire_from_total_reset_ge : forall (nc : NeuroCircuit),
  ContraInhib nc ->
  let N1 := (get_neuron nc 1) in
  let S := CI_N1_steps_to_fire_from_total_reset nc in
  Tau N1 <= nat_mult_Q S (Weights N1 3) + Weights N1 3 + Weights N1 0.
Proof.
  intros nc HCI N1. remember (CI_N1_steps_to_fire_from_total_reset nc) as S. simpl.
  set ((Tau N1 - Weights N1 0) / Weights N1 3 - 1) as q.
  specialize (ceiling_nat_greater q) as Hq. unfold q in Hq. unfold N1 in Hq. clear q.
  unfold CI_N1_steps_to_fire_from_total_reset in HeqS. rewrite <- HeqS in Hq. clear HeqS.
  (* Arithmetic *)
  unpack_HCI. clear TwoSupplementCI TwoNeuronCI Hw00 Hw01 Hw02 Hw03 Hw10 Hw11 Hw12.
  fold N1 in Hq, Hw13. Qle_mult (Weights N1 3) in Hq.
  Qsimpl in Hq. Qsimpl in Hq. Qsimpl in Hq. Qsimpl in Hq.
  rewrite nat_mult_Q_equiv. lra.
Qed.







(** SECTION 1.4 - Constants are invariant over time **)

(* Invariance for K0, K1, K0-, K1-, Delta0, Delta1. *)

Proposition CI_N0_cycle_length_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_N0_cycle_length (advance_circ_n ac t) = CI_N0_cycle_length ac.
Proof.
  intros ac t. unfold CI_N0_cycle_length. fold (get_neuron_after ac 0 t).
  rewrite advance_circ_tau. rewrite advance_circ_weights. reflexivity.
Qed.

Proposition CI_N1_cycle_length_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_N1_cycle_length (advance_circ_n ac t) = CI_N1_cycle_length ac.
Proof.
  intros ac t. unfold CI_N1_cycle_length. fold (get_neuron_after ac 1 t).
  rewrite advance_circ_tau. rewrite advance_circ_weights. reflexivity.
Qed.

Proposition CI_N0_reset_to_firing_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_N0_reset_to_firing (advance_circ_n ac t) = CI_N0_reset_to_firing ac.
Proof.
  intros ac t. unfold CI_N0_reset_to_firing. fold (get_neuron_after ac 0 t).
  rewrite advance_circ_tau. rewrite advance_circ_weights. reflexivity.
Qed.

Proposition CI_N1_reset_to_firing_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_N1_reset_to_firing (advance_circ_n ac t) = CI_N1_reset_to_firing ac.
Proof.
  intros ac t. unfold CI_N1_reset_to_firing. fold (get_neuron_after ac 1 t).
  rewrite advance_circ_tau. rewrite advance_circ_weights. reflexivity.
Qed.

Proposition CI_N1_curpot_change_during_N0_cycle_invariant :
  forall (ac : ActiveCircuit) (t : nat),
  CI_N1_curpot_change_during_N0_cycle (advance_circ_n ac t)
  = CI_N1_curpot_change_during_N0_cycle ac.
Proof.
  intros ac t. unfold CI_N1_curpot_change_during_N0_cycle. fold (get_neuron_after ac 1 t).
  repeat rewrite advance_circ_weights. rewrite CI_N0_cycle_length_invariant. reflexivity.
Qed.

Proposition CI_N0_curpot_change_during_N1_cycle_invariant :
  forall (ac : ActiveCircuit) (t : nat),
  CI_N0_curpot_change_during_N1_cycle (advance_circ_n ac t)
  = CI_N0_curpot_change_during_N1_cycle ac.
Proof.
  intros ac t. unfold CI_N0_curpot_change_during_N1_cycle. fold (get_neuron_after ac 0 t).
  repeat rewrite advance_circ_weights. rewrite CI_N1_cycle_length_invariant. reflexivity.
Qed.



(* Invariance of Delta0 and Delta1 being positive or negative *)

Proposition CI_Delta0_neg_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_Delta0_neg ac <-> CI_Delta0_neg (advance_circ_n ac t).
Proof.
  intros ac t. unfold CI_Delta0_neg.
  rewrite CI_N0_curpot_change_during_N1_cycle_invariant. reflexivity.
Qed.

Proposition CI_Delta0_pos_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_Delta0_pos ac <-> CI_Delta0_pos (advance_circ_n ac t).
Proof.
  intros ac t. unfold CI_Delta0_pos.
  rewrite CI_N0_curpot_change_during_N1_cycle_invariant. reflexivity.
Qed.

Proposition CI_Delta1_neg_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_Delta1_neg ac <-> CI_Delta1_neg (advance_circ_n ac t).
Proof.
  intros ac t. unfold CI_Delta1_neg.
  rewrite CI_N1_curpot_change_during_N0_cycle_invariant. reflexivity.
Qed.

Proposition CI_Delta1_pos_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_Delta1_pos ac <-> CI_Delta1_pos (advance_circ_n ac t).
Proof.
  intros ac t. unfold CI_Delta1_pos.
  rewrite CI_N1_curpot_change_during_N0_cycle_invariant. reflexivity.
Qed.



(* Invariance of simtoN0, simtoN1, and simrep. *)

Proposition CI_simtoN0_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_simtoN0 ac <-> CI_simtoN0 (advance_circ_n ac t).
Proof.
  intros ac t. unfold CI_simtoN0.
  unfold CI_N0_steps_to_fire_from_sim. fold (get_neuron_after ac 0 t).
  unfold CI_N1_steps_to_fire_from_sim. fold (get_neuron_after ac 1 t).
  repeat rewrite advance_circ_tau. repeat rewrite advance_circ_weights.
  reflexivity.
Qed.

Proposition CI_simtoN1_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_simtoN1 ac <-> CI_simtoN1 (advance_circ_n ac t).
Proof.
  intros ac t. unfold CI_simtoN1.
  unfold CI_N0_steps_to_fire_from_sim. fold (get_neuron_after ac 0 t).
  unfold CI_N1_steps_to_fire_from_sim. fold (get_neuron_after ac 1 t).
  repeat rewrite advance_circ_tau. repeat rewrite advance_circ_weights.
  reflexivity.
Qed.

Proposition CI_simrep_invariant : forall (ac : ActiveCircuit) (t : nat),
  CI_simrep ac <-> CI_simrep (advance_circ_n ac t).
Proof.
  intros ac t. unfold CI_simrep.
  unfold CI_N0_steps_to_fire_from_sim. fold (get_neuron_after ac 0 t).
  unfold CI_N1_steps_to_fire_from_sim. fold (get_neuron_after ac 1 t).
  repeat rewrite advance_circ_tau. repeat rewrite advance_circ_weights.
  reflexivity.
Qed.



(* Invariance of S0, S1, S0-, S1-. *)

Proposition CI_N0_steps_to_fire_from_sim_invariant :
  forall (ac : ActiveCircuit) (t : nat),
  CI_N0_steps_to_fire_from_sim (advance_circ_n ac t)
  = CI_N0_steps_to_fire_from_sim ac.
Proof.
  intros ac t. unfold CI_N0_steps_to_fire_from_sim. fold (get_neuron_after ac 0 t).
  repeat rewrite advance_circ_weights. rewrite advance_circ_tau. reflexivity.
Qed.

Proposition CI_N1_steps_to_fire_from_sim_invariant :
  forall (ac : ActiveCircuit) (t : nat),
  CI_N1_steps_to_fire_from_sim (advance_circ_n ac t)
  = CI_N1_steps_to_fire_from_sim ac.
Proof.
  intros ac t. unfold CI_N1_steps_to_fire_from_sim. fold (get_neuron_after ac 1 t).
  repeat rewrite advance_circ_weights. rewrite advance_circ_tau. reflexivity.
Qed.

Proposition CI_N0_steps_to_fire_total_reset_invariant :
  forall (ac : ActiveCircuit) (t : nat),
  CI_N0_steps_to_fire_from_total_reset (advance_circ_n ac t)
  = CI_N0_steps_to_fire_from_total_reset ac.
Proof.
  intros ac t. unfold CI_N0_steps_to_fire_from_total_reset. fold (get_neuron_after ac 0 t).
  repeat rewrite advance_circ_weights. rewrite advance_circ_tau. reflexivity.
Qed.

Proposition CI_N1_steps_to_fire_total_reset_invariant :
  forall (ac : ActiveCircuit) (t : nat),
  CI_N1_steps_to_fire_from_total_reset (advance_circ_n ac t)
  = CI_N1_steps_to_fire_from_total_reset ac.
Proof.
  intros ac t. unfold CI_N1_steps_to_fire_from_total_reset. fold (get_neuron_after ac 1 t).
  repeat rewrite advance_circ_weights. rewrite advance_circ_tau. reflexivity.
Qed.











(** ------------------------------------- **)
(** PART 2 - EXPRESSING WHEN NEURONS FIRE **)
(** ------------------------------------- **)



(** SECTION 2.1 - Whether a neuron fires in the next T steps **)

(* A lot of results will be based on whether or not a neuron fires within a certain
   amount of time. In this section, we define propositions that express these facts:

   - We say a neuron doesn't fire BEFORE time T if they don't fire for each t<T;
   - We say a neuron doesn't fire WITHIN time T if they don't fire for each t<=T.

   This section defines these properties and shows how they are connected. *)


(* First, we have two propositions (for each of N0 and N1) that express that the neuron
   does or doesn't fire within a certain timeframe.
   We will establish later that exactly one of these must hold; this is done by
   showing they are equivalent to boolean propositions. *)

Definition CI_N0_fires_before (ac : ActiveCircuit) (T : nat) : Prop :=
  exists (t : nat), (t < T)%nat /\ firing (get_neuron_after ac 0 t) = true.

Definition CI_N0_doesnt_fire_before (ac : ActiveCircuit) (T : nat) : Prop :=
  forall (t : nat), (t < T)%nat -> firing (get_neuron_after ac 0 t) = false.

Definition CI_N1_fires_before (ac : ActiveCircuit) (T : nat) : Prop :=
  exists (t : nat), (t < T)%nat /\ firing (get_neuron_after ac 1 t) = true.

Definition CI_N1_doesnt_fire_before (ac : ActiveCircuit) (T : nat) : Prop :=
  forall (t : nat), (t < T)%nat -> firing (get_neuron_after ac 1 t) = false.



(* Next, we introduce similar propositions which use the inequality instead of the
   strict inequality. *)

Definition CI_N0_fires_within (ac : ActiveCircuit) (T : nat) : Prop :=
  exists (t : nat), (t <= T)%nat /\ firing (get_neuron_after ac 0 t) = true.

Definition CI_N0_doesnt_fire_within (ac : ActiveCircuit) (T : nat) : Prop :=
  forall (t : nat), (t <= T)%nat -> firing (get_neuron_after ac 0 t) = false.

Definition CI_N1_fires_within (ac : ActiveCircuit) (T : nat) : Prop :=
  exists (t : nat), (t <= T)%nat /\ firing (get_neuron_after ac 1 t) = true.

Definition CI_N1_doesnt_fire_within (ac : ActiveCircuit) (T : nat) : Prop :=
  forall (t : nat), (t <= T)%nat -> firing (get_neuron_after ac 1 t) = false.



(* These can be expressed using the previous definitions. *)

Remark CI_N0_fires_within_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_fires_within ac T <-> CI_N0_fires_before ac (S T).
Proof. intros ac T. split; intros [t [Ht Hfire]]; exists t; split; try lia; try trivial. Qed.

Remark CI_N0_doesnt_fire_within_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_doesnt_fire_within ac T <-> CI_N0_doesnt_fire_before ac (S T).
Proof. intros ac T. split; intros H t Ht; apply H; lia. Qed.

Remark CI_N1_fires_within_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_fires_within ac T <-> CI_N1_fires_before ac (S T).
Proof. intros ac T. split; intros [t [Ht Hfire]]; exists t; split; try lia; try trivial. Qed.

Remark CI_N1_doesnt_fire_within_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_doesnt_fire_within ac T <-> CI_N1_doesnt_fire_before ac (S T).
Proof. intros ac T. split; intros H t Ht; apply H; lia. Qed.










(** SECTION 2.2 - Basic results about firing before/within **)

(* In this section, we show some basic results about the propositions we defined
   in the previous section.
   Note that, since the "fires within" propositions can be expressed using the
   "fires before" propositions, anything true about the latter is also true
   of the former. We express results for each of them to make later proofs shorter.

   We establish the following results:
   - Equivalent conditions for "fires before"/"doesnt fire before" when applied to
     a successor.
   - The condition "doesnt fire within" implies "doesnt fire before".
   - When "doesnt fire before" is applied to "ac" with time "S T", it implies that
     that "doesnt fire before" is also true of "advance_circ ac" with time "T".
   - Applying "doesnt fire before" to a sum has a nice equivalent expression.
   - The "fires before" proposition has a "forward" property, while "doesnt fire before"
     has a "backward" property.
*)



(* First, we show how the "doesnt fire before" propositions act when applied
   to a successor. *)

Proposition CI_N0_doesnt_fire_before_S : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_doesnt_fire_before ac (S T) <->
  firing (get_neuron_after ac 0 T) = false /\ CI_N0_doesnt_fire_before ac T.
Proof.
  intros ac T. split; [intros H | intros [H H']].
  - unfold CI_N0_doesnt_fire_before in *. split; [| intros t Ht]; apply H; lia.
  - unfold CI_N0_doesnt_fire_before in *. intros t Ht. rewrite Nat.lt_succ_r in Ht.
    apply Nat.le_lteq in Ht. destruct Ht. apply H'. apply H0. rewrite H0. apply H.
Qed.

Proposition CI_N1_doesnt_fire_before_S : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_doesnt_fire_before ac (S T) <->
  firing (get_neuron_after ac 1 T) = false /\ CI_N1_doesnt_fire_before ac T.
Proof.
  intros ac T. split; [intros H | intros [H H']].
  - unfold CI_N1_doesnt_fire_before in *. split; [| intros t Ht]; apply H; lia.
  - unfold CI_N1_doesnt_fire_before in *. intros t Ht. rewrite Nat.lt_succ_r in Ht.
    apply Nat.le_lteq in Ht. destruct Ht. apply H'. apply H0. rewrite H0. apply H.
Qed.

(* We get analogous results for "doesnt fire within" *)

Proposition CI_N0_doesnt_fire_within_S : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_doesnt_fire_within ac (S T) <->
  firing (get_neuron_after ac 0 (S T)) = false /\ CI_N0_doesnt_fire_within ac T.
Proof.
  intros ac T. repeat rewrite CI_N0_doesnt_fire_within_equiv in *.
  apply CI_N0_doesnt_fire_before_S.
Qed.

Proposition CI_N1_doesnt_fire_within_S : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_doesnt_fire_within ac (S T) <->
  firing (get_neuron_after ac 1 (S T)) = false /\ CI_N1_doesnt_fire_within ac T.
Proof.
  intros ac T. repeat rewrite CI_N1_doesnt_fire_within_equiv in *.
  apply CI_N1_doesnt_fire_before_S.
Qed.



(* Next, we show how "doesnt fire within" implies "doesnt fire before". *)

Proposition CI_N0_doesnt_fire_within_implies_before : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_doesnt_fire_within ac T -> CI_N0_doesnt_fire_before ac T.
Proof.
  intros ac T H. rewrite CI_N0_doesnt_fire_within_equiv in H.
  rewrite CI_N0_doesnt_fire_before_S in H. apply H.
Qed.

Proposition CI_N1_doesnt_fire_within_implies_before : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_doesnt_fire_within ac T -> CI_N1_doesnt_fire_before ac T.
Proof.
  intros ac T H. rewrite CI_N1_doesnt_fire_within_equiv in H.
  rewrite CI_N1_doesnt_fire_before_S in H. apply H.
Qed.



(* Next, we show how not firing for a certain time tells us about the circuit after
   it has advanced. *)

Proposition CI_N0_doesnt_fire_before_S_advance : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_doesnt_fire_before ac (S T) ->
  CI_N0_doesnt_fire_before (advance_circ ac) T.
Proof.
  intros ac T H. unfold CI_N0_doesnt_fire_before in *. intros t Ht.
  rewrite get_neuron_after_advance. apply H. lia.
Qed.

Proposition CI_N1_doesnt_fire_before_S_advance : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_doesnt_fire_before ac (S T) ->
  CI_N1_doesnt_fire_before (advance_circ ac) T.
Proof.
  intros ac T H. unfold CI_N1_doesnt_fire_before in *. intros t Ht.
  rewrite get_neuron_after_advance. apply H. lia.
Qed.

Proposition CI_N0_doesnt_fire_within_S_advance : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_doesnt_fire_within ac (S T) ->
  CI_N0_doesnt_fire_within (advance_circ ac) T.
Proof.
  intros ac T H. unfold CI_N0_doesnt_fire_within in *. intros t Ht.
  rewrite get_neuron_after_advance. apply H. lia.
Qed.

Proposition CI_N1_doesnt_fire_within_S_advance : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_doesnt_fire_within ac (S T) ->
  CI_N1_doesnt_fire_within (advance_circ ac) T.
Proof.
  intros ac T H. unfold CI_N1_doesnt_fire_within in *. intros t Ht.
  rewrite get_neuron_after_advance. apply H. lia.
Qed.



(* We obtain similar results as above when the argument is a sum. *)

Proposition CI_N0_doesnt_fire_within_sum : forall (ac : ActiveCircuit) (T1 T2 : nat),
  CI_N0_doesnt_fire_within ac (T2+T1) <->
  (CI_N0_doesnt_fire_within ac T1 /\
   CI_N0_doesnt_fire_within (advance_circ_n ac T1) T2).
Proof.
  intros ac T1 T2. split.
  - intros H. unfold CI_N0_doesnt_fire_within in *. split.
    + intros t Ht. apply H. lia.
    + intros t Ht. rewrite get_neuron_after_advance_n. apply H. lia.
  - intros [H1 H2]. unfold CI_N0_doesnt_fire_within in *. intros t Ht.
    destruct (t <=? T1)%nat eqn:Ht'.
    + rewrite Nat.leb_le in Ht'. apply H1. apply Ht'.
    + rewrite Nat.leb_gt in Ht'. assert (Hlt : (t - T1 <= T2)%nat). { lia. }
      specialize (H2 (t-T1)%nat Hlt). rewrite get_neuron_after_advance_n in H2.
      assert (Ht'' : (t = T1 + (t-T1))%nat). { lia. } rewrite Ht''. apply H2.
Qed.

Proposition CI_N1_doesnt_fire_within_sum : forall (ac : ActiveCircuit) (T1 T2 : nat),
  CI_N1_doesnt_fire_within ac (T2+T1) <->
  (CI_N1_doesnt_fire_within ac T1 /\
   CI_N1_doesnt_fire_within (advance_circ_n ac T1) T2).
Proof.
  intros ac T1 T2. split.
  - intros H. unfold CI_N1_doesnt_fire_within in *. split.
    + intros t Ht. apply H. lia.
    + intros t Ht. rewrite get_neuron_after_advance_n. apply H. lia.
  - intros [H1 H2]. unfold CI_N1_doesnt_fire_within in *. intros t Ht.
    destruct (t <=? T1)%nat eqn:Ht'.
    + rewrite Nat.leb_le in Ht'. apply H1. apply Ht'.
    + rewrite Nat.leb_gt in Ht'. assert (Hlt : (t - T1 <= T2)%nat). { lia. }
      specialize (H2 (t-T1)%nat Hlt). rewrite get_neuron_after_advance_n in H2.
      assert (Ht'' : (t = T1 + (t-T1))%nat). { lia. } rewrite Ht''. apply H2.
Qed.



(* Next, we show that "fires before" and "fires within" satisfy a "forward" property. *)

Proposition CI_N0_fires_before_forward :
  forall (ac : ActiveCircuit) (m n : nat), (m <= n)%nat ->
  CI_N0_fires_before ac m ->
  CI_N0_fires_before ac n.
Proof.
  intros ac m n Hmn. unfold CI_N0_fires_before. intros [t [Ht Hfire]].
  exists t. split. lia. apply Hfire.
Qed.

Proposition CI_N1_fires_before_forward :
  forall (ac : ActiveCircuit) (m n : nat), (m <= n)%nat ->
  CI_N1_fires_before ac m ->
  CI_N1_fires_before ac n.
Proof.
  intros ac m n Hmn. unfold CI_N1_fires_before. intros [t [Ht Hfire]].
  exists t. split. lia. apply Hfire.
Qed.

Proposition CI_N0_fires_within_forward :
  forall (ac : ActiveCircuit) (m n : nat), (m <= n)%nat ->
  CI_N0_fires_within ac m ->
  CI_N0_fires_within ac n.
Proof.
  intros ac m n Hmn. repeat rewrite CI_N0_fires_within_equiv.
  apply CI_N0_fires_before_forward. lia.
Qed.

Proposition CI_N1_fires_within_forward :
  forall (ac : ActiveCircuit) (m n : nat), (m <= n)%nat ->
  CI_N1_fires_within ac m ->
  CI_N1_fires_within ac n.
Proof.
  intros ac m n Hmn. repeat rewrite CI_N1_fires_within_equiv.
  apply CI_N1_fires_before_forward. lia.
Qed.



(* Next, we show that "doesnt fire before" and "doesnt fire within" satisfy
   a "backward" property. *)

Proposition CI_N0_doesnt_fire_before_backward :
  forall (ac : ActiveCircuit) (m n : nat), (m <= n)%nat ->
  CI_N0_doesnt_fire_before ac n ->
  CI_N0_doesnt_fire_before ac m.
Proof.
  intros ac m n Hmn. unfold CI_N0_doesnt_fire_before. intros H t Ht. apply H. lia.
Qed.

Proposition CI_N1_doesnt_fire_before_backward :
  forall (ac : ActiveCircuit) (m n : nat), (m <= n)%nat ->
  CI_N1_doesnt_fire_before ac n ->
  CI_N1_doesnt_fire_before ac m.
Proof.
  intros ac m n Hmn. unfold CI_N1_doesnt_fire_before. intros H t Ht. apply H. lia.
Qed.

Proposition CI_N0_doesnt_fire_within_backward :
  forall (ac : ActiveCircuit) (m n : nat), (m <= n)%nat ->
  CI_N0_doesnt_fire_within ac n ->
  CI_N0_doesnt_fire_within ac m.
Proof.
  intros ac m n Hmn. unfold CI_N0_doesnt_fire_within. intros H t Ht. apply H. lia.
Qed.

Proposition CI_N1_doesnt_fire_within_backward :
  forall (ac : ActiveCircuit) (m n : nat), (m <= n)%nat ->
  CI_N1_doesnt_fire_within ac n ->
  CI_N1_doesnt_fire_within ac m.
Proof.
  intros ac m n Hmn. unfold CI_N1_doesnt_fire_within. intros H t Ht. apply H. lia.
Qed.





(** SECTION 2.3 - Firing (or not) as a boolean **)

(* In this section, we define boolean functions to express the "fires before"
   propositions. We then show that these boolean functions are equivalent to our
   propositional functions. This tells us that exactly one of "fires before" and
   "doesnt fire before" must hold (this is trivial classically, but we show it
   constructively). *)



(* We start with the definitions of these boolean functions *)

Fixpoint CI_N0_fires_before_b (ac : ActiveCircuit) (T : nat) : bool :=
  match T with
  | O => false
  | S T' => (CI_N0_fires_before_b ac T') || (firing (get_neuron_after ac 0 T'))
  end.

Fixpoint CI_N1_fires_before_b (ac : ActiveCircuit) (T : nat) : bool :=
  match T with
  | O => false
  | S T' => (CI_N1_fires_before_b ac T') || (firing (get_neuron_after ac 1 T'))
  end.



(* Before showing that these booleans are equivalent to the propositions, we establish
   some lemmas to shorten the forthcoming proofs. *)

Lemma CI_N0_fires_before_b_S_true : forall (ac : ActiveCircuit) (t : nat),
  CI_N0_fires_before_b ac (S t) = true <->
  (CI_N0_fires_before_b ac t = true \/ firing (get_neuron_after ac 0 t) = true).
Proof. intros ac t. simpl. rewrite orb_true_iff. reflexivity. Qed.

Lemma CI_N1_fires_before_b_S_true : forall (ac : ActiveCircuit) (t : nat),
  CI_N1_fires_before_b ac (S t) = true <->
  (CI_N1_fires_before_b ac t = true \/ firing (get_neuron_after ac 1 t) = true).
Proof. intros ac t. simpl. rewrite orb_true_iff. reflexivity. Qed.

Lemma CI_N0_fires_before_b_S_false : forall (ac : ActiveCircuit) (t : nat),
  CI_N0_fires_before_b ac (S t) = false <->
  (CI_N0_fires_before_b ac t = false /\ firing (get_neuron_after ac 0 t) = false).
Proof. intros ac t. simpl. rewrite orb_false_iff. reflexivity. Qed.

Lemma CI_N1_fires_before_b_S_false : forall (ac : ActiveCircuit) (t : nat),
  CI_N1_fires_before_b ac (S t) = false <->
  (CI_N1_fires_before_b ac t = false /\ firing (get_neuron_after ac 1 t) = false).
Proof. intros ac t. simpl. rewrite orb_false_iff. reflexivity. Qed.



(* We show that "N0_fires_before_b" being true is equivalent to the proposition
   "N0_fires_before" holding. *)

Proposition CI_N0_fires_before_b_true_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_fires_before_b ac T = true <->
  CI_N0_fires_before ac T.
Proof.
  intros ac T. induction T as [| T IH].
  (* Base case. *)
  - split.
    + simpl. intros H. discriminate H.
    + unfold CI_N0_fires_before. intros [t [Ht _]]. apply Nat.nlt_0_r in Ht. destruct Ht.
  (* Inductive step. *)
  - split.
    + intros H. apply CI_N0_fires_before_b_S_true in H. destruct H.
      * (* Use the IH *) rewrite IH in H. clear IH. unfold CI_N0_fires_before in *.
        destruct H as [t [Ht Hfire]]. exists t. split. lia. apply Hfire.
      * (* Fires at time T *) clear IH. unfold CI_N0_fires_before. exists T.
        split. lia. apply H.
    + intros H. apply CI_N0_fires_before_b_S_true. unfold CI_N0_fires_before in H.
      destruct H as [t [Ht Hfire]]. rewrite Nat.lt_succ_r in Ht. apply Nat.le_lteq in Ht.
      destruct Ht.
      * (* Use the IH *) left. apply IH. exists t. split; trivial.
      * (* Fires at time T *) clear IH. right. rewrite H in Hfire. apply Hfire.
Qed.

Proposition CI_N1_fires_before_b_true_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_fires_before_b ac T = true <->
  CI_N1_fires_before ac T.
Proof.
  intros ac T. induction T as [| T IH].
  (* Base case. *)
  - split.
    + simpl. intros H. discriminate H.
    + unfold CI_N1_fires_before. intros [t [Ht _]]. apply Nat.nlt_0_r in Ht. destruct Ht.
  (* Inductive step. *)
  - split.
    + intros H. apply CI_N1_fires_before_b_S_true in H. destruct H.
      * (* Use the IH *) rewrite IH in H. clear IH. unfold CI_N1_fires_before in *.
        destruct H as [t [Ht Hfire]]. exists t. split. lia. apply Hfire.
      * (* Fires at time T *) clear IH. unfold CI_N1_fires_before. exists T.
        split. lia. apply H.
    + intros H. apply CI_N1_fires_before_b_S_true. unfold CI_N1_fires_before in H.
      destruct H as [t [Ht Hfire]]. rewrite Nat.lt_succ_r in Ht. apply Nat.le_lteq in Ht.
      destruct Ht.
      * (* Use the IH *) left. apply IH. exists t. split; trivial.
      * (* Fires at time T *) clear IH. right. rewrite H in Hfire. apply Hfire.
Qed.

(* We show that "N0_fires_before_b" being false is equivalent to the proposition
   "N0_doesnt_fire_before" holding. *)

Proposition CI_N0_fires_before_b_false_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_fires_before_b ac T = false <->
  CI_N0_doesnt_fire_before ac T.
Proof.
  intros ac T. induction T as [| T IH].
  (* Base case. *)
  - split.
    + unfold CI_N0_doesnt_fire_before. intros H t Ht. lia.
    + simpl. intros H. reflexivity.
  (* Inductive step. *)
  - split.
    + intros H. apply CI_N0_fires_before_b_S_false in H. destruct H as [H H'].
      unfold CI_N0_doesnt_fire_before. intros t Ht.
      rewrite Nat.lt_succ_r in Ht. apply Nat.le_lteq in Ht. destruct Ht as [Ht | Ht].
      * (* Use the IH *) rewrite IH in H. clear IH. unfold CI_N0_doesnt_fire_before in H.
        apply H. apply Ht.
      * (* Fires at time T *) rewrite Ht. apply H'.
    + intros H. apply CI_N0_fires_before_b_S_false.
      rewrite CI_N0_doesnt_fire_before_S in H. destruct H as [H H']. split.
      * (* Use the IH *) apply IH. apply H'.
      * (* Fires at time T *) apply H.
Qed.

Proposition CI_N1_fires_before_b_false_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_fires_before_b ac T = false <->
  CI_N1_doesnt_fire_before ac T.
Proof.
  intros ac T. induction T as [| T IH].
  (* Base case. *)
  - split.
    + unfold CI_N1_doesnt_fire_before. intros H t Ht. lia.
    + simpl. intros H. reflexivity.
  (* Inductive step. *)
  - split.
    + intros H. apply CI_N1_fires_before_b_S_false in H. destruct H as [H H'].
      unfold CI_N1_doesnt_fire_before. intros t Ht.
      rewrite Nat.lt_succ_r in Ht. apply Nat.le_lteq in Ht. destruct Ht as [Ht | Ht].
      * (* Use the IH *) rewrite IH in H. clear IH. unfold CI_N1_doesnt_fire_before in H.
        apply H. apply Ht.
      * (* Fires at time T *) rewrite Ht. apply H'.
    + intros H. apply CI_N1_fires_before_b_S_false.
      rewrite CI_N1_doesnt_fire_before_S in H. destruct H as [H H']. split.
      * (* Use the IH *) apply IH. apply H'.
      * (* Fires at time T *) apply H.
Qed.



(* We now use these boolean equivalences to show that the propositions "fires before"
   and "doesnt fire before" are complementary. *)

(* First, we show that at least one of them must always be true. *)

Proposition CI_N0_fires_before_or_not : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_fires_before ac T \/ CI_N0_doesnt_fire_before ac T.
Proof.
  intros ac T. destruct (CI_N0_fires_before_b ac T) eqn:Hfire.
  - left. rewrite <- CI_N0_fires_before_b_true_equiv. apply Hfire.
  - right. rewrite <- CI_N0_fires_before_b_false_equiv. apply Hfire.
Qed.

Proposition CI_N1_fires_before_or_not : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_fires_before ac T \/ CI_N1_doesnt_fire_before ac T.
Proof.
  intros ac T. destruct (CI_N1_fires_before_b ac T) eqn:Hfire.
  - left. rewrite <- CI_N1_fires_before_b_true_equiv. apply Hfire.
  - right. rewrite <- CI_N1_fires_before_b_false_equiv. apply Hfire.
Qed.

(* Second, we show that they cannot both be true. *)

Proposition CI_N0_fires_before_xor : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_fires_before ac T -> CI_N0_doesnt_fire_before ac T -> False.
Proof.
  intros ac T Htrue Hfalse.
  rewrite <- CI_N0_fires_before_b_true_equiv in Htrue.
  rewrite <- CI_N0_fires_before_b_false_equiv in Hfalse.
  destruct (CI_N0_fires_before_b ac T). discriminate Hfalse. discriminate Htrue.
Qed.

Proposition CI_N1_fires_before_xor : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_fires_before ac T -> CI_N1_doesnt_fire_before ac T -> False.
Proof.
  intros ac T Htrue Hfalse.
  rewrite <- CI_N1_fires_before_b_true_equiv in Htrue.
  rewrite <- CI_N1_fires_before_b_false_equiv in Hfalse.
  destruct (CI_N1_fires_before_b ac T). discriminate Hfalse. discriminate Htrue.
Qed.



(* We get analogous results for "within" *)

Proposition CI_N0_fires_within_or_not : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_fires_within ac T \/ CI_N0_doesnt_fire_within ac T.
Proof.
  intros ac T. rewrite CI_N0_fires_within_equiv. rewrite CI_N0_doesnt_fire_within_equiv.
  apply CI_N0_fires_before_or_not.
Qed.

Proposition CI_N1_fires_within_or_not : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_fires_within ac T \/ CI_N1_doesnt_fire_within ac T.
Proof.
  intros ac T. rewrite CI_N1_fires_within_equiv. rewrite CI_N1_doesnt_fire_within_equiv.
  apply CI_N1_fires_before_or_not.
Qed.

Proposition CI_N0_fires_within_xor : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_fires_within ac T -> CI_N0_doesnt_fire_within ac T -> False.
Proof.
  intros ac T. rewrite CI_N0_fires_within_equiv. rewrite CI_N0_doesnt_fire_within_equiv.
  apply CI_N0_fires_before_xor.
Qed.

Proposition CI_N1_fires_within_xor : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_fires_within ac T -> CI_N1_doesnt_fire_within ac T -> False.
Proof.
  intros ac T. rewrite CI_N1_fires_within_equiv. rewrite CI_N1_doesnt_fire_within_equiv.
  apply CI_N1_fires_before_xor.
Qed.








(** SECTION 2.4 - Which neuron fires first/next, and when **)

(* A lot of results talk about which neuron fires next. In this section, we define
   propositions that express these ideas. There are two flavors to such a statement:

   - We say (e.g.) N0 fires FIRST at time T if no neuron fires for t<T and N0 fires
     alone at time T;
   - We say (e.g.) N0 fires NEXT at time T if no neuron fires for 0<t<T and N0 fires
     alone at time T.

   We make this distinction e.g. to talk about firing cycles. From an N0 reset state, we
   might want to say that N0 fires FIRST at time K0-, whereas from a timestep where N0
   is currently firing, we might want to say that N0 fires NEXT at time K0. *)


(* First, we will express which neuron is the first to fire, INCLUDING
   either neuron firing at time t=0. *)

Definition CI_N0_fires_first_at (ac : ActiveCircuit) (T : nat) : Prop :=
  CI_N0_doesnt_fire_before ac T /\
  CI_N1_doesnt_fire_within ac T /\
  firing (get_neuron_after ac 0 T) = true.

Definition CI_N1_fires_first_at (ac : ActiveCircuit) (T : nat) : Prop :=
  CI_N0_doesnt_fire_within ac T /\
  CI_N1_doesnt_fire_before ac T /\
  firing (get_neuron_after ac 1 T) = true.

Definition CI_N0N1_fire_first_at (ac : ActiveCircuit) (T : nat) : Prop :=
  CI_N0_doesnt_fire_before ac T /\
  CI_N1_doesnt_fire_before ac T /\
  firing (get_neuron_after ac 0 T) = true /\
  firing (get_neuron_after ac 1 T) = true.



(* Next, we will express which neuron is the first to fire, EXCLUDING
   either neuron firing at time t=0. *)

Definition CI_N0_fires_next_at (ac : ActiveCircuit) (T : nat) : Prop :=
  (forall (t : nat), (0 < t < T)%nat -> firing (get_neuron_after ac 0 t) = false) /\
  (forall (t : nat), (0 < t <= T)%nat -> firing (get_neuron_after ac 1 t) = false) /\
  (firing (get_neuron_after ac 0 T) = true).

Definition CI_N1_fires_next_at (ac : ActiveCircuit) (T : nat) : Prop :=
  (forall (t : nat), (0 < t <= T)%nat -> firing (get_neuron_after ac 0 t) = false) /\
  (forall (t : nat), (0 < t < T)%nat -> firing (get_neuron_after ac 1 t) = false) /\
  (firing (get_neuron_after ac 1 T) = true).

Definition CI_N0N1_fire_next_at (ac : ActiveCircuit) (T : nat) : Prop :=
  (forall (t : nat), (0 < t < T)%nat -> firing (get_neuron_after ac 0 t) = false) /\
  (forall (t : nat), (0 < t < T)%nat -> firing (get_neuron_after ac 1 t) = false) /\
  (firing (get_neuron_after ac 0 T) = true) /\
  (firing (get_neuron_after ac 1 T) = true).



(* The "fired next" propositions can be expressed in terms of "fires first" when T>0. *)

Remark CI_N0_fires_next_at_S_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N0_fires_next_at ac (S T) <->
  CI_N0_fires_first_at (advance_circ ac) T.
Proof.
  intros ac T. unfold CI_N0_fires_next_at. unfold CI_N0_fires_first_at. split.
  - intros [H0 [H1 H0fire]]. split; [| split].
    + intros t Ht. apply (H0 (S t)). lia.
    + intros t Ht. apply (H1 (S t)). lia.
    + apply H0fire.
  - intros [H0 [H1 H0fire]]. split; [| split].
    + intros t [Ht0 Ht]. apply Nat.succ_pred_pos in Ht0. remember (Nat.pred t) as t'.
      clear Heqt'. specialize (H0 t'). rewrite <- Ht0. apply H0. lia.
    + intros t [Ht0 Ht]. apply Nat.succ_pred_pos in Ht0. remember (Nat.pred t) as t'.
      clear Heqt'. specialize (H1 t'). rewrite <- Ht0. apply H1. lia.
    + apply H0fire.
Qed.

Remark CI_N1_fires_next_at_S_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N1_fires_next_at ac (S T) <->
  CI_N1_fires_first_at (advance_circ ac) T.
Proof.
  intros ac T. unfold CI_N1_fires_next_at. unfold CI_N1_fires_first_at. split.
  - intros [H0 [H1 H1fire]]. split; [| split].
    + intros t Ht. apply (H0 (S t)). lia.
    + intros t Ht. apply (H1 (S t)). lia.
    + apply H1fire.
  - intros [H0 [H1 H1fire]]. split; [| split].
    + intros t [Ht0 Ht]. apply Nat.succ_pred_pos in Ht0. remember (Nat.pred t) as t'.
      clear Heqt'. specialize (H0 t'). rewrite <- Ht0. apply H0. lia.
    + intros t [Ht0 Ht]. apply Nat.succ_pred_pos in Ht0. remember (Nat.pred t) as t'.
      clear Heqt'. specialize (H1 t'). rewrite <- Ht0. apply H1. lia.
    + apply H1fire.
Qed.

Remark CI_N0N1_fire_next_at_S_equiv : forall (ac : ActiveCircuit) (T : nat),
  CI_N0N1_fire_next_at ac (S T) <->
  CI_N0N1_fire_first_at (advance_circ ac) T.
Proof.
  intros ac T. unfold CI_N0N1_fire_next_at. unfold CI_N0N1_fire_first_at. split.
  - intros [H0 [H1 [H0fire H1fire]]]. split; [| split; [| split]].
    + intros t Ht. apply (H0 (S t)). lia.
    + intros t Ht. apply (H1 (S t)). lia.
    + apply H0fire.
    + apply H1fire.
  - intros [H0 [H1 [H0fire H1fire]]]. split; [| split; [| split]].
    + intros t [Ht0 Ht]. apply Nat.succ_pred_pos in Ht0. remember (Nat.pred t) as t'.
      clear Heqt'. specialize (H0 t'). rewrite <- Ht0. apply H0. lia.
    + intros t [Ht0 Ht]. apply Nat.succ_pred_pos in Ht0. remember (Nat.pred t) as t'.
      clear Heqt'. specialize (H1 t'). rewrite <- Ht0. apply H1. lia.
    + apply H0fire.
    + apply H1fire.
Qed.







(** SECTION 2.5 - The first time a given neuron fires **)

(* In the previous section, we used propositions to talk about first/next time
   a neuron fires: which neuron it is, and after how much time.
   In this section, we'll fix a neuron (N0 or N1) and ask when it fires, irrespective
   of when the other neuron fires. *)

Definition CI_first_fire_of_N0_at (ac : ActiveCircuit) (T : nat) : Prop :=
  CI_N0_doesnt_fire_before ac T /\
  firing (get_neuron_after ac 0 T) = true.

Definition CI_first_fire_of_N1_at (ac : ActiveCircuit) (T : nat) : Prop :=
  CI_N1_doesnt_fire_before ac T /\
  firing (get_neuron_after ac 1 T) = true.

(* These will be useful in the next section. *)







(** SECTION 2.6 - Firing eventually and firing next **)

(* Consider the following argument snippet:
       "We know a neuron eventually fires. So, consider the next time a neuron fires..."
   In order to make such an argument, we need to know that the existence of a time
   where a neuron fires implies the existence of a NEXT time a neuron fires.
   This is basically saying that the natural numbers are well-ordered, but the claim
   is not true in general: it is only true for boolean propositions. *)



(* We start very generally. The following lemmas allow us to conclude that, if a
   natural number satisfies a boolean proposition, then there is a least natural number
   satisfying the proposition. *)

Lemma exists_least_nat_prelim : forall (P : nat -> bool) (n : nat),
  (forall m, (m <= n)%nat -> P m = false)
  \/ (exists m, (m <= n)%nat /\ P m = true /\ forall k, (k < m)%nat -> P k = false).
Proof.
  intros P n. induction n as [| n [IH | IH]].
  - (* P 0 is either true or false. *)
    destruct (P 0%nat) eqn:P0.
    + right. exists 0%nat. split. apply Nat.le_refl. split. apply P0.
      intros k Hk. exfalso. apply (Nat.nlt_0_r k). apply Hk.
    + left. intros m Hm. apply Nat.le_0_r in Hm. rewrite Hm. apply P0.
  - (* Induction step case 1 : P0 - Pn are false. *)
    (* P (S n) is either true or false. *)
    destruct (P (S n)) eqn:PSn.
    + (* P (S n) is true, and S n is the first number to make P true. *)
      right. exists (S n). split. apply Nat.le_refl. split. apply PSn.
      intros k Hk. apply IH. apply le_S_n. apply Hk.
    + (* P (S n) is false, so all numbers so far have made P false. *)
      left. intros m Hm. apply Nat.le_succ_r in Hm. destruct Hm.
      apply IH. apply H. rewrite H. apply PSn.
  - (* Induction step case 2 : An element of P0 - Pn is true. *)
    (* Use the induction hypothesis directly. *)
    right. destruct IH as [m [Hm1 [Hm2 Hm3]]].
    exists m. split. apply (Nat.le_trans m n (S n)). apply Hm1. apply Nat.le_succ_diag_r.
    split. apply Hm2. apply Hm3.
Qed.

Lemma exists_least_nat {P : nat -> bool} : forall (n : nat), P n = true ->
  (exists m, (m <= n)%nat /\ P m = true /\ forall k, (k < m)%nat -> P k = false).
Proof.
  intros n Hn. specialize (exists_least_nat_prelim P n) as [H | H].
  - (* Impossible case. *)
    specialize (H n (Nat.le_refl n)) as H. rewrite H in Hn. discriminate Hn.
  - apply H.
Qed.



(* We use this to show that, if a particular neuron fires, there is a time at which
   it first fired. *)

Proposition neuron_firing_implies_minimal_firing : forall (ac : ActiveCircuit) (id t : nat),
  (firing (get_neuron_after ac id t) = true) ->
  exists k, (k <= t)%nat
    /\ (firing (get_neuron_after ac id k) = true)
    /\ (forall i, (i < k)%nat -> firing (get_neuron_after ac id i) = false).
Proof.
  intros ac id t Hfire.
  remember (fun n => firing (get_neuron_after ac id n)) as P.
  assert (HP : P t = true). { rewrite HeqP. apply Hfire. }
  specialize (exists_least_nat t HP) as Hleast. rewrite HeqP in Hleast. apply Hleast.
Qed.

Corollary N0_firing_implies_minimal_N0_firing : forall (ac : ActiveCircuit) (t : nat),
  firing (get_neuron_after ac 0 t) = true ->
  exists k, (k <= t)%nat /\ CI_first_fire_of_N0_at ac k.
Proof.
  intros ac t H. apply neuron_firing_implies_minimal_firing in H as [k [Hk [Hfire Hfire']]].
  exists k. split. apply Hk. unfold CI_first_fire_of_N0_at. split; [| apply Hfire].
  unfold CI_N0_doesnt_fire_before. apply Hfire'.
Qed.

Corollary N1_firing_implies_minimal_N1_firing : forall (ac : ActiveCircuit) (t : nat),
  firing (get_neuron_after ac 1 t) = true ->
  exists k, (k <= t)%nat /\ CI_first_fire_of_N1_at ac k.
Proof.
  intros ac t H. apply neuron_firing_implies_minimal_firing in H as [k [Hk [Hfire Hfire']]].
  exists k. split. apply Hk. unfold CI_first_fire_of_N1_at. split; [| apply Hfire].
  unfold CI_N1_doesnt_fire_before. apply Hfire'.
Qed.



(* Next, we use the general result to show that, if some neuron fired, then there
   is a least time at which some neuron fired. *)

Proposition any_firing_implies_minimal_firing : forall (ac : ActiveCircuit) (t : nat),
  (firing (get_neuron_after ac 0 t) = true \/
   firing (get_neuron_after ac 1 t) = true) ->
  exists k, (k <= t)%nat
    /\ (firing (get_neuron_after ac 0 k) = true \/
        firing (get_neuron_after ac 1 k) = true)
    /\ CI_N0_doesnt_fire_before ac k
    /\ CI_N1_doesnt_fire_before ac k.
Proof.
  intros ac t Hfire.
  remember (fun n => firing (get_neuron_after ac 0 n)
                  || firing (get_neuron_after ac 1 n)) as P.
  assert (HP : P t = true). { rewrite HeqP. rewrite orb_true_iff. apply Hfire. }
  specialize (exists_least_nat t HP) as Hleast.
  destruct Hleast as [m [Hm [HPtrue HPfalse]]].
  exists m. split. apply Hm. split; [| split].
  - rewrite HeqP in HPtrue. rewrite orb_true_iff in HPtrue. apply HPtrue.
  - unfold CI_N0_doesnt_fire_before. intros k Hk. rewrite HeqP in HPfalse.
    specialize (HPfalse k Hk). rewrite orb_false_iff in HPfalse. apply HPfalse.
  - unfold CI_N1_doesnt_fire_before. intros k Hk. rewrite HeqP in HPfalse.
    specialize (HPfalse k Hk). rewrite orb_false_iff in HPfalse. apply HPfalse.
Qed.

(* In particular, if some neuron fired, then there is a time at which one (or both)
   of the neurons fired first. *)

Proposition CI_firing_implies_first_firing : forall (ac : ActiveCircuit) (t : nat),
  (firing (get_neuron_after ac 0 t) = true \/
   firing (get_neuron_after ac 1 t) = true) ->
  exists k, (k <= t)%nat /\
    (CI_N0_fires_first_at ac k
     \/ CI_N1_fires_first_at ac k
     \/ CI_N0N1_fire_first_at ac k).
Proof.
  (* Apply the previous result. *)
  intros ac t Hfire.
  apply any_firing_implies_minimal_firing in Hfire as [k [Hk [Hfire [Hnofire0 Hnofire1]]]].
  exists k. split. apply Hk.

  (* Split into cases depending on which neuron fires. *)
  destruct Hfire as [Hfire0 | Hfire1].
  - (* N0 fires. Determine whether N1 fires. *)
    destruct (firing (get_neuron_after ac 1 k)) eqn:Hfire1.
    + (* Both neurons fire. *)
      right. right. unfold CI_N0N1_fire_first_at. split; [| split; [| split]]; trivial.
    + (* N0 fires alone. *)
      left. unfold CI_N0_fires_first_at. split. apply Hnofire0. split; [| apply Hfire0].
      rewrite CI_N1_doesnt_fire_within_equiv. rewrite CI_N1_doesnt_fire_before_S.
      split; trivial.
  - (* N1 fires. Determine whether N0 fires. *)
    destruct (firing (get_neuron_after ac 0 k)) eqn:Hfire0.
    + (* Both neurons fire. *)
      right. right. unfold CI_N0N1_fire_first_at. split; [| split; [| split]]; trivial.
    + (* N1 fires alone. *)
      right. left. unfold CI_N1_fires_first_at.
      split; [| split; [apply Hnofire1 | apply Hfire1]].
      rewrite CI_N0_doesnt_fire_within_equiv. rewrite CI_N0_doesnt_fire_before_S.
      split; trivial.
Qed.

Corollary N0_firing_implies_first_firing : forall (ac : ActiveCircuit) (t : nat),
  firing (get_neuron_after ac 0 t) = true ->
  exists k, (k <= t)%nat /\
    (CI_N0_fires_first_at ac k
     \/ CI_N1_fires_first_at ac k
     \/ CI_N0N1_fire_first_at ac k).
Proof. intros ac t H. apply CI_firing_implies_first_firing. left. apply H. Qed.

Corollary N1_firing_implies_first_firing : forall (ac : ActiveCircuit) (t : nat),
  firing (get_neuron_after ac 1 t) = true ->
  exists k, (k <= t)%nat /\
    (CI_N0_fires_first_at ac k
     \/ CI_N1_fires_first_at ac k
     \/ CI_N0N1_fire_first_at ac k).
Proof. intros ac t H. apply CI_firing_implies_first_firing. right. apply H. Qed.











(** ---------------------------------------- **)
(** PART 3 - BASIC RESULTS ABOUT CI CIRCUITS **)
(** ---------------------------------------- **)



(** SECTION 3.1 - Single step advancements **)

(* In this section, we establish formulas for all the different cases of N0 and N1 firing.
   To do so, we use the tactic below.
   We show how the proof works in the first case, and omit comments for the rest. *)

Ltac curpot_get_neuron_advance_AC Hlen HnbrSuppl Hfire0 Hfire1 Hsuppl :=
  rewrite AC_get_neuron_advance_circ;
      [| rewrite Hlen; lia];
  rewrite Hlen; rewrite HnbrSuppl; simpl;
  unfold NextPotential; unfold potential;
  unfold AC_output_map; unfold NC_output_map;
    repeat rewrite Hlen;
    repeat rewrite Hfire0;
    repeat rewrite Hfire1;
    repeat rewrite Hsuppl;
    simpl.



(* Suppose neither N0 nor N1 fired. *)

Theorem CI_1step_curpot_FF : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
    let N0 := (get_neuron ac 0) in
    let N1 := (get_neuron ac 1) in
    let N0' := (get_neuron (advance_circ ac) 0) in
    let N1' := (get_neuron (advance_circ ac) 1) in
    firing N0 = false ->
    firing N1 = false ->
    (CurPot N0' == CurPot N0 + Weights N0 2 /\
     CurPot N1' == CurPot N1 + Weights N1 3).
Proof.
  intros ac HCI Hfiring Hleak N0 N1 N0' N1' Hfire0 Hfire1.
  (* Put the hypotheses into a more useful form. *)
  unpack_HCI. unpack_CI_Hleak. unfold N0, N1, N0', N1' in *.
  apply next_suppl_inputs_always_firing in Hfiring.
  (* Handle N0' and N1' separately. *) split.
  - (* Use the personalized tactic to simplify the CurPot expression. *)
    curpot_get_neuron_advance_AC TwoNeuronCI TwoSupplementCI Hfire0 Hfire1 Hfiring.
    (* Apply the hypotheses about weights and leak factors, and use basic arithmetic. *)
    rewrite Hleak0. rewrite Hw03. field.
  - (* Do it again for N1'. *)
    curpot_get_neuron_advance_AC TwoNeuronCI TwoSupplementCI Hfire0 Hfire1 Hfiring.
    rewrite Hleak1. rewrite Hw12. field.
Qed.



(* Suppose N0 fired and N1 didn't. *)

Theorem CI_1step_curpot_TF : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
    let N0 := (get_neuron ac 0) in
    let N1 := (get_neuron ac 1) in
    let N0' := (get_neuron (advance_circ ac) 0) in
    let N1' := (get_neuron (advance_circ ac) 1) in
    firing N0 = true ->
    firing N1 = false ->
    (CurPot N0' == Weights N0 2 /\
     CurPot N1' == CurPot N1 + Weights N1 3 + Weights N1 0).
Proof.
  intros ac HCI Hfiring Hleak N0 N1 N0' N1' Hfire0 Hfire1.
  unpack_HCI. unpack_CI_Hleak. unfold N0, N1, N0', N1' in *.
  apply next_suppl_inputs_always_firing in Hfiring. split.
  - curpot_get_neuron_advance_AC TwoNeuronCI TwoSupplementCI Hfire0 Hfire1 Hfiring.
    rewrite Hw03. rewrite Hw00. field.
  - curpot_get_neuron_advance_AC TwoNeuronCI TwoSupplementCI Hfire0 Hfire1 Hfiring.
    rewrite Hleak1. rewrite Hw12. field.
Qed.

Corollary CI_fire_to_N0_reset : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (firing (get_neuron ac 0) = true) ->
  (firing (get_neuron ac 1) = false) ->
  (CI_N0_reset_state (advance_circ ac)).
Proof.
  intros ac HCI Hfiring Hleak Hfire0 Hfire1. unfold CI_N0_reset_state.
  specialize (CI_1step_curpot_TF ac HCI Hfiring Hleak Hfire0 Hfire1) as [H _].
  rewrite H. rewrite <- advance_circ_n_1. fold (get_neuron_after ac 0 1).
  rewrite advance_circ_weights. apply Qeq_refl.
Qed.





(* Suppose N1 fired and N0 didn't. *)

Theorem CI_1step_curpot_FT : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
    let N0 := (get_neuron ac 0) in
    let N1 := (get_neuron ac 1) in
    let N0' := (get_neuron (advance_circ ac) 0) in
    let N1' := (get_neuron (advance_circ ac) 1) in
    firing N0 = false ->
    firing N1 = true ->
    (CurPot N0' == CurPot N0 + Weights N0 2 + Weights N0 1 /\
     CurPot N1' == Weights N1 3).
Proof.
  intros ac HCI Hfiring Hleak N0 N1 N0' N1' Hfire0 Hfire1.
  unpack_HCI. unpack_CI_Hleak. unfold N0, N1, N0', N1' in *.
  apply next_suppl_inputs_always_firing in Hfiring. split.
  - curpot_get_neuron_advance_AC TwoNeuronCI TwoSupplementCI Hfire0 Hfire1 Hfiring.
    rewrite Hleak0. rewrite Hw03. field.
  - curpot_get_neuron_advance_AC TwoNeuronCI TwoSupplementCI Hfire0 Hfire1 Hfiring.
    rewrite Hw12. rewrite Hw11. field.
Qed.

Corollary CI_fire_to_N1_reset : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (firing (get_neuron ac 0) = false) ->
  (firing (get_neuron ac 1) = true) ->
  (CI_N1_reset_state (advance_circ ac)).
Proof.
  intros ac HCI Hfiring Hleak Hfire0 Hfire1. unfold CI_N1_reset_state.
  specialize (CI_1step_curpot_FT ac HCI Hfiring Hleak Hfire0 Hfire1) as [_ H].
  rewrite H. rewrite <- advance_circ_n_1. fold (get_neuron_after ac 1 1).
  rewrite advance_circ_weights. apply Qeq_refl.
Qed.





(* Suppose N0 and N1 both fired. *)

Theorem CI_1step_curpot_TT : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
    let N0 := (get_neuron ac 0) in
    let N1 := (get_neuron ac 1) in
    let N0' := (get_neuron (advance_circ ac) 0) in
    let N1' := (get_neuron (advance_circ ac) 1) in
    firing N0 = true ->
    firing N1 = true ->
    (CurPot N0' == Weights N0 2 + Weights N0 1 /\
     CurPot N1' == Weights N1 3 + Weights N1 0).
Proof.
  intros ac HCI Hfiring Hleak N0 N1 N0' N1' Hfire0 Hfire1.
  unpack_HCI. unpack_CI_Hleak. unfold N0, N1, N0', N1' in *.
  apply next_suppl_inputs_always_firing in Hfiring. split.
  - curpot_get_neuron_advance_AC TwoNeuronCI TwoSupplementCI Hfire0 Hfire1 Hfiring.
    rewrite Hw00. rewrite Hw03. field.
  - curpot_get_neuron_advance_AC TwoNeuronCI TwoSupplementCI Hfire0 Hfire1 Hfiring.
    rewrite Hw12. rewrite Hw11. field.
Qed.

Corollary CI_both_fire_to_total_reset : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (firing (get_neuron ac 0) = true) ->
  (firing (get_neuron ac 1) = true) ->
  (CI_total_reset_state (advance_circ ac)).
Proof.
  intros ac HCI Hfiring Hleak Hfire0 Hfire1.
  specialize (CI_1step_curpot_TT ac HCI Hfiring Hleak Hfire0 Hfire1) as Hcurpot.
  unfold CI_total_reset_state. rewrite <- advance_circ_n_1.
  fold (get_neuron_after ac 0 1). fold (get_neuron_after ac 1 1).
  repeat rewrite advance_circ_weights. unfold get_neuron_after.
  rewrite advance_circ_n_1. apply Hcurpot.
Qed.







(** SECTION 3.2 - Moving forward several steps without firing **)

(* The next proposition shows that, as long as neither neuron fires, the current
   potential increases predictably. *)

Proposition CI_no_firing_n_curpot_increase : forall (ac : ActiveCircuit) (t : nat),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
    let N0 := (get_neuron ac 0) in
    let N1 := (get_neuron ac 1) in
    let N0aftern := (get_neuron_after ac 0 t) in
    let N1aftern := (get_neuron_after ac 1 t) in
    CI_N0_doesnt_fire_before ac t ->
    CI_N1_doesnt_fire_before ac t ->
       (CurPot N0aftern == CurPot N0 + (nat_mult_Q t (Weights N0 2))
     /\ CurPot N1aftern == CurPot N1 + (nat_mult_Q t (Weights N1 3))).
Proof.
  (* Go by induction on t. *)
  intros ac t HCI Hfiring Hleak. induction t as [| t IH].
  (* The base case is trivial. *)
  - unfold get_neuron_after. simpl. intros _ _. split; field.
  (* Inductive step: start by simplifying. *)
  - simplify_top_let_in IH. simplify_top_let_in IH. unfold_all_let. intros Hfire0 Hfire1.
    unfold_all_let_in IH. apply CI_N0_doesnt_fire_before_S in Hfire0 as [Hfire0' Hfire0].
    apply CI_N1_doesnt_fire_before_S in Hfire1 as [Hfire1' Hfire1].
    specialize (IH Hfire0 Hfire1). destruct IH as [IH0 IH1].
    (* Replace the expressions in the result using IH. *)
    simpl. assert (Harith : forall a b c, a+(b+c) == (a+c)+b). { intros a b c. field. }
    repeat rewrite Harith. rewrite <- IH0. rewrite <- IH1.
    (* Change everything to ac' = advance_circ_n ac t. *)
    clear Harith Hfire0 Hfire1 IH0 IH1. unfold N0, N1 in *. clear N0 N1.
    repeat rewrite <- (advance_circ_weights ac _ t).
    unfold get_neuron_after in *. rewrite advance_circ_n_rec.
    apply (advance_circ_CI _ t) in HCI.
    apply (advance_circ_always_firing _ t) in Hfiring.
    apply (advance_circ_no_leakage _ t) in Hleak.
    remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.
    (* Apply the single step formula. *)
    apply CI_1step_curpot_FF; trivial.
Qed.



(* As a corollary, we find that eventually, a neuron must fire. *)

Proposition CI_eventually_neuron_fires_weak : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  exists (t : nat), firing (get_neuron_after ac 0 t) = true \/
                    firing (get_neuron_after ac 1 t) = true.
Proof.
  intros ac HCI Hfiring Hleak.
  (* We will assume that no neuron has fired for long enough that N0 accumulates
     too much charge. First, determine what 'long enough' is. *)
  unpack_HCI. clear TwoSupplementCI TwoNeuronCI Hw10 Hw11 Hw12 Hw13.
  set (get_neuron ac 0) as N0. fold N0 in Hw00, Hw01, Hw02, Hw03.
  set ((Tau N0 - CurPot N0)/(Weights N0 2)) as q.
  specialize (ceiling_nat_greater q) as Hineq.
  remember (ceiling_nat q) as K. clear HeqK. unfold q in Hineq. clear q.
  Qle_mult (Weights N0 2) in Hineq. Qsimpl in Hineq.
  Qle_add (CurPot N0) in Hineq. Qsimpl in Hineq. rewrite Qplus_comm in Hineq.
  clear Hw03 Hw03 Hw01 Hw00.

  (* Now, split into cases depending on whether a neuron fires in the next K steps. *)
  destruct (CI_N0_fires_before_or_not ac K) as [Hfire0 | Hfire0].
  - (* If N0 fires before time K, we're done. *)
    unfold CI_N0_fires_before in Hfire0. destruct Hfire0 as [t [_ Hfire0]].
    exists t. left. apply Hfire0.
  - (* If N0 doesn't fire, check N1. *)
    destruct (CI_N1_fires_before_or_not ac K) as [Hfire1 | Hfire1].
    + (* If N1 fires before time K, we're done. *)
      unfold CI_N1_fires_before in Hfire1. destruct Hfire1 as [t [_ Hfire1]].
      exists t. right. apply Hfire1.

    + (* Neither neuron fires in the next K steps. So, apply the current potential formula. *)
      specialize (CI_no_firing_n_curpot_increase
        ac K HCI Hfiring Hleak Hfire0 Hfire1) as [Hcurpot0 _].
      (* N0 must fire: its current potential is too high. *)
      exists K. left. rewrite firing_curpot_true. rewrite advance_circ_tau.
      rewrite Hcurpot0. rewrite nat_mult_Q_equiv. apply Hineq.
Qed.

(* The above corollary can be refined to obtain the time at which a neuron first fired. *)

Corollary CI_eventually_neuron_fires : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
    exists (t : nat),
    CI_N0_fires_first_at ac t \/
    CI_N1_fires_first_at ac t \/
    CI_N0N1_fire_first_at ac t.
Proof.
  intros ac HCI Hfiring Hleak.
  specialize (CI_eventually_neuron_fires_weak ac HCI Hfiring Hleak) as [t Hfire].
  apply CI_firing_implies_first_firing in Hfire. destruct Hfire as [k [_ Hfire']].
  exists k. apply Hfire'.
Qed.







(** SECTION 3.3 - Bounding the current potential after a number of steps **)

(* In this section, we obtain an upper bound on how much current potential a neuron
   can accumulate after a given number of steps. *)



(* We start with an easy remark. *)

Remark curpot_positive_when_firing : forall (N : Neuron),
  (firing N = true) -> (CurPot N > 0).
Proof.
  intros N Hfired. rewrite firing_curpot_true in Hfired.
  apply (Qlt_le_trans _ (Tau N)). apply PosTau. apply Hfired.
Qed.



(* Inequality on current potential after one step. *)

Theorem CI_N0_curpot_ineq_single : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := (get_neuron ac 0) in
  let N0' := (get_neuron (advance_circ ac) 0) in
  CurPot N0' <= CurPot N0 + Weights N0 2.
Proof.
  intros ac HCI Hfiring Hleak. unfold_all_let.
  (* Unpack the hypotheses. *)
  apply next_suppl_inputs_always_firing in Hfiring as Hfiring'.
  unpack_HCI. unpack_CI_Hleak.
  (* Go by cases on whether N0 or N1 fires. *)
  destruct (firing (get_neuron ac 0)) eqn:N0fired;
  destruct (firing (get_neuron ac 1)) eqn:N1fired;
  (* In some cases, we will need to note that the current potential is positive. *)
  try specialize (curpot_positive_when_firing (get_neuron ac 0) N0fired) as Hcurpot0;
  try specialize (curpot_positive_when_firing (get_neuron ac 1) N1fired) as Hcurpot1;
  (* Then, apply the tactic to simplify the current potential. *)
  try (curpot_get_neuron_advance_AC
    TwoNeuronCI TwoSupplementCI N0fired N1fired Hfiring');
  (* At this point, we'll be able to solve with lra, perhaps with a bit of help. *)
  try lra; try (rewrite Hleak0; lra); try (rewrite Hleak1; lra).
Qed.

Theorem CI_N1_curpot_ineq_single : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N1 := (get_neuron ac 1) in
  let N1' := (get_neuron (advance_circ ac) 1) in
  CurPot N1' <= CurPot N1 + Weights N1 3.
Proof.
  intros ac HCI Hfiring Hleak. unfold_all_let.
  (* Unpack the hypotheses. *)
  apply next_suppl_inputs_always_firing in Hfiring as Hfiring'.
  unpack_HCI. unpack_CI_Hleak.
  (* Go by cases on whether N0 or N1 fires. *)
  destruct (firing (get_neuron ac 0)) eqn:N0fired;
  destruct (firing (get_neuron ac 1)) eqn:N1fired;
  (* In some cases, we will need to note that the current potential is positive. *)
  try specialize (curpot_positive_when_firing (get_neuron ac 0) N0fired) as Hcurpot0;
  try specialize (curpot_positive_when_firing (get_neuron ac 1) N1fired) as Hcurpot1;
  (* Then, apply the tactic to simplify the current potential. *)
  try (curpot_get_neuron_advance_AC
    TwoNeuronCI TwoSupplementCI N0fired N1fired Hfiring');
  (* At this point, we'll be able to solve with lra, perhaps with a bit of help. *)
  try lra; try (rewrite Hleak0; lra); try (rewrite Hleak1; lra).
Qed.



(* Inequality on current potential after multiple steps *)

Corollary CI_N0_curpot_ineq_mn : forall (ac : ActiveCircuit) (m n : nat),
  (ContraInhib (TheCircuit ac)) ->
  (inputs_always_firing ac) ->
  (no_leakage (TheCircuit ac)) ->
  let N0 := (get_neuron (advance_circ_n ac m) 0) in
  let N0' := (get_neuron (advance_circ_n ac (n+m)) 0) in
  CurPot N0' <= CurPot N0 + nat_mult_Q n (Weights N0 2).
Proof.
  intros ac m n HCI Hfiring Hleak. induction n as [| n IH].
  - (* Base case. *)
    simpl. lra.
  - (* Inductive step. *)
    intros N0 N0plusSn.
    remember (get_neuron (advance_circ_n ac (n+m)) 0) as N0plusn.

    (* Apply transitivity. The first half will be using the previous result,
       and the second half is using the induction hypothesis. *)
    apply (Qle_trans _ (CurPot N0plusn + Weights N0 2)).
    + (* Replace ac with ac' = (advance_circ_n ac m+n)... *)
      clear IH. apply (advance_circ_CI _ (n+m)) in HCI.
      apply (advance_circ_always_firing _ (n+m)) in Hfiring.
      apply (advance_circ_no_leakage _ (n+m)) in Hleak.
      unfold N0. rewrite <- (advance_circ_weights _ 0 n).
      unfold get_neuron_after. rewrite <- advance_circ_n_plus.
      unfold N0plusSn. rewrite HeqN0plusn. rewrite Nat.add_succ_l.
      rewrite advance_circ_n_rec.
      remember (advance_circ_n ac (n+m)) as ac'.
      clear N0plusSn HeqN0plusn N0plusn N0 Heqac' ac.
      (* ...and apply the previous result. *)
      apply CI_N0_curpot_ineq_single; trivial.

    + (* Use the induction hypothesis. *)
      simpl. assert (HQ : forall a b c d, (a <= c+d) -> (a+b <= c+(b+d))).
      { intros a b c d H. lra. } apply HQ. apply IH.
Qed.

Corollary CI_N1_curpot_ineq_mn : forall (ac : ActiveCircuit) (m n : nat),
  (ContraInhib (TheCircuit ac)) ->
  (inputs_always_firing ac) ->
  (no_leakage (TheCircuit ac)) ->
  let N1 := (get_neuron (advance_circ_n ac m) 1) in
  let N1' := (get_neuron (advance_circ_n ac (n+m)) 1) in
  CurPot N1' <= CurPot N1 + nat_mult_Q n (Weights N1 3).
Proof.
  intros ac m n HCI Hfiring Hleak. induction n as [| n IH].
  - (* Base case. *)
    simpl. lra.
  - (* Inductive step. *)
    intros N1 N1plusSn.
    remember (get_neuron (advance_circ_n ac (n+m)) 1) as N1plusn.

    (* Apply transitivity. The first half will be using the previous result,
       and the second half is using the induction hypothesis. *)
    apply (Qle_trans _ (CurPot N1plusn + Weights N1 3)).
    + (* Replace ac with ac' = (advance_circ_n ac m+n)... *)
      clear IH. apply (advance_circ_CI _ (n+m)) in HCI.
      apply (advance_circ_always_firing _ (n+m)) in Hfiring.
      apply (advance_circ_no_leakage _ (n+m)) in Hleak.
      unfold N1. rewrite <- (advance_circ_weights _ 1 n).
      unfold get_neuron_after. rewrite <- advance_circ_n_plus.
      unfold N1plusSn. rewrite HeqN1plusn. rewrite Nat.add_succ_l.
      rewrite advance_circ_n_rec.
      remember (advance_circ_n ac (n+m)) as ac'.
      clear N1plusSn HeqN1plusn N1plusn N1 Heqac' ac.
      (* ...and apply the previous result. *)
      apply CI_N1_curpot_ineq_single; trivial.

    + (* Use the induction hypothesis. *)
      simpl. assert (HQ : forall a b c d, (a <= c+d) -> (a+b <= c+(b+d))).
      { intros a b c d H. lra. } apply HQ. apply IH.
Qed.



(* Now, we'll specialize the above corollaries to use them more easily. *)

Corollary CI_N0_curpot_ineq : forall (ac : ActiveCircuit) (t : nat),
  (ContraInhib (TheCircuit ac)) ->
  (inputs_always_firing ac) ->
  (no_leakage (TheCircuit ac)) ->
    CurPot (get_neuron_after ac 0 t)
    <= CurPot (get_neuron ac 0) + nat_mult_Q t (Weights (get_neuron ac 0) 2).
Proof.
  intros ac t HCI Hfiring Hleak.
  specialize (CI_N0_curpot_ineq_mn ac 0 t HCI Hfiring Hleak) as H.
  rewrite Nat.add_comm in H. simpl in H. apply H.
Qed.

Corollary CI_N1_curpot_ineq : forall (ac : ActiveCircuit) (t : nat),
  (ContraInhib (TheCircuit ac)) ->
  (inputs_always_firing ac) ->
  (no_leakage (TheCircuit ac)) ->
    CurPot (get_neuron_after ac 1 t)
    <= CurPot (get_neuron ac 1) + nat_mult_Q t (Weights (get_neuron ac 1) 3).
Proof.
  intros ac t HCI Hfiring Hleak.
  specialize (CI_N1_curpot_ineq_mn ac 0 t HCI Hfiring Hleak) as H.
  rewrite Nat.add_comm in H. simpl in H. apply H.
Qed.







(** SECTION 3.4 - Using an inequality to show that a neuron doesn't fire **)

Theorem CI_ineq_to_show_not_firing_N0 : forall (ac : ActiveCircuit) (t : nat),
  (ContraInhib (TheCircuit ac)) ->
  (inputs_always_firing ac) ->
  (no_leakage (TheCircuit ac)) ->
    let N0 := (get_neuron ac 0) in
    (CurPot N0 + nat_mult_Q t (Weights N0 2) < Tau N0) ->
    (firing (get_neuron_after ac 0 t) = false).
Proof.
  intros ac t HCI Hfiring Hleak N0 Hcurpot. unfold N0 in *; clear N0.
  (* Combine the hypothesis with the inequality from the previous result. *)
  specialize (CI_N0_curpot_ineq ac t HCI Hfiring Hleak) as Hcurpot'.
  specialize (Qle_lt_trans _ _ _ Hcurpot' Hcurpot) as Hcurpot''. clear Hcurpot Hcurpot'.
  (* Apply curpot definition of firing *)
  rewrite firing_curpot_false. rewrite advance_circ_tau. apply Hcurpot''.
Qed.

Theorem CI_ineq_to_show_not_firing_N1 : forall (ac : ActiveCircuit) (t : nat),
  (ContraInhib (TheCircuit ac)) ->
  (inputs_always_firing ac) ->
  (no_leakage (TheCircuit ac)) ->
    let N1 := (get_neuron ac 1) in
    (CurPot N1 + nat_mult_Q t (Weights N1 3) < Tau N1) ->
    (firing (get_neuron_after ac 1 t) = false).
Proof.
  intros ac t HCI Hfiring Hleak N1 Hcurpot. unfold N1 in *; clear N1.
  (* Combine the hypothesis with the inequality from the previous result. *)
  specialize (CI_N1_curpot_ineq ac t HCI Hfiring Hleak) as Hcurpot'.
  specialize (Qle_lt_trans _ _ _ Hcurpot' Hcurpot) as Hcurpot''. clear Hcurpot Hcurpot'.
  (* Apply curpot definition of firing *)
  rewrite firing_curpot_false. rewrite advance_circ_tau. apply Hcurpot''.
Qed.











(** ---------------------- **)
(** PART 4 - FIRING CYCLES **)
(** ---------------------- **)



(** SECTION 4.1 - Basic firing cycle behavior **)

(* We first show the options from an N0 (resp. N1) reset state. *)

(* In this lemma, K represents K0-. *)

Lemma CI_N0_reset_state_options : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N0_reset_to_firing ac in
  (* Suppose we are in an N0 reset state. *)
  (CI_N0_reset_state ac) ->
  (* If N1 doesn't fire within the next K timesteps, then N0 fires alone after
     exactly K timesteps. *)
  (CI_N1_doesnt_fire_within ac K) ->
  CI_N0_fires_first_at ac K.
Proof.
  intros ac HCI Hfiring Hleak N0 N1 K Hreset HN1fire.
  (* We must show that N0 fires next after K timesteps. There are two steps to this. *)
  (* Step 1: We need to show that N0 doesn't fire at time t for each t<K. *)
  assert (HN0fire : CI_N0_doesnt_fire_before ac K).
  {
    unfold CI_N0_doesnt_fire_before. intros t Ht.
    (* To do so, we use a previous result and the fact that N0 just reset. *)
    apply (CI_ineq_to_show_not_firing_N0 ac t HCI Hfiring Hleak).
    unfold CI_N0_reset_state in Hreset. rewrite Hreset.
    (* This inequality holds directly by definition of K. *)
    apply CI_N0_reset_to_firing_lt; trivial.
  } split. apply HN0fire. split. apply HN1fire.

  (* Step 2: After K steps, N0 does fire. *)
  (* Use what we have so far to get a formula for the current potential of N0. *)
  apply CI_N1_doesnt_fire_within_implies_before in HN1fire.
  specialize (CI_no_firing_n_curpot_increase ac K HCI Hfiring Hleak HN0fire HN1fire)
    as [Hcurpot0 _].
  (* Show that we have enough current potential to fire, given that we started from
     an N0 reset state. *)
  rewrite firing_curpot_true. rewrite Hcurpot0.
  rewrite advance_circ_tau. unfold CI_N0_reset_state in Hreset. rewrite Hreset.
  fold N0. clear Hreset HN0fire HN1fire Hcurpot0 N1.
  (* We now just appeal to the definition of K. *)
  apply CI_N0_reset_to_firing_ge; trivial.
Qed.

(* In this lemma, K represents K1-. *)

Lemma CI_N1_reset_state_options : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N1_reset_to_firing ac in
  (* Suppose we are in an N1 reset state. *)
  (CI_N1_reset_state ac) ->
  (* If N0 doesn't fire within the next K timesteps, then N1 fires alone after
     exactly K timesteps. *)
  (CI_N0_doesnt_fire_within ac K) ->
  CI_N1_fires_first_at ac K.
Proof.
  intros ac HCI Hfiring Hleak N0 N1 K Hreset HN0fire.
  (* We must show that N1 fires next after K timesteps. There are two steps to this. *)
  (* Step 1: We need to show that N1 doesn't fire at time t for each t<K. *)
  assert (HN1fire : CI_N1_doesnt_fire_before ac K).
  {
    unfold CI_N1_doesnt_fire_before. intros t Ht.
    (* To do so, we use a previous result and the fact that N1 just reset. *)
    apply (CI_ineq_to_show_not_firing_N1 ac t HCI Hfiring Hleak).
    unfold CI_N1_reset_state in Hreset. rewrite Hreset.
    (* This inequality holds directly by definition of K. *)
    apply CI_N1_reset_to_firing_lt; trivial.
  } split. apply HN0fire. split. apply HN1fire.

  (* Step 2: After K steps, N1 does fire. *)
  (* Use what we have so far to get a formula for the current potential of N1. *)
  apply CI_N0_doesnt_fire_within_implies_before in HN0fire.
  specialize (CI_no_firing_n_curpot_increase ac K HCI Hfiring Hleak HN0fire HN1fire)
    as [_ Hcurpot1].
  (* Show that we have enough current potential to fire, given that we started from
     an N1 reset state. *)
  rewrite firing_curpot_true. rewrite Hcurpot1.
  rewrite advance_circ_tau. unfold CI_N1_reset_state in Hreset. rewrite Hreset.
  fold N1. clear Hreset HN0fire HN1fire Hcurpot1 N0.
  (* We now just appeal to the definition of K. *)
  apply CI_N1_reset_to_firing_ge; trivial.
Qed.



(* Now, we show the options from the time when a neuron fires. *)

(* In this lemma, K represents K0. *)

Lemma CI_N0_cycle : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N0_cycle_length ac in
  (* Suppose N0 just fired alone. *)
  (firing N0 = true) ->
  (firing N1 = false) ->
  (* Suppose N1 doesn't fire within the next K timesteps. *)
  CI_N1_doesnt_fire_within ac K ->
  (* Then N0 fires alone after exactly K timesteps, and the current potential
     of N1 changes predictably. *)
  (CI_N0_fires_next_at ac K /\
   CurPot (get_neuron_after ac 1 K) ==
   CurPot N1 + CI_N1_curpot_change_during_N0_cycle ac).
Proof.
  intros ac HCI Hfiring Hleak N0 N1 K Hfire0 Hfire1 HN1fire.
  (* Our strategy is to move forward one timestep, where we'll be in a reset state,
     and then apply the previous result. So, we start by replacing K with
     CI_N0_reset_to_firing. *)
  unfold CI_N1_curpot_change_during_N0_cycle. fold N1.
  unfold K in *. clear K. rewrite CI_N0_cycle_length_S in *; try trivial.
  remember (CI_N0_reset_to_firing ac) as K.
  (* Adjust the conclusion accordingly. *)
  rewrite <- nat_mult_Q_equiv. simpl.

  (* Next, since N0 fires alone, we conclude that, after 1 step, we're in an N0 reset
     state, and the current potential of N1 has changed.
     We can insert the new current potential of N1 in the conclusion. *)
  specialize (CI_fire_to_N0_reset ac HCI Hfiring Hleak Hfire0 Hfire1) as Hreset.
  specialize (CI_1step_curpot_TF ac HCI Hfiring Hleak Hfire0 Hfire1) as [_ Hcurpot1].
  fold N1 in Hcurpot1.
  assert (Harith : forall a b c d, a+(b+c+d) == (a+b+d)+c). { intros a b c d. field. }
  rewrite Harith. clear Harith. rewrite <- Hcurpot1. clear Hcurpot1 Hfire0 Hfire1.

  (* Now, move the circuit forward one timestep. *)
  apply (advance_circ_CI _ 1) in HCI.
  apply (advance_circ_always_firing _ 1) in Hfiring.
  apply (advance_circ_no_leakage _ 1) in Hleak.
  rewrite <- (CI_N0_reset_to_firing_invariant _ 1) in HeqK.
  apply CI_N1_doesnt_fire_within_S_advance in HN1fire.
  rewrite CI_N0_fires_next_at_S_equiv. rewrite <- get_neuron_after_advance.
  unfold N1. rewrite <- (advance_circ_weights _ _ 1).
  rewrite <- get_neuron_after_advance. rewrite advance_circ_weights.
  rewrite advance_circ_n_1 in *. remember (advance_circ ac) as ac'.
  clear N1 N0 Heqac' ac.

  (* We can now apply the previous lemma to conclude that N0 fires after K steps. *)
  rewrite HeqK in HN1fire.
  specialize (CI_N0_reset_state_options ac' HCI Hfiring Hleak Hreset HN1fire) as HN0fire.
  rewrite <- HeqK in *.
  (* We now attack the conclusions. *)
  split. apply HN0fire.
  (* Since the neurons don't fire for K steps, we can use the current potential formula. *)
  apply CI_N1_doesnt_fire_within_implies_before in HN1fire. destruct HN0fire as [HN0fire _].
  specialize (CI_no_firing_n_curpot_increase ac' K HCI Hfiring Hleak HN0fire HN1fire)
      as [_ Hcurpot1K]. apply Hcurpot1K.
Qed.

(* In this lemma, K represents K1. *)

Lemma CI_N1_cycle : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N1_cycle_length ac in
  (* Suppose N1 just fired alone. *)
  (firing N0 = false) ->
  (firing N1 = true) ->
  (* Suppose N0 doesn't fire within the next K timesteps. *)
  CI_N0_doesnt_fire_within ac K ->
  (* Then N1 fires alone after exactly K timesteps, and the current potential
     of N0 changes predictably. *)
  (CI_N1_fires_next_at ac K /\
   CurPot (get_neuron_after ac 0 K) ==
   CurPot N0 + CI_N0_curpot_change_during_N1_cycle ac).
Proof.
  intros ac HCI Hfiring Hleak N0 N1 K Hfire0 Hfire1 HN0fire.
  (* Our strategy is to move forward one timestep, where we'll be in a reset state,
     and then apply the previous result. So, we start by replacing K with
     CI_N1_reset_to_firing. *)
  unfold CI_N0_curpot_change_during_N1_cycle. fold N0.
  unfold K in *. clear K. rewrite CI_N1_cycle_length_S in *; try trivial.
  remember (CI_N1_reset_to_firing ac) as K.
  (* Adjust the conclusion accordingly. *)
  rewrite <- nat_mult_Q_equiv. simpl.

  (* Next, since N1 fires alone, we conclude that, after 1 step, we're in an N1 reset
     state, and the current potential of N0 has changed.
     We can insert the new current potential of N0 in the conclusion. *)
  specialize (CI_fire_to_N1_reset ac HCI Hfiring Hleak Hfire0 Hfire1) as Hreset.
  specialize (CI_1step_curpot_FT ac HCI Hfiring Hleak Hfire0 Hfire1) as [Hcurpot0 _].
  fold N0 in Hcurpot0.
  assert (Harith : forall a b c d, a+(b+c+d) == (a+b+d)+c). { intros a b c d. field. }
  rewrite Harith. clear Harith. rewrite <- Hcurpot0. clear Hcurpot0 Hfire0 Hfire1.

  (* Now, move the circuit forward one timestep. *)
  apply (advance_circ_CI _ 1) in HCI.
  apply (advance_circ_always_firing _ 1) in Hfiring.
  apply (advance_circ_no_leakage _ 1) in Hleak.
  rewrite <- (CI_N1_reset_to_firing_invariant _ 1) in HeqK.
  apply CI_N0_doesnt_fire_within_S_advance in HN0fire.
  rewrite CI_N1_fires_next_at_S_equiv. rewrite <- get_neuron_after_advance.
  unfold N0. rewrite <- (advance_circ_weights _ _ 1).
  rewrite <- get_neuron_after_advance. rewrite advance_circ_weights.
  rewrite advance_circ_n_1 in *. remember (advance_circ ac) as ac'.
  clear N1 N0 Heqac' ac.

  (* We can now apply the previous lemma to conclude that N1 fires after K steps. *)
  rewrite HeqK in HN0fire.
  specialize (CI_N1_reset_state_options ac' HCI Hfiring Hleak Hreset HN0fire) as HN1fire.
  rewrite <- HeqK in *.
  (* We now attack the conclusions. *)
  split. apply HN1fire.
  (* Since the neurons don't fire for K steps, we can use the current potential formula. *)
  apply CI_N0_doesnt_fire_within_implies_before in HN0fire.
  destruct HN1fire as [_ [HN1fire _]].
  specialize (CI_no_firing_n_curpot_increase ac' K HCI Hfiring Hleak HN0fire HN1fire)
      as [Hcurpot0K _]. apply Hcurpot0K.
Qed.







(** SECTION 4.2 - Firing cycles with positive delta **)

(* The goal of this section is to show what happens during firing cycles where a neuron
   has positive delta. If Delta1 > 0, then as N0 goes through firing cycles, N1
   accumulates charge and eventually fires; if Delta0 > 0, then as N1 goes through
   firing cycles, N0 accumulates charge and eventually fires. *)



(* We first generalize the firing cycles result: as N0 (resp. N1) goes through n
   firing cycles, we see how the current potential of N1 changes. *)

Lemma CI_N0_firing_cycle_repeat_options : forall (ac : ActiveCircuit) (n : nat),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N0_cycle_length ac in
  (* Suppose N0 fires alone. *)
  firing N0 = true ->
  firing N1 = false ->
  (* Suppose N1 doesn't fire within n*K timesteps. *)
  CI_N1_doesnt_fire_within ac (n * K) ->
  (* Then N0 fires alone after exactly n*K timesteps,
     and the current potential of N1 changes predictably. *)
  (firing (get_neuron_after ac 0 (n * K)) = true /\
   firing (get_neuron_after ac 1 (n * K)) = false /\
   CurPot (get_neuron_after ac 1 (n * K)) ==
      CurPot N1 + nat_mult_Q n (nat_mult_Q K (Weights N1 3) + (Weights N1 0))).
Proof.
  intros ac n HCI Hfiring Hleak N0 N1 K Hfire0 Hfire1 HN1fire. induction n as [|n IH].
  (* Base case: we just apply our assumptions. *)
  - unfold get_neuron_after. simpl. fold N0 N1. split. apply Hfire0.
    split. apply Hfire1. field.

  (* Inductive step. *)
  - (* We start by using the backward property of "doesnt fire within" to access
       the IH assumptions. *)
    apply (CI_N1_doesnt_fire_within_backward _ (n*K)) in HN1fire as HN1fire'; [| lia].
    specialize (IH HN1fire') as [IHfire0 [IHfire1 IHcurpot]]. clear HN1fire'.

    (* So, N0 fires alone after n*K timesteps, and we have a formula for the
       current potential of N1.
       Modify the current potential formula in the conclusion by using the IH,
       and move the circuit forward by (n * K) steps. *)
    simpl. assert (Harith : forall a b c d, a+(b+c+d) == (a+d)+b+c).
    { intros a b c d. field. } rewrite Harith. rewrite <- IHcurpot.
    clear Harith IHcurpot Hfire0 Hfire1.
    apply (advance_circ_CI _ (n * K)) in HCI.
    apply (advance_circ_always_firing _ (n * K)) in Hfiring.
    apply (advance_circ_no_leakage _ (n * K)) in Hleak.
    unfold N1. repeat rewrite <- (advance_circ_weights _ _ (n*K)).
    unfold get_neuron_after in *. rewrite advance_circ_n_plus.
    simpl in HN1fire. apply CI_N1_doesnt_fire_within_sum in HN1fire as [_ HN1fire].
    remember (advance_circ_n ac (n * K)) as ac'.
    set (CI_N0_cycle_length ac') as K'.
    assert (HK : K = K'). { unfold K, K'. symmetry.
      rewrite Heqac'. apply CI_N0_cycle_length_invariant. }
    rewrite HK in *. clear N0 N1 HK Heqac' K n ac.

    (* Apply the previous result. *)
    specialize (CI_N0_cycle ac' HCI Hfiring Hleak IHfire0 IHfire1 HN1fire)
      as [HN0fire Hcurpot].
    fold K' in HN0fire. unfold CI_N0_fires_next_at in HN0fire.
    destruct HN0fire as [HN0fire [_ HN0fireK]]. split; [| split].
    + apply HN0fireK.
    + apply HN1fire. lia.
    + unfold CI_N1_curpot_change_during_N0_cycle in Hcurpot. fold K' in Hcurpot.
      rewrite nat_mult_Q_equiv. unfold get_neuron_after in Hcurpot. lra.
Qed.



Lemma CI_N1_firing_cycle_repeat_options : forall (ac : ActiveCircuit) (n : nat),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N1_cycle_length ac in
  (* Suppose N1 fires alone. *)
  firing N0 = false ->
  firing N1 = true ->
  (* Suppose N0 doesn't fire within n*K timesteps. *)
  CI_N0_doesnt_fire_within ac (n * K) ->
  (* Then N1 fires alone after exactly n*K timesteps,
     and the current potential of N0 changes predictably. *)
  (firing (get_neuron_after ac 0 (n * K)) = false /\
   firing (get_neuron_after ac 1 (n * K)) = true /\
   CurPot (get_neuron_after ac 0 (n * K)) ==
      CurPot N0 + nat_mult_Q n (nat_mult_Q K (Weights N0 2) + (Weights N0 1))).
Proof.
  intros ac n HCI Hfiring Hleak N0 N1 K Hfire0 Hfire1 HN0fire. induction n as [|n IH].
  (* Base case: we just apply our assumptions. *)
  - unfold get_neuron_after. simpl. fold N0 N1. split. apply Hfire0.
    split. apply Hfire1. field.

  (* Inductive step. *)
  - (* We start by using the backward property of "doesnt fire within" to access
       the IH assumptions. *)
    apply (CI_N0_doesnt_fire_within_backward _ (n*K)) in HN0fire as HN0fire'; [| lia].
    specialize (IH HN0fire') as [IHfire0 [IHfire1 IHcurpot]]. clear HN0fire'.

    (* So, N1 fires alone after n*K timesteps, and we have a formula for the
       current potential of N0.
       Modify the current potential formula in the conclusion by using the IH,
       and move the circuit forward by (n * K) steps. *)
    simpl. assert (Harith : forall a b c d, a+(b+c+d) == (a+d)+b+c).
    { intros a b c d. field. } rewrite Harith. rewrite <- IHcurpot.
    clear Harith IHcurpot Hfire0 Hfire1.
    apply (advance_circ_CI _ (n * K)) in HCI.
    apply (advance_circ_always_firing _ (n * K)) in Hfiring.
    apply (advance_circ_no_leakage _ (n * K)) in Hleak.
    unfold N0. repeat rewrite <- (advance_circ_weights _ _ (n*K)).
    unfold get_neuron_after in *. rewrite advance_circ_n_plus.
    simpl in HN0fire. apply CI_N0_doesnt_fire_within_sum in HN0fire as [_ HN0fire].
    remember (advance_circ_n ac (n * K)) as ac'.
    set (CI_N1_cycle_length ac') as K'.
    assert (HK : K = K'). { unfold K, K'. symmetry.
      rewrite Heqac'. apply CI_N1_cycle_length_invariant. }
    rewrite HK in *. clear N0 N1 HK Heqac' K n ac.

    (* Apply the previous result. *)
    specialize (CI_N1_cycle ac' HCI Hfiring Hleak IHfire0 IHfire1 HN0fire)
      as [HN1fire Hcurpot].
    fold K' in HN1fire. unfold CI_N1_fires_next_at in HN1fire.
    destruct HN1fire as [_ [HN1fire HN1fireK]]. split; [| split].
    + apply HN0fire. lia.
    + apply HN1fireK.
    + unfold CI_N0_curpot_change_during_N1_cycle in Hcurpot. fold K' in Hcurpot.
      rewrite nat_mult_Q_equiv. unfold get_neuron_after in Hcurpot. lra.
Qed.



(* We're now ready to show that, if Delta1 > 0 (resp. Delta0 > 0), then
   N1 (resp. N0) eventually fires. *)

Corollary CI_N1_eventually : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  CI_Delta1_pos ac ->
  exists (t : nat), firing (get_neuron_after ac 1 t) = true.
Proof.
  intros ac HCI Hfiring Hleak HDelta1.
  (* First, find a time when a neuron fires. *)
  specialize (CI_eventually_neuron_fires_weak ac HCI Hfiring Hleak) as Hnextfire.
  destruct Hnextfire as [t [Hfire0 | Hfire1]].
  - (* If N0 fires, check whether N1 also fires. *)
    destruct (firing (get_neuron_after ac 1 t)) eqn:Hfire1.
    + (* Trivial case: N1 fires with N0. *) exists t. apply Hfire1.

    + (* We now assume N0 fires alone at time t. Advance the circuit to this time. *)
      apply (advance_circ_CI _ t) in HCI.
      apply (advance_circ_always_firing _ t) in Hfiring.
      apply (advance_circ_no_leakage _ t) in Hleak.
      rewrite (CI_Delta1_pos_invariant _ t) in HDelta1.
      unfold get_neuron_after in Hfire0, Hfire1. remember (advance_circ_n ac t) as ac'.
      (* We modify the conclusion so we can get rid of ac. *)
      assert (Hconcl : (exists x, firing (get_neuron_after ac' 1 x) = true) ->
        (exists t0, firing (get_neuron_after ac 1 t0) = true)).
      { intros [x Hx]. rewrite Heqac' in Hx. unfold get_neuron_after in *.
        rewrite <- advance_circ_n_plus in Hx. exists (x+t)%nat. apply Hx. }
      apply Hconcl. clear Hconcl Heqac' t ac.

      (* We now have a circuit that starts with N0 firing alone, and we want to show
         that N1 fires. *)
      (* Pick a big enough n that, if N1 doesn't fire after n N0-firing-cyles,
         then the previous lemma would imply that N1 has too much current potential. *)
      unfold CI_Delta1_pos in HDelta1. unfold CI_N1_curpot_change_during_N0_cycle in HDelta1.
      set (CI_N0_cycle_length ac') as K. fold K in HDelta1.
      set (get_neuron ac' 0) as N0. set (get_neuron ac' 1) as N1.
      fold N0 N1 in HDelta1, Hfire0, Hfire1.
      assert (HfindK : exists n,
        CurPot N1 + nat_mult_Q n (nat_mult_Q K (Weights N1 3) + (Weights N1 0)) >= Tau N1).
      {
        remember (Tau N1) as T. remember (CurPot N1) as C.
        remember (nat_mult_Q K (Weights N1 3) + Weights N1 0) as M.
        (* To show such an n exists, we need to show M>0 and then construct the ceiling.
           Note that M>0 by the assumption of notN0dom. *)
        assert (HM : M > 0). { rewrite HeqM. rewrite nat_mult_Q_equiv. apply HDelta1. }
        clear HeqM HeqC HeqT K N1 N0 Hfire1 Hfire0 HDelta1 Hleak Hfiring HCI ac'.
        specialize (ceiling_nat_greater ((T-C)/M)) as Hceil.
        remember (ceiling_nat ((T-C)/M)) as n. exists n. rewrite nat_mult_Q_equiv.
        Qle_mult M in Hceil. Qle_add C in Hceil. repeat Qsimpl in Hceil. lra.
      } destruct HfindK as [n Hn].

      (* Apply the theorem about N0 firing cycles. *)
      specialize (CI_N0_firing_cycle_repeat_options ac' n HCI Hfiring Hleak Hfire0 Hfire1)
        as Hprev. fold N0 N1 K in Hprev.
      destruct (CI_N1_fires_within_or_not ac' (n*K)) as [HN1fire | HN1fire].
      * (* Case 1 : N1 has already fired. *)
        unfold CI_N1_fires_within in HN1fire. destruct HN1fire as [t [_ Hfiret]].
        exists t. apply Hfiret.
      * (* Case 2 : N1 has accumulated current potential. *)
        specialize (Hprev HN1fire). destruct Hprev as [_ [_ Hcurpot]].
        exists (n * K)%nat. rewrite firing_curpot_true.
        rewrite Hcurpot. rewrite advance_circ_tau. apply Hn.

  - (* Trivial case : N1 fires alone. *) exists t. apply Hfire1.
Qed.



Corollary CI_N0_eventually : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  CI_Delta0_pos ac ->
  exists (t : nat), firing (get_neuron_after ac 0 t) = true.
Proof.
  intros ac HCI Hfiring Hleak HDelta0.
  (* First, find a time when a neuron fires. *)
  specialize (CI_eventually_neuron_fires_weak ac HCI Hfiring Hleak) as Hnextfire.
  destruct Hnextfire as [t [Hfire0 | Hfire1]].
  - (* Trivial case : N0 fires. *) exists t. apply Hfire0.
  - (* If N1 fires, check whether N0 also fires. *)
    destruct (firing (get_neuron_after ac 0 t)) eqn:Hfire0.
    + (* Trivial case: N0 fires with N1. *) exists t. apply Hfire0.

    + (* We now assume N1 fires alone at time t. Advance the circuit to this time. *)
      apply (advance_circ_CI _ t) in HCI.
      apply (advance_circ_always_firing _ t) in Hfiring.
      apply (advance_circ_no_leakage _ t) in Hleak.
      rewrite (CI_Delta0_pos_invariant _ t) in HDelta0.
      unfold get_neuron_after in Hfire0, Hfire1. remember (advance_circ_n ac t) as ac'.
      (* We modify the conclusion so we can get rid of ac. *)
      assert (Hconcl : (exists x, firing (get_neuron_after ac' 0 x) = true) ->
        (exists t0, firing (get_neuron_after ac 0 t0) = true)).
      { intros [x Hx]. rewrite Heqac' in Hx. unfold get_neuron_after in *.
        rewrite <- advance_circ_n_plus in Hx. exists (x+t)%nat. apply Hx. }
      apply Hconcl. clear Hconcl Heqac' t ac.

      (* We now have a circuit that starts with N1 firing alone, and we want to show
         that N0 fires. *)
      (* Pick a big enough n that, if N0 doesn't fire after n N1-firing-cyles,
         then the previous lemma would imply that N0 has too much current potential. *)
      unfold CI_Delta0_pos in HDelta0. unfold CI_N0_curpot_change_during_N1_cycle in HDelta0.
      set (CI_N1_cycle_length ac') as K. fold K in HDelta0.
      set (get_neuron ac' 0) as N0. set (get_neuron ac' 1) as N1.
      fold N0 N1 in HDelta0, Hfire0, Hfire1.
      assert (HfindK : exists n,
        CurPot N0 + nat_mult_Q n (nat_mult_Q K (Weights N0 2) + (Weights N0 1)) >= Tau N0).
      {
        remember (Tau N0) as T. remember (CurPot N0) as C.
        remember (nat_mult_Q K (Weights N0 2) + Weights N0 1) as M.
        (* To show such an n exists, we need to show M>0 and then construct the ceiling.
           Note that M>0 by the assumption of notN0dom. *)
        assert (HM : M > 0). { rewrite HeqM. rewrite nat_mult_Q_equiv. apply HDelta0. }
        clear HeqM HeqC HeqT K N1 N0 Hfire1 Hfire0 HDelta0 Hleak Hfiring HCI ac'.
        specialize (ceiling_nat_greater ((T-C)/M)) as Hceil.
        remember (ceiling_nat ((T-C)/M)) as n. exists n. rewrite nat_mult_Q_equiv.
        Qle_mult M in Hceil. Qle_add C in Hceil. repeat Qsimpl in Hceil. lra.
      } destruct HfindK as [n Hn].

      (* Apply the theorem about N1 firing cycles. *)
      specialize (CI_N1_firing_cycle_repeat_options ac' n HCI Hfiring Hleak Hfire0 Hfire1)
        as Hprev. fold N0 N1 K in Hprev.
      destruct (CI_N0_fires_within_or_not ac' (n*K)) as [HN0fire | HN0fire].
      * (* Case 1 : N0 has already fired. *)
        unfold CI_N0_fires_within in HN0fire. destruct HN0fire as [t [_ Hfiret]].
        exists t. apply Hfiret.
      * (* Case 2 : N0 has accumulated current potential. *)
        specialize (Hprev HN0fire). destruct Hprev as [_ [_ Hcurpot]].
        exists (n * K)%nat. rewrite firing_curpot_true.
        rewrite Hcurpot. rewrite advance_circ_tau. apply Hn.
Qed.



(* We can refine these results to find when the neuron fires first. *)

Corollary CI_N1_eventually_first : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  CI_Delta1_pos ac ->
  exists (t : nat), CI_first_fire_of_N1_at ac t.
Proof.
  intros ac HCI Hfiring Hleak HDelta1.
  specialize (CI_N1_eventually ac HCI Hfiring Hleak HDelta1) as [t Hfiret].
  specialize (N1_firing_implies_minimal_N1_firing ac t Hfiret) as [k [_ Hfirek]].
  exists k. apply Hfirek.
Qed.

Corollary CI_N0_eventually_first : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  CI_Delta0_pos ac ->
  exists (t : nat), CI_first_fire_of_N0_at ac t.
Proof.
  intros ac HCI Hfiring Hleak HDelta0.
  specialize (CI_N0_eventually ac HCI Hfiring Hleak HDelta0) as [t Hfiret].
  specialize (N0_firing_implies_minimal_N0_firing ac t Hfiret) as [k [_ Hfirek]].
  exists k. apply Hfirek.
Qed.







(** SECTION 4.3 - Firing cycles with negative delta **)

(* The goal of this section is to show what happens during firing cycles where a neuron
   has negative delta. If N0 fires alone and Delta1 <= 0, then N1 never fires again;
   if N1 fires alone and Delta0 <= 0, then N0 never fires again. *)



(* We first show that if Delta1 is negative, then N1 can't fire during
   an N0 firing cycle. *)

Proposition CI_N1_stops_during_N0_cycle : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N0_cycle_length ac in
  (* Suppose Delta1 is negative, and N0 just fired alone. *)
  CI_Delta1_neg ac ->
  (firing N0 = true) ->
  (firing N1 = false) ->
  (* Then N1 doesn't fire within the next K timesteps. *)
  CI_N1_doesnt_fire_within ac K.
Proof.
  intros ac HCI Hfiring Hleak N0 N1 K HDelta1 Hfire0 Hfire1.
  unfold CI_N1_doesnt_fire_within. intros t Ht.
  (* We take care of the case t=0 which is true by assumption. *)
  destruct t as [| t]. apply Hfire1. rewrite Nat.le_succ_l in Ht.
  (* We have a formula for the curpot of N1 after one timestep since N0 fired alone. *)
  specialize (CI_1step_curpot_TF ac HCI Hfiring Hleak Hfire0 Hfire1) as [_ Hcurpot1].
  (* The only important thing about (CurPot N1) is that it is less than tau1. *)
  assert (HC : CurPot (get_neuron ac 1) < Tau (get_neuron ac 1)).
  { rewrite firing_curpot_false in Hfire1. apply Hfire1. }
  remember (CurPot (get_neuron ac 1)) as C. clear HeqC.
  (* Replace K with N0_reset_to_firing *)
  unfold K in Ht. clear K. rewrite CI_N0_cycle_length_S in Ht; try trivial.
  rewrite Nat.lt_succ_r in Ht.

  (* Advance the circuit by one timestep. *)
  clear N0 N1 Hfire0 Hfire1.
  apply (advance_circ_CI _ 1) in HCI.
  apply (advance_circ_always_firing _ 1) in Hfiring.
  apply (advance_circ_no_leakage _ 1) in Hleak.
  rewrite (CI_Delta1_neg_invariant _ 1) in HDelta1.
  rewrite <- (CI_N0_reset_to_firing_invariant _ 1) in Ht.
  repeat rewrite <- (advance_circ_weights _ _ 1) in Hcurpot1.
  rewrite <- (advance_circ_tau _ _ 1) in HC.
  unfold get_neuron_after in *. simpl. fold (get_neuron_after (advance_circ ac) 1 t).
  rewrite advance_circ_n_1 in *. remember (advance_circ ac) as ac'. clear Heqac' ac.

  (* Use the inequality result from a previous section. *)
  apply CI_ineq_to_show_not_firing_N1; try trivial.
  (* All that's left is some arithmetic with our assumptions.
     First, put everything into the form we want. *)
  rewrite Hcurpot1. clear Hcurpot1. unfold CI_Delta1_neg in HDelta1.
  unfold CI_N1_curpot_change_during_N0_cycle in HDelta1. rewrite nat_mult_Q_equiv.
  rewrite CI_N0_cycle_length_S in *; try trivial. simpl in HDelta1.
  apply nat_to_Q_le in Ht.
  (* Then, clear all that's not necessary. *)
  unpack_HCI. clear Hw00 Hw01 Hw02 Hw03 Hw10 Hw11 Hw12 TwoSupplementCI TwoNeuronCI.
  remember (nat_to_Q t) as t'.
  remember (nat_to_Q (CI_N0_reset_to_firing ac')) as L.
  remember (Weights (get_neuron ac' 1) 3) as W.
  remember (Weights (get_neuron ac' 1) 0) as W'.
  remember (Tau (get_neuron ac' 1)) as T.
  clear HeqT Heqt' t HeqW' HeqW HeqL Hleak Hfiring HCI ac'.
  (* Now, do some arithmetic. *)
  rewrite Qmult_plus_distr_l in HDelta1. Qsimpl in HDelta1.
  Qle_mult W in Ht. Qle_add_l W in Ht. Qle_add W' in Ht. lra.
Qed.

(* Dually, if Delta0 is negative, then N0 can't fire during an N1 firing cycle. *)

Proposition CI_N0_stops_during_N1_cycle : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N1_cycle_length ac in
  (* Suppose Delta0 is negative, and N1 just fired alone. *)
  CI_Delta0_neg ac ->
  (firing N0 = false) ->
  (firing N1 = true) ->
  (* Then N0 doesn't fire within the next K timesteps. *)
  CI_N0_doesnt_fire_within ac K.
Proof.
  intros ac HCI Hfiring Hleak N0 N1 K HDelta0 Hfire0 Hfire1.
  unfold CI_N0_doesnt_fire_within. intros t Ht.
  (* We take care of the case t=0 which is true by assumption. *)
  destruct t as [| t]. apply Hfire0. rewrite Nat.le_succ_l in Ht.
  (* We have a formula for the curpot of N0 after one timestep since N1 fired alone. *)
  specialize (CI_1step_curpot_FT ac HCI Hfiring Hleak Hfire0 Hfire1) as [Hcurpot0 _].
  (* The only important thing about (CurPot N0) is that it is less than tau0. *)
  assert (HC : CurPot (get_neuron ac 0) < Tau (get_neuron ac 0)).
  { rewrite firing_curpot_false in Hfire0. apply Hfire0. }
  remember (CurPot (get_neuron ac 0)) as C. clear HeqC.
  (* Replace K with N1_reset_to_firing *)
  unfold K in Ht. clear K. rewrite CI_N1_cycle_length_S in Ht; try trivial.
  rewrite Nat.lt_succ_r in Ht.

  (* Advance the circuit by one timestep. *)
  clear N0 N1 Hfire0 Hfire1.
  apply (advance_circ_CI _ 1) in HCI.
  apply (advance_circ_always_firing _ 1) in Hfiring.
  apply (advance_circ_no_leakage _ 1) in Hleak.
  rewrite (CI_Delta0_neg_invariant _ 1) in HDelta0.
  rewrite <- (CI_N1_reset_to_firing_invariant _ 1) in Ht.
  repeat rewrite <- (advance_circ_weights _ _ 1) in Hcurpot0.
  rewrite <- (advance_circ_tau _ _ 1) in HC.
  unfold get_neuron_after in *. simpl. fold (get_neuron_after (advance_circ ac) 1 t).
  rewrite advance_circ_n_1 in *. remember (advance_circ ac) as ac'. clear Heqac' ac.

  (* Use the inequality result from a previous section. *)
  apply CI_ineq_to_show_not_firing_N0; try trivial.
  (* All that's left is some arithmetic with our assumptions.
     First, put everything into the form we want. *)
  rewrite Hcurpot0. clear Hcurpot0. unfold CI_Delta0_neg in HDelta0.
  unfold CI_N0_curpot_change_during_N1_cycle in HDelta0. rewrite nat_mult_Q_equiv.
  rewrite CI_N1_cycle_length_S in *; try trivial. simpl in HDelta0.
  apply nat_to_Q_le in Ht.
  (* Then, clear all that's not necessary. *)
  unpack_HCI. clear Hw00 Hw01 Hw03 Hw10 Hw11 Hw12 Hw13 TwoSupplementCI TwoNeuronCI.
  remember (nat_to_Q t) as t'.
  remember (nat_to_Q (CI_N1_reset_to_firing ac')) as L.
  remember (Weights (get_neuron ac' 0) 2) as W.
  remember (Weights (get_neuron ac' 0) 1) as W'.
  remember (Tau (get_neuron ac' 0)) as T.
  clear HeqT Heqt' t HeqW' HeqW HeqL Hleak Hfiring HCI ac'.
  (* Now, do some arithmetic. *)
  rewrite Qmult_plus_distr_l in HDelta0. Qsimpl in HDelta0.
  Qle_mult W in Ht. Qle_add_l W in Ht. Qle_add W' in Ht. lra.
Qed.



(* Next, if Delta1 is negative, and if N0 fires alone, then N1 doesn't fire
   for n*K steps. *)

Corollary CI_N1_never_firing_n : forall (ac : ActiveCircuit) (n : nat),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N0_cycle_length ac in
  (* Suppose Delta1 is negative, and N0 just fired alone. *)
  CI_Delta1_neg ac ->
  (firing N0 = true) ->
  (firing N1 = false) ->
  (* Then, after n*K timesteps, N0 fires alone, and N1 hasn't fired. *)
  CI_N1_doesnt_fire_within ac (n*K) /\
  firing (get_neuron_after ac 0 (n*K)) = true /\
  firing (get_neuron_after ac 1 (n*K)) = false.
Proof.
  intros ac n HCI Hfiring Hleak N0 N1 K HDelta1 Hfire0 Hfire1. induction n as [| n IH].
  (* We go by induction on n. The base case follows trivially from our assumptions. *)
  - split; [| split].
    * simpl. unfold CI_N1_doesnt_fire_within. intros t Ht. apply Nat.le_0_r in Ht.
      rewrite Ht. apply Hfire1.
    * apply Hfire0.
    * apply Hfire1.

  (* For the inductive step, we start by using the fact that N1 doesn't fire for the
     first n*K timesteps. *)
  - clear Hfire0 Hfire1 N0 N1. destruct IH as [HN1fire [Hfire0 Hfire1]].
    simpl. rewrite CI_N1_doesnt_fire_within_sum. rewrite and_assoc.
    split. apply HN1fire. clear HN1fire.

    (* Now, we advance the circuit (n*K) timesteps. *)
    unfold K in *. clear K. remember (CI_N0_cycle_length ac) as K.
    apply (advance_circ_CI _ (n*K)) in HCI.
    apply (advance_circ_always_firing _ (n*K)) in Hfiring.
    apply (advance_circ_no_leakage _ (n*K)) in Hleak.
    rewrite (CI_Delta1_neg_invariant _ (n*K)) in HDelta1.
    rewrite <- (CI_N0_cycle_length_invariant _ (n*K)) in HeqK.
    rewrite Nat.add_comm. repeat rewrite <- get_neuron_after_advance_n in *.
    unfold get_neuron_after in Hfire0, Hfire1.
    remember (advance_circ_n ac (n*K)) as ac'. clear Heqac' ac.

    (* Since we have negative Delta1, we know that N1 doesn't fire within K steps. *)
    specialize (CI_N1_stops_during_N0_cycle
        ac' HCI Hfiring Hleak HDelta1 Hfire0 Hfire1) as Hnofire. rewrite <- HeqK in Hnofire.
    split. apply Hnofire. rewrite HeqK in Hnofire.
    (* Now all we need is to apply the general firing cycle result. *)
    specialize (CI_N0_cycle ac' HCI Hfiring Hleak Hfire0 Hfire1 Hnofire) as H.
    destruct H as [HN0fire _]. rewrite <- HeqK in HN0fire, Hnofire.
    unfold CI_N0_fires_next_at in HN0fire. destruct HN0fire as [Hfire0t [Hfire1t Hfire0K]].
    split.
      * apply Hfire0K.
      * apply Hfire1t. split; [| lia]. rewrite HeqK. rewrite CI_N0_cycle_length_S.
        lia. apply HCI.
Qed.

(* Dually, if Delta0 is negative, and if N1 fires alone, then N0 doesn't fire
   for n*K steps. *)

Corollary CI_N0_never_firing_n : forall (ac : ActiveCircuit) (n : nat),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  let K := CI_N1_cycle_length ac in
  (* Suppose Delta0 is negative, and N1 just fired alone. *)
  CI_Delta0_neg ac ->
  (firing N0 = false) ->
  (firing N1 = true) ->
  (* Then, after n*K timesteps, N1 fires alone, and N0 hasn't fired. *)
  CI_N0_doesnt_fire_within ac (n*K) /\
  firing (get_neuron_after ac 0 (n*K)) = false /\
  firing (get_neuron_after ac 1 (n*K)) = true.
Proof.
  intros ac n HCI Hfiring Hleak N0 N1 K HDelta0 Hfire0 Hfire1. induction n as [| n IH].
  (* We go by induction on n. The base case follows trivially from our assumptions. *)
  - split; [| split].
    * simpl. unfold CI_N0_doesnt_fire_within. intros t Ht. apply Nat.le_0_r in Ht.
      rewrite Ht. apply Hfire0.
    * apply Hfire0.
    * apply Hfire1.

  (* For the inductive step, we start by using the fact that N0 doesn't fire for the
     first n*K timesteps. *)
  - clear Hfire0 Hfire1 N0 N1. destruct IH as [HN0fire [Hfire0 Hfire1]].
    simpl. rewrite CI_N0_doesnt_fire_within_sum. rewrite and_assoc.
    split. apply HN0fire. clear HN0fire.

    (* Now, we advance the circuit (n*K) timesteps. *)
    unfold K in *. clear K. remember (CI_N1_cycle_length ac) as K.
    apply (advance_circ_CI _ (n*K)) in HCI.
    apply (advance_circ_always_firing _ (n*K)) in Hfiring.
    apply (advance_circ_no_leakage _ (n*K)) in Hleak.
    rewrite (CI_Delta0_neg_invariant _ (n*K)) in HDelta0.
    rewrite <- (CI_N1_cycle_length_invariant _ (n*K)) in HeqK.
    rewrite Nat.add_comm. repeat rewrite <- get_neuron_after_advance_n in *.
    unfold get_neuron_after in Hfire0, Hfire1.
    remember (advance_circ_n ac (n*K)) as ac'. clear Heqac' ac.

    (* Since we have negative Delta1, we know that N1 doesn't fire within K steps. *)
    specialize (CI_N0_stops_during_N1_cycle
        ac' HCI Hfiring Hleak HDelta0 Hfire0 Hfire1) as Hnofire. rewrite <- HeqK in Hnofire.
    split. apply Hnofire. rewrite HeqK in Hnofire.
    (* Now all we need is to apply the general firing cycle result. *)
    specialize (CI_N1_cycle ac' HCI Hfiring Hleak Hfire0 Hfire1 Hnofire) as H.
    destruct H as [HN1fire _]. rewrite <- HeqK in HN1fire, Hnofire.
    unfold CI_N0_fires_next_at in HN1fire. destruct HN1fire as [Hfire0t [Hfire1t Hfire1K]].
    split.
      * apply Hfire0t. split; [| lia]. rewrite HeqK. rewrite CI_N1_cycle_length_S.
        lia. apply HCI.
      * apply Hfire1K.
Qed.



(* Finally, if N0 fires alone and Delta1 is negative, then N1 never fires again. *)

Corollary CI_N1_never_firing : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  (* Suppose Delta1 is negative, and N0 just fired alone. *)
  CI_Delta1_neg ac ->
  (firing N0 = true) ->
  (firing N1 = false) ->
  (* Then N1 never fires again. *)
  forall (t : nat), firing (get_neuron_after ac 1 t) = false.
Proof.
  intros ac HCI Hfiring Hleak N0 N1 HDelta1 Hfire0 Hfire1 t.
  (* It suffices to pick n such that t <= n*K. For simplicity, we pick n=t. *)
  specialize (CI_N1_never_firing_n ac t HCI Hfiring Hleak HDelta1 Hfire0 Hfire1) as [H _].
  unfold CI_N1_doesnt_fire_within in H. apply H. rewrite CI_N0_cycle_length_S.
  lia. apply HCI.
Qed.

(* Dually, if N0 fires alone and Delta1 is negative, then N1 never fires again. *)

Corollary CI_N0_never_firing : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  let N0 := get_neuron ac 0 in
  let N1 := get_neuron ac 1 in
  (* Suppose Delta0 is negative, and N1 just fired alone. *)
  CI_Delta0_neg ac ->
  (firing N0 = false) ->
  (firing N1 = true) ->
  (* Then N0 never fires again. *)
  forall (t : nat), firing (get_neuron_after ac 0 t) = false.
Proof.
  intros ac HCI Hfiring Hleak N0 N1 HDelta0 Hfire0 Hfire1 t.
  (* It suffices to pick n such that t <= n*K. For simplicity, we pick n=t. *)
  specialize (CI_N0_never_firing_n ac t HCI Hfiring Hleak HDelta0 Hfire0 Hfire1) as [H _].
  unfold CI_N0_doesnt_fire_within in H. apply H. rewrite CI_N1_cycle_length_S.
  lia. apply HCI.
Qed.











(** ------------------------------ **)
(** PART 5 - FIRING SIMULTANEOUSLY **)
(** ------------------------------ **)



(** SECTION 5.1 - Firing from a total reset state **)

(* In this section, we'll see how the current potential of the neurons behave when
   we start from a total reset state. We'll obtain results based on the constants
   S0- and S1-. *)

(* The following lemmas show that, if we start from a total reset state,
   then N0 (resp. N1) doesn't fire for at least S0- (resp. S1-) steps. *)

Lemma CI_total_reset_N0_doesnt_fire_before : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (CI_total_reset_state ac) ->
  CI_N0_doesnt_fire_before ac (CI_N0_steps_to_fire_from_total_reset ac).
Proof.
  intros ac HCI Hfiring Hleak [Hcurpot0 _] t Ht.
  (* By a previous lemma, it suffices to establish a current potential inequality. *)
  apply CI_ineq_to_show_not_firing_N0; trivial. rewrite Hcurpot0.
  (* The inequality holds by definition of S0-. *)
  apply CI_N0_steps_to_fire_from_total_reset_lt in Ht; trivial. lra.
Qed.

Lemma CI_total_reset_N1_doesnt_fire_before : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (CI_total_reset_state ac) ->
  CI_N1_doesnt_fire_before ac (CI_N1_steps_to_fire_from_total_reset ac).
Proof.
  intros ac HCI Hfiring Hleak [_ Hcurpot1] t Ht.
  (* By a previous lemma, it suffices to establish a current potential inequality. *)
  apply CI_ineq_to_show_not_firing_N1; trivial. rewrite Hcurpot1.
  (* The inequality holds by definition of S1-. *)
  apply CI_N1_steps_to_fire_from_total_reset_lt in Ht; trivial. lra.
Qed.

(* The following lemmas show that, if we start from a total reset state,
   and N1 (resp. N0) doesn't fire for at least S0- (resp. S1-) steps,
   then N0 (resp. N1) fires after that number of steps. *)

Lemma CI_total_reset_N0_fires : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (CI_total_reset_state ac) ->
  let S := CI_N0_steps_to_fire_from_total_reset ac in
  (CI_N1_doesnt_fire_before ac S) ->
  firing (get_neuron_after ac 0 S) = true.
Proof.
  intros ac HCI Hfiring Hleak Hreset S HN1fire.
  (* Conclude that neither neuron fires for S steps. *)
  specialize (CI_total_reset_N0_doesnt_fire_before ac HCI Hfiring Hleak Hreset) as HN0fire.
  fold S in HN0fire.
  (* Apply the current potential formula. *)
  specialize (CI_no_firing_n_curpot_increase ac S HCI Hfiring Hleak HN0fire HN1fire)
    as [Hcurpot0 _]. clear HN0fire HN1fire.
  (* Show that we have enough current potential to fire, using the property of S. *)
  destruct Hreset as [Hinit0 _]. rewrite firing_curpot_true.
  rewrite Hcurpot0. rewrite Hinit0. rewrite advance_circ_tau.
  specialize (CI_N0_steps_to_fire_from_total_reset_ge ac HCI) as HS.
  fold S in HS. simpl in HS. lra.
Qed.

Lemma CI_total_reset_N1_fires : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (CI_total_reset_state ac) ->
  let S := CI_N1_steps_to_fire_from_total_reset ac in
  (CI_N0_doesnt_fire_before ac S) ->
  firing (get_neuron_after ac 1 S) = true.
Proof.
  intros ac HCI Hfiring Hleak Hreset S HN0fire.
  (* Conclude that neither neuron fires for S steps. *)
  specialize (CI_total_reset_N1_doesnt_fire_before ac HCI Hfiring Hleak Hreset) as HN1fire.
  fold S in HN1fire.
  (* Apply the current potential formula. *)
  specialize (CI_no_firing_n_curpot_increase ac S HCI Hfiring Hleak HN0fire HN1fire)
    as [_ Hcurpot1]. clear HN0fire HN1fire.
  (* Show that we have enough current potential to fire, using the property of S. *)
  destruct Hreset as [_ Hinit1]. rewrite firing_curpot_true.
  rewrite Hcurpot1. rewrite Hinit1. rewrite advance_circ_tau.
  specialize (CI_N1_steps_to_fire_from_total_reset_ge ac HCI) as HS.
  fold S in HS. simpl in HS. lra.
Qed.







(** SECTION 5.2 - After firing simultaneously **)

(* In this section, we describe what happens after the neurons fire simultaneously.
   The result depends on the constants S0, S1. *)

(* First, if S0 < S1, then N0 fires first after S0 steps. *)

Proposition CI_sim_N0 : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume that N0 and N1 just fired, and that S0 < S1. *)
  firing (get_neuron ac 0) = true ->
  firing (get_neuron ac 1) = true ->
  CI_simtoN0 ac ->
  (* Then the next neuron to fire is N0, after S0 steps. *)
  CI_N0_fires_next_at ac (CI_N0_steps_to_fire_from_sim ac).
Proof.
  intros ac HCI Hfiring Hleak Hfire0 Hfire1 HsimtoN0.
  (* Both neurons fired, so after one step, we're in a total reset state. *)
  specialize (CI_both_fire_to_total_reset ac HCI Hfiring Hleak Hfire0 Hfire1) as Hreset.
  (* Move the circuit forward one timestep. *)
  apply (advance_circ_CI ac 1) in HCI.
  apply (advance_circ_always_firing ac 1) in Hfiring.
  apply (advance_circ_no_leakage ac 1) in Hleak.
  apply (CI_simtoN0_invariant ac 1) in HsimtoN0.
  rewrite <- (CI_N0_steps_to_fire_from_sim_invariant ac 1).
  rewrite CI_N0_steps_to_fire_from_sim_S; [| apply HCI].
  rewrite CI_N0_fires_next_at_S_equiv.
  rewrite advance_circ_n_1 in *. remember (advance_circ ac) as ac'.
  clear Hfire0 Hfire1 Heqac' ac.

  (* We're now in a total reset state, so we'll apply the previous results to find
     that the neurons don't fire for certain amounts of time. *)
  specialize (CI_total_reset_N0_doesnt_fire_before ac' HCI Hfiring Hleak Hreset)
    as Hnotfire0.
  specialize (CI_total_reset_N1_doesnt_fire_before ac' HCI Hfiring Hleak Hreset)
    as Hnotfire1.
  rewrite CI_simtoN0_equiv in HsimtoN0; [| apply HCI].
  remember (CI_N0_steps_to_fire_from_total_reset ac') as S0.
  remember (CI_N1_steps_to_fire_from_total_reset ac') as S1.
  (* Use these results to show that N0 fires first after S0 steps. *)
  unfold CI_N0_fires_first_at. split; [| split].
  - apply Hnotfire0.
  - apply (CI_N1_doesnt_fire_before_backward _ (S S0)) in Hnotfire1.
    rewrite <- CI_N1_doesnt_fire_within_equiv in Hnotfire1. apply Hnotfire1. apply HsimtoN0.
  - (* Use the previous lemma to conclude N0 fires. *)
    apply (CI_N1_doesnt_fire_before_backward _ S0) in Hnotfire1; [| lia].
    rewrite HeqS0 in *. apply CI_total_reset_N0_fires; trivial.
Qed.

(* Second, if S1 < S0, then N1 fires first after S1 steps. *)

Proposition CI_sim_N1 : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume that N0 and N1 just fired, and that S1 < S0. *)
  firing (get_neuron ac 0) = true ->
  firing (get_neuron ac 1) = true ->
  CI_simtoN1 ac ->
  (* Then the next neuron to fire is N1, after S1 steps. *)
  CI_N1_fires_next_at ac (CI_N1_steps_to_fire_from_sim ac).
Proof.
  intros ac HCI Hfiring Hleak Hfire0 Hfire1 HsimtoN1.
  (* Both neurons fired, so after one step, we're in a total reset state. *)
  specialize (CI_both_fire_to_total_reset ac HCI Hfiring Hleak Hfire0 Hfire1) as Hreset.
  (* Move the circuit forward one timestep. *)
  apply (advance_circ_CI ac 1) in HCI.
  apply (advance_circ_always_firing ac 1) in Hfiring.
  apply (advance_circ_no_leakage ac 1) in Hleak.
  apply (CI_simtoN1_invariant ac 1) in HsimtoN1.
  rewrite <- (CI_N1_steps_to_fire_from_sim_invariant ac 1).
  rewrite CI_N1_steps_to_fire_from_sim_S; [| apply HCI].
  rewrite CI_N1_fires_next_at_S_equiv.
  rewrite advance_circ_n_1 in *. remember (advance_circ ac) as ac'.
  clear Hfire0 Hfire1 Heqac' ac.

  (* We're now in a total reset state, so we'll apply the previous results to find
     that the neurons don't fire for certain amounts of time. *)
  specialize (CI_total_reset_N0_doesnt_fire_before ac' HCI Hfiring Hleak Hreset)
    as Hnotfire0.
  specialize (CI_total_reset_N1_doesnt_fire_before ac' HCI Hfiring Hleak Hreset)
    as Hnotfire1.
  rewrite CI_simtoN1_equiv in HsimtoN1; [| apply HCI].
  remember (CI_N0_steps_to_fire_from_total_reset ac') as S0.
  remember (CI_N1_steps_to_fire_from_total_reset ac') as S1.
  (* Use these results to show that N1 fires first after S1 steps. *)
  unfold CI_N1_fires_first_at. split; [| split].
  - apply (CI_N0_doesnt_fire_before_backward _ (S S1)) in Hnotfire0.
    rewrite <- CI_N0_doesnt_fire_within_equiv in Hnotfire0. apply Hnotfire0. apply HsimtoN1.
  - apply Hnotfire1.
  - (* Use the previous lemma to conclude N1 fires. *)
    apply (CI_N0_doesnt_fire_before_backward _ S1) in Hnotfire0; [| lia].
    rewrite HeqS1 in *. apply CI_total_reset_N1_fires; trivial.
Qed.

(* Third, if S0 = S1, then N0 and N1 fire together after S0 = S1 steps. *)

Proposition CI_sim_N0N1 : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume that N0 and N1 just fired, and that S0 = S1. *)
  firing (get_neuron ac 0) = true ->
  firing (get_neuron ac 1) = true ->
  CI_simrep ac ->
  (* Then the next neuron to fire is both N0 and N1, after S0 (= S1) steps. *)
  CI_N0N1_fire_next_at ac (CI_N0_steps_to_fire_from_sim ac).
Proof.
  intros ac HCI Hfiring Hleak Hfire0 Hfire1 Hsimrep.
  (* Both neurons fired, so after one step, we're in a total reset state. *)
  specialize (CI_both_fire_to_total_reset ac HCI Hfiring Hleak Hfire0 Hfire1) as Hreset.
  (* Move the circuit forward one timestep. *)
  apply (advance_circ_CI ac 1) in HCI.
  apply (advance_circ_always_firing ac 1) in Hfiring.
  apply (advance_circ_no_leakage ac 1) in Hleak.
  apply (CI_simrep_invariant ac 1) in Hsimrep.
  rewrite <- (CI_N0_steps_to_fire_from_sim_invariant ac 1).
  rewrite CI_N0_steps_to_fire_from_sim_S; [| apply HCI].
  rewrite CI_N0N1_fire_next_at_S_equiv.
  rewrite advance_circ_n_1 in *. remember (advance_circ ac) as ac'.
  clear Hfire0 Hfire1 Heqac' ac.

  (* We're now in a total reset state, so we'll apply the previous results to find
     that the neurons don't fire for certain amounts of time. *)
  specialize (CI_total_reset_N0_doesnt_fire_before ac' HCI Hfiring Hleak Hreset)
    as Hnotfire0.
  specialize (CI_total_reset_N1_doesnt_fire_before ac' HCI Hfiring Hleak Hreset)
    as Hnotfire1.
  rewrite CI_simrep_equiv in Hsimrep; [| apply HCI].
  remember (CI_N0_steps_to_fire_from_total_reset ac') as S0.
  remember (CI_N1_steps_to_fire_from_total_reset ac') as S1.
  (* Use these results to show that N0 and N1 fire after S0 steps. *)
  unfold CI_N0N1_fire_first_at. split; [| split; [| split]].
  - apply Hnotfire0.
  - rewrite Hsimrep. apply Hnotfire1.
  - (* Use the previous lemma to conclude N0 fires. *)
    rewrite <- Hsimrep in Hnotfire1. rewrite HeqS0 in *.
    apply CI_total_reset_N0_fires; trivial.
  - (* Use the previous lemma to conclude N1 fires. *)
    rewrite Hsimrep. rewrite Hsimrep in Hnotfire0. rewrite HeqS1 in *.
    apply CI_total_reset_N1_fires; trivial.
Qed.







(** SECTION 5.3 - Firing simultaneously forever **)

(* We start by showing that the neurons fire together at time n*S0 for each n,
   and that prior to that, their firing was identical. *)
(* Note: in the proposition, we use S0 (= S1), and not just S, to distinguish from
   the successor. *)

Proposition CI_simrep_simultaneous_firing_n : forall (ac : ActiveCircuit) (n : nat),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume that N0 and N1 just fired, and that simrep holds *)
  firing (get_neuron ac 0) = true ->
  firing (get_neuron ac 1) = true ->
  CI_simrep ac ->
  let S0 := CI_N0_steps_to_fire_from_sim ac in
  (* Then the neurons fire together at time n*S0, and prior to that, they fired
     identically. *)
  (firing (get_neuron_after ac 0 (n*S0)) = true /\
   firing (get_neuron_after ac 1 (n*S0)) = true /\
   forall (t : nat), (t < n*S0)%nat ->
   firing (get_neuron_after ac 0 t) = firing (get_neuron_after ac 1 t)).
Proof.
  intros ac n HCI Hfiring Hleak Hfire0 Hfire1 Hsimrep S0.
  induction n as [| n [IH0 [IH1 IHsame]]].
  (* Base case *)
  - split. apply Hfire0. split. apply Hfire1. intros t Ht. lia.
  (* Inductive step *)
  - (* Advance the circuit by n*S0 steps. IHsame and part of the conclusion need
       to remain untouched, though. *)
    clear Hfire0 Hfire1.
    apply (advance_circ_CI _ (n*S0)) in HCI.
    apply (advance_circ_always_firing _ (n*S0)) in Hfiring.
    apply (advance_circ_no_leakage _ (n*S0)) in Hleak.
    rewrite (CI_simrep_invariant _ (n*S0)) in Hsimrep.
    unfold get_neuron_after in *. simpl. rewrite advance_circ_n_plus.
    set (CI_N0_steps_to_fire_from_sim (advance_circ_n ac (n*S0))) as S0'.
    assert (HS0 : S0' = S0). { unfold S0, S0'. apply CI_N0_steps_to_fire_from_sim_invariant. }
    remember (advance_circ_n ac (n*S0)) as ac'. rewrite <- HS0.
    rewrite <- HS0 in IHsame, Heqac'. clear HS0 S0.
    fold (get_neuron_after ac' 0 S0'). fold (get_neuron_after ac' 1 S0').

    (* Apply the previous result. *)
    specialize (CI_sim_N0N1 ac' HCI Hfiring Hleak IH0 IH1 Hsimrep) as Hprev.
    fold S0' in Hprev. unfold CI_N0N1_fire_next_at in Hprev.
    destruct Hprev as [Hfire0t [Hfire1t [Hfire0S Hfire1S]]].
    (* We know that the neurons fire after S0 steps. *)
    split. apply Hfire0S. split. apply Hfire1S.

    (* We now need to show that the neurons' firing has been identical. To do this,
       we must split into cases t < n*S0 and t = n*S0 + t' (where t' < S0). *)
    intros t Ht. destruct (t <? n*S0')%nat eqn:Htcase.
    + rewrite Nat.ltb_lt in Htcase. apply IHsame. apply Htcase.
    + rewrite Nat.ltb_ge in Htcase. remember (t - n*S0')%nat as t'.
      assert (Ht'1 : (t = n*S0' + t')%nat). { lia. }
      assert (Ht'2 : (t' < S0')%nat). { lia. }
      rewrite Ht'1. rewrite Nat.add_comm. rewrite advance_circ_n_plus.
      rewrite <- Heqac'.
      (* Split into cases t' = 0 or t' > 0 *)
      destruct t'.
      * simpl. rewrite IH0. rewrite IH1. reflexivity.
      * fold (get_neuron_after ac' 0 (S t')). fold (get_neuron_after ac' 1 (S t')).
        rewrite Hfire0t; [| lia]. rewrite Hfire1t; [| lia]. reflexivity.
Qed.

(* As a corollary, we find that if the two neurons fire together and S0 = S1,
   then their firing is identical forever. *)

Corollary CI_simrep_implies_identical_firing : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume that N0 and N1 just fired, and S0 = S1. *)
  firing (get_neuron ac 0) = true ->
  firing (get_neuron ac 1) = true ->
  CI_simrep ac ->
  (* Then the firing of N0 and N1 is identical forever. *)
  forall (t : nat),
  firing (get_neuron_after ac 0 t) = firing (get_neuron_after ac 1 t).
Proof.
  intros ac HCI Hfiring Hleak Hfire0 Hfire1 Hsimrep t.
  (* Use the previous result with some n such that t < n*S0.
     For simplicity, we can take n = t+1; it just requires noting that S0 > 0. *)
  apply (CI_simrep_simultaneous_firing_n ac (S t)); trivial.
  rewrite CI_N0_steps_to_fire_from_sim_S. lia. apply HCI.
Qed.







(** SECTION 5.4 - Delta inequalities imply inequalities for S0, S1 **)

(* In this section, we show how Delta0, Delta1 being positive or negative can impact
   the possible relationships between S0 and S1. *)

(* First, we show that if Delta0 > 0 and Delta1 <= 0, then S0 <= S1. *)

Proposition CI_D0_ineq : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (* Assume Delta0 > 0 and Delta1 <= 0. *)
  CI_Delta0_pos ac ->
  CI_Delta1_neg ac ->
  (* Then S0 <= S1. *)
  let S0 := CI_N0_steps_to_fire_from_sim ac in
  let S1 := CI_N1_steps_to_fire_from_sim ac in
  (S0 <= S1)%nat.
Proof.
  intros ac HCI HDelta0 HDelta1 S0 S1.
  (* Introduce the values K0, K1 in the hypotheses. *)
  set (get_neuron ac 0) as N0. set (get_neuron ac 1) as N1.
  set (CI_N0_cycle_length ac) as K0. set (CI_N1_cycle_length ac) as K1.
  unfold CI_Delta0_pos in HDelta0. unfold CI_N0_curpot_change_during_N1_cycle in HDelta0.
  unfold CI_Delta1_neg in HDelta1. unfold CI_N1_curpot_change_during_N0_cycle in HDelta1.
  fold N0 K1 in HDelta0. fold N1 K0 in HDelta1.

  (* It suffices to show S0 <= K0 + K1 <= S1. *)
  apply (Nat.le_trans _ (K0 + K1)).

  (* First step : S0 <= K0 + K1. *)
  - (* Clear unnecessary information. *)
    unpack_HCI. clear Hw00 Hw01 Hw03 Hw10 Hw11 Hw12 Hw13 TwoSupplementCI TwoNeuronCI.
    fold N0 in Hw02. clear S1 HDelta1.
    (* Rearrange the Delta0 and add K0. *)
    Qlt_div (Weights N0 2) in HDelta0. Qsimpl in HDelta0. Qsimpl in HDelta0.
    Qlt_add_l (nat_to_Q K0) in HDelta0. Qsimpl in HDelta0.
    rewrite Qplus_assoc in HDelta0. rewrite <- nat_to_Q_plus in HDelta0.
    (* Unpack the ceiling property for K0 and apply it to HDelta0. *)
    assert (HK0ineq : (Tau N0 / Weights N0 2) <= nat_to_Q K0).
    { unfold N0, K0. unfold CI_N0_cycle_length. apply ceiling_nat_greater. }
    specialize (Qle_lt_trans _ _ _ HK0ineq HDelta0) as Hineq. apply Qlt_le_weak in Hineq.
    (* Isolate the nat_to_Q part. *)
    Qle_sub (Weights N0 1 / Weights N0 2) in Hineq.
    Qsimpl in Hineq. rewrite <- Qdiv_minus_distr in Hineq; trivial.
    (* Use the property of the ceiling function in Hineq to recover S0. *)
    apply ceiling_nat_least_greater_nat in Hineq. unfold N0 in Hineq.
    fold (CI_N0_steps_to_fire_from_sim ac) in Hineq. fold S0 in Hineq. apply Hineq.

  (* Second step : K0 + K1 <= S1 *)
  - (* Clear unnecessary information. *)
    unpack_HCI. clear Hw00 Hw01 Hw02 Hw03 Hw10 Hw11 Hw12 TwoSupplementCI TwoNeuronCI.
    fold N1 in Hw13. clear S0 HDelta0.
    (* Rearrange the Delta1 and add K1. *)
    Qle_div (Weights N1 3) in HDelta1. Qsimpl in HDelta1. Qsimpl in HDelta1.
    Qle_add_l (nat_to_Q K1) in HDelta1. Qsimpl in HDelta1.
    rewrite Qplus_assoc in HDelta1. rewrite <- nat_to_Q_plus in HDelta1.
    rewrite Nat.add_comm in HDelta1.
    (* Unpack the ceiling property for K1 and apply it to HDelta1. *)
    assert (HK1 : nat_to_Q K1 < Tau N1 / Weights N1 3 + 1).
    { unfold K1. unfold CI_N1_cycle_length. apply ceiling_nat_lt.
      specialize (PosTau N1) as Hpos. Qlt_div (Weights N1 3) in Hpos. Qsimpl in Hpos. lra. }
    specialize (Qle_lt_trans _ _ _ HDelta1 HK1) as Hineq.
    (* Isolate the nat_to_Q part. *)
    Qlt_sub (Weights N1 0 / Weights N1 3) in Hineq. Qsimpl in Hineq.
    assert (Harith : forall a b c, (c>0) -> a/c + 1 - b/c == (a-b)/c + 1).
    { intros a b c H. field. lra. } rewrite Harith in Hineq; try trivial. clear Harith.
    (* Use the property of the ceiling function in Hineq. *)
    assert (HS1 : (Tau N1 - Weights N1 0) / Weights N1 3 <= nat_to_Q S1).
    { apply ceiling_nat_greater. } Qle_add 1 in HS1. rewrite <- nat_to_Q_1 in HS1.
    rewrite <- nat_to_Q_plus in HS1. rewrite Nat.add_comm in HS1.
    specialize (Qlt_le_trans _ _ _ Hineq HS1) as Hineq'. rewrite <- nat_to_Q_lt in Hineq'.
    lia.
Qed.



(* Next, we show that if Delta0 <= 0 and Delta1 > 0, then S1 <= S0. *)

Proposition CI_D1_ineq : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (* Assume Delta0 <= 0 and Delta1 > 0. *)
  CI_Delta0_neg ac ->
  CI_Delta1_pos ac ->
  (* Then S1 <= S0. *)
  let S0 := CI_N0_steps_to_fire_from_sim ac in
  let S1 := CI_N1_steps_to_fire_from_sim ac in
  (S1 <= S0)%nat.
Proof.
  intros ac HCI HDelta0 HDelta1 S0 S1.
  (* Introduce the values K0, K1 in the hypotheses. *)
  set (get_neuron ac 0) as N0. set (get_neuron ac 1) as N1.
  set (CI_N0_cycle_length ac) as K0. set (CI_N1_cycle_length ac) as K1.
  unfold CI_Delta0_neg in HDelta0. unfold CI_N0_curpot_change_during_N1_cycle in HDelta0.
  unfold CI_Delta1_pos in HDelta1. unfold CI_N1_curpot_change_during_N0_cycle in HDelta1.
  fold N0 K1 in HDelta0. fold N1 K0 in HDelta1.

  (* It suffices to show S1 <= K1 + K0 <= S0. *)
  apply (Nat.le_trans _ (K1 + K0)).

  (* First step : S1 <= K1 + K0. *)
  - (* Clear unnecessary information. *)
    unpack_HCI. clear Hw00 Hw01 Hw02 Hw03 Hw10 Hw11 Hw12 TwoSupplementCI TwoNeuronCI.
    fold N1 in Hw13. clear S0 HDelta0.
    (* Rearrange the Delta1 and add K1. *)
    Qlt_div (Weights N1 3) in HDelta1. Qsimpl in HDelta1. Qsimpl in HDelta1.
    Qlt_add_l (nat_to_Q K1) in HDelta1. Qsimpl in HDelta1.
    rewrite Qplus_assoc in HDelta1. rewrite <- nat_to_Q_plus in HDelta1.
    (* Unpack the ceiling property for K1 and apply it to HDelta1. *)
    assert (HK1ineq : (Tau N1 / Weights N1 3) <= nat_to_Q K1).
    { unfold N1, K1. unfold CI_N1_cycle_length. apply ceiling_nat_greater. }
    specialize (Qle_lt_trans _ _ _ HK1ineq HDelta1) as Hineq. apply Qlt_le_weak in Hineq.
    (* Isolate the nat_to_Q part. *)
    Qle_sub (Weights N1 0 / Weights N1 3) in Hineq.
    Qsimpl in Hineq. rewrite <- Qdiv_minus_distr in Hineq; trivial.
    (* Use the property of the ceiling function in Hineq to recover S1. *)
    apply ceiling_nat_least_greater_nat in Hineq. unfold N1 in Hineq.
    fold (CI_N1_steps_to_fire_from_sim ac) in Hineq. fold S1 in Hineq. apply Hineq.

  (* Second step : K1 + K0 <= S1 *)
  - (* Clear unnecessary information. *)
    unpack_HCI. clear Hw00 Hw01 Hw03 Hw10 Hw11 Hw12 Hw13 TwoSupplementCI TwoNeuronCI.
    fold N0 in Hw02. clear S1 HDelta1.
    (* Rearrange the Delta0 and add K0. *)
    Qle_div (Weights N0 2) in HDelta0. Qsimpl in HDelta0. Qsimpl in HDelta0.
    Qle_add_l (nat_to_Q K0) in HDelta0. Qsimpl in HDelta0.
    rewrite Qplus_assoc in HDelta0. rewrite <- nat_to_Q_plus in HDelta0.
    rewrite Nat.add_comm in HDelta0.
    (* Unpack the ceiling property for K0 and apply it to HDelta0. *)
    assert (HK0 : nat_to_Q K0 < Tau N0 / Weights N0 2 + 1).
    { unfold K0. unfold CI_N0_cycle_length. apply ceiling_nat_lt.
      specialize (PosTau N0) as Hpos. Qlt_div (Weights N0 2) in Hpos. Qsimpl in Hpos. lra. }
    specialize (Qle_lt_trans _ _ _ HDelta0 HK0) as Hineq.
    (* Isolate the nat_to_Q part. *)
    Qlt_sub (Weights N0 1 / Weights N0 2) in Hineq. Qsimpl in Hineq.
    assert (Harith : forall a b c, (c>0) -> a/c + 1 - b/c == (a-b)/c + 1).
    { intros a b c H. field. lra. } rewrite Harith in Hineq; try trivial. clear Harith.
    (* Use the property of the ceiling function in Hineq. *)
    assert (HS0 : (Tau N0 - Weights N0 1) / Weights N0 2 <= nat_to_Q S0).
    { apply ceiling_nat_greater. } Qle_add 1 in HS0. rewrite <- nat_to_Q_1 in HS0.
    rewrite <- nat_to_Q_plus in HS0. rewrite Nat.add_comm in HS0.
    specialize (Qlt_le_trans _ _ _ Hineq HS0) as Hineq'. rewrite <- nat_to_Q_lt in Hineq'.
    lia.
Qed.







(** SECTION 5.5 - Edge case conditions **)

(* In this section, we talk about the "edge case conditions". These are conditions
   which lead us to the implausible scenario of N0 and N1 firing simultaneously forever,
   preventing one of the neurons from dominating.
   The conditions depend on the values of Delta0 and Delta1. *)

(* Case DX is when Delta0 and Delta1 are both negative, meaning both neurons have the
   potential to dominate.
   The edge case conditions here are: S0 = S1, and the first time either neuron fires,
   the other happens to fire too. *)

Definition CI_edge_case_conditions_DX (ac : ActiveCircuit) : Prop :=
  CI_N0_steps_to_fire_from_sim ac = CI_N1_steps_to_fire_from_sim ac /\
  exists (T : nat), CI_N0N1_fire_first_at ac T.

(* Case D0 is when Delta0 > 0 and Delta1 <= 0, meaning only N0 has the
   potential to dominate.
   The edge case conditions here are: S0 = S1, and the first time N0 fires,
   N1 happens to fire too. *)

Definition CI_edge_case_conditions_D0 (ac : ActiveCircuit) : Prop :=
  CI_N0_steps_to_fire_from_sim ac = CI_N1_steps_to_fire_from_sim ac /\
  exists (T : nat), CI_first_fire_of_N0_at ac T
    /\ firing (get_neuron_after ac 1 T) = true.

(* Case D1 is when Delta0 <= 0 and Delta1 > 0, meaning only N1 has the
   potential to dominate.
   The edge case conditions here are: S0 = S1, and the first time N1 fires,
   N0 happens to fire too. *)

Definition CI_edge_case_conditions_D1 (ac : ActiveCircuit) : Prop :=
  CI_N0_steps_to_fire_from_sim ac = CI_N1_steps_to_fire_from_sim ac /\
  exists (T : nat), CI_first_fire_of_N1_at ac T
    /\ firing (get_neuron_after ac 0 T) = true.

(* There are no edge case conditions for the case where Delta0, Delta1 are both positive,
   since in that case neither neuron can dominate anyway. *)



(* We now show that if a circuit satisfies its corresponding edge case conditions,
   then the two neurons fire simultaneously forever.
   We start with a proposition expressing this outcome. *)

Definition CI_eventually_fire_simultaneously_forever (ac : ActiveCircuit) : Prop :=
  exists (T : nat), forall (t : nat),
  firing (get_neuron_after ac 0 (t+T)) = firing (get_neuron_after ac 1 (t+T)).

(* Now, we show that the edge case conditions lead to this conclusion. *)

(* Case DX *)

Proposition CI_DX_sim : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Suppose we are in case DX and satisfy the corresponding edge case conditions. *)
  CI_Delta0_neg ac ->
  CI_Delta1_neg ac ->
  CI_edge_case_conditions_DX ac ->
  (* Then the neurons eventually fire simultaneously forever. *)
  CI_eventually_fire_simultaneously_forever ac.
Proof.
  intros ac HCI Hfiring Hleak HDelta0 HDelta1 Hedge. destruct Hedge as [HS [T Hnext]].
  unfold CI_eventually_fire_simultaneously_forever. exists T. intros t.
  rewrite Nat.add_comm. repeat rewrite <- get_neuron_after_advance_n.

  (* Advance the circuit T steps. *)
  apply (advance_circ_CI _ T) in HCI.
  apply (advance_circ_always_firing _ T) in Hfiring.
  apply (advance_circ_no_leakage _ T) in Hleak.
  rewrite (CI_Delta0_neg_invariant _ T) in HDelta0.
  rewrite (CI_Delta1_neg_invariant _ T) in HDelta1.
  rewrite <- (CI_N0_steps_to_fire_from_sim_invariant _ T) in HS.
  rewrite <- (CI_N1_steps_to_fire_from_sim_invariant _ T) in HS.
  destruct Hnext as [_ [_ [Hfire0 Hfire1]]]. unfold get_neuron_after in Hfire0, Hfire1.
  remember (advance_circ_n ac T) as ac'. clear Heqac' T ac.

  (* Apply a previous result. *)
  apply CI_simrep_implies_identical_firing; trivial.
Qed.

(* Case D0 *)

Proposition CI_D0_sim : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Suppose we are in case D0 and satisfy the corresponding edge case conditions. *)
  CI_Delta0_pos ac ->
  CI_Delta1_neg ac ->
  CI_edge_case_conditions_D0 ac ->
  (* Then the neurons eventually fire simultaneously forever. *)
  CI_eventually_fire_simultaneously_forever ac.
Proof.
  intros ac HCI Hfiring Hleak HDelta0 HDelta1 Hedge. destruct Hedge as [HS [T Hnext]].
  unfold CI_eventually_fire_simultaneously_forever. exists T. intros t.
  rewrite Nat.add_comm. repeat rewrite <- get_neuron_after_advance_n.

  (* Advance the circuit T steps. *)
  apply (advance_circ_CI _ T) in HCI.
  apply (advance_circ_always_firing _ T) in Hfiring.
  apply (advance_circ_no_leakage _ T) in Hleak.
  rewrite (CI_Delta0_pos_invariant _ T) in HDelta0.
  rewrite (CI_Delta1_neg_invariant _ T) in HDelta1.
  rewrite <- (CI_N0_steps_to_fire_from_sim_invariant _ T) in HS.
  rewrite <- (CI_N1_steps_to_fire_from_sim_invariant _ T) in HS.
  destruct Hnext as [[_ Hfire0] Hfire1]. unfold get_neuron_after in Hfire0, Hfire1.
  remember (advance_circ_n ac T) as ac'. clear Heqac' T ac.

  (* Apply a previous result. *)
  apply CI_simrep_implies_identical_firing; trivial.
Qed.

(* Case D1 *)

Proposition CI_D1_sim : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Suppose we are in case D1 and satisfy the corresponding edge case conditions. *)
  CI_Delta0_neg ac ->
  CI_Delta1_pos ac ->
  CI_edge_case_conditions_D1 ac ->
  (* Then the neurons eventually fire simultaneously forever. *)
  CI_eventually_fire_simultaneously_forever ac.
Proof.
  intros ac HCI Hfiring Hleak HDelta0 HDelta1 Hedge. destruct Hedge as [HS [T Hnext]].
  unfold CI_eventually_fire_simultaneously_forever. exists T. intros t.
  rewrite Nat.add_comm. repeat rewrite <- get_neuron_after_advance_n.

  (* Advance the circuit T steps. *)
  apply (advance_circ_CI _ T) in HCI.
  apply (advance_circ_always_firing _ T) in Hfiring.
  apply (advance_circ_no_leakage _ T) in Hleak.
  rewrite (CI_Delta0_neg_invariant _ T) in HDelta0.
  rewrite (CI_Delta1_pos_invariant _ T) in HDelta1.
  rewrite <- (CI_N0_steps_to_fire_from_sim_invariant _ T) in HS.
  rewrite <- (CI_N1_steps_to_fire_from_sim_invariant _ T) in HS.
  destruct Hnext as [[_ Hfire1] Hfire0]. unfold get_neuron_after in Hfire0, Hfire1.
  remember (advance_circ_n ac T) as ac'. clear Heqac' T ac.

  (* Apply a previous result. *)
  apply CI_simrep_implies_identical_firing; trivial.
Qed.










(** -------------------- **)
(** PART 6 - CONCLUSIONS **)
(** -------------------- **)



(** SECTION 6.1 - Possible outcomes **)

(* In this section, we formally express the possible outcomes for a circuit:
   N0 dominating, N1 dominating, or neither neuron dominating.
   (There is also the possibility of the neurons firing together forever, but
   that is discussed on the section on the edge case conditions.) *)

(* There are two conditions for a neuron to dominate: it must fire indefinitely,
   and the other neuron must eventually stop firing. We'll see below that in fact,
   with our assumptions, it suffices to only require that the other neuron stops firing. *)

(* These definitions tell us when a neuron fires indefinitely. *)

Definition CI_N0_fires_indefinitely (ac : ActiveCircuit) : Prop :=
  forall (T : nat), exists (t : nat),
  firing (get_neuron_after ac 0 (T+t)) = true.

Definition CI_N1_fires_indefinitely (ac : ActiveCircuit) : Prop :=
  forall (T : nat), exists (t : nat),
  firing (get_neuron_after ac 1 (T+t)) = true.

(* These definitions tell us when a neuron stops firing. *)

Definition CI_N0_eventually_stops_firing (ac : ActiveCircuit) :=
  exists (T : nat), forall (t : nat),
  firing (get_neuron_after ac 0 (T+t)) = false.

Definition CI_N1_eventually_stops_firing (ac : ActiveCircuit) : Prop :=
  exists (T : nat), forall (t : nat),
  firing (get_neuron_after ac 1 (T+t)) = false.



(* We can now state the definitions of our neurons dominating (or not).  *)

Definition CI_N0_dominates (ac : ActiveCircuit) : Prop :=
  CI_N0_fires_indefinitely ac /\ CI_N1_eventually_stops_firing ac.

Definition CI_N1_dominates (ac : ActiveCircuit) : Prop :=
  CI_N1_fires_indefinitely ac /\ CI_N0_eventually_stops_firing ac.

(* If neither neuron dominates, then either both neurons stop firing eventually, or
   both neurons fire indefinitely. However, with our hypotheses, we can exclude the
   case "both neurons stop firing" (thanks to corollary "CI_eventually_neuron_fires"),
   so neither neuron firing means that both neurons fire indefinitely. So, we'll use
   this condition for our conclusions. *)

Definition CI_both_neurons_fire_indefinitely (ac : ActiveCircuit) : Prop :=
  CI_N0_fires_indefinitely ac /\ CI_N1_fires_indefinitely ac.

(* Perhaps we might like to define a "neither neuron dominates" proposition as below,
   and show that it is equivalent to the "both neurons fire indefinitely" definition
   under our hypotheses.

      Definition CI_neither_neuron_dominates (ac : ActiveCircuit) : Prop :=
      ~ CI_N0_dominates ac /\ ~ CI_N1_dominates ac.

   Equivalently, we may like to show that, under our hypotheses, one of the three conditions
   above must hold.

   Unfortunately, this is a priori not possible constructively, since the above analysis
   assumes the law of excluded middle. Interestingly, proving these results does turn out
   to be possible, but only AFTER establishing all our main results.

*)



(* The following remarks show that a neuron firing indefinitely can be postponed. *)

Remark CI_N0_fires_indefinitely_postponed : forall (ac : ActiveCircuit) (n : nat),
  CI_N0_fires_indefinitely (advance_circ_n ac n) ->
  CI_N0_fires_indefinitely ac.
Proof.
  intros ac n Hfire. unfold CI_N0_fires_indefinitely in *. intros T.
  specialize (Hfire T). destruct Hfire as [t Hfire].
  rewrite get_neuron_after_advance_n in Hfire. rewrite (Nat.add_comm n) in Hfire.
  rewrite <- Nat.add_assoc in Hfire. exists (t+n)%nat. apply Hfire.
Qed.

Remark CI_N1_fires_indefinitely_postponed : forall (ac : ActiveCircuit) (n : nat),
  CI_N1_fires_indefinitely (advance_circ_n ac n) ->
  CI_N1_fires_indefinitely ac.
Proof.
  intros ac n Hfire. unfold CI_N1_fires_indefinitely in *. intros T.
  specialize (Hfire T). destruct Hfire as [t Hfire].
  rewrite get_neuron_after_advance_n in Hfire. rewrite (Nat.add_comm n) in Hfire.
  rewrite <- Nat.add_assoc in Hfire. exists (t+n)%nat. apply Hfire.
Qed.

(* The following remarks show that a neuron eventually stopping can be postponed. *)

Remark CI_N0_eventually_stops_firing_postponed : forall (ac : ActiveCircuit) (n : nat),
  CI_N0_eventually_stops_firing (advance_circ_n ac n) ->
  CI_N0_eventually_stops_firing ac.
Proof.
  intros ac n Hstop. unfold CI_N0_eventually_stops_firing in *.
  destruct Hstop as [T Hstop]. exists (n+T)%nat.
  intros t. specialize (Hstop t). rewrite get_neuron_after_advance_n in Hstop.
  rewrite Nat.add_assoc in Hstop. apply Hstop.
Qed.

Remark CI_N1_eventually_stops_firing_postponed : forall (ac : ActiveCircuit) (n : nat),
  CI_N1_eventually_stops_firing (advance_circ_n ac n) ->
  CI_N1_eventually_stops_firing ac.
Proof.
  intros ac n Hstop. unfold CI_N1_eventually_stops_firing in *.
  destruct Hstop as [T Hstop]. exists (n+T)%nat.
  intros t. specialize (Hstop t). rewrite get_neuron_after_advance_n in Hstop.
  rewrite Nat.add_assoc in Hstop. apply Hstop.
Qed.

(* The following remarks show that a neuron dominating can be postponed. *)

Remark CI_N0_dominates_postponed : forall (ac : ActiveCircuit) (n : nat),
  CI_N0_dominates (advance_circ_n ac n) ->
  CI_N0_dominates ac.
Proof.
  intros ac n Hdom. unfold CI_N0_dominates in *. destruct Hdom as [Hfire Hstop]. split.
  - apply (CI_N0_fires_indefinitely_postponed ac n Hfire).
  - apply (CI_N1_eventually_stops_firing_postponed ac n Hstop).
Qed.

Remark CI_N1_dominates_postponed : forall (ac : ActiveCircuit) (n : nat),
  CI_N1_dominates (advance_circ_n ac n) ->
  CI_N1_dominates ac.
Proof.
  intros ac n Hdom. unfold CI_N1_dominates in *. destruct Hdom as [Hfire Hstop]. split.
  - apply (CI_N1_fires_indefinitely_postponed ac n Hfire).
  - apply (CI_N0_eventually_stops_firing_postponed ac n Hstop).
Qed.




(* We note that, if one neuron stops firing, then the other fires indefinitely
   (and hence dominates). *)

Proposition CI_N0_stops_implies_N1_fires_indefinitely : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  CI_N0_eventually_stops_firing ac ->
  CI_N1_fires_indefinitely ac.
Proof.
  intros ac HCI Hfiring Hleak Hstop. unfold CI_N0_eventually_stops_firing in Hstop.

  (* Advance the circuit so that N0 no longer fires. *)
  destruct Hstop as [T Hfire0].
  apply (advance_circ_CI _ T) in HCI.
  apply (advance_circ_always_firing _ T) in Hfiring.
  apply (advance_circ_no_leakage _ T) in Hleak.
  assert (Hfire0' : forall (t : nat),
    firing (get_neuron_after (advance_circ_n ac T) 0 t) = false).
  { intros t. rewrite get_neuron_after_advance_n. apply Hfire0. } clear Hfire0.
  apply (CI_N1_fires_indefinitely_postponed _ T).
  remember (advance_circ_n ac T) as ac'. clear Heqac' T ac.

  unfold CI_N1_fires_indefinitely. intros T.
  (* Advance the circuit by T steps. *)
  apply (advance_circ_CI _ T) in HCI.
  apply (advance_circ_always_firing _ T) in Hfiring.
  apply (advance_circ_no_leakage _ T) in Hleak.
  assert (Hfire0'' : forall (t : nat),
    firing (get_neuron_after (advance_circ_n ac' T) 0 t) = false).
  { intros t. rewrite get_neuron_after_advance_n. apply Hfire0'. } clear Hfire0'.
  assert (Hconcl :
    (exists (t:nat), firing (get_neuron_after (advance_circ_n ac' T) 1 t) = true)
    -> (exists t : nat, firing (get_neuron_after ac' 1 (T + t)) = true)).
  { intros [t Ht]. exists t. rewrite <- get_neuron_after_advance_n. apply Ht. } apply Hconcl.
  remember (advance_circ_n ac' T) as ac''. clear Hconcl Heqac'' T ac'.

  (* Use a previous result to find that a neuron eventually fires. *)
  specialize (CI_eventually_neuron_fires_weak ac'' HCI Hfiring Hleak) as Hfire.
  (* Split into cases depending on which neuron fires. *)
  destruct Hfire as [t [Hfire | Hfire]].
  - (* N0 fires, but that's impossible. *)
    rewrite Hfire0'' in Hfire. discriminate Hfire.
  - (* N1 fires, and we're done. *)
    exists t. apply Hfire.
Qed.

Corollary CI_N0_stops_implies_N1_dominates : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  CI_N0_eventually_stops_firing ac ->
  CI_N1_dominates ac.
Proof.
  intros ac HCI Hfiring Hleak Hstop. unfold CI_N1_dominates. split.
  - apply CI_N0_stops_implies_N1_fires_indefinitely; trivial.
  - apply Hstop.
Qed.



Proposition CI_N1_stops_implies_N0_fires_indefinitely : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  CI_N1_eventually_stops_firing ac ->
  CI_N0_fires_indefinitely ac.
Proof.
  intros ac HCI Hfiring Hleak Hstop. unfold CI_N1_eventually_stops_firing in Hstop.

  (* Advance the circuit so that N1 no longer fires. *)
  destruct Hstop as [T Hfire1].
  apply (advance_circ_CI _ T) in HCI.
  apply (advance_circ_always_firing _ T) in Hfiring.
  apply (advance_circ_no_leakage _ T) in Hleak.
  assert (Hfire1' : forall (t : nat),
    firing (get_neuron_after (advance_circ_n ac T) 1 t) = false).
  { intros t. rewrite get_neuron_after_advance_n. apply Hfire1. } clear Hfire1.
  apply (CI_N0_fires_indefinitely_postponed _ T).
  remember (advance_circ_n ac T) as ac'. clear Heqac' T ac.

  unfold CI_N0_fires_indefinitely. intros T.
  (* Advance the circuit by T steps. *)
  apply (advance_circ_CI _ T) in HCI.
  apply (advance_circ_always_firing _ T) in Hfiring.
  apply (advance_circ_no_leakage _ T) in Hleak.
  assert (Hfire1'' : forall (t : nat),
    firing (get_neuron_after (advance_circ_n ac' T) 1 t) = false).
  { intros t. rewrite get_neuron_after_advance_n. apply Hfire1'. } clear Hfire1'.
  assert (Hconcl :
    (exists (t:nat), firing (get_neuron_after (advance_circ_n ac' T) 0 t) = true)
    -> (exists t : nat, firing (get_neuron_after ac' 0 (T + t)) = true)).
  { intros [t Ht]. exists t. rewrite <- get_neuron_after_advance_n. apply Ht. } apply Hconcl.
  remember (advance_circ_n ac' T) as ac''. clear Hconcl Heqac'' T ac'.

  (* Use a previous result to find that a neuron eventually fires. *)
  specialize (CI_eventually_neuron_fires_weak ac'' HCI Hfiring Hleak) as Hfire.
  (* Split into cases depending on which neuron fires. *)
  destruct Hfire as [t [Hfire | Hfire]].
  - (* N0 fires, and we're done. *)
    exists t. apply Hfire.
  - (* N1 fires, but that's impossible. *)
    rewrite Hfire1'' in Hfire. discriminate Hfire.
Qed.

Corollary CI_N1_stops_implies_N0_dominates : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  CI_N1_eventually_stops_firing ac ->
  CI_N0_dominates ac.
Proof.
  intros ac HCI Hfiring Hleak Hstop. unfold CI_N0_dominates. split.
  - apply CI_N1_stops_implies_N0_fires_indefinitely; trivial.
  - apply Hstop.
Qed.







(** SECTION 6.2 - Conclusions for each case **)

(* In case D0, neuron N0 dominates, unless the circuit satisfies the edge case conditions. *)

Theorem CI_D0_thm : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume we're in case D0. *)
  CI_Delta0_pos ac ->
  CI_Delta1_neg ac ->
  (* Then N0 dominates unless the circuit satisfies the edge case conditions. *)
  CI_N0_dominates ac \/ CI_edge_case_conditions_D0 ac.
Proof.
  intros ac HCI Hfiring Hleak HDelta0 HDelta1.
  (* Since Delta0 > 0, we know that N0 eventually fires at some time t. *)
  specialize (CI_N0_eventually_first ac HCI Hfiring Hleak HDelta0) as [t Hfire0].
  (* Split into cases depending on whether N1 fires at that time or not. *)
  destruct (firing (get_neuron_after ac 1 t)) eqn:Hfire1.

  (* Suppose N1 fired. That means we may be encountering the edge case conditions.
     We know that S0 <= S1 because of the values of Delta0 and Delta1, so we'll split
     into cases depending on whether S0 = S1. *)
  - specialize (CI_D0_ineq ac HCI HDelta0 HDelta1) as HS0S1.
    simplify_all_let_in HS0S1. apply Nat.le_lteq in HS0S1. destruct HS0S1 as [HS0S1 | HS0S1].

    (* In this case, S0 < S1, so we're not in the edge case conditions. *)
    + left. clear HDelta0. destruct Hfire0 as [_ Hfire0].
      (* Advance the circuit by t steps. *)
      apply (advance_circ_CI _ t) in HCI.
      apply (advance_circ_always_firing _ t) in Hfiring.
      apply (advance_circ_no_leakage _ t) in Hleak.
      rewrite (CI_Delta1_neg_invariant _ t) in HDelta1.
      unfold get_neuron_after in Hfire0, Hfire1.
      unfold S0, S1 in HS0S1. clear S0 S1.
      rewrite <- (CI_N0_steps_to_fire_from_sim_invariant _ t) in HS0S1.
      rewrite <- (CI_N1_steps_to_fire_from_sim_invariant _ t) in HS0S1.
      apply (CI_N0_dominates_postponed _ t).
      remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.

      (* Since the neurons fired simultaneously and S0 < S1, we know that N0 fires
         next alone. *)
      fold (CI_simtoN0 ac') in HS0S1.
      specialize (CI_sim_N0 ac' HCI Hfiring Hleak Hfire0 Hfire1 HS0S1) as Hnext.
      remember (CI_N0_steps_to_fire_from_sim ac') as T.
      assert (HT : (0 < T <= T)%nat).
      { rewrite HeqT. rewrite CI_N0_steps_to_fire_from_sim_S. lia. apply HCI. }
      clear HeqT HS0S1 Hfire0 Hfire1.
      destruct Hnext as [_ [Hfire1 Hfire0]]. specialize (Hfire1 T HT). clear HT.

      (* Move the circuit forward T steps. *)
      apply (advance_circ_CI _ T) in HCI.
      apply (advance_circ_always_firing _ T) in Hfiring.
      apply (advance_circ_no_leakage _ T) in Hleak.
      rewrite (CI_Delta1_neg_invariant _ T) in HDelta1.
      unfold get_neuron_after in Hfire0, Hfire1.
      apply (CI_N0_dominates_postponed _ T).
      remember (advance_circ_n ac' T) as ac''. clear Heqac'' T ac'.

      (* By a previous result, since Delta1 <= 0, N0 dominates immediately. *)
      specialize (CI_N1_never_firing ac'' HCI Hfiring Hleak HDelta1 Hfire0 Hfire1) as Hnever.
      apply (CI_N1_stops_implies_N0_dominates ac'' HCI Hfiring Hleak).
      unfold CI_N1_eventually_stops_firing. exists O. intros t. apply Hnever.

    (* In this case, S0 = S1, so we are just in the edge case conditions. *)
    + right. unfold CI_edge_case_conditions_D0. split. apply HS0S1.
      exists t. split. apply Hfire0. apply Hfire1.

  (* Suppose N1 didn't fire. Then N0 fired alone at time t. *)
  - destruct Hfire0 as [_ Hfire0]. left. clear HDelta0.
    (* Advance the circuit by t steps. *)
    apply (advance_circ_CI _ t) in HCI.
    apply (advance_circ_always_firing _ t) in Hfiring.
    apply (advance_circ_no_leakage _ t) in Hleak.
    rewrite (CI_Delta1_neg_invariant _ t) in HDelta1.
    unfold get_neuron_after in Hfire0, Hfire1.
    apply (CI_N0_dominates_postponed _ t).
    remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.

    (* By a previous result, since Delta1 <= 0, N0 dominates immediately. *)
    specialize (CI_N1_never_firing ac' HCI Hfiring Hleak HDelta1 Hfire0 Hfire1) as Hnever.
    apply (CI_N1_stops_implies_N0_dominates ac' HCI Hfiring Hleak).
    unfold CI_N1_eventually_stops_firing. exists O. intros t. apply Hnever.
Qed.



(* In case D1, neuron N1 dominates, unless the circuit satisfies the edge case conditions. *)

Theorem CI_D1_thm : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume we're in case D1. *)
  CI_Delta0_neg ac ->
  CI_Delta1_pos ac ->
  (* Then N1 dominates unless the circuit satisfies the edge case conditions. *)
  CI_N1_dominates ac \/ CI_edge_case_conditions_D1 ac.
Proof.
  intros ac HCI Hfiring Hleak HDelta0 HDelta1.
  (* Since Delta1 > 0, we know that N1 eventually fires at some time t. *)
  specialize (CI_N1_eventually_first ac HCI Hfiring Hleak HDelta1) as [t Hfire1].
  (* Split into cases depending on whether N0 fires at that time or not. *)
  destruct (firing (get_neuron_after ac 0 t)) eqn:Hfire0.

  (* Suppose N0 fired. That means we may be encountering the edge case conditions.
     We know that S1 <= S0 because of the values of Delta0 and Delta1, so we'll split
     into cases depending on whether S0 = S1. *)
  - specialize (CI_D1_ineq ac HCI HDelta0 HDelta1) as HS0S1.
    simplify_all_let_in HS0S1. apply Nat.le_lteq in HS0S1. destruct HS0S1 as [HS0S1 | HS0S1].

    (* In this case, S1 < S0, so we're not in the edge case conditions. *)
    + left. clear HDelta1. destruct Hfire1 as [_ Hfire1].
      (* Advance the circuit by t steps. *)
      apply (advance_circ_CI _ t) in HCI.
      apply (advance_circ_always_firing _ t) in Hfiring.
      apply (advance_circ_no_leakage _ t) in Hleak.
      rewrite (CI_Delta0_neg_invariant _ t) in HDelta0.
      unfold get_neuron_after in Hfire0, Hfire1.
      unfold S0, S1 in HS0S1. clear S0 S1.
      rewrite <- (CI_N0_steps_to_fire_from_sim_invariant _ t) in HS0S1.
      rewrite <- (CI_N1_steps_to_fire_from_sim_invariant _ t) in HS0S1.
      apply (CI_N1_dominates_postponed _ t).
      remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.

      (* Since the neurons fired simultaneously and S1 < S0, we know that N1 fires
         next alone. *)
      fold (CI_simtoN1 ac') in HS0S1.
      specialize (CI_sim_N1 ac' HCI Hfiring Hleak Hfire0 Hfire1 HS0S1) as Hnext.
      remember (CI_N1_steps_to_fire_from_sim ac') as T.
      assert (HT : (0 < T <= T)%nat).
      { rewrite HeqT. rewrite CI_N1_steps_to_fire_from_sim_S. lia. apply HCI. }
      clear HeqT HS0S1 Hfire0 Hfire1.
      destruct Hnext as [Hfire0 [_ Hfire1]]. specialize (Hfire0 T HT). clear HT.

      (* Move the circuit forward T steps. *)
      apply (advance_circ_CI _ T) in HCI.
      apply (advance_circ_always_firing _ T) in Hfiring.
      apply (advance_circ_no_leakage _ T) in Hleak.
      rewrite (CI_Delta0_neg_invariant _ T) in HDelta0.
      unfold get_neuron_after in Hfire0, Hfire1.
      apply (CI_N1_dominates_postponed _ T).
      remember (advance_circ_n ac' T) as ac''. clear Heqac'' T ac'.

      (* By a previous result, since Delta0 <= 0, N1 dominates immediately. *)
      specialize (CI_N0_never_firing ac'' HCI Hfiring Hleak HDelta0 Hfire0 Hfire1) as Hnever.
      apply (CI_N0_stops_implies_N1_dominates ac'' HCI Hfiring Hleak).
      unfold CI_N0_eventually_stops_firing. exists O. intros t. apply Hnever.

    (* In this case, S0 = S1, so we are just in the edge case conditions. *)
    + right. unfold CI_edge_case_conditions_D1. split. symmetry. apply HS0S1.
      exists t. split. apply Hfire1. apply Hfire0.

  (* Suppose N0 didn't fire. Then N1 fired alone at time t. *)
  - destruct Hfire1 as [_ Hfire1]. left. clear HDelta1.
    (* Advance the circuit by t steps. *)
    apply (advance_circ_CI _ t) in HCI.
    apply (advance_circ_always_firing _ t) in Hfiring.
    apply (advance_circ_no_leakage _ t) in Hleak.
    rewrite (CI_Delta0_neg_invariant _ t) in HDelta0.
    unfold get_neuron_after in Hfire0, Hfire1.
    apply (CI_N1_dominates_postponed _ t).
    remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.

    (* By a previous result, since Delta0 <= 0, N1 dominates immediately. *)
    specialize (CI_N0_never_firing ac' HCI Hfiring Hleak HDelta0 Hfire0 Hfire1) as Hnever.
    apply (CI_N0_stops_implies_N1_dominates ac' HCI Hfiring Hleak).
    unfold CI_N0_eventually_stops_firing. exists O. intros t. apply Hnever.
Qed.



(* In case DX, there are several options, depending on which neuron fires first. 
   - N0 fires first and dominates
   - N1 fires first and dominates
   - N0 and N1 fire first together, S0 < S1, and N0 dominates
   - N0 and N1 fire first together, S1 < S0, and N1 dominates
   - The edge case conditions are satisfied
*)

(* We use a few final quick definitions to state this theorem. *)

Definition CI_N0_fires_first (ac : ActiveCircuit) :=
  exists (T : nat), CI_N0_fires_first_at ac T.
Definition CI_N1_fires_first (ac : ActiveCircuit) :=
  exists (T : nat), CI_N1_fires_first_at ac T.
Definition CI_N0N1_fire_first (ac : ActiveCircuit) :=
  exists (T : nat), CI_N0N1_fire_first_at ac T.

Theorem CI_DX_thm : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume we're in case DX. *)
  CI_Delta0_neg ac ->
  CI_Delta1_neg ac ->
  (* Then there are several options. *)
  ((CI_N0_fires_first ac /\ CI_N0_dominates ac) \/
   (CI_N1_fires_first ac /\ CI_N1_dominates ac) \/
   (CI_N0N1_fire_first ac /\ CI_simtoN0 ac /\ CI_N0_dominates ac) \/
   (CI_N0N1_fire_first ac /\ CI_simtoN1 ac /\ CI_N1_dominates ac) \/
   (CI_edge_case_conditions_DX ac)).
Proof.
  intros ac HCI Hfiring Hleak HDelta0 HDelta1.
  (* We start by seeing which neuron fires first. *)
  specialize (CI_eventually_neuron_fires ac HCI Hfiring Hleak) as [t Hfire].
  destruct Hfire as [Hfire | [Hfire | Hfire]].

  - (* N0 fires first, and it dominates. *)
    left. split. unfold CI_N0_fires_first. exists t. apply Hfire.
    (* Advance the circuit by t steps. *)
    apply (advance_circ_CI _ t) in HCI.
    apply (advance_circ_always_firing _ t) in Hfiring.
    apply (advance_circ_no_leakage _ t) in Hleak.
    rewrite (CI_Delta0_neg_invariant _ t) in HDelta0.
    rewrite (CI_Delta1_neg_invariant _ t) in HDelta1.
    destruct Hfire as [_ [Hfire1 Hfire0]]. rewrite CI_N1_doesnt_fire_within_equiv in Hfire1.
    apply CI_N1_doesnt_fire_before_S in Hfire1 as [Hfire1 _].
    unfold get_neuron_after in Hfire0, Hfire1.
    apply (CI_N0_dominates_postponed _ t).
    remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.

    (* By a previous result, since N0 fires alone and Delta1 <= 0, N0 dominates. *)
    specialize (CI_N1_never_firing ac' HCI Hfiring Hleak HDelta1 Hfire0 Hfire1) as Hnever.
    apply (CI_N1_stops_implies_N0_dominates ac' HCI Hfiring Hleak).
    unfold CI_N1_eventually_stops_firing. exists O. intros t. apply Hnever.


  - (* N1 fires first, and it dominates. *)
    right. left. split. unfold CI_N1_fires_first. exists t. apply Hfire.
    (* Advance the circuit by t steps. *)
    apply (advance_circ_CI _ t) in HCI.
    apply (advance_circ_always_firing _ t) in Hfiring.
    apply (advance_circ_no_leakage _ t) in Hleak.
    rewrite (CI_Delta0_neg_invariant _ t) in HDelta0.
    rewrite (CI_Delta1_neg_invariant _ t) in HDelta1.
    destruct Hfire as [Hfire0 [_ Hfire1]]. rewrite CI_N0_doesnt_fire_within_equiv in Hfire0.
    apply CI_N0_doesnt_fire_before_S in Hfire0 as [Hfire0 _].
    unfold get_neuron_after in Hfire0, Hfire1.
    apply (CI_N1_dominates_postponed _ t).
    remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.

    (* By a previous result, since N1 fires alone and Delta0 <= 0, N1 dominates. *)
    specialize (CI_N0_never_firing ac' HCI Hfiring Hleak HDelta0 Hfire0 Hfire1) as Hnever.
    apply (CI_N0_stops_implies_N1_dominates ac' HCI Hfiring Hleak).
    unfold CI_N0_eventually_stops_firing. exists O. intros t. apply Hnever.


  - (* N0 and N1 fire simultaneously. *)
    right. right.
    (* Split into cases depending on whether S0 < S1, S1 < S0, or S0 = S1. *)
    set (CI_N0_steps_to_fire_from_sim ac) as S0.
    set (CI_N1_steps_to_fire_from_sim ac) as S1.
    specialize (Nat.lt_trichotomy S0 S1) as HS0S1. rewrite (or_comm (_ = _)) in HS0S1.
    destruct HS0S1 as [HS0S1 | [HS0S1 | HS0S1]].


    + (* S0 < S1. Then N0 dominates. *)
      left. split. unfold CI_N0N1_fire_first. exists t. apply Hfire. split. apply HS0S1.
      clear HDelta0. destruct Hfire as [_ [_ [Hfire0 Hfire1]]].
      (* First, move the circuit forward by t steps. *)
      apply (advance_circ_CI _ t) in HCI.
      apply (advance_circ_always_firing _ t) in Hfiring.
      apply (advance_circ_no_leakage _ t) in Hleak.
      rewrite (CI_Delta1_neg_invariant _ t) in HDelta1.
      unfold get_neuron_after in Hfire0, Hfire1.
      unfold S0, S1 in HS0S1. clear S0 S1.
      rewrite <- (CI_N0_steps_to_fire_from_sim_invariant _ t) in HS0S1.
      rewrite <- (CI_N1_steps_to_fire_from_sim_invariant _ t) in HS0S1.
      apply (CI_N0_dominates_postponed _ t).
      remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.

      (* Since the neurons fired simultaneously and S0 < S1, we know that N0 fires
         next alone. *)
      fold (CI_simtoN0 ac') in HS0S1.
      specialize (CI_sim_N0 ac' HCI Hfiring Hleak Hfire0 Hfire1 HS0S1) as Hnext.
      remember (CI_N0_steps_to_fire_from_sim ac') as T.
      assert (HT : (0 < T <= T)%nat).
      { rewrite HeqT. rewrite CI_N0_steps_to_fire_from_sim_S. lia. apply HCI. }
      clear HeqT HS0S1 Hfire0 Hfire1.
      destruct Hnext as [_ [Hfire1 Hfire0]]. specialize (Hfire1 T HT). clear HT.

      (* Move the circuit forward T steps. *)
      apply (advance_circ_CI _ T) in HCI.
      apply (advance_circ_always_firing _ T) in Hfiring.
      apply (advance_circ_no_leakage _ T) in Hleak.
      rewrite (CI_Delta1_neg_invariant _ T) in HDelta1.
      unfold get_neuron_after in Hfire0, Hfire1.
      apply (CI_N0_dominates_postponed _ T).
      remember (advance_circ_n ac' T) as ac''. clear Heqac'' T ac'.

      (* By a previous result, since Delta1 <= 0, N0 dominates immediately. *)
      specialize (CI_N1_never_firing ac'' HCI Hfiring Hleak HDelta1 Hfire0 Hfire1) as Hnever.
      apply (CI_N1_stops_implies_N0_dominates ac'' HCI Hfiring Hleak).
      unfold CI_N1_eventually_stops_firing. exists O. intros t. apply Hnever.


    + (* S1 < S0. Then N1 dominates. *)
      right. left. split. unfold CI_N0N1_fire_first.
      exists t. apply Hfire. split. apply HS0S1.
      clear HDelta1. destruct Hfire as [_ [_ [Hfire0 Hfire1]]].

      (* First, advance the circuit by t steps. *)
      apply (advance_circ_CI _ t) in HCI.
      apply (advance_circ_always_firing _ t) in Hfiring.
      apply (advance_circ_no_leakage _ t) in Hleak.
      rewrite (CI_Delta0_neg_invariant _ t) in HDelta0.
      unfold get_neuron_after in Hfire0, Hfire1.
      unfold S0, S1 in HS0S1. clear S0 S1.
      rewrite <- (CI_N0_steps_to_fire_from_sim_invariant _ t) in HS0S1.
      rewrite <- (CI_N1_steps_to_fire_from_sim_invariant _ t) in HS0S1.
      apply (CI_N1_dominates_postponed _ t).
      remember (advance_circ_n ac t) as ac'. clear Heqac' t ac.

      (* Since the neurons fired simultaneously and S1 < S0, we know that N1 fires
         next alone. *)
      fold (CI_simtoN1 ac') in HS0S1.
      specialize (CI_sim_N1 ac' HCI Hfiring Hleak Hfire0 Hfire1 HS0S1) as Hnext.
      remember (CI_N1_steps_to_fire_from_sim ac') as T.
      assert (HT : (0 < T <= T)%nat).
      { rewrite HeqT. rewrite CI_N1_steps_to_fire_from_sim_S. lia. apply HCI. }
      clear HeqT HS0S1 Hfire0 Hfire1.
      destruct Hnext as [Hfire0 [_ Hfire1]]. specialize (Hfire0 T HT). clear HT.

      (* Move the circuit forward T steps. *)
      apply (advance_circ_CI _ T) in HCI.
      apply (advance_circ_always_firing _ T) in Hfiring.
      apply (advance_circ_no_leakage _ T) in Hleak.
      rewrite (CI_Delta0_neg_invariant _ T) in HDelta0.
      unfold get_neuron_after in Hfire0, Hfire1.
      apply (CI_N1_dominates_postponed _ T).
      remember (advance_circ_n ac' T) as ac''. clear Heqac'' T ac'.

      (* By a previous result, since Delta0 <= 0, N1 dominates immediately. *)
      specialize (CI_N0_never_firing ac'' HCI Hfiring Hleak HDelta0 Hfire0 Hfire1) as Hnever.
      apply (CI_N0_stops_implies_N1_dominates ac'' HCI Hfiring Hleak).
      unfold CI_N0_eventually_stops_firing. exists O. intros t. apply Hnever.


    + (* S0 = S1. Then we are in the edge case conditions. *)
      right. right. unfold CI_edge_case_conditions_DX. split. apply HS0S1.
      exists t. apply Hfire.
Qed.



(* Finally, in case ND, neither neuron dominates. *)

Theorem CI_ND_thm : forall (ac : ActiveCircuit),
  (ContraInhib ac) ->
  (inputs_always_firing ac) ->
  (no_leakage ac) ->
  (* Assume we're in case ND. *)
  CI_Delta0_pos ac ->
  CI_Delta1_pos ac ->
  (* Then both neurons fire indefinitely. *)
  CI_both_neurons_fire_indefinitely ac.
Proof.
  intros ac HCI Hfiring Hleak HDelta0 HDelta1.
  unfold CI_both_neurons_fire_indefinitely. split.

  (* We show N0 fires indefinitely. *)
  - unfold CI_N0_fires_indefinitely. intros T. clear HDelta1.
    (* Move the circuit forward T steps. (The conclusion can't yet change.) *)
    apply (advance_circ_CI _ T) in HCI.
    apply (advance_circ_always_firing _ T) in Hfiring.
    apply (advance_circ_no_leakage _ T) in Hleak.
    rewrite (CI_Delta0_pos_invariant _ T) in HDelta0.
    remember (advance_circ_n ac T) as ac'.

    (* Since Delta0 > 0, we know N0 eventually fires. *)
    specialize (CI_N0_eventually ac' HCI Hfiring Hleak HDelta0) as Hfire0.
    destruct Hfire0 as [t Hfire0]. exists t. rewrite <- get_neuron_after_advance_n.
    rewrite Heqac' in Hfire0. apply Hfire0.

  (* We show N1 fires indefinitely. *)
  - unfold CI_N1_fires_indefinitely. intros T. clear HDelta0.
    (* Move the circuit forward T steps. (The conclusion can't yet change.) *)
    apply (advance_circ_CI _ T) in HCI.
    apply (advance_circ_always_firing _ T) in Hfiring.
    apply (advance_circ_no_leakage _ T) in Hleak.
    rewrite (CI_Delta1_pos_invariant _ T) in HDelta1.
    remember (advance_circ_n ac T) as ac'.

    (* Since Delta1 > 0, we know N1 eventually fires. *)
    specialize (CI_N1_eventually ac' HCI Hfiring Hleak HDelta1) as Hfire1.
    destruct Hfire1 as [t Hfire1]. exists t. rewrite <- get_neuron_after_advance_n.
    rewrite Heqac' in Hfire1. apply Hfire1.
Qed.








