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
Require Import ActiveCircuit_Prelims.







(* This document develops the concept of active circuits. *)

(** TABLE OF CONTENTS

1 - Basic definitions

2 - Advancing an active circuit

3 - Specific kinds of active circuits

4 - Circuit structure unaffected by advancing


**)





(** SECTION 1 - Basic definitions **)

(* An active circuit consists of a NeuroCircuit and a potentially unlimited number
   of external inputs which will let the circuit advance through time. *)


Record ActiveCircuit :=
  MakeAC {
      TheCircuit : NeuroCircuit;
      TheInputs : Stream (nat -> bool);
  }.

(* We coerce an ActiveCircuit to be a NeuroCircuit. *)

Coercion TheCircuit : ActiveCircuit >-> NeuroCircuit.





(** SECTION 2 - Advancing an active circuit **)

(* Use NextStepC to advance the circuit by one timestep, using the inputs
   from the input stream. *)

Definition advance_circ (ac : ActiveCircuit) : ActiveCircuit :=
  MakeAC (NextStepC ac (Streams.hd (TheInputs ac)))
                    (Streams.tl (TheInputs ac)).

(* We advance the circuit by n steps by recursively calling advance_circ. *)

Fixpoint advance_circ_n (ac : ActiveCircuit) (n : nat) : ActiveCircuit :=
  match n with
  | O => ac
  | S n' => advance_circ_n (advance_circ ac) n'
  end.

(* An alternative recursive property. *)

Proposition advance_circ_n_rec : forall (ac : ActiveCircuit) (n : nat),
  advance_circ_n ac (S n) = advance_circ (advance_circ_n ac n).
Proof.
  intros ac n. generalize dependent ac. induction n as [| n IH].
  - reflexivity.
  - intros ac. simpl. rewrite <- IH. reflexivity.
Qed.

Proposition advance_circ_n_1 : forall (ac : ActiveCircuit),
  advance_circ_n ac 1%nat = advance_circ ac.
Proof. reflexivity. Qed.

(* The advance_circ_n function applied with a sum. *)

Proposition advance_circ_n_plus : forall (ac : ActiveCircuit) (m n : nat),
  advance_circ_n ac (m + n) = advance_circ_n (advance_circ_n ac n) m.
Proof.
  intros ac m. generalize dependent ac. induction m. reflexivity.
  intros ac n. simpl. rewrite IHm. rewrite <- advance_circ_n_rec. reflexivity.
Qed.

(* We show how using advance_circ_n affects the underlying circuit and
   the stream of inputs. *)

(* For the circuit, it's equivalent to using NstepsCircuit. *)

Proposition advance_circ_n_circ : forall (ac : ActiveCircuit) (n : nat),
  TheCircuit (advance_circ_n ac n)
  = NstepsCircuit ac (hd_n_rev n (TheInputs ac)).
Proof.
  (* Simple induction when using NstepsCircuit_rec. *)
  intros ac n. generalize dependent ac. induction n as [|n' IHn].
  - intros ac. reflexivity.
  - intros ac. unfold hd_n_rev. simpl. rewrite NstepsCircuit_rec. apply IHn.
Qed.

(* For the Stream, it's equivalent to removing the first n elements. *)

Proposition advance_circ_n_str : forall (ac : ActiveCircuit) (n : nat),
  TheInputs (advance_circ_n ac n) = Str_nth_tl n (TheInputs ac).
Proof.
  intros ac n. generalize dependent ac. induction n as [|n IH].
  - reflexivity.
  - intros ac. simpl. rewrite IH. reflexivity.
Qed.

(* The following lemmas tell us that both the size and the number of supplemental
   inputs of a circuit don't change when advancing. *)

Proposition advance_circ_n_len : forall (ac : ActiveCircuit) (n : nat),
  length (ListNeuro (advance_circ_n ac n)) = length (ListNeuro ac).
Proof.
  intros ac n. rewrite advance_circ_n_circ. apply listneuro_nstep_length.
Qed.

Proposition advance_circ_n_suppl : forall (ac : ActiveCircuit) (n : nat),
  SupplInput (advance_circ_n ac n) = SupplInput ac.
Proof.
  intros ac n. generalize dependent ac. induction n as [| n IH].
  - intros ac. reflexivity.
  - intros ac. simpl. rewrite IH. reflexivity.
Qed.



(* Next, we want to be able to describe the neurons that we get when we
   advance a circuit. This is pretty easy to do using corollary get_neuron_NextStepC.
   To simplify further, we introduce the following definition. *)

Definition AC_output_map (ac : ActiveCircuit) :=
  NC_output_map ac (Streams.hd (TheInputs ac)).

(* This is the result we want. *)

Corollary AC_get_neuron_advance_circ : forall (ac : ActiveCircuit) (k : nat),
  (k < length (ListNeuro ac))%nat ->
    get_neuron (advance_circ ac) k =
      NextNeuron
        (AC_output_map ac) 
        (length (ListNeuro ac) + SupplInput ac)
        (get_neuron ac k).
Proof.
  intros ac k Hk. simpl. apply get_neuron_NextStepC. apply Hk.
Qed.

(* We also introduce the following notation for getting the neuron in an active
   circuit after advancing a certain number of times. *)

Definition get_neuron_after (ac : ActiveCircuit) (id : nat) (t : nat) : Neuron :=
  get_neuron (advance_circ_n ac t) id.

(* The following proposition is just used to make rewriting a bit easier. *)

Proposition get_neuron_after_dfn : forall (ac : ActiveCircuit) (id t : nat),
  get_neuron (advance_circ_n ac t) id = get_neuron_after ac id t.
Proof. reflexivity. Qed.

(* Combining get_neuron_after with advance_circ_n just gives a sum *)

Proposition get_neuron_after_advance : forall (ac : ActiveCircuit) (id t : nat),
  get_neuron_after (advance_circ ac) id t = get_neuron_after ac id (S t).
Proof. intros ac id t. reflexivity. Qed.

Proposition get_neuron_after_advance_n : forall (ac : ActiveCircuit) (id t1 t2 : nat),
  get_neuron_after (advance_circ_n ac t1) id t2 = get_neuron_after ac id (t1+t2).
Proof.
  intros ac id t1 t2. unfold get_neuron_after. rewrite Nat.add_comm.
  rewrite advance_circ_n_plus. reflexivity.
Qed.





(** SECTION 3 - Specific kinds of active circuits **)

(* Circuits where the supplemental inputs are always firing. *)

Definition all_firing (n : nat) := true.

Definition inputs_always_firing (c : ActiveCircuit) : Prop := 
  TheInputs c = const_stream all_firing.

(* Note: for the above definition, we say the streams are equal using strict equality (=).
   There is a built-in proposition for talking about streams being equal more
   generally ("EqSt"), but it uses strict equality for the terms of the type of the stream.
   This isn't ideal here since these streams are of type nat -> bool, and these
   shouldn't really be compared using =.
   We could define an alternative equivalence relation on "Stream A" based on an equivalence
   relation already defined on A. But, we'll leave that to another time.
*)

Remark next_suppl_inputs_always_firing : forall (ac : ActiveCircuit),
  inputs_always_firing ac -> Streams.hd (TheInputs ac) = all_firing.
Proof.
  intros ac H. unfold inputs_always_firing in H.
  rewrite H. simpl. reflexivity.
Qed.



(* Circuits with no leakage. *)

Definition no_leakage (nc : NeuroCircuit) : Prop := forall (N : Neuron),
  (In N (ListNeuro nc)) -> (Leak_Factor N == 1).

Proposition no_leakage_equiv : forall (nc : NeuroCircuit),
  (no_leakage nc) <->
  (forall (n : nat), (n < length (ListNeuro nc))%nat ->
    Leak_Factor (get_neuron nc n) == 1).
Proof.
  intros nc. split; intros H.
  - intros n Hn. unfold no_leakage in H. apply H. apply get_neuron_correct. apply Hn.
  - unfold no_leakage. intros N HN. rewrite <- (get_neuron_in _ _ HN).
    apply H. apply IdInfLen. apply HN.
Qed.





(* Rewriting NextPotential with firing *)

Lemma NextPotential_firing_true {N : Neuron} {inp : nat -> bool} {len : nat} :
  (firing N = true) ->
  (NextPotential N inp len) = (potential (Weights N) inp len).
Proof.
  intros H. unfold NextPotential. rewrite H. reflexivity.
Qed.

Lemma NextPotential_firing_false {N : Neuron} {inp : nat -> bool} {len : nat} :
  (firing N = false) ->
  (NextPotential N inp len) = (potential (Weights N) inp len)
                              + (Leak_Factor N) * (CurPot N).
Proof.
  intros H. unfold NextPotential. rewrite H. reflexivity.
Qed.





(** SECTION 4 - Circuit structure unaffected by advancing **)

(* Advancing a circuit does not affect the underlying NeuronFeatures. *)

Theorem advance_circ_NF_unaffected :
  forall (ac : ActiveCircuit) (id t : nat),
  (id < length (ListNeuro ac))%nat ->
  Feature (get_neuron_after ac id t) = Feature (get_neuron ac id).
Proof.
  intros ac id t Hid. symmetry.
  apply NF_unaffected_NstepsCircuit with
    (nc := TheCircuit ac) (inplist := hd_n_rev t (TheInputs ac)).
  - apply get_neuron_correct. apply Hid.
  - rewrite <- advance_circ_n_circ. apply get_neuron_correct.
    rewrite advance_circ_n_len. apply Hid.
  - specialize (get_neuron_correct (TheCircuit ac) id Hid) as [_ Hid']. rewrite Hid'.
    symmetry. apply get_neuron_correct. rewrite advance_circ_n_len. apply Hid.
Qed.

Corollary advance_circ_no_leakage : forall (ac : ActiveCircuit) (t : nat),
  no_leakage ac -> no_leakage (advance_circ_n ac t).
Proof.
  intros ac t H. unfold no_leakage. intros N HN.
  specialize (IdInfLen _ _ HN) as HNid. rewrite advance_circ_n_len in HNid.
  apply get_neuron_in in HN. rewrite get_neuron_after_dfn in HN. rewrite <- HN.
  rewrite advance_circ_NF_unaffected; [| apply HNid].
  apply H. apply get_neuron_correct. apply HNid.
Qed.

Corollary advance_circ_weights : forall (ac : ActiveCircuit) (id t k : nat),
  Weights (get_neuron_after ac id t) k = Weights (get_neuron ac id) k.
Proof.
  intros ac id t k.
  destruct (id <? length (ListNeuro ac))%nat eqn:Hid.
  - rewrite advance_circ_NF_unaffected. reflexivity. apply Nat.ltb_lt. apply Hid.
  - rewrite Nat.ltb_ge in Hid. unfold get_neuron_after. repeat rewrite get_neuron_default.
    reflexivity. apply Hid. rewrite advance_circ_n_len. apply Hid.
Qed.

Corollary advance_circ_tau : forall (ac : ActiveCircuit) (id t : nat),
  Tau (get_neuron_after ac id t) = Tau (get_neuron ac id).
Proof.
  intros ac id t.
  destruct (id <? length (ListNeuro ac))%nat eqn:Hid.
  - rewrite advance_circ_NF_unaffected. reflexivity. apply Nat.ltb_lt. apply Hid.
  - rewrite Nat.ltb_ge in Hid. unfold get_neuron_after. repeat rewrite get_neuron_default.
    reflexivity. apply Hid. rewrite advance_circ_n_len. apply Hid.
Qed.

Lemma advance_circ_CI : forall (ac : ActiveCircuit) (t : nat),
  ContraInhib ac -> ContraInhib (advance_circ_n ac t).
Proof.
  intros ac t H. destruct H. split.
  - rewrite <- TwoSupplementCI. apply advance_circ_n_suppl.
  - rewrite <- TwoNeuronCI. apply advance_circ_n_len.
  - intros N Hin Hid. apply get_neuron_in in Hin. rewrite get_neuron_after_dfn in Hin.
    rewrite <- Hin. repeat rewrite advance_circ_weights.
    repeat rewrite Hid. clear Hid Hin N. apply FirstNeuronCI;
    apply get_neuron_correct; rewrite TwoNeuronCI; apply Nat.lt_0_2.
  - intros N Hin Hid. apply get_neuron_in in Hin. rewrite get_neuron_after_dfn in Hin.
    rewrite <- Hin. repeat rewrite advance_circ_weights.
    repeat rewrite Hid. clear Hid Hin N. apply SecondNeuroCI;
    apply get_neuron_correct; rewrite TwoNeuronCI; apply Nat.lt_1_2.
Qed.

Lemma advance_circ_always_firing : forall (ac : ActiveCircuit) (n : nat),
  inputs_always_firing ac -> inputs_always_firing (advance_circ_n ac n).
Proof.
  intros ac n H. unfold inputs_always_firing. rewrite advance_circ_n_str.
  unfold inputs_always_firing in H. rewrite H. apply const_stream_nth_tl.
Qed.






