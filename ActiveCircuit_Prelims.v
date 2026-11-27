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




(* This document exists to set up preliminaries for the 'ActiveCircuit.v' file. *)

(** TABLE OF CONTENTS


PART A - Concepts not related to Neurons

A.1 - Streams basics

A.2 - The first n elements of a Stream



PART B - Concepts that are related to Neurons

B.1 - NstepsCircuit alternative characterization

B.2 - Functional extensionality and NextNeuron

B.3 - NstepsCircuit doesn't affect NeuronFeatures

B.4 - Advancing the circuit using get_neuron

B.5 - Contralateral Inhibition hypotheses and get_neuron

**)












(** SECTION A.1 - Streams basics **)

(* A basic result that isn't in the standard library. *)

Proposition Str_nth_S {A : Type} : forall (k : nat) (s : Stream A),
  Str_nth (S k) s = Str_nth k (Streams.tl s).
Proof. unfold Str_nth. reflexivity. Qed.

(* Defining constant streams. *)

CoFixpoint const_stream {A : Type} (a : A) : Stream A := Cons a (const_stream a).

Remark const_stream_nth_tl {A : Type} : forall (a : A) (n : nat),
  Str_nth_tl n (const_stream a) = const_stream a.
Proof.
  intros a n. induction n as [| n IH]. { reflexivity. } { simpl. apply IH. }
Qed.

Remark const_stream_nth {A : Type} : forall (a : A) (n : nat),
  Str_nth n (const_stream a) = a.
Proof.
  intros a n. unfold Str_nth. rewrite const_stream_nth_tl. reflexivity.
Qed.







(** SECTION A.2 - The first n elements of a Stream **)

(* First, we need a function that returns the first n elements of a stream. *)

Fixpoint hd_n {A : Type} (n : nat) (s : Stream A) : list A :=
  match n with
  | O => []
  | S n' => (Streams.hd s) :: (hd_n n' (Streams.tl s))
  end.

(* This proposition gives you the length of hd_n. *)

Proposition hd_n_len {A : Type} : forall (n : nat) (s : Stream A),
  length (hd_n n s) = n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - intros s. simpl. rewrite IH. reflexivity.
Qed.

(* This proposition shows what you get when applying the above with m+n. *)

Proposition hd_n_plus {A : Type} : forall (m n : nat) (s : Stream A),
  (hd_n (m+n) s) = (hd_n m s) ++ (hd_n n (Str_nth_tl m s)).
Proof.
  induction m as [| m IH].
  - intros n s. reflexivity.
  - intros n s. simpl. f_equal. apply IH.
Qed.

(* This proposition compares the elements of hd_n n s to the elements of s.
   We first need a lemma about natural numbers, though. *)

Lemma lt_S_n_stt_bool : forall (a b : nat), (S a <? S b)%nat = (a <? b)%nat.
Proof.
  intros a b. destruct (S a <? S b)%nat eqn:SltS.
  - symmetry. apply Nat.ltb_lt. apply Nat.ltb_lt in SltS. lia.
  - symmetry. apply Nat.ltb_ge. apply Nat.ltb_ge in SltS. lia.
Qed.

Proposition hd_n_nth_full {A : Type} : forall (n : nat) (s : Stream A),
  forall (k : nat) (def : A),
    nth k (hd_n n s) def = if (k <? n)%nat then Str_nth k s else def.
Proof.
  intros n s k def. generalize dependent n. generalize dependent s.
  induction k as [| k IH].
  - destruct n; reflexivity.
  - intros s n. destruct n.
    + reflexivity.
    +  simpl. rewrite lt_S_n_stt_bool. rewrite Str_nth_S. apply IH.
Qed.

Proposition hd_n_nth {A : Type} : forall (n : nat) (s : Stream A),
  forall (k : nat) (def : A), (k < n)%nat ->
    nth k (hd_n n s) def = Str_nth k s.
Proof.
  intros n s k def H. apply Nat.ltb_lt in H.
  rewrite hd_n_nth_full. rewrite H. reflexivity.
Qed.


(* Here's a function that does the inverse of the above function: it
   takes a list of elements and adds them to the front of the stream. *)

Fixpoint pad_stream {A : Type} (l : list A) (s : Stream A) : Stream A :=
  match l with
  | [] => s
  | a :: l' => Cons a (pad_stream l' s)
  end.

Proposition pad_stream_nth_full {A : Type} :
  forall (n : nat) (l : list A) (s : Stream A) (def : A),
    Str_nth n (pad_stream l s)
    = if (n <? length l)%nat then (nth n l def) else (Str_nth (n - length l) s).
Proof.
  induction n as [| n IH].
  - intros l s def. destruct l; reflexivity.
  - intros l s def. destruct l.
    + reflexivity.
    + simpl. rewrite lt_S_n_stt_bool. rewrite <- IH. unfold Str_nth. reflexivity.
Qed.


(* The hd_n and pad_stream functions are essentially inverses. *)

Theorem hd_n_pad_stream {A : Type} : forall (l : list A) (s : Stream A),
  hd_n (length l) (pad_stream l s) = l.
Proof.
  induction l as [| a l IH].
  - reflexivity.
  - intros s. simpl. f_equal. apply IH.
Qed.

Theorem pad_stream_hd_n {A : Type} : forall (n : nat) (s : Stream A),
  EqSt s (pad_stream (hd_n n s) (Str_nth_tl n s)).
Proof.
  induction n as [| n IH].
  - simpl. apply EqSt_reflex.
  - intros s. apply eqst.
    + reflexivity.
    + simpl. apply IH.
Qed.


(* For later, we'll also need a function that gets the first n elements, but in reverse. *)

Definition hd_n_rev {A : Type} (n : nat) (s : Stream A) : list A := rev (hd_n n s).








(** SECTION B.1 - NstepsCircuit alternative characterization **)

(* The function NstepsCircuit takes in parameters (nc,l), where nc is a circuit
   and l is a list of inputs. It then processes the inputs of l, one at a time,
   to move the circuit forward.

   However, this processing is done in the reverse order: for the list (x :: (y :: nil)),
   the input y is applied to the circuit first, then x. This is easier for certain proofs,
   but for active circuits, we prefer the reverse. So, we use an alternative,
   NstepsCircuit', which applies NstepsCircuit to the reverse of a list.
*)

Definition NstepsCircuit' (nc: NeuroCircuit) (inp: list (nat -> bool)) : NeuroCircuit :=
  NstepsCircuit nc (rev inp).

Remark NstepsCircuit_NstepsCircuit' : forall nc inp,
  NstepsCircuit nc inp = NstepsCircuit' nc (rev inp).
Proof.
  intros nc inp. unfold NstepsCircuit'. rewrite rev_involutive. reflexivity.
Qed.

(* The recursive property of this definition. *)

Theorem NstepsCircuit'_rec : forall (nc : NeuroCircuit)
  (h : nat -> bool) (tl : list (nat -> bool)),
    NstepsCircuit' nc (h::tl) = NstepsCircuit' (NextStepC nc h) tl.
Proof.
  intros nc h tl. rewrite <- (rev_involutive tl). remember (rev tl) as l.
  clear Heql. clear tl. induction l as [| x l' IH].
  - reflexivity.
  - unfold NstepsCircuit'. rewrite rev_involutive. simpl.
    rewrite rev_app_distr. rewrite rev_involutive. simpl.
    unfold NstepsCircuit' in IH. simpl in IH. rewrite rev_involutive in IH.
    rewrite IH. reflexivity.
Qed.

(* The following corollary shows how NstepsCircuit behaves : it applies
   the elements of its list to the circuit in reverse order. *)

Proposition NstepsCircuit_rec : forall (nc : NeuroCircuit)
  (h : nat -> bool) (l : list (nat -> bool)),
    NstepsCircuit nc (l ++ [h]) = NstepsCircuit (NextStepC nc h) l.
Proof.
  intros nc h l. repeat rewrite NstepsCircuit_NstepsCircuit'.
  rewrite rev_unit. apply NstepsCircuit'_rec.
Qed.





(** SECTION B.2 - Functional extensionality and NextNeuron **)

(* In this section, we show that the NextNeuron function is unaffected
   by functional extensionality.
   That is, if two functions inp1, inp2 are the same on all inputs (or
   even just a certain finite segment), then:
       NextNeuron inp1 len N = NextNeuron inp2 len N.
*)

Lemma potential_functional_ext :
  forall (weights : nat -> Q) (inp1 inp2 : nat -> bool) (len : nat),
    (forall (n : nat), (n < len)%nat -> inp1 n = inp2 n) ->
    (potential weights inp1 len) = (potential weights inp2 len).
Proof.
  intros weights inp1 inp2 len H. induction len as [| len IH].
  - reflexivity.
  - simpl.
    assert (Heq1 : inp1 len = inp2 len).
    { apply H. apply Nat.lt_succ_diag_r. }
    assert (Heq2 : potential weights inp1 len = potential weights inp2 len).
    { apply IH. intros n H'. apply H. apply (Nat.lt_trans n len (S len)).
      apply H'. apply Nat.lt_succ_diag_r. }
    rewrite Heq1. rewrite Heq2. reflexivity.
Qed.

Lemma NextPotential_functional_ext :
  forall (N : Neuron) (inp1 inp2 : nat -> bool) (len : nat),
    (forall (n : nat), (n < len)%nat -> inp1 n = inp2 n) ->
    (NextPotential N inp1 len) = (NextPotential N inp2 len).
Proof.
  intros N inp1 inp2 len H. unfold NextPotential.
  rewrite (potential_functional_ext _ inp1 inp2 _ H). reflexivity.
Qed.

Lemma NextNeuron_functional_ext :
  forall (inp1 inp2 : nat -> bool) (len : nat) (N : Neuron),
    (forall (n : nat), (n < len)%nat -> inp1 n = inp2 n) ->
    (NextNeuron inp1 len N) = (NextNeuron inp2 len N).
Proof.
  intros inp1 inp2 len N H. unfold NextNeuron.
  rewrite (NextPotential_functional_ext _ inp1 inp2 _ H). reflexivity.
Qed.





(** SECTION B.3 - NstepsCircuit doesn't affect NeuronFeatures **)

(* In this section, we show that applying NextStepC and NstepsCircuit
   doesn't affect the underlying NeuronFeatures of the circuit. *)

Proposition NF_unaffected_NextStepC :
  forall (nc : NeuroCircuit) (inp : nat -> bool) (N N' : Neuron),
    (In N (ListNeuro nc)) ->
    (In N' (ListNeuro (NextStepC nc inp))) ->
    (Id N = Id N') ->
    (Feature N = Feature N').
Proof.
  intros nc inp N N' Hin Hin' Hid.
  (* We'll show that N' comes from some x in nc with the same underlying NF. *)
  simpl in Hin'. unfold NextListNeuro in Hin'. apply in_map_iff in Hin'.
  destruct Hin' as [x [Hx Hinx]]. rewrite <- Hx. simpl.
  f_equal. apply (same_id_same_neuron _ _ nc). apply Hin. apply Hinx.
  (* Now we just need to show that x and N have the same ID. *)
  rewrite Hid. rewrite <- Hx. simpl. reflexivity.
Qed.

Proposition NF_unaffected_NstepsCircuit :
  forall (nc : NeuroCircuit) (inplist : list (nat -> bool)) (N N' : Neuron),
    (In N (ListNeuro nc)) ->
    (In N' (ListNeuro (NstepsCircuit nc inplist))) ->
    (Id N = Id N') ->
    (Feature N = Feature N').
Proof.
  intros nc inplist. generalize dependent nc. induction inplist as [| inp inplist IH].
  - intros nc N N' Hin Hin' Hid. f_equal. apply (same_id_same_neuron _ _ nc).
    apply Hin. apply Hin'. apply Hid.
  - intros nc N NSn Hin Hin' Hid.
    (* Get the neuron Nn in the circuit after n = length inplist steps, and
       apply the induction hypothesis to N and Nn. *)
    specialize (len_inf_in_listneuro (Id N) (NstepsCircuit nc inplist)) as HNn.
    rewrite listneuro_nstep_length in HNn.
    pose proof (HNn (IdInfLen _ _ Hin)) as [Nn [HinNn HidNn]].
    symmetry in HidNn. specialize (IH nc N Nn Hin HinNn HidNn). rewrite IH.
    (* Now, apply the previous result. *)
    apply NF_unaffected_NextStepC with (nc := (NstepsCircuit nc inplist)) (inp := inp).
    apply HinNn. apply Hin'. rewrite <- HidNn. apply Hid.
Qed.













(** SECTION B.4 - Advancing the circuit and get_neuron **)

(* In this section, we show how various functions which advance a NeuroCircuit,
   such as NextNeuroInNC and NextStepC, can be expressed using the get_neuron
   function. *)

(* First, we introduce a function which creates a map nat->bool which gives us
   the inputs that will be used to calculate a Neuron's potential.
   - For k < length (ListNeuro nc), we use get_neuron to get the kth neuron of the
     circuit, and look at whether it fired.
   - Otherwise, we use the supplemental inputs provided. *)

Definition NC_output_map (nc : NeuroCircuit) (supplInp : nat -> bool) (k : nat) :=
  if (k <? (length (ListNeuro nc)))%nat
  then (firing (get_neuron nc k))
  else (supplInp k).

(* We can express NextNeuroInNC using the above map. *)

Proposition NextNeuroInNC_using_get_neuron :
  forall (nc : NeuroCircuit) (supplInp : nat -> bool) (N : Neuron),
    (NextNeuroInNC nc supplInp N) =
    (NextNeuron (NC_output_map nc supplInp) (length (ListNeuro nc) + SupplInput nc) N).
Proof.
  intros nc supplInp N.
  unfold NextNeuroInNC. unfold NC_output_map. reflexivity.
Qed.


(* Next, we show that if we apply NextStepC to a circuit nc and we want to find the
   neuron with id=k using get_neuron, it's the same as applying NextNeuroInNC to
   get_neuron nc k. *)

Proposition get_neuron_NextStepC_commute :
  forall (nc : NeuroCircuit) (id : nat) (inp : nat -> bool),
    (id < length (ListNeuro nc))%nat ->
    get_neuron (NextStepC nc inp) id = NextNeuroInNC nc inp (get_neuron nc id).
Proof.
  intros nc k inp H1.
  (* The neuron N = get_neuron nc k is uniquely determined as the neuron
     in Listneuro nc with ID = k. *)
  apply get_neuron_correct in H1 as [H2 H3].
  remember (get_neuron nc k) as N. clear HeqN.
  (* We let Nnext be the 'next step' neuron of N. *)
  remember (NextNeuroInNC nc inp N) as Nnext.
  (* Its ID is also k. *)
  assert (HkId : k = Id (Feature Nnext)).
  { rewrite HeqNnext. simpl. symmetry. apply H3. }
  rewrite HkId.
  (* By proposition, get_neuron_in, it just suffices to show that Nnext is in the list. *)
  apply get_neuron_in. rewrite HeqNnext. unfold NextStepC. simpl.
  unfold NextListNeuro. apply in_map. apply H2.
Qed.

(* Combining the two previous propositions gives a nice result. *)

Corollary get_neuron_NextStepC :
  forall (nc : NeuroCircuit) (id : nat) (supplInp : nat -> bool),
    (id < length (ListNeuro nc))%nat ->
      get_neuron (NextStepC nc supplInp) id =
        NextNeuron (NC_output_map nc supplInp)
                   (length (ListNeuro nc) + SupplInput nc)
                   (get_neuron nc id).
Proof.
  intros nc id supplInp H.
  rewrite get_neuron_NextStepC_commute; [| apply H].
  apply NextNeuroInNC_using_get_neuron.
Qed.





(** SECTION B.5 - Contralateral Inhibition hypotheses and get_neuron **)

(* A way to rephrase the ContraInhibition hypotheses using get_neuron. *)

(* First, a specialization of get_neuron_correct to the case of a CI circuit,
   where there are only two neurons. *)

Proposition CI_get_neuron_correct : forall (nc : NeuroCircuit),
  (ContraInhib nc) ->
  (In (get_neuron nc 0) (ListNeuro nc))
  /\ (In (get_neuron nc 1) (ListNeuro nc))
  /\ (Id (get_neuron nc 0) = 0%nat)
  /\ (Id (get_neuron nc 1) = 1%nat).
Proof.
  intros nc H. destruct H.
  pose proof (get_neuron_correct nc 0) as H0. rewrite TwoNeuronCI in H0.
  pose proof (get_neuron_correct nc 1) as H1. rewrite TwoNeuronCI in H1.
  specialize (H0 Nat.lt_0_2). specialize (H1 Nat.lt_1_2).
  split. apply H0. split. apply H1. split. apply H0. apply H1.
Qed.


Proposition CI_get_neuron_weights_0 : forall (nc : NeuroCircuit),
  (ContraInhib nc) ->
  let N0 := (get_neuron nc 0) in
       Weights N0 1 < 0
    /\ Weights N0 2 > 0
    /\ Weights N0 3 == 0.
Proof.
  intros nc HCI N0.
  (* Use proposition CI_get_neuron_correct. *)
  pose proof HCI as HCI'. apply CI_get_neuron_correct in HCI' as [Hin [_ [Hid _]]].
  fold N0 in Hin. fold N0 in Hid.
  (* Get the weights property from HCI. *)
  destruct HCI as [_ _ Hweights0 _]. specialize (Hweights0 N0 Hin Hid).
  apply Hweights0.
Qed.

Proposition CI_get_neuron_weights_1 : forall (nc : NeuroCircuit),
  (ContraInhib nc) ->
  let N1 := (get_neuron nc 1) in
       Weights N1 0 < 0
    /\ Weights N1 2 == 0
    /\ Weights N1 3 > 0.
Proof.
  intros nc HCI N1.
  (* Use proposition CI_get_neuron_correct. *)
  pose proof HCI as HCI'. apply CI_get_neuron_correct in HCI' as [_ [Hin [_ Hid]]].
  fold N1 in Hin. fold N1 in Hid.
  (* Get the weights property from HCI. *)
  destruct HCI as [_ _ _ Hweights1]. specialize (Hweights1 N1 Hin Hid).
  apply Hweights1.
Qed.




