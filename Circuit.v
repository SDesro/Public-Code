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
Require Import Facts Neuron SortList.





(**

  TABLE OF CONTENTS

    SECTION 1 - CIRCUIT DEFINITION AND BASIC PROPERTIES

    SECTION 2 - INITIAL CIRCUITS

    SECTION 3 - GETTING NEURONS FROM A CIRCUIT

    SECTION 4 - ADVANCING THE CIRCUIT

    SECTION 5 - WELL-FORMED CIRCUITS

    SECTION 6 - VARIOUS LEMMAS

    SECTION 7 - NEURONS WITH SINGLE INPUTS INSIDE CIRCUITS

    SECTION 8 - EQUIVALENCE OF CIRCUITS

    SECTION 9 - MISC FACTS

    SECTION 10 - NEURON PROPERTIES AT THE CIRCUIT LEVEL

**)






(** SECTION 1 - CIRCUIT DEFINITION AND BASIC PROPERTIES **)

(* We start with the description of a neuronal circuit. *)

Record NeuroCircuit :=
  MakeCircuit {
      Time : nat;
      ListNeuro : list Neuron;
      SupplInput : nat;
      IdNeuroDiff : forall n m l1 l2 l3,
        ListNeuro = l1 ++ n :: l2 ++ m :: l3 -> Id n <> Id m;
      IdInfLen : forall n,
        In n ListNeuro ->
        (Id n < length ListNeuro)%nat;
      TimeNeuro : forall n,
        In n ListNeuro ->
        length (Output n) = (Time + 1)%nat; 
    }.



(* The conditions IdNeuroDiff and IdInfLen ensure that the list of neurons in a circuit
   consists of neurons with IDs 0, 1, ..., length ListNeuro - 1.
   The lemmas below show that this is the case. *)

(* First, if two neurons in a circuit have the same ID, then they are the same neuron.
   (This is a direct consequence of condition IdNeuroDiff.) *)

Lemma same_id_same_neuron : forall n1 n2 nc,
    In n1 (ListNeuro nc) ->
    In n2 (ListNeuro nc) ->
    Id n1 = Id n2 ->
    n1 = n2.
Proof.
  intros n1 n2 nc Hn1 Hn2 Hid.
  (* Write ListNeuro nc as l1 ++ n1 :: l2. Then n1 = n2 or n2 is in one of the halves. *)
  apply in_split in Hn1 as [l1 [l2 Hn1]]. rewrite Hn1 in Hn2.
  apply in_app_or in Hn2 as [Hn2 | [Hn2 | Hn2]].
  - (* We can write ListNeuro nc = l0' ++ n2 :: l1' ++ n1 :: l2 and apply IdNeuroDiff. *)
    apply in_split in Hn2 as [l0' [l1' Hn2]]. subst.
    rewrite <- app_assoc, <- app_comm_cons in Hn1.
    apply IdNeuroDiff in Hn1. exfalso. apply Hn1. symmetry. apply Hid.
  - (* We have n1 = n2, as desired. *)
    apply Hn2.
  - (* We can write ListNeuro nc = l1 ++ n1 :: l2' ++ n2 :: l3' and apply IdNeuroDiff. *)
    apply in_split in Hn2 as [l2' [l3' Hn2]]. subst.
    apply IdNeuroDiff in Hn1. exfalso. apply Hn1. apply Hid.
Qed.



(* Next, we want to show that for any ID that is within range (i.e. from zero to
   length ListNeuro - 1), there is a neuron with that ID.
   To do so, we'll first prove that for any circuit "nc", there is a circuit "nc'" with the
   same neurons but where the list of neurons in "nc'" is sorted by ID. *)

Lemma exists_sorted_nc_part : forall nc,
  exists nc',
    Sorted (fun (x y : Neuron) => (Id x < Id y)%nat) (ListNeuro nc') /\
      (forall n, In n (ListNeuro nc) <-> In n (ListNeuro nc')) /\
      length (ListNeuro nc) = length (ListNeuro nc').
Proof.
  intros nc.
  assert (forall n m l1 l2 l3,
             sort_list _ (ListNeuro nc) (fun (x : Neuron) => Id x) =
               l1 ++ n :: l2 ++ m :: l3 -> Id n <> Id m) as H.
  { intros n m l1 l2 l3 H.
    apply sort_list_app_inj2 in H as [l1' [l2' [l3' [H|H]]]].
    now apply IdNeuroDiff in H.
    apply IdNeuroDiff in H.
    now apply not_eq_sym. }
  assert (forall n : Neuron,
    In n (sort_list _ (ListNeuro nc) (fun (x : Neuron) => Id x)) ->
    (Id n < length (sort_list _ (ListNeuro nc) (fun (x : Neuron) => Id x)))%nat)
  as H0.
  { intros x Hin.
    apply sort_list_in in Hin.
    rewrite <- sort_list_length.
    now apply IdInfLen. }
  assert (forall n : Neuron,
             In n (sort_list _ (ListNeuro nc) (fun x => Id x)) ->
             length (Output n) = (Time nc + 1)%nat) as H1.
  { intros x Hin.
    apply sort_list_in in Hin.
    now apply TimeNeuro. }
  exists (MakeCircuit (Time nc)
                      (sort_list _ (ListNeuro nc) (fun (x : Neuron) => Id x))
                      (SupplInput nc) H H0 H1 ).
  unfold ListNeuro at 1 4 7.
  split; [|split; [apply sort_list_in|apply sort_list_length]].
  clear H H0 H1.
  specialize (IdNeuroDiff nc) as H.
  induction (ListNeuro nc) as [|hd tl IH].
  apply Sorted_nil.
  simpl.
  apply sort_list_aux_sorted.
  intros n Hin.
  apply sort_list_in in Hin.
  apply in_split in Hin as [l1 [l2 Hin]].
  subst.
  apply (H _ _ [] l1 l2); trivial.
  apply IH.
  intros n m l1 l2 l3 H0.
  apply (H _ _ (hd :: l1) l2 l3).
  subst.
  apply app_comm_cons.
Qed.

(* For every id < length (ListNeuro nc), there is a neuron in the list with that ID. *)

Lemma len_inf_in_listneuro : forall id nc,
    (id < length (ListNeuro nc))%nat ->
    exists n, In n (ListNeuro nc) /\ Id n = id.
Proof.
  intros id nc Hlen.
  assert (Hsort := exists_sorted_nc_part nc).
  destruct Hsort as [nc' [Hsort [Hin Hlen2]]].
  rewrite Hlen2 in Hlen.
  assert (exists n : Neuron, In n (ListNeuro nc') /\ Id n = id) as H.
  - assert (Hinf := IdInfLen nc').
    clear Hlen2 Hin.
    revert Hlen.
    assert (Hn := Nat.eq_refl (length (ListNeuro nc'))).
    revert Hn.
    set (n:= length (ListNeuro nc')) at 2.
    clearbody n.
    revert Hsort Hinf.
    set (l := ListNeuro nc'). 
    clearbody l.
    revert l.
    (* We now show by induction on n the following statement:
       If l is a list of length n whose elements are strictly increasing, and
       each element is < n, then every element < n appears in l.
       For the inductive step, pick some k < n+1, and write l = l' ++ [x].
       If k < n, then since l' is a list of length n whose elements are strictly increasing,
       then we can find k in l'. (Each element of l' is < x <= n, because x < S n.)
       If k = n, then apply lemma sorted_eq_length_fst_eq.
    *)
    induction n as [|m IH]; intros l Hsort Hinf Hlen H.
    * apply length_zero_iff_nil in Hlen. subst.
      now destruct (Nat.nlt_0_r id).
    * apply length_S_last_elt in Hlen as [y [l3 [H0 H1]]].
      subst l.
      rewrite length_app in H.
      rewrite Nat.add_1_r in H.
      apply PeanoNat.lt_n_Sm_le in H.
      apply Nat.le_lteq in H as [H0|H0].
      -- apply Sorted_app1 in Hsort as Hsort'.
         apply IH in Hsort'; trivial.
         destruct Hsort' as [n [Hsort1 Hsort2]].
         exists n.
         split; trivial.
         apply in_or_app; now left.
         intros x H2.
         assert (Id y < length (l3 ++ [y]))%nat.
         apply (Hinf y).
         apply in_or_app; right; now left.
         assert (Id x < Id y)%nat.
         apply in_split in H2 as [l4 [l5 Hin]].
         subst.
         rewrite <- ! app_assoc in Hsort.
         apply Sorted_app2 in Hsort.
         rewrite <- app_comm_cons in Hsort.
         apply Sorted_extends in Hsort as H4; [|intros x' y' z; apply Nat.lt_trans].
         apply (proj1 (Forall_forall _ _)) with y in H4; trivial.
         apply in_or_app.
         right; now left.
         apply Nat.le_succ_l in H3.
         apply (Nat.le_lt_trans _ _ _ H3) in H.
         rewrite length_app in H.
         rewrite Nat.add_1_r in H.
         apply Nat.le_succ_l.
         now apply PeanoNat.lt_S_n.
      -- exists y; split.
         apply in_or_app; right; now left.
         rewrite H0.
         symmetry.
         apply (sorted_eq_length_fst_eq _ (fun (x : Neuron) => Id x) y l3 []); trivial.
  - destruct H as [n [H H0]].
    exists n; split; trivial.
    now apply Hin.
Qed.















(** SECTION 2 - INITIAL CIRCUITS **)

(* Definition of an initial circuit. *)

Definition is_initial (nc : NeuroCircuit) :=
  forall n, In n (ListNeuro nc) -> is_initial_neuro n.

(* A few simple properties. *)

(* In an initial circuit, the output of every neuron is [false]. *)

Lemma is_initial_output : forall nc,
    is_initial nc ->
    forall n, In n (ListNeuro nc) -> Output n = [false].
Proof.
  intros nc H n Hin. apply H. apply Hin.
Qed.

(* In an initial circuit, the current potential of every neuron is zero. *)

Lemma is_initial_curpot : forall nc,
    is_initial nc ->
    forall n, In n (ListNeuro nc) -> CurPot n == 0.
Proof.
  intros nc H x Hin. apply H. apply Hin.
Qed.

(* In an initial circuit with at least one neuron, the time is zero. *)

Lemma is_initial_time : forall nc,
    is_initial nc ->
    (0 < length (ListNeuro nc))%nat ->
    Time nc = 0%nat.
Proof.
  intros nc H Hlen.
  apply len_inf_in_listneuro in Hlen as [n [Hin Hid]].
  apply is_initial_output in Hin as Hout; trivial.
  assert (length (Output n) = 0 + 1)%nat as H0.
  now rewrite Hout.
  rewrite (TimeNeuro _ _ Hin) in H0.
  now apply Nat.add_cancel_r in H0.
Qed.











(** SECTION 3 - GETTING NEURONS FROM A CIRCUIT **)

(* This function searches for a neuron with a given ID in a circuit.
   If it cannot find such a neuron, it returns 'NeuronEmpty' as a default.
   The default case will mostly not make a difference. *)

Definition get_neuron (nc : NeuroCircuit) (id : nat) : Neuron :=
  match find (fun (N : Neuron) => Id N =? id)%nat (ListNeuro nc) with
  | Some N => N
  | None => NeuronEmpty
  end.

(* The following two properties show that this definition behaves
   the way we want. *)

Proposition get_neuron_in : forall (nc : NeuroCircuit) (N : Neuron),
  In N (ListNeuro nc) -> get_neuron nc (Id N) = N.
Proof.
  intros nc N Hin. unfold get_neuron.
  (* Go by cases on whether we find the neuron; in case we don't, there will be a
     contradiction. *)
  destruct (find (fun x : Neuron => Id x =? Id N)%nat (ListNeuro nc)) as [N' |] eqn:Hfind.
  - (* We found the neuron. *)
    apply find_some in Hfind as [Hin' Hid]. apply Nat.eqb_eq in Hid.
    apply (same_id_same_neuron _ _ _ Hin' Hin Hid).
  - (* We didn't find the neuron, which is impossible. *)
    exfalso. specialize (find_none _ _ Hfind N Hin) as Hid. simpl in Hid.
    apply Nat.eqb_neq in Hid. apply Hid. reflexivity.
Qed.

Proposition get_neuron_correct : forall (nc : NeuroCircuit) (id : nat),
  (id < length (ListNeuro nc))%nat ->
  (In (get_neuron nc id) (ListNeuro nc))
  /\ (Id (Feature (get_neuron nc id)) = id).
Proof.
  intros nc id H. apply len_inf_in_listneuro in H as [N [H1 H2]].
  apply get_neuron_in in H1 as H3. rewrite H2 in H3. rewrite H3.
  split. apply H1. apply H2.
Qed.

(* A proposition about the default case. *)

Proposition get_neuron_default : forall (nc : NeuroCircuit) (id : nat),
  (id >= length (ListNeuro nc))%nat -> (get_neuron nc id = NeuronEmpty).
Proof.
  intros nc id Hid. unfold get_neuron. rewrite find_none_converse. reflexivity.
  intros N HIn. apply IdInfLen in HIn.
  specialize (Nat.lt_le_trans _ _ _ HIn Hid) as H.
  apply Nat.eqb_neq. intros H'. rewrite H' in H. apply (Nat.lt_irrefl id). apply H.
Qed.

(* A fact about the weights of "get_neuron". *)

Lemma get_neuron_weights : forall (nc : NeuroCircuit) (id : nat),
  (id < length (ListNeuro nc))%nat ->
  (Weights (get_neuron nc id) id == 0).
Proof.
  intros nc id H. remember (get_neuron nc id) as N.
  assert (Hid : Id N = id).
  { rewrite HeqN. apply get_neuron_correct. apply H. }
  rewrite <- Hid. apply WId.
Qed.











(** SECTION 4 - ADVANCING THE CIRCUIT **)

(* In this section, we develop functions that "advance" the circuit. That is, given
   some data for the external inputs, we update the current potentials of each neuron
   in the circuit.

   In fact, what this means is we construct a new circuit with the updated values. In
   order to do so, we'll need lemmas to prove correctness in addition to functions that
   perform the necessary computation. *)



(* We start by defining the function "NextNeuroInNC". It takes a circuit, some data
   for external inputs ("inp"), and a Neuron, and creates the updated version of that
   Neuron obtained by processing the inputs of the circuit and the external inputs. *)

Definition NextNeuroInNC (nc : NeuroCircuit) (inp : nat -> bool) := NextNeuron
  (fun x => if (x <? length (ListNeuro nc))%nat
            then firing (get_neuron nc x)
            else inp x)
  (length (ListNeuro nc) + SupplInput nc).

(* The following function applies "NextNeuroInNC" to every neuron in a
   circuit, yielding a list of updated neurons. *)

Definition NextListNeuro (nc : NeuroCircuit) (inp : nat -> bool) :=
  (map (NextNeuroInNC nc inp) (ListNeuro nc)).



(* We are now ready to prove some results about the functions defined above. This will
   eventually show that they can be used to define a valid circuit. *)

(* The NextNeuroInNC function preserves the underlying NeuronFeature. *)

Lemma NextNeuroInNC_neuro_same_feature : forall nc inp n,
    Feature (NextNeuroInNC nc inp n) = Feature n.
Proof.
  intros nc inp n.
  unfold NextNeuroInNC.
  apply next_neuro_same_feature.
Qed.

(* The list obtained from NextListNeuro still satisfies the "IdNeuroDiff" property of
   a circuit. *)

Lemma id_neuro_diff_next :
  forall (nc : NeuroCircuit) inp (n m : Neuron) (l1 l2 l3 : list Neuron),
    NextListNeuro nc inp = l1 ++ n :: l2 ++ m :: l3 ->
    Id n <> Id m.
Proof.
  intros nc inp n m l1 l2 l3 H.
  unfold NextListNeuro in H.
  apply map_list_app_inj in H as [n' [l1' [l [H [H1 [H2 H3]]]]]].
  apply map_list_app_inj in H2 as [m' [l2' [l3' [H2 [H4 [H5 H6]]]]]].
  subst.
  apply IdNeuroDiff in H.
  now rewrite 2 NextNeuroInNC_neuro_same_feature.
Qed.

(* The list obtained from NextListNeuro still satisfies the "IdInfLen" property of
   a circuit. *)

Lemma idinf_next : forall (nc : NeuroCircuit) inp (n : Neuron),
    In n (NextListNeuro nc inp) ->
    (Id n < length (NextListNeuro nc inp))%nat.
Proof.
  intros nc inp n H.
  unfold NextListNeuro in *.
  rewrite length_map.
  apply in_map_iff in H as [n0 [H H0]].
  subst.
  apply IdInfLen in H0.
  now rewrite NextNeuroInNC_neuro_same_feature.
Qed.

(* For each neuron in the list obtained from NextListNeuro, the length of its output list
   is one more than the previous time value. *)

Lemma next_time : forall nc inp n,
    In n (NextListNeuro nc inp) ->
    length (Output n) = (Time nc + 1 + 1)%nat.
Proof.
  intros nc inp n H.
  unfold NextListNeuro in *.
  apply in_map_iff in H as [n0 [H H0]].
  apply (TimeNeuro nc) in H0.
  subst.
  unfold NextNeuron, Output at 1.
  simpl.
  rewrite H0.
  now rewrite 2 Nat.add_1_r.
Qed.




(* With the above results established, we can use "NextListNeuro" to create an updated
   circuit based on external inputs, though we don't use it by name (it
   makes certain things simpler). *)

Definition NextStepC (nc : NeuroCircuit) (inp : nat -> bool) :=
  MakeCircuit (Time nc + 1)%nat (map (NextNeuroInNC nc inp) (ListNeuro nc)) (SupplInput nc)
    (id_neuro_diff_next nc inp) (idinf_next nc inp) (next_time _ _).

(* This function iterates NextStepC on a list of input sequences. Note that the inputs
   are processed in reverse order: the head of the list of inputs is the last set of
   inputs to be applied to the circuit. *)

Fixpoint NstepsCircuit (nc: NeuroCircuit) (inp: list (nat -> bool)) : NeuroCircuit :=
  match inp with
  | nil => nc
  | h::tl => (NextStepC (NstepsCircuit nc tl) h) 
  end.

(* We remark that the above function preserves the length and number of supplemental inputs
   of a circuit. *)

Lemma listneuro_nstep_length : forall inp nc,
    length (ListNeuro (NstepsCircuit nc inp)) = length (ListNeuro nc).
Proof.
  intros inp nc.
  induction inp as [|i inp IH]; trivial.
  simpl.
  unfold NextListNeuro.
  now rewrite length_map.
Qed.

Lemma listneuro_nstep_supplinput : forall inp nc,
    SupplInput (NstepsCircuit nc inp) = SupplInput nc.
Proof.
  intros inp nc.
  induction inp as [|i inp IH]; trivial.
Qed.

(* The following functions let us obtain the output and current potential of a neuron
   in a circuit after processing a list of input sequences. *)

Definition output_neuron nc inp id := Output (get_neuron (NstepsCircuit nc inp) id).

Definition curpot_neuron nc inp id := CurPot (get_neuron (NstepsCircuit nc inp) id).












(** SECTION 5 - WELL-FORMED CIRCUITS **)

(* A circuit is well-formed if each of its neurons is well-formed. *)

Definition well_formed_circuit nc :=
  (forall n : Neuron, In n (ListNeuro nc) -> well_formed_neuron n).

(* We note that applying NextStepC or NstepsCircuit preserves well-formedness. *)

Lemma well_formed_nstep : forall inp nc,
    well_formed_circuit nc ->
    well_formed_circuit (NextStepC nc inp).
Proof.
  intros inp nc H n Hin.
  simpl in Hin.
  unfold NextListNeuro in Hin.
  apply in_map_iff in Hin as [n' [Hin1 Hin2]].
  subst.
  apply H in Hin2.
  unfold NextNeuroInNC.
  now apply well_formed_nextneuron.
Qed.

Lemma well_formed_nstepcir : forall inp nc,
    well_formed_circuit nc ->
    well_formed_circuit (NstepsCircuit nc inp).
Proof.
  intros inp nc H.
  induction inp as [|i inp IH]; trivial.
  simpl.
  now apply well_formed_nstep.
Qed.











(** SECTION 6 - VARIOUS LEMMAS **)


(* The following two lemmas use "curpot_neuron" and "output_neuron", which look at a neuron
   after updating the circuit with a list of input sequences, but in this case, the list
   of inputs is empty. So, we just have the current potential of the original neuron. *)

Lemma curpot_neuron_CurPot : forall n nc,
    In n (ListNeuro nc) ->
    curpot_neuron nc [] (Id n) = CurPot n.
Proof.
  intros n nc H.
  unfold curpot_neuron.
  simpl.
  now rewrite (get_neuron_in _ _ H).
Qed.

Lemma output_neuron_Output : forall n nc,
    In n (ListNeuro nc) ->
    output_neuron nc [] (Id n) = Output n.
Proof.
  intros n nc H.
  unfold output_neuron.
  simpl.
  now rewrite (get_neuron_in _ _ H).
Qed.

(* Given a neuron "n" in a circuit, if we advance the circuit by a certain number of steps,
   we find a new version "n'" of "n" in the advanced circuit. In particular, "n'" has
   the same NeuronFeature as "n", and its output and current potential are determined
   by the "output_neuron" and "curpot_neuron" functions. *)

Lemma in_listneuro_nstepnc : forall n nc inp,
    In n (ListNeuro nc) ->
    exists n',
      In n' (ListNeuro (NstepsCircuit nc inp)) /\
        Feature n = Feature n' /\
        Output n' = output_neuron nc inp (Id n) /\
        CurPot n' = curpot_neuron nc inp (Id n).
Proof.
  intros n nc inp H.
  induction inp as [|i inp IH].
  - exists n; repeat split; trivial.
    unfold output_neuron.
    simpl.
    rewrite get_neuron_in; trivial.
    unfold curpot_neuron.
    simpl.
    rewrite get_neuron_in; trivial.
  - simpl.
    unfold NextListNeuro.
    destruct IH as [n1 [IH1 [IH2 [IH3 IH4]]]].
    exists (NextNeuron
              (fun x : nat =>
                 if (x <? length (ListNeuro (NstepsCircuit nc inp)))%nat
                 then firing (get_neuron (NstepsCircuit nc inp) x)
                 else i x)
              (length (ListNeuro (NstepsCircuit nc inp)) +
                 SupplInput (NstepsCircuit nc inp)) n1).
    repeat split.
    * now apply in_map.
    * now rewrite next_neuro_same_feature.
    * unfold output_neuron.
      rewrite IH2.
      rewrite <- (next_neuro_same_feature 
        (fun x : nat => if (x <? length (ListNeuro (NstepsCircuit nc inp)))%nat
                        then firing (get_neuron (NstepsCircuit nc inp) x)
                        else i x) n1 (length (ListNeuro (NstepsCircuit nc inp))
                                      + SupplInput (NstepsCircuit nc inp))).
      rewrite get_neuron_in; trivial.
      simpl.
      unfold NextNeuroInNC.
      now apply in_map.
    * unfold curpot_neuron.
      rewrite IH2.
      rewrite <- (next_neuro_same_feature
        (fun x : nat => if (x <? length (ListNeuro (NstepsCircuit nc inp)))%nat
                        then firing (get_neuron (NstepsCircuit nc inp) x)
                        else i x) n1 (length (ListNeuro (NstepsCircuit nc inp))
                                      + SupplInput (NstepsCircuit nc inp))).
      rewrite get_neuron_in; trivial.
      simpl.
      unfold NextNeuroInNC.
      now apply in_map.
Qed.



(* The next few lemmas give us recursive characterizations of the functions "curpot_neuron"
   and "output_neuron" in terms of each other. *)

(* First, "curpot_neuron" is obtained by calculating the current potential recursively. *)

Lemma NstepsCircuit_curpot_neuron : forall nc i inp n,
    In n (ListNeuro nc) ->
    curpot_neuron nc (i :: inp) (Id n) ==
      potential (Weights n)
                (fun x : nat =>
                   if (x <? length (ListNeuro nc))%nat
                   then firing (get_neuron (NstepsCircuit nc inp) x)
                   else i x)
                (length (ListNeuro nc) +
                   SupplInput nc) +
        (if Tau n <=? curpot_neuron nc inp (Id n)
         then 0
         else Leak_Factor n * curpot_neuron nc inp (Id n)).
Proof.
  intros nc i inp n Hin.
  unfold curpot_neuron.
  apply (in_listneuro_nstepnc _ _ (i :: inp)) in Hin as [n' [Hin1 [Hin2 [Hin3 Hin4]]]].
  apply get_neuron_in in Hin1 as H.
  rewrite Hin2.
  rewrite H.
  simpl in Hin1.
  unfold NextListNeuro in Hin1.
  apply in_map_iff in Hin1 as [n1 [H1 H2]].
  apply get_neuron_in in H2.
  subst.
  rewrite NextNeuroInNC_neuro_same_feature.
  rewrite H2.
  unfold NextNeuroInNC.
  rewrite listneuro_nstep_length, listneuro_nstep_supplinput.
  simpl.
  unfold NextPotential.
  assert (potential (Weights n1)
      (fun x : nat =>
       if (x <? length (ListNeuro nc))%nat
       then firing (get_neuron (NstepsCircuit nc inp) x)
       else i x) (length (ListNeuro nc) + SupplInput nc) ==
            potential (Weights n1)
    (fun x : nat =>
     if (x <? length (ListNeuro nc))%nat
     then firing (get_neuron (NstepsCircuit nc inp) x)
     else i x) (length (ListNeuro nc) + SupplInput nc)) as Hpot.
  apply potential_equiv_inp.
  intros m Hm.
  case_eq (m <? length (ListNeuro nc))%nat; intros Hlen; trivial.
  unfold firing. case_eq (Tau n1 <=? CurPot n1); intros H0.
  apply (Qeq_trans _ _ _ Hpot).
  symmetry.
  apply Qplus_0_r.
  now apply Qplus_inj_r.
Qed.

(* Next, "output_neuron" is obtained by comparing the firing threshold with the value
   of "curpot_neuron". *)

Lemma NstepsCircuit_output_neuron : forall nc i inp n,
    In n (ListNeuro nc) ->
    output_neuron nc (i :: inp) (Id n) =
      (Tau n <=? curpot_neuron nc (i :: inp) (Id n))
        :: output_neuron nc inp (Id n).
Proof.
  intros nc i inp n Hin.
  apply (in_listneuro_nstepnc _ _ inp) in Hin as [n' [Hin1 [Hin2 [_ Hcur]]]].
  unfold output_neuron.
  unfold curpot_neuron.
  rewrite Hin2.
  rewrite (get_neuron_in _ _ Hin1).
  apply (in_map (NextNeuroInNC (NstepsCircuit nc inp) i)) in Hin1.
  apply (get_neuron_in (NstepsCircuit nc (i :: inp))) in Hin1 as H.
  rewrite NextNeuroInNC_neuro_same_feature in H.
  now rewrite H.
Qed.



(* The next four lemmas refine the previous one. *)

(* First, if the "curpot_neuron" yields a value larger than the current potential,
   then "output_neuron" yields a list starting with "true". *)

Lemma curpot_neuron_output_true : forall nc i inp n,
    In n (ListNeuro nc) ->
    Tau n <= curpot_neuron nc (i::inp) (Id n) <->
      output_neuron nc (i :: inp) (Id n)
      = true :: output_neuron nc inp (Id n).
Proof.
  intros nc i inp n Hin.
  split.
  - intros Hcur.
    rewrite NstepsCircuit_output_neuron; trivial.
    f_equal.
    now apply Qle_bool_iff.
  - intros Hout.
    rewrite NstepsCircuit_output_neuron in Hout; trivial.
    inversion Hout.
    now apply Qle_bool_iff.
Qed.

(* This lemma is a less specific version of the previous one. *)

Lemma curpot_neuron_output_true_2 : forall nc inp n,
    In n (ListNeuro nc) ->
    is_initial nc -> 
    Tau n <= curpot_neuron nc inp (Id n) <->
      exists l, output_neuron nc inp (Id n) = true :: l.
Proof.
  intros nc [|i inp] n Hin Hinit.
  split.
  - intros H.
    rewrite (curpot_neuron_CurPot _ _ Hin) in H.
    apply (fun H => Qle_eq_r _ _ _ H (is_initial_curpot _ Hinit _ Hin)) in H.
    apply Qle_not_lt in H.
    destruct H.
    apply (PosTau n).
  - intros [l H].
    rewrite (output_neuron_Output _ _ Hin) in H.
    rewrite (is_initial_output _ Hinit _ Hin) in H.
    inversion H.
  - split; intros H.
    exists (output_neuron nc inp (Id n)).
    now apply curpot_neuron_output_true.
    destruct H as [l H].
    apply curpot_neuron_output_true; trivial.
    rewrite H.
    rewrite NstepsCircuit_output_neuron in H; trivial.
    now inversion H.
Qed.



(* Second, if the "curpot_neuron" yields a value smaller than the current potential,
   then "output_neuron" yields a list starting with "false". *)

Lemma curpot_neuron_output_false : forall nc i inp n,
    In n (ListNeuro nc) ->
    curpot_neuron nc (i::inp) (Id n) < Tau n <->
      output_neuron nc (i :: inp) (Id n)
      = false :: output_neuron nc inp (Id n).
Proof.
  intros nc i inp n Hin.
  split.
  - intros Hcur.
    rewrite NstepsCircuit_output_neuron; trivial.
    f_equal.
    now apply Qleb_lt.
  - intros Hout.
    rewrite NstepsCircuit_output_neuron in Hout; trivial.
    inversion Hout.
    now apply Qleb_lt.
Qed.

(* This lemma is a less specific version of the previous one. *)

Lemma curpot_neuron_output_false_2 : forall nc inp n,
    In n (ListNeuro nc) ->
    is_initial nc ->
    curpot_neuron nc inp (Id n) < Tau n <->
      exists l, output_neuron nc inp (Id n) = false :: l.
Proof.
  intros nc [|i inp] n Hin Hinit.
  split.
  - intros H.
    rewrite (output_neuron_Output _ _ Hin).
    rewrite (is_initial_output _ Hinit _ Hin).
    exists []; trivial.
  - intros [l H].
    rewrite (curpot_neuron_CurPot _ _ Hin).
    apply (fun H => Qlt_eq_l _ _ _ H (Qeq_sym _ _ (is_initial_curpot _ Hinit _ Hin))).
    apply (PosTau n).
  - split; intros H.
    exists (output_neuron nc inp (Id n)).
    now apply curpot_neuron_output_false.
    destruct H as [l H].
    apply curpot_neuron_output_false; trivial.
    rewrite H.
    rewrite NstepsCircuit_output_neuron in H; trivial.
    now inversion H.
Qed.









(** SECTION 7 - NEURONS WITH SINGLE INPUTS INSIDE CIRCUITS **)

(* Single-input current potential and output *)

(* Given a neuron "n" with one input, after the circuit processes a set of inputs,
   the current potential of "n" is calculated recursively, while only using a single
   input value each time.
   This is the equivalent of the similarly-named "CurPot_cons_oi" in the Neuron.v file. *)

Lemma curpot_cons_oi : forall id i inp (n : Neuron) nc,
    One_Input_Or_Less n id (length (ListNeuro nc) + SupplInput nc) ->
    In n (ListNeuro nc) ->
    curpot_neuron nc (i :: inp) (Id n) ==
      (if
          if (id <? length (ListNeuro nc))%nat
          then hd false (output_neuron nc inp id)
          else i id
      then Weights n id
      else 0) + (if Tau n <=? curpot_neuron nc inp (Id n)
   then 0
   else Leak_Factor n * curpot_neuron nc inp (Id n)).
Proof.
  intros id i inp n nc Hoi Hin.
  revert i.
  unfold output_neuron. rewrite <- firing_correct.
  induction inp as [|i' inp IH]; intros i.
  - rewrite NstepsCircuit_curpot_neuron; trivial.
    apply Qplus_inj_r.
    now rewrite (potential_oi _ _ _ _ Hoi).
  - rewrite NstepsCircuit_curpot_neuron; trivial.
    apply Qplus_inj_r.
    now rewrite potential_oi.
Qed.

(* These lemmas say: in an initial circuit, suppose we have a neuron with a single
   input "id" whose weight is larger than the firing threshold.
   Then, after a sequence of inputs, the current potential and output list depend only
   on the value at "id" of the last input. *)

Lemma curpot_cons_w_greater_tau_oi : forall id i inp (n : Neuron) nc,
    One_Input_Or_Less n id (length (ListNeuro nc) + SupplInput nc) ->
    Tau n <= Weights n id ->
    is_initial nc ->
    In n (ListNeuro nc) ->
    curpot_neuron nc (i :: inp) (Id n) ==
      if if (id <? length (ListNeuro nc))%nat
          then hd false (output_neuron nc inp id)
          else i id
      then Weights n id
      else 0.
Proof.
  intros id i inp n nc Hoi H Hinit Hin.
  revert i.
  induction inp as [|i' inp IH]; intros i.
  - apply (Qeq_trans _ _ _ (curpot_cons_oi _ _ _ _ _ Hoi Hin)).
    rewrite curpot_neuron_CurPot; trivial.
    apply (is_initial_curpot _ Hinit) in Hin as Hinit'.
    rewrite ! (Qeq_bool_equiv_r _ _ _ Hinit').
    apply Qeq_sym.
    apply Qeq_plus_0_l_eq.
    apply Qplus_inj_l; apply Qeq_sym.
    rewrite if_false_r; [|apply Qleb_lt; apply (Feature n)].
    apply mul_0_iff.
    now right.
  -  apply (Qeq_trans _ _ _ (curpot_cons_oi _ _ _ _ _ Hoi Hin)).
    apply Qeq_sym.
    apply Qeq_plus_0_l_eq.
    apply Qplus_inj_l; apply Qeq_sym.
    case_eq (Tau n <=? curpot_neuron nc (i' :: inp) (Id n)); intros H0.
    apply Qeq_refl.
    apply mul_0_iff.
    right.
    rewrite IH.
    case_eq (if (id <? length (ListNeuro nc))%nat
    then hd false (output_neuron nc inp id)
    else i' id); intros H1; [|apply Qeq_refl].
    rewrite ! (Qeq_bool_equiv_r _ _ _ (IH _)), H1 in H0.
    apply Qle_bool_iff in H.
    rewrite H0 in H.
    inversion H.
Qed.

Lemma output_cons_w_greater_tau_oi : forall id i inp (n : Neuron) nc,
    One_Input_Or_Less n id (length (ListNeuro nc) + SupplInput nc) ->
    Tau n <= Weights n id ->
    is_initial nc ->
    In n (ListNeuro nc) ->
    output_neuron nc (i :: inp) (Id n) = (if (id <? length (ListNeuro nc))%nat
          then hd false (output_neuron nc inp id)
          else i id) :: output_neuron nc inp (Id n).
Proof.
  intros id i inp n nc Hoi H Hinit Hin.
  rewrite NstepsCircuit_output_neuron; trivial.
  f_equal.
  rewrite (Qeq_bool_equiv_r _ _ _ (curpot_cons_w_greater_tau_oi _ _ _ _ _ Hoi H Hinit Hin)).
  case_eq (if (id <? length (ListNeuro nc))%nat
     then hd false (output_neuron nc inp id)
     else i id); intros H1.
  now apply Qle_bool_iff.
  apply Qleb_lt.
  apply (PosTau n).
Qed.












(** SECTION 8 - EQUIVALENCE OF CIRCUITS **)

(* We say two circuits nc1, nc2 are equivalent if:
   - They have the same number of neurons;
   - They have the same number of supplemental inputs;
   - The neurons with corresponding identifiers are equivalent. *)

Definition EquivNeuroCircuit nc1 nc2 :=
  Time nc1 = Time nc2 /\
    length (ListNeuro nc1) = length (ListNeuro nc2) /\
    (forall n1 n2, In n1 (ListNeuro nc1) -> In n2 (ListNeuro nc2) ->
                   Id n1 = Id n2 ->
                   EquivNeuron n1 n2 (length (ListNeuro nc1) + SupplInput nc1)%nat) /\
    SupplInput nc1 = SupplInput nc2.



(* We show that equivalence of circuits is an equivalence relation. *)

(* Reflexivity *)

Lemma EquivNeuroCircuit_refl : forall nc,
    EquivNeuroCircuit nc nc.
Proof.
  intros nc.
  repeat split; trivial; assert (H2 := same_id_same_neuron _ _ _ H H0 H1);
  intros; subst n1; trivial; apply Qeq_refl.
Qed.

(* Symmetry *)

Lemma EquivNeuroCircuit_sym : forall nc1 nc2,
    EquivNeuroCircuit nc1 nc2 ->
    EquivNeuroCircuit nc2 nc1.
Proof.
  intros nc1 nc2 [Htime [Hlen [Hneur Hsuppl]]].
  split; [|split; [|split]]; try solve [now symmetry].
  intros n1 n2 H H0 H1.
  symmetry in H1; specialize (Hneur _ _ H0 H H1).
  rewrite Hlen, Hsuppl in Hneur.
  now apply EquivNeuron_sym.
Qed.

(* Transitivity *)

Lemma EquivNeuroCircuit_trans : forall nc1 nc2 nc3,              
    EquivNeuroCircuit nc1 nc2 ->
    EquivNeuroCircuit nc2 nc3 ->
    EquivNeuroCircuit nc1 nc3.
Proof.
  intros nc1 nc2 nc3 [Htime1 [Hlen1 [Hneur1 Hsuppl1]]] [Htime2 [Hlen2 [Hneur2 Hsuppl2]]].
  split; [|split; [|split]].
  - now rewrite Htime1.
  - now rewrite Hlen1.
  - intros n1 n3 H H0 H1.
    apply IdInfLen in H as H2.
    rewrite Hlen1 in H2.
    apply len_inf_in_listneuro in H2 as [n2 [H2 H3]].
    symmetry in H3.
    rewrite H3 in H1.
    specialize (Hneur1 _ _ H H2 H3).
    specialize (Hneur2 _ _ H2 H0 H1).
    rewrite <- Hlen1, <- Hsuppl1 in Hneur2.
    revert Hneur1 Hneur2.
    apply EquivNeuron_trans.
  - now rewrite Hsuppl1.
Qed.



(* Next, we want to show that equivalence of circuits is preserved when the circuits
   process a list of input seqeuences. *)

(* First, we need the following lemma. It says that, when we process inputs for equivalent
   circuits, the current potential and outputs remain the same between the two circuits. *)

Lemma curpot_output_neuron_Equiv : forall nc1 nc2 inp n,
    (n < length (ListNeuro nc1))%nat ->
    EquivNeuroCircuit nc1 nc2 ->
    curpot_neuron nc1 inp n == curpot_neuron nc2 inp n
    /\ output_neuron nc1 inp n = output_neuron nc2 inp n.
Proof.
  intros nc1 nc2 inp n H [Ha [Hb [Hc Hd]]].
  revert n H. induction inp as [|i inp IH]; intros n H.
  - generalize H; intros H0.
    rewrite Hb in H0.
    apply len_inf_in_listneuro in H as [n1 [H1 H2]].
    apply len_inf_in_listneuro in H0 as [n2 [H3 H4]].
    subst.
    split.
    * unfold curpot_neuron.
      simpl.
      rewrite (get_neuron_in _ _ H1).
      rewrite <- H4.
      rewrite (get_neuron_in _ _ H3).
      apply Hc; trivial.
      now symmetry.
    * unfold output_neuron.
      simpl.
      rewrite (get_neuron_in _ _ H1).
      rewrite <- H4.
      rewrite (get_neuron_in _ _ H3).
      apply Hc; trivial.
      now symmetry.
  - generalize H; intros H0.
    generalize H; intros Hlen.
    rewrite Hb in H0.
    apply len_inf_in_listneuro in H as [n1 [H1 H2]].
    apply len_inf_in_listneuro in H0 as [n2 [H3 H4]].
    subst.
    rewrite <- H4 at 2 4.
    assert (curpot_neuron nc1 (i :: inp) (Id n1) ==
              curpot_neuron nc2 (i :: inp) (Id n2)).
    * rewrite 2 NstepsCircuit_curpot_neuron; trivial.
      symmetry in H4.
      apply (Hc _ _ H1 H3) in H4 as [[H4a [H4b [H4c H4d]]] [H5 H6]].
      rewrite <- H4a.
      rewrite (Qeq_bool_equiv _ _ _ _ H4d (proj1 (IH _ Hlen))).
      assert (potential (Weights n1)
    (fun x : nat =>
     if (x <? length (ListNeuro nc1))%nat
     then firing (get_neuron (NstepsCircuit nc1 inp) x)
     else i x) (length (ListNeuro nc1) + SupplInput nc1) ==
  potential (Weights n2)
    (fun x : nat =>
     if (x <? length (ListNeuro nc2))%nat
     then firing (get_neuron (NstepsCircuit nc2 inp) x)
     else i x) (length (ListNeuro nc2) + SupplInput nc2)) as Hpot.
      apply (Qeq_trans _ _ _ (potential_equiv_weight _ (Weights n2) _ _ H4b)).
      rewrite <- Hb, <- Hd.
      apply potential_equiv_inp.
      intros m H.
      case_eq (m <? length (ListNeuro nc1))%nat; intros H'; trivial.
      apply Nat.ltb_lt in H'.
      repeat rewrite firing_correct.
      f_equal.
      now apply IH.
      destruct (Tau n2 <=? curpot_neuron nc2 inp (Id n1)).
      -- now apply Qplus_inj_r.
      -- apply Qeq_plus_compat; trivial.
         apply Qeq_mul_compat; trivial.
         now apply IH.
    * split; trivial.
      case_eq (curpot_neuron nc1 (i :: inp) (Id n1) <? Tau n1); intros H0.
      -- apply Qltb_lt in H0.
         rewrite (proj1 (curpot_neuron_output_false _ _ _ _ H1) H0).
         apply (Qlt_eq_l _ _ _ H0) in H.
         symmetry in H4.
         destruct (Hc _ _ H1 H3 H4) as [[_ [_ [_ Htau]]] [_ _]].
         apply (Qlt_eq_r _ _ _ H) in Htau.
         rewrite (proj1 (curpot_neuron_output_false _ _ _ _ H3) Htau).
         f_equal.
         rewrite <- H4.
         apply IH.
         now apply IdInfLen.
      -- apply Qltb_ge in H0.
         rewrite (proj1 (curpot_neuron_output_true _ _ _ _ H1) H0).
         apply (Qle_eq_r _ _ _ H0) in H.
         symmetry in H4.
         destruct (Hc _ _ H1 H3 H4) as [[_ [_ [_ Htau]]] [_ _]].
         apply (Qle_eq_l _ _ _ H) in Htau.
         rewrite (proj1 (curpot_neuron_output_true _ _ _ _ H3) Htau).
         f_equal.
         rewrite <- H4.
         apply IH.
         now apply IdInfLen.
Qed.

(* Equivalence of circuits is preserved by NextStepC. *)

Lemma EquivNeuroCircuit_NextStepC : forall nc1 nc2 inp,
    EquivNeuroCircuit nc1 nc2 ->
    EquivNeuroCircuit (NextStepC nc1 inp) (NextStepC nc2 inp).
Proof.
  intros nc1 nc2 inp Hcir.
  generalize Hcir; intros [H1 [H2 [H3 H4]]].
  split; [|split; [|split]]; trivial.
  - simpl. now rewrite H1.
  - simpl. unfold NextListNeuro.
    now rewrite ! length_map.
  - intros n1 n2 H H0 H6.
    simpl in H, H0.
    unfold NextListNeuro in H, H0.
    apply in_map_iff in H as [n3 [Ha Hb]].
    apply in_map_iff in H0 as [n4 [Hc Hd]].
    subst.
    simpl in H6.
    simpl.
    unfold NextListNeuro.
    rewrite length_map.
    specialize (H3 _ _ Hb Hd H6).
    repeat split; try solve [now apply H3].
    * unfold NextNeuroInNC.
      assert (H7 := nextneuron_equiv _ _
        (fun x : nat =>
          if (x <? length (ListNeuro nc1))%nat
          then firing (get_neuron nc1 x)
          else inp x)
        (length (ListNeuro nc1) + SupplInput nc1) H3).
      rewrite (proj1 (proj2 H7)).
      clear H7.
      rewrite <- H2, <- H4.
      apply (fun H => proj1 (proj2 (nextneuron_equiv_inp _ _ _ _ H))).
      intros m H.
      case_eq (m <? length (ListNeuro nc1))%nat; intros H'; trivial.
      repeat rewrite firing_correct. f_equal.
      apply Nat.ltb_lt in H'.
      now apply (curpot_output_neuron_Equiv _ _ [] _ H') in Hcir as [_ Hcir].
    * unfold NextNeuroInNC.
      assert (H7 := nextneuron_equiv _ _
        (fun x : nat =>
          if (x <? length (ListNeuro nc1))%nat
          then firing (get_neuron nc1 x)
          else inp x)
        (length (ListNeuro nc1) + SupplInput nc1) H3).
      rewrite (proj2 (proj2 H7)).
      clear H7.
      rewrite <- H2, <- H4.
      apply (fun H => proj2 (proj2 (nextneuron_equiv_inp _ _ _ _ H))).
      intros m H.
      case_eq (m <? length (ListNeuro nc1))%nat; intros H'; trivial.
      repeat rewrite firing_correct. f_equal.
      apply Nat.ltb_lt in H'.
      now apply (curpot_output_neuron_Equiv _ _ [] _ H') in Hcir as [_ Hcir].
Qed.

(* Equivalence of circuits is preserved by NstepsCircuit. *)

Lemma EquivNeuroCircuit_NstepsCircuit : forall nc1 nc2 inp,
    EquivNeuroCircuit nc1 nc2 ->
    EquivNeuroCircuit (NstepsCircuit nc1 inp) (NstepsCircuit nc2 inp).
Proof.
  intros nc1 nc2 inp H.
  induction inp as [|i inp IH]; trivial.
  simpl.
  now apply EquivNeuroCircuit_NextStepC.
Qed.











(** SECTION 9 - MISC FACTS **)

(* The following function takes a sequence of inputs and changes it to take into account
   whether neurons in a circuit have fired. It will help us obtain formulas for the
   current potential and output of a neuron in the context of a circuit. *)

Fixpoint inp_mult inp nc:=
  match inp with
  | nil => nil
  | i :: inp => (fun x : nat =>
                   if (x <? length (ListNeuro nc))%nat
                   then firing (get_neuron (NstepsCircuit nc inp) x)
                   else i x) :: inp_mult inp nc
  end.

(* This lemma makes it easier to unfold the definition. *)

Lemma inp_mult_unfold : forall inp nc,
    inp_mult inp nc =
      match inp with
      | nil => nil
      | i :: inp => (fun x : nat =>
                       if (x <? length (ListNeuro nc))%nat
                       then firing (get_neuron (NstepsCircuit nc inp) x)
                       else i x) :: inp_mult inp nc
      end.
Proof.
  intros [|i inp] nc; trivial.
Qed.



(* We now show how "inp_mult" can be used for advancing the circuit and obtaining
   the current potential and outputs of neurons. *)

Lemma curpot_neuron_nstep : forall nc inp n,
    In n (ListNeuro nc) ->
    curpot_neuron nc inp (Id n)
    ==  CurPot (AfterNstepsNeuron n (inp_mult inp nc)
                                    (length (ListNeuro nc) + SupplInput nc)%nat).
Proof.
  intros nc inp n Hin.
  induction inp as [|i inp IH].
  - unfold curpot_neuron.
    simpl.
    rewrite (get_neuron_in _ _ Hin).
    apply Qeq_refl.
  - rewrite NstepsCircuit_curpot_neuron; trivial.
    simpl.
    unfold NextPotential, firing.
    rewrite ! after_nsteps_same_feature.
    rewrite <- (Qeq_bool_equiv_r _ _ _ IH).
    case_eq (Tau n <=? curpot_neuron nc inp (Id n)); intros H1.
    apply Qplus_0_r.
    apply Qplus_inj_l.
    apply Qeq_mul_compat_r; trivial.
Qed.

Lemma output_neuron_nstep : forall nc inp n,
    In n (ListNeuro nc) ->
    output_neuron nc inp (Id n)
    = Output (AfterNstepsNeuron n (inp_mult inp nc) 
                                  (length (ListNeuro nc) + SupplInput nc)).
Proof.
  intros nc inp n Hin.
  induction inp as [|i inp IH].
  - unfold output_neuron.
    simpl.
    now rewrite (get_neuron_in _ _ Hin).
  - assert (H := curpot_neuron_nstep _ (i :: inp) _ Hin).
    case_eq (Tau n <=? curpot_neuron nc (i :: inp) (Id n)); intros H0.
    * apply Qle_bool_iff in H0.
      rewrite (proj1 (curpot_neuron_output_true _ _ _ _ Hin) H0).
      apply (fun H' => Qle_eq_r _ _ _ H' H) in H0.
      rewrite inp_mult_unfold.
      rewrite inp_mult_unfold in H0.
      rewrite (proj1 (AfterNSN_curpot_output_true _ _ _ _) H0).
      now f_equal.
    * apply Qleb_lt in H0.
      rewrite (proj1 (curpot_neuron_output_false _ _ _ _ Hin) H0).
      apply (fun H' => Qlt_eq_l _ _ _ H' H) in H0. 
      rewrite inp_mult_unfold.
      rewrite inp_mult_unfold in H0.
      rewrite (proj1 (AfterNSN_curpot_output_false _ _ _ _) H0).
      now f_equal.
Qed.



(* Next, we have some lemmas about single-input neurons. They will tell us how to obtain
   the current potential and output of the neuron depending on whether their single input
   is external or not. *)

(* External input: the next two lemmas tell us how to obtain the current potential and
   output of a one-input neuron when its single input is an external input. In particular,
   we only need to use AfterNstepsNeuron instead of looking at the whole circuit. *)

Lemma curpot_neuron_nstep_oi_ext : forall nc id inp n,
    In n (ListNeuro nc) ->
    One_Input_Or_Less n id (length (ListNeuro nc) + SupplInput nc) ->
    (length (ListNeuro nc) <= id)%nat ->
    curpot_neuron nc inp (Id n)
    == CurPot (AfterNstepsNeuron n inp (length (ListNeuro nc) + SupplInput nc)).
Proof.
  intros nc id inp n Hin Hoi Hid.
  induction inp as [|i inp IH].
  now rewrite (curpot_neuron_CurPot  _ _ Hin).
  apply (Qeq_trans _ _ _ (curpot_cons_oi _ _ _ _ _ Hoi Hin)).
  rewrite (CurPot_cons_oi _ _ _ _ _ Hoi).
  apply Nat.ltb_ge in Hid.
  rewrite Hid.
  apply Qplus_inj_l.
  rewrite (Qeq_bool_equiv_r _ _ _ IH).
  destruct (Tau n <=?
              CurPot (AfterNstepsNeuron n inp (length (ListNeuro nc) + SupplInput nc))).
  apply Qeq_refl.
  now apply Qeq_mul_compat_r.
Qed.

Lemma output_neuron_nstep_oi_ext : forall nc id inp n,
    In n (ListNeuro nc) ->
    One_Input_Or_Less n id (length (ListNeuro nc) + SupplInput nc) ->
    (length (ListNeuro nc) <= id)%nat ->
    output_neuron nc inp (Id n)
    = Output (AfterNstepsNeuron n inp (length (ListNeuro nc) + SupplInput nc)).
Proof.
  intros nc id inp n Hin Hoi Hid.
  induction inp as [|i inp IH].
  now rewrite (output_neuron_nstep _ _ _ Hin).
  rewrite NstepsCircuit_output_neuron; trivial.
  rewrite AfterNSN_curpot_output_unfold.
  f_equal.
  apply Qeq_bool_equiv_r.
  apply (curpot_neuron_nstep_oi_ext _ id); trivial.
  apply IH.
Qed.



(* Internal input: the next three lemmas tell us how to obtain the current potential and
   output of a one-input neuron when its single input is an internal input.
   We need to apply output_neuron recursively, using AfterNstepsNeuron at each step. *)

Lemma curpot_neuron_nstep_oi_int : forall nc i id inp n,
    is_initial nc ->
    In n (ListNeuro nc) ->
    One_Input_Or_Less n id (length (ListNeuro nc) + SupplInput nc) ->
    (id < length (ListNeuro nc))%nat ->
    curpot_neuron nc (i :: inp) (Id n)
    == CurPot (AfterNstepsNeuron n
         (map (fun i => (fun x => i)) (output_neuron nc inp id))
         (length (ListNeuro nc) + SupplInput nc)).
Proof.
  intros nc i id inp n Ht0 Hin Hoi Hid.
  generalize Hid; intros Hidn.
  apply len_inf_in_listneuro in Hidn as [n' [Hinn' Hidn']].
  subst id.
  revert i.
  induction inp as [|i' inp IH]; intros i;
  apply (Qeq_trans _ _ _ (curpot_cons_oi _ _ _ _ _ Hoi Hin)).
  - assert (output_neuron nc [] (Id n') = [false])as H.
    now rewrite (output_neuron_Output _ _ Hinn'), (is_initial_output _ Ht0 _ Hinn').
    rewrite H, map_cons, (CurPot_cons_oi _ _ _ _ _ Hoi).
    apply Qeq_plus_compat.
    * apply Nat.ltb_lt in Hid.
      rewrite Hid.
      apply Qeq_refl.
    * now rewrite (curpot_neuron_CurPot  _ _ Hin).
  - rewrite (NstepsCircuit_output_neuron _ _ _ _ Hinn'), map_cons.
    rewrite (CurPot_cons_oi _ _ _ _ _ Hoi).
    rewrite (Qeq_bool_equiv_r _ _ _ (IH _)).
    apply Qeq_plus_compat.
    * apply Nat.ltb_lt in Hid.
      rewrite Hid.
      apply Qeq_refl.
    * destruct (Tau n <=?
        CurPot (AfterNstepsNeuron n
          (map (fun (i0 : bool) (x : nat) => i0)%nat (output_neuron nc inp (Id n')))
          (length (ListNeuro nc) + SupplInput nc))).
  apply Qeq_refl.
  now apply Qeq_mul_compat_r.
Qed.

Lemma output_neuron_nstep_oi_in_aux : forall nc i id inp n,
    is_initial nc ->
    In n (ListNeuro nc) ->
    One_Input_Or_Less n id (length (ListNeuro nc) + SupplInput nc) ->
    (id < length (ListNeuro nc))%nat ->
    output_neuron nc (i :: inp) (Id n)
    = Output (AfterNstepsNeuron n
        (map (fun i => (fun x => i)) (output_neuron nc inp id))
        (length (ListNeuro nc) + SupplInput nc)).
Proof.
  intros nc i id inp n Ht0 Hin Hoi Hid.
  generalize Hid; intros Hidn.
  apply len_inf_in_listneuro in Hidn as [n' [Hinn' Hidn']].
  subst id.
  revert i.
  induction inp as [|i' inp IH]; intros i; rewrite (NstepsCircuit_output_neuron _ _ _ _ Hin).
  - assert (output_neuron nc [] (Id n') = [false])as H.
    now rewrite (output_neuron_Output _ _ Hinn'), (is_initial_output _ Ht0 _ Hinn').
    rewrite H, map_cons, AfterNSN_curpot_output_unfold.
    f_equal.
    * rewrite (Qeq_bool_equiv_r _ _ _ (curpot_neuron_nstep_oi_int _ _ _ _ _ Ht0 Hin Hoi Hid)).
      now rewrite H, map_cons.
    * now rewrite (output_neuron_Output  _ _ Hin).
  - rewrite (NstepsCircuit_output_neuron _ _ _ _ Hinn'), map_cons.
    rewrite AfterNSN_curpot_output_unfold.
    f_equal; [|apply IH].
    rewrite (Qeq_bool_equiv_r _ _ _ (curpot_neuron_nstep_oi_int _ _ _ _ _ Ht0 Hin Hoi Hid)).
    now rewrite (NstepsCircuit_output_neuron _ _ _ _ Hinn'), map_cons.
Qed.

Lemma output_neuron_nstep_oi_in : forall nc id inp n,
    is_initial nc ->
    In n (ListNeuro nc) ->
    One_Input_Or_Less n id (length (ListNeuro nc) + SupplInput nc) ->
    (id < length (ListNeuro nc))%nat ->
    output_neuron nc inp (Id n)
    = Output (AfterNstepsNeuron n
        (if (0 <? length inp)%nat
         then (map (fun i => (fun x => i)) (output_neuron nc (tl inp) id))
         else [])
        (length (ListNeuro nc) + SupplInput nc)).
Proof.
  intros nc id inp n Hinit Hin Hoi Hid.
  destruct inp as [|i inp].
  - unfold output_neuron.
    simpl.
    now rewrite (get_neuron_in _ _ Hin).
  - now apply output_neuron_nstep_oi_in_aux.
Qed.














(** SECTION 10 - NEURON PROPERTIES AT THE CIRCUIT LEVEL **)

(* In this section, we build on neuron properties by viewing the neurons in the context
   of a circuit. **)

(* Always Positive *)

Lemma AlwaysNNegNC: forall n inp nc,
    is_initial nc ->
    In n (ListNeuro nc) ->
    (forall id,
      (id < length (ListNeuro nc) + SupplInput nc)%nat ->
      0 <= Weights n id) ->
    0 <= curpot_neuron nc inp (Id n).
Proof.
  intros n inp nc Hinit Hin Hw.
  rewrite curpot_neuron_nstep; trivial.
  apply Hinit in Hin.
  now apply Always_N_Neg.  
Qed.



(* Inhibitor Effect *)

Lemma Inhibitor_Effect_NC : forall n inp nc,
    is_initial nc ->
    In n (ListNeuro nc) ->
    (forall id,
      (id < length (ListNeuro nc) + SupplInput nc)%nat ->
      Weights n id <= 0) ->
    forall a,
      In a (output_neuron nc inp (Id n)) ->
      a = false.
Proof.
  intros n inp nc Hinit Hin Htau a.
  rewrite output_neuron_nstep; trivial.
  apply Hinit in Hin.
  now apply Inhibitor_Effect.
Qed.



(* Delayer Effect : with internal and external unique input *)

Lemma One_Input_NC_delay_Int : forall n1 n2 inp nc,
    is_initial nc ->
    In n1 (ListNeuro nc) ->
    In n2 (ListNeuro nc) ->
    One_Input_Or_Less n1 (Id n2) (length (ListNeuro nc) + SupplInput nc) ->
    Tau n1 <= Weights n1 (Id n2) ->
    output_neuron nc inp (Id n1)
    = tl (output_neuron nc inp (Id n2)) ++ [false].
Proof.
  intros n1 n2 inp nc Hinit Hin1 Hin2 Hoi Htau .
  apply IdInfLen in Hin2 as Hlen2.
  apply Hinit in Hin1 as Hinit1.
  destruct (Hinit _ Hin2) as [_ Houtput2].
  rewrite (output_neuron_nstep_oi_in _ (Id n2));
  try solve [now apply SimplS_One_Input_Or_Less_succ|trivial].
  rewrite (Delayer_Effect (Id n2)); trivial.
  case_eq (0 <? length inp)%nat; intros H.
  * f_equal.
    apply Nat.ltb_lt in H.
    apply (nth_split _ (fun _ => false)) in H as [l1 [l2 [Ha Hb]]].
    apply length_zero_iff_nil in Hb.
    subst.
    rewrite Ha.
    simpl.
    rewrite map_map, map_id.
    now rewrite NstepsCircuit_output_neuron.
  * apply Nat.ltb_ge in H.
    apply Nat.le_0_r in H.
    apply length_zero_iff_nil in H.
    subst.
    unfold output_neuron.
    simpl.
    rewrite (get_neuron_in _ _ Hin2).
    now rewrite Houtput2.
Qed.

Lemma One_Input_NC_delay_Ext: forall n m inp nc,
    is_initial nc ->
    In n (ListNeuro nc) ->
    (length (ListNeuro nc) <= m)%nat ->
    (m < length (ListNeuro nc) + SupplInput nc) %nat ->
    One_Input_Or_Less n m (length (ListNeuro nc) + SupplInput nc) ->
    Tau n <= Weights n m ->
    output_neuron nc inp (Id n) =
      map (fun f => f m) inp ++ [false].
Proof.
  intros n m inp nc Hinit Hin Hm1 Hm2 Hoi Htau.
  apply Hinit in Hin as Hinit'.
  rewrite (output_neuron_nstep_oi_ext _ m _ _ Hin); trivial.
  now apply (Delayer_Effect m).
Qed.




(* Filtering Effect *)

Lemma One_Input_NC_Filtering_Effect : forall n m inp nc,
    is_initial nc ->
    In n (ListNeuro nc) ->
    (m < length (ListNeuro nc) + SupplInput nc) %nat ->
    One_Input_Or_Less n m (length (ListNeuro nc) + SupplInput nc) ->
    Weights n m < Tau n ->
    forall a1 a2 l1 l2,
      output_neuron nc inp (Id n) = l1 ++ a1 :: a2 :: l2 -> a1 && a2 = false.
Proof.
  intros n m inp nc Hinit Hin Hm2 Hoi Htau.
  apply Hinit in Hin as Hinit'.
  case_eq (m <? length (ListNeuro nc))%nat; intros Hm.
  - apply Nat.ltb_lt in Hm.
    rewrite (output_neuron_nstep_oi_in _ m inp _ Hinit Hin Hoi); trivial.
    now apply (Filtering_Effect m).
  - apply Nat.ltb_ge in Hm; rewrite (output_neuron_nstep_oi_ext _ m inp _ Hin Hoi); trivial.
    now apply (Filtering_Effect m).
Qed.



(* Spike Decrease : with internal and external unique input *)

Lemma One_Input_NC_Spike_Decreasing_Int : forall n1 n2 inp nc,
    is_initial nc ->
    In n1 (ListNeuro nc) ->
    In n2 (ListNeuro nc) ->
    One_Input_Or_Less n1 (Id n2) (length (ListNeuro nc) + SupplInput nc) ->
    (count_occ bool_dec (output_neuron nc inp (Id n1)) true
     <= count_occ bool_dec (output_neuron nc (tl inp) (Id n2)) true)%nat.
Proof.
  intros n1 n2 inp nc Hinit Hin1 Hin2 Hoi.
  apply Hinit in Hin1 as Hinit'.
  apply IdInfLen in Hin2 as Hlen2.
  rewrite (output_neuron_nstep_oi_in _ (Id n2));
  try solve [now apply SimplS_One_Input_Or_Less_succ|trivial].
  case_eq (0 <? length inp)%nat; intros Hlen.
  * assert (H := Spike_Decreasing _
      (map (fun (x : bool) (_ : nat) => x) (output_neuron nc (tl inp) (Id n2)))
      _ _ Hoi Hinit').
    now rewrite map_map, map_id in H.
  * simpl.
    destruct Hinit' as [_ Houtput].
    rewrite Houtput.
    apply Nat.le_0_l.
Qed.

Lemma One_Input_NC_Spike_Decreasing_Ext: forall n m inp nc,
    is_initial nc ->
    In n (ListNeuro nc) ->
    (length (ListNeuro nc) <= m)%nat ->
    (m < length (ListNeuro nc) + SupplInput nc) %nat ->
    One_Input_Or_Less n m (length (ListNeuro nc) + SupplInput nc) ->
    (count_occ bool_dec (output_neuron nc inp (Id n)) true
     <= count_occ bool_dec (map (fun f => f m) inp) true)%nat.
Proof.
  intros n m inp nc Hinit Hin Hm1 Hm2 Hoi.
  apply Hinit in Hin as Hinit'.
  rewrite (output_neuron_nstep_oi_ext _ m _ _ Hin); trivial.
  now apply (Spike_Decreasing m).
Qed.
