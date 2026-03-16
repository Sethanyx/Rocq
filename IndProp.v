Set Warnings "-notation-overridden".
From LF Require Export Logic.

Fixpoint div2 (n : nat) : nat :=
    match n with
    | 0 => 0
    | 1 => 0
    | S (S n) => S (div2 n)
    end.

Definition csf (n : nat) : nat :=
    if even n then div2 n
    else (3*n)+1.

(*Propositions <-> Types*)
(*Collatz_holds_for n is a proposition which is trying to express
n satisfies Collatz Conjecture. Therefore, according to Curry-Howard,
we know Collatz_holds_for n is also a type. And Collatz_holds_for is
a type constructor. Therefore, when we say the type is same which means
Collatz_holds_for n is same, i.e. n should be same.*)
(*If we add (n:nat) to the first line of definition, i.e.,
Inductive Collatz_holds_for (n : nat) : nat -> Prop :=,
then it means n is a global const, when we call Collatz_holds_for n,
the value of n will never change. It should be always same as the 
original call, for example,
Example Collatz_holds_for_12 : Collatz_holds_for 12. Then when we
use Inductive Collatz_holds_for to prove this, the Collatz_holds_for n
should keep the same. But Collatz_holds_for (div2 n) will violate the 
requirement.*)

Inductive Collatz_holds_for : nat -> Prop :=
    | Chf_one : Collatz_holds_for 1
    | Chf_even (n : nat) : even n = true ->
                           Collatz_holds_for (div2 n) ->
                           Collatz_holds_for n
    | Chf_odd (n : nat) : even n = false ->
                          Collatz_holds_for (3 * n + 1) ->
                          Collatz_holds_for n.
                          
Example Collatz_holds_for_12 : Collatz_holds_for 12.
Proof.
    apply (Chf_even 12). simpl. reflexivity. simpl.
    apply (Chf_even 6). reflexivity. simpl.
    apply (Chf_odd 3). reflexivity. simpl.
    apply (Chf_even 10). reflexivity. simpl.
    apply (Chf_odd 5). reflexivity. simpl.
    apply (Chf_even 16). reflexivity. simpl.
    apply (Chf_even 8). reflexivity. simpl.
    apply (Chf_even 4). reflexivity. simpl.
    apply (Chf_even 2). reflexivity. simpl.
    apply Chf_one.
Qed.

Inductive le : nat -> nat -> Prop :=
    | le_n (n : nat) : le n n
    | le_S (n m : nat) : le n m -> le n (S m).
    
Notation "n <= m" := (le n m) (at level 70).

Example le_3_5 : le 3 5.
Proof.
    apply (le_S 3 4). apply (le_S 3 3). apply (le_n 3).
Qed.

Inductive clos_trans {X: Type} (R : X -> X -> Prop) : X -> X -> Prop :=
    | t_step (x y : X) : R x y -> clos_trans R x y
    | t_trans (x y z : X) : clos_trans R x y -> clos_trans R y z -> clos_trans R x z.

Inductive Person : Type := Sage | Cleo | Ridley | Moss.

Inductive parent_of : Person -> Person -> Prop :=
    | po_SC : parent_of Sage Cleo
    | po_SR : parent_of Sage Ridley
    | po_CM : parent_of Cleo Moss.

(*In this example, Sage is a parent of both Cleo and Ridley*)

Definition ancestor_of : Person -> Person -> Prop :=
    clos_trans parent_of.

Example ancestor_of_ex : ancestor_of Sage Moss.
Proof.
    unfold ancestor_of. apply (t_trans parent_of Sage Cleo Moss).
    apply (t_step parent_of Sage Cleo). apply po_SC.
    apply (t_step parent_of Cleo Moss). apply po_CM.
Qed.

Inductive clos_refl_trans {X:Type} (R: X->X->Prop) : X->X->Prop :=
    | rt_step (x y : X) : R x y -> clos_refl_trans R x y
    | rt_refl (x : X) : clos_refl_trans R x x
    | rt_trans (x y z : X) : clos_refl_trans R x y ->
                             clos_refl_trans R y z ->
                             clos_refl_trans R x z.

Inductive Perm3 {X:Type} : list X -> list X -> Prop :=
    | Perm3_swap12 (a b c : X) :
        Perm3 [a;b;c] [b;a;c]
    | Perm3_swap23 (a b c : X) :
        Perm3 [a;b;c] [a;c;b]
    | Perm3_trans (l1 l2 l3 : list X) :
        Perm3 l1 l2 ->
        Perm3 l2 l3 ->
        Perm3 l1 l3.

Example perm3_refl : Perm3 [1;2;3] [1;2;3].
Proof.
    apply (Perm3_trans [1;2;3] [1;3;2] [1;2;3]). apply Perm3_swap23.
    apply Perm3_swap23.
Qed.

Inductive ev : nat -> Prop :=
    | ev_0 : ev 0
    | ev_SS (n : nat) : ev n -> ev (S (S n)).

Theorem ev_double : forall n,
    ev (double n).
Proof.
    intros n. induction n as [|n' IHn'].
    simpl. apply ev_0.
    simpl. apply ev_SS. apply IHn'.
Qed.

Lemma Perm3_ex1 : Perm3 [1;2;3] [2;3;1].
Proof.
    apply (Perm3_trans [1;2;3] [2;1;3] [2;3;1]).
    apply (Perm3_swap12 1 2 3).
    apply (Perm3_swap23 2 1 3).
Qed.



