From LF Require Export Basics.
Open Scope nat_scope.

Theorem add_0_r : forall n : nat,
n + 0 = n.

Proof.
    intros n. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite -> IHn'. reflexivity.
Qed.

Theorem minus_n_n : forall n : nat,
minus n n = 0.

Proof. 
    intros n. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite -> IHn'. reflexivity.
Qed.

Theorem mul_0_r : forall n : nat, n * 0 = 0.
Proof.
    intros n. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite -> IHn'. reflexivity.
Qed.

Theorem plus_n_Sm : forall n m : nat, S (n + m) = n + (S m).
Proof.
    intros n m. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite -> IHn'. reflexivity.
Qed.

Theorem add_comm : forall n m : nat,
n + m = m + n.

Proof.
    intros n m. induction n as [|n' IHn'].
    - simpl. rewrite add_0_r. reflexivity.
    - simpl. rewrite -> IHn'. rewrite plus_n_Sm. reflexivity.
Qed.

Theorem add_assoc : forall n m p : nat,
n + (m + p) = (n + m) + p.

Proof.
    intros n m p. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite -> IHn'. reflexivity.
Qed.

Fixpoint double (n : nat) : nat :=
    match n with
    | O => O
    | S n' => S (S (double n'))
    end.

Lemma double_plus : forall n, double n = n + n.

Proof.
    intros n. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite -> IHn'. rewrite plus_n_Sm. reflexivity.
Qed.

Theorem eqb_refl : forall n : nat,
n =? n = true.

Proof.
    intros n. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite -> IHn'. reflexivity.
Qed.

Theorem even_S : forall n : nat,
even (S n) = negb (even n).

Proof.
    intros n. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - rewrite IHn'. simpl. rewrite negb_involutive. reflexivity.
Qed.

Theorem mult_0_plus' : forall n m : nat,
(n + 0 + 0) * m = n * m.

Proof.
    intros n m.
    replace (n + 0 + 0) with n.
    - reflexivity.
    - induction n as [|n' IHn'].
        + simpl. reflexivity.
        + simpl. rewrite <- IHn'. reflexivity.
Qed.

Theorem plus_rearrange : forall n m p q : nat,
(n + m) + (p + q) = (m + n) + (p + q).

Proof.
    intros n m p q.
    replace (n + m) with (m + n).
    - reflexivity.
    - rewrite add_comm. reflexivity.
Qed.

Theorem add_shuffle3 : forall n m p : nat,
n + (m + p) = m + (n + p).

Proof.
    intros n m p.
    replace (n + (m + p)) with (n + m + p).
    - rewrite (add_comm n m). rewrite (add_assoc m n p). reflexivity.
    - rewrite add_assoc. reflexivity.
Qed.

Theorem mult_n_Sm : forall n m : nat,
n * (S m) = n + (n * m).

Proof.
    intros n m. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite IHn'. rewrite add_shuffle3. reflexivity.
Qed.

Theorem mul_comm : forall m n : nat,
m * n = n * m.

Proof.
    intros m n. induction m as [|m' IHm'].
    - simpl. rewrite mul_0_r. reflexivity.
    - simpl. rewrite IHm'. rewrite mult_n_Sm. reflexivity.
Qed.

Theorem leb_refl : forall n : nat,
(n <=? n) = true.

Proof.
    intros n. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite IHn'. reflexivity.
Qed.

Theorem zero_neqb_S : forall n : nat,
0 =? (S n) = false.

Proof.
    intros n. simpl. reflexivity.
Qed.

Theorem andb_false_r : forall b : bool,
    andb b false = false.

Proof.
    intros b. destruct b as [|] eqn : Eb.
    - simpl. reflexivity.
    - simpl. reflexivity.
Qed.

Theorem S_neqb_0 : forall n : nat,
    (S n) =? 0 = false.

Proof.
    intros n. simpl. reflexivity.
Qed.

Theorem mult_1_l : forall n : nat, 1 * n = n.

Proof.
    intros n. simpl. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite IHn'. reflexivity.
Qed.

Theorem all3_spec : forall b c : bool,
    orb
        (andb b c)
        (orb (negb b) (negb c))
    = true.

Proof.
    intros b c. destruct b as [|] eqn : Eb.
    {
        simpl. destruct c as [|] eqn : Ec.
        - simpl. reflexivity.
        - simpl. reflexivity.
    }
    {
        simpl. destruct c as [|] eqn : Ec.
        - simpl. reflexivity.
        - simpl. reflexivity.
    }
Qed.

Theorem mult_plus_distr_r : forall n m p : nat,
(n + m) * p = (n * p) + (m * p).

Proof.
    intros n m p. induction n as [|n' IHn'].
    {
        simpl. reflexivity.
    }
    {
        simpl. rewrite IHn'. rewrite add_assoc. reflexivity.
    }
Qed.

Theorem mult_assoc : forall n m p : nat,
(n * m) * p = n * (m * p).

Proof.
    intros n m p. induction n as [|n' IHn'].
    {
        simpl. reflexivity.
    }
    {
        simpl. rewrite mult_plus_distr_r. rewrite IHn'. reflexivity.
    }
Qed.

Inductive bin : Type :=
    | Z
    | B0 (n : bin)
    | B1 (n : bin).

Fixpoint incr (m : bin) : bin :=
    match m with
    | Z => B1 Z
    | B0 n => B1 n
    | B1 n => B0 (incr n)
    end.

Fixpoint bin_to_nat (m : bin) : nat :=
    match m with
    | Z => 0
    | B0 n => bin_to_nat n + bin_to_nat n
    | B1 n => S (bin_to_nat n + bin_to_nat n)
    end.

Theorem bin_to_nat_pres_incr : forall b : bin,
    bin_to_nat (incr b) = S (bin_to_nat b).

Proof.
    intros b. induction b as [|b0 IHb0|b1 IHb1].
    - simpl. reflexivity.
    - simpl. reflexivity.
    - simpl. rewrite IHb1. simpl. rewrite add_comm. simpl. reflexivity.
Qed.

Fixpoint nat_to_bin (n : nat) : bin :=
    match n with
    | O => Z
    | S n' => incr (nat_to_bin n')
    end.

Theorem nat_bin_nat : forall n : nat,
bin_to_nat (nat_to_bin n) = n.

Proof.
    intros n. induction n as [|n' IHn'].
    - simpl. reflexivity.
    - simpl. rewrite bin_to_nat_pres_incr. rewrite -> IHn'. reflexivity.
Qed.

Lemma double_incr : forall n : nat,
double (S n) = S (S (double n)).

Proof.
    intros n. simpl. reflexivity.
Qed.

Definition double_bin (b:bin) : bin :=
    match b with
    | Z => Z
    | B0 n => B0 (B0 n)
    | B1 n => B0 (B1 n)
    end.

Example double_bin_zero : double_bin Z = Z.
Proof.
    simpl. reflexivity.
Qed.

Lemma double_incr_bin : forall b : bin,
double_bin (incr b) = incr (incr (double_bin b)).

Proof.
    intros b. induction b as [|b0 IHb0|b1 IHb1].
    - simpl. reflexivity.
    - simpl. reflexivity.
    - simpl. reflexivity.
Qed.

(*B0 (B0 Z) = B0 Z = Z = 0*)

Fixpoint normalize (b:bin) : bin :=
    match b with
    | Z => Z
    | B0 n => double_bin (normalize n)
    | B1 n => incr (double_bin (normalize n))
    end.

Example normalize_zero_0 : normalize Z = Z.
Proof.
    simpl. reflexivity.
Qed.

Example normalize_zero_1 : normalize (B0 Z) = Z.
Proof.
    simpl. reflexivity.
Qed.

Example normalize_zero_2 : normalize (B0 (B0 Z)) = Z.
Proof.
    simpl. reflexivity.
Qed.

Example normalize_1_1 : normalize (B1 (B0 Z)) = B1 Z.
Proof.
    simpl. reflexivity.
Qed.

Lemma nat_to_bin_double : forall n : nat,
nat_to_bin (n + n) = double_bin (nat_to_bin n).

Proof.
    intros n. induction n as [|n' IHn'].
    {
        simpl. reflexivity.
    }
    {
        simpl. rewrite add_comm. simpl.
        rewrite -> IHn'. rewrite double_incr_bin. reflexivity.
    }
Qed.

Theorem bin_nat_bin : forall b : bin,
nat_to_bin (bin_to_nat b) = normalize b.

Proof.
    intros b. induction b as [|B0 IHb0|B1 IHb1].
    { simpl. reflexivity. }
    { 
        simpl. rewrite <- IHb0. 
        rewrite nat_to_bin_double.
        reflexivity.
    }
    {
        simpl. rewrite <- IHb1.
        rewrite nat_to_bin_double.
        reflexivity.
    }
Qed.





    



