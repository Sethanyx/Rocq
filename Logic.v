From LF Require Export Poly.
From LF Require Export Lists.
From LF Require Export Tactics.

Check (forall n m : nat, n + m = m + n) : Prop.

Check 2 = 2 : Prop.
Check 3 = 2 : Prop.
Check forall n : nat, n = 2 : Prop.

Theorem plus_2_2_is_4 : 2 + 2 = 4.
Proof. reflexivity. Qed.

Definition plus_claim : Prop := 2 + 2 = 4.
Check plus_claim.

Definition is_three (n : nat) : Prop :=
    n = 3.
Check is_three.

Definition injective {A B} (f : A -> B) : Prop :=
    forall x y : A, f x = f y -> x = y.

Lemma succ_inj : injective S.
Proof.
    intros x y H. injection H as H. apply H.
Qed.

Check @eq : forall A : Type, A -> A -> Prop.

Example and_example : 3 + 4 = 7 /\ 2 * 2 = 4.
Proof.
    split.
    - reflexivity.
    - reflexivity.
Qed.

Check @conj : forall A B : Prop, A -> B -> A /\ B.

Example and_example' : 3 + 4 = 7 /\ 2 * 2 = 4.
Proof.
    split.
    - reflexivity.
    - reflexivity.
Qed.

Example plus_is_0 : forall n m : nat,
    n + m = 0 -> n = 0 /\ m = 0.
Proof.
    intros n m H.
    split.
    destruct n as [|n'] eqn:En.
    {
        reflexivity.
    }
    {
        discriminate H.
    }
    assert (Hn : n = 0). {
        destruct n as [|n'] eqn:En.
    {
        reflexivity.
    }
    {
        discriminate H.
    }
    }
    rewrite Hn in H. simpl in H. apply H.
Qed.

Lemma and_example2 : forall n m : nat,
    n = 0 /\ m = 0 -> n + m = 0.
Proof.
    intros n m H.
    destruct H as [H1 H2].
    rewrite H1. rewrite H2.
    simpl. reflexivity.
Qed.

Lemma and_example2' : forall n m : nat,
    n = 0 /\ m = 0 -> n + m = 0.
Proof.
    intros n m [H1 H2].
    rewrite H1. rewrite H2.
    reflexivity.
Qed.

Lemma and_example2'' : forall n m : nat,
    n = 0 -> m = 0 -> n + m = 0.
Proof.
    intros n m H1 H2.
    rewrite H1. rewrite H2.
    reflexivity.
Qed.

Lemma and_example3 : forall n m : nat,
    n + m = 0 -> n * m = 0.
Proof.
    intros n m H. 
    assert (Hnm : forall n m : nat, n + m = 0 -> n = 0).
    {
        intros n0 m0 H0. destruct n0 as [|n0'].
        {
            reflexivity.   
        }
        {
            discriminate H0.
        }   
    }
    apply Hnm in H. rewrite H. reflexivity.
Qed.

Lemma proj1 : forall P Q : Prop,
    P /\ Q -> P.
Proof.
    intros P Q [H1 H2]. apply H1.
Qed.

Lemma proj2 : forall P Q : Prop,
    P /\ Q -> Q.
Proof.
    intros P Q [_ HPQ].
    apply HPQ.
Qed.

Theorem and_commut : forall P Q : Prop,
    P /\ Q -> Q /\ P.
Proof.
    intros P Q [H1 H2].
    split.
    apply H2. apply H1.
Qed.

Theorem and_assoc : forall P Q R : Prop,
    P /\ (Q /\ R) -> (P /\ Q) /\ R.
Proof.
    intros P Q R.
    intros [HP [HQ HR]].
    split. split.
    apply HP. apply HQ. apply HR.
Qed.

Check and.

Lemma factor_is_O : forall n m : nat,
    n = 0 \/ m = 0 -> n * m = 0.
Proof.
    intros n m [Hn | Hm].
    rewrite Hn. reflexivity.
    rewrite Hm. rewrite <- mult_n_O.
    reflexivity.
Qed.

Lemma or_intro_l : forall A B : Prop,
    A -> A \/ B.
Proof.
    intros A B H. left. apply H.
Qed.

Lemma zero_or_succ : forall n : nat,
    n = 0 \/ n = S (pred n).
Proof.
    intros n.
    destruct n as [|n'].
    {
        left. reflexivity.
    }
    {
        right. f_equal.   
    }
Qed.

Theorem or_commut : forall P Q : Prop,
    P \/ Q -> Q \/ P.
Proof.
    intros P Q [HP | HQ].
    right. apply HP.
    left. apply HQ.
Qed.

Definition not (P:Prop) := P -> False.
Check not : Prop -> Prop.
Notation "~ x" := (not x) : type_scope.

Theorem ex_falso_quodlibet : forall (P : Prop),
    False -> P.
Proof.
    intros P contra. destruct contra.
Qed.

Theorem not_implies_our_not : forall (P : Prop),
    ~ P -> (forall Q : Prop, P -> Q).
Proof.
    intros P H1 Q H2.
    apply H1 in H2. destruct H2.
Qed.

Notation "x <> y" := (~(x = y)) : type_scope.

Theorem zero_not_one : 0 <> 1.
Proof.
    unfold not. intros H. discriminate H.
Qed.

Theorem not_False : ~ False.
Proof.
    unfold not. intros H. destruct H.
Qed.

Theorem contradiction_implies_anything :
    forall P Q : Prop, (P /\ ~ P) -> Q.
Proof.
    intros P Q [H1 H2]. unfold not in H2.
    apply H2 in H1. destruct H1.
Qed.

Theorem double_neg : forall P : Prop,
    P -> ~~ P.
Proof.
    intros P. unfold not.
    intros H1 H2. apply H2 in H1.
    destruct H1.
Qed.

Theorem contrapositive : forall (P Q : Prop),
    (P -> Q) -> (~ Q -> ~ P).
Proof.
    intros P Q H1. unfold not. intros H2 H3.
    apply H2. apply H1. apply H3.
Qed.

Theorem not_both_true_and_false : forall P : Prop,
    ~ (P /\ ~ P).
Proof.
    intros P. unfold not at 1.
    intros [H1 H2]. unfold not in H2.
    apply H2. apply H1.
Qed.

Theorem de_morgan_not_or : forall (P Q : Prop),
    ~ (P \/ Q) -> ~ P /\ ~ Q.
Proof.
    intros P Q H. unfold not in H. 
    split.
    unfold not. intros HP. apply H. left. apply HP.
    unfold not. intros HQ. apply H. right. apply HQ.
Qed.

Lemma not_S_pred_n : ~(forall n : nat, S (pred n) = n).
Proof.
    intros n. specialize (n 0). discriminate n.
Qed.

Theorem not_true_is_false : forall b : bool,
    b <> true -> b = false.
Proof.
    intros b H. unfold not in H. destruct b.
    {
        apply ex_falso_quodlibet. apply H. reflexivity.
    }
    {
        reflexivity.
    }
Qed.

Lemma True_is_true : True.
Proof. apply I. Qed.

Definition disc_fn (n : nat) : Prop := 
    match n with
    | O => True
    | S _ => False
    end.

Theorem disc_example : forall n : nat, ~ (O = S n).
Proof.
    intros n. unfold not. intros contra.
    assert (H : disc_fn O). { simpl. apply I. }
    rewrite contra in H. simpl in H. apply H.
Qed.

Definition disc_fl (X : Type) (l : list X) : Prop :=
    match l with
    | [] => True
    | h :: t => False
    end.

Theorem nil_is_not_cons : forall X (x : X) (xs : list X),
    ~ (nil = x :: xs).
Proof.
    intros X x xs. unfold not. intros contra.
    assert (H : disc_fl X []). { simpl. apply I. }
    rewrite contra in H. simpl in H. apply H.
Qed.

Print "<->".

Theorem iff_sym : forall P Q : Prop,
    (P <-> Q) -> (Q <-> P).
Proof.
    intros P Q [H1 H2]. unfold iff. split.
    apply H2. apply H1.
Qed.

Lemma not_true_iff_false : forall b,
    (b <> true) <-> (b = false).
Proof.
    intros b. unfold iff. split.
    {
        intros H. unfold not in H. destruct b eqn:Eb.
        {
            assert (Htrue : true = true). { reflexivity. }
            apply H in Htrue. destruct Htrue. 
        }
        {
            reflexivity.
        }
    }
    {
        intros H. unfold not. intros Htrue. rewrite H in Htrue.
        discriminate Htrue.
    }
Qed.

Lemma apply_iff_example1 : forall P Q R : Prop,
    (P <-> Q) -> (Q -> R) -> (P -> R).
Proof.
    intros P Q R Hiff H HP. apply H. apply Hiff. apply HP.
Qed.

Lemma apply_iff_example2 : forall P Q R : Prop,
    (P <-> Q) -> (P -> R) -> (Q -> R).
Proof.
    intros P Q R Hiff H HQ. apply H. apply Hiff. apply HQ.
Qed.

Theorem iff_refl : forall P : Prop, P <-> P.
Proof.
    intros P. unfold iff. split.
    intros H. apply H.
    intros H. apply H.
Qed.

Theorem iff_trans : forall P Q R : Prop,
    (P <-> Q) -> (Q <-> R) -> (P <-> R).
Proof.
    intros P Q R [H1 H2] [H3 H4]. unfold iff. split.
    intros HP. apply H3, H1, HP.
    intros HR. apply H2, H4, HR.
Qed.

Theorem or_distributes_over_and : forall P Q R : Prop,
    P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R).
Proof.
    intros P Q R. unfold iff. split.
    {
        intros [H1 | H2]. 
        {
            split.
            - left. apply H1.   
            - left. apply H1.
        }
        {
            destruct H2 as [H3 H4]. split. 
            - right. apply H3.
            - right. apply H4.    
        }
    }
    {
        intros [H1 H2]. destruct H1 as [H3 | H4].
        - left. apply H3.
        - destruct H2 as [H5 | H6].
            + left. apply H5.
            + right. split.
                apply H4. apply H6.
    }
Qed.

From Stdlib Require Import Setoids.Setoid.

Lemma mul_eq_0 : forall n m, n * m = 0 <-> n = 0 \/ m = 0.
Proof.
    intros n m. split.
    {
        intros H. destruct n as [|n'].
        left. reflexivity.
        right. simpl in H. destruct m as [|m'].
        - reflexivity.
        - discriminate H.  
    }
    {
        intros [H1 | H2].
        rewrite H1. simpl. reflexivity.
        rewrite H2. apply mul_0_r.
    }
Qed.

Theorem or_assoc : forall P Q R : Prop,
    P \/ (Q \/ R) <-> (P \/ Q) \/ R.
Proof.
    intros P Q R. split.
    intros [H1 | [H2 | H3]].
    left. left. apply H1.
    left. right. apply H2.
    right. apply H3.
    intros [[H1 | H2] | H3].
    left. apply H1.
    right. left. apply H2.
    right. right. apply H3.
Qed.

Lemma mul_eq_0_ternary : forall n m p,
    n * m * p = 0 <-> n = 0 \/ m = 0 \/ p = 0.
Proof.
    intros n m p. rewrite mul_eq_0. rewrite mul_eq_0.
    rewrite or_assoc. reflexivity.
Qed.

Definition Even x := exists n : nat, x = double n.
Check Even.

Lemma four_is_even : Even 4.
Proof.
    unfold Even. exists 2. reflexivity.
Qed.

Theorem exists_example2 : forall n,
    (exists m, n = 4 + m) ->
    (exists o, n = 2 + o).
Proof.
    intros n H. destruct H as [m H2].
    exists (2 + m). simpl. simpl in H2. apply H2.
Qed.

Theorem dist_not_exists : forall (X : Type) (P : X -> Prop),
    (forall x, P x) -> ~ (exists x, ~ (P x)).
Proof.
    intros X P H. unfold not. intros [x HPx]. apply HPx.
    apply H.
Qed.

Theorem dist_exists_or : forall (X:Type) (P Q : X -> Prop),
    (exists x, P x \/ Q x) -> (exists x, P x) \/ (exists x, Q x).
Proof.
    intros X P Q [x [HP | HQ]].
    left. exists x. apply HP.
    right. exists x. apply HQ.
Qed.

Theorem leb_plus_exists : forall n m, 
    n <=? m = true -> exists x, m = x + n.
Proof.
    intros n m H. induction n as [|n' IHn']. generalize dependent m.
    {
        intros m H. exists m. assert (Hm : m = m + 0). 
        { induction m as [|m' IHm']. 
            reflexivity. simpl. f_equal. apply IHm'. simpl. reflexivity. }
        apply Hm.
    }
    {
        assert (HS : forall n' m, (S n' <=? m) = true -> (n' <=? m) = true).
        {
            intros n1 m1 H1. generalize dependent n1. induction m1 as [|m1' IHm1'].
            intros n1 H1. discriminate H1. 
            intros n1 H1. simpl in H1. destruct n1 as [|n1'].
            {
                reflexivity.
            }
            {
                simpl. apply IHm1'. apply H1.
            }
        }
        apply IHn' in HS.
        {
            destruct HS as [x HS]. exists (x-1). destruct x as [|x'].
            rewrite HS in H.
            assert (H0 : 0 + n' = n'). { reflexivity. }
            rewrite H0 in H.
            assert (HF : forall n', S n' <=? n' = false).
            {
                intros n''. induction n'' as [|n''' IHn'''].
                {
                    reflexivity.   
                }
                {
                    apply IHn'''.   
                }
            }
            rewrite HF in H. discriminate H.
            simpl.
            assert (Hsub : forall x, x - 0 = x).
            {
                intros x. destruct x as [|xx].
                simpl. reflexivity.
                simpl. reflexivity.  
            }
            rewrite Hsub. rewrite <- plus_n_Sm.
            simpl in HS. apply HS.
        }
        {
            apply H.
        }
    }
Qed.

Theorem leb_plus_exists' : forall n m, 
    n <=? m = true -> exists x, m = x + n.
Proof.
    intros n. induction n as [|n' IHn'].
    {
        intros m H. exists m.
        induction m as [|m' IHm'].
        - reflexivity.
        - simpl. f_equal. apply IHm'. apply H.
    }
    {
        intros m H. destruct m as [|m'].
        - simpl in H. discriminate H.
        - simpl in H. apply IHn' in H. destruct H as [x H].
        destruct x as [|x'].
        {
            exists 0. simpl. f_equal. simpl in H. apply H.
        }
        {
            exists (S x'). rewrite <- plus_n_Sm. f_equal. apply H.
        } 
    }
Qed.

Theorem plus_exists_leb : forall n m, 
    (exists x, m = n + x) -> n <=? m = true.
Proof.
    intros n. induction n as [|n' IHn'].
    {
        intros m [x H]. simpl. reflexivity.
    }
    {
        intros m [x H]. destruct m as [|m'].
        discriminate H.
        simpl. apply IHn'. exists x. simpl in H. injection H as H.
        apply H.
    }
Qed.

Fixpoint In {A : Type} (x : A) (l : list A) : Prop :=
    match l with
    | [] => False
    | x' :: l' => x' = x \/ In x l'
    end.

Example In_example_1 : In 4 [1; 2; 3; 4; 5].
Proof. simpl. right. right. right. left. reflexivity. Qed.

Example In_example_2 :
    forall n, In n [2; 4] ->
    exists n', n = 2 * n'.
Proof.
    intros n H. simpl in H. destruct H as [H1 | [H2 | H3]].
    exists 1. simpl. rewrite H1. reflexivity.
    exists 2. simpl. rewrite H2. reflexivity.
    destruct H3.
Qed.

Theorem In_map : 
    forall (A B : Type) (f : A -> B) (l : list A) (x : A),
        In x l ->
        In (f x) (map f l).
Proof.
    intros A B f l x H. induction l as [|h l' IHl'].
    simpl in H. destruct H.
    simpl. simpl in H. destruct H as [H1 | H2].
    rewrite H1. left. reflexivity.
    right. apply IHl'. apply H2.
Qed.

Lemma and_distributes_over_or : forall P Q R : Prop,
    P /\ (Q \/ R) <-> (P /\ Q) \/ (P /\ R).
Proof.
    intros P Q R. split.
    {
        intros H. destruct H as [H1 [H2 | H3]].
        left. split. apply H1. apply H2.
        right. split. apply H1. apply H3.
    }
    {
        intros H. destruct H as [[H1 H2] | [H3 H4]].
        split. apply H1. left. apply H2.
        split. apply H3. right. apply H4. 
    }
Qed.

Theorem In_map_iff : 
    forall (A B : Type) (f : A -> B) (l : list A) (y : B),
        In y (map f l) <->
        exists x, f x = y /\ In x l.
Proof.
    intros A B f l y. split.
    {
        intros H. induction l as [|h l' IHl'].
        simpl in H. destruct H.
        simpl in H. destruct H as [H1 | H2].
        {
            exists h. split.
            apply H1. simpl. left. reflexivity.
        }
        {
            simpl. destruct (IHl' H2) as [x [Hfx HIn]].
            exists x. split. apply Hfx.
            right. apply HIn.
        }
    }
    {
        intros H. destruct H as [x [H1 H2]].
        induction l as [|h l' IHl'].
        simpl in H2. destruct H2.
        simpl. simpl in H2. destruct H2 as [Hhx | Hxl'].
        rewrite Hhx. left. apply H1.
        apply IHl' in Hxl'. right. apply Hxl'.
    }
Qed.

Check plus : nat -> nat -> nat.
Check @rev : forall X, list X -> list X.

Check add_comm.
Check plus_id_example.

Lemma add_comm3 : 
    forall x y z, x + (y + z) = (z + y) + x.
Proof.
    intros x y z.
    rewrite (add_comm x (y + z)).
    rewrite (add_comm y z).
    reflexivity.
Qed.

Theorem in_not_nil :
    forall A (x : A) (l : list A),
        In x l -> l <> [].
Proof.
    intros A x l H. unfold not. intros Hl.
    rewrite Hl in H. simpl in H. destruct H.
Qed.

Lemma in_not_nil_42 :
    forall l : list nat, In 42 l -> l <> [].
Proof.
    intros l H. apply in_not_nil with (x := 42). apply H.
Qed.

Lemma in_not_nil_42_take4 :
    forall l : list nat, In 42 l -> l <> [].
Proof.
    intros l H.
    apply (in_not_nil nat 42 l).
    apply H.
Qed.

Example lemma_application_ex :
    forall {n : nat} (ns : list nat),
        In n (map (fun m => m * 0) ns) ->
        n = 0.
Proof.
    intros n ns H. 
    destruct (proj1 _ _ (In_map_iff _ _ _ _ _) H) as [m [Hm _]].
    rewrite mul_0_r in Hm. rewrite Hm. reflexivity.
Qed.

Lemma even_double : forall k, even (double k) = true.
Proof.
    intros k. induction k as [|k' IHk'].
    simpl. reflexivity.
    simpl. apply IHk'.
Qed.

Lemma even_double_conv : forall n, exists k,
    n = if even n then double k else S (double k).
Proof.
    intros n. induction n as [|n' IHn'].
    {
        exists 0. simpl. reflexivity.
    }
    {
        destruct IHn' as [k' H]. 
        rewrite even_S. destruct (even n'). simpl.
        exists k'. rewrite H. reflexivity.
        simpl. exists (S k'). simpl. f_equal. apply H.
    }
Qed.

Theorem even_bool_prop : forall n, even n = true <-> Even n.
Proof.
    intros n. split.
    intros H. destruct (even_double_conv n) as [k Hk].
    rewrite Hk. rewrite H. unfold Even. exists k. reflexivity.
    unfold Even. intros H. destruct H as [n0 H]. rewrite H.
    apply even_double.
Qed.

Theorem eqb_eq : forall n m,
    n =? m = true <-> n = m.
Proof.
    intros n. induction n as [|n' IHn'].
    {
        intros m. split.
        destruct m as [|m'].
        intros Hm. reflexivity.
        intros Hm. discriminate Hm.
        destruct m as [|m'].
        intros Hm. reflexivity.
        intros Hm. discriminate Hm. 
    }
    {
        intros m. destruct m as [|m'].
        simpl. split.
        intros H. discriminate H.
        intros H. discriminate H.
        simpl. split.
        intros H. f_equal. rewrite <- IHn'. apply H.
        intros H. injection H as H. rewrite IHn'. apply H.
    }
Qed.

Theorem andb_true_iff : forall b1 b2 : bool,
    b1 && b2 = true <-> b1 = true /\ b2 = true.
Proof.
    intros b1 b2. split.
    intros H. split.
    destruct b1. reflexivity. simpl in H. discriminate H.
    apply (andb_true_elim2 b1 b2) in H. apply H.
    intros [H1 H2]. rewrite H1, H2. simpl. reflexivity.
Qed.

Theorem orb_true_iff : forall b1 b2 : bool,
    b1 || b2 = true <-> b1 = true \/ b2 = true.
Proof.
    intros b1 b2. split.
    intros H.
    destruct b1. left. reflexivity.
    right. simpl in H. apply H.
    intros [H1 | H2].
    rewrite H1. simpl. reflexivity.
    rewrite H2. destruct b1.
    reflexivity. reflexivity.
Qed.

Search not true iff false.

Theorem eqb_neq : forall x y : nat,
    x =? y = false <-> x <> y.
Proof.
    intros x y. rewrite <- not_true_iff_false. unfold not.
    split.
    intros H. rewrite <- eqb_eq. apply H.
    intros H1 H2. rewrite eqb_eq in H2. apply H1 in H2. apply H2.
Qed.

Theorem eqb_neq' : forall x y : nat,
    x =? y = false <-> x <> y.
Proof.
    intros x. induction x as [|x' IHx'].
    {
        intros y. split.
        intros H. destruct y as [|y'].
        discriminate H. unfold not. intros H1. discriminate H1.
        intros H. destruct y as [|y'].
        contradiction. simpl. reflexivity.
    }
    {
        intros y. split.
        destruct y as [|y'].
        intros H. unfold not. intro H1. discriminate H1.
        intros H. simpl in H. unfold not. intro H1. injection H1 as H1.
        apply IHx' in H. rewrite H1 in H. contradiction.
        intros H. unfold not in H.
        destruct y as [|y']. simpl. reflexivity.
        apply IHx'. unfold not. intro H1. 
        destruct H. f_equal. apply H1.
    }
Qed.

Example function_equality_ex1 : 
    (fun x => 3 + x) = (fun x => (pred 4) + x).
Proof.
    simpl. reflexivity.
Qed.

Axiom functional_extensionality : forall {X Y : Type} {f g : X -> Y},
    (forall x, f x = g x) -> f = g.

Example function_equality_ex2 :
    (fun x => plus x 1) = (fun x => plus 1 x).
Proof.
    apply functional_extensionality. intros x.
    induction x as [|x'].
    reflexivity. simpl. f_equal. rewrite IHx'. simpl. reflexivity.
Qed.

Print Assumptions function_equality_ex2.

Fixpoint rev_append {X} (l1 l2 : list X) : list X :=
    match l1 with
    | [] => l2
    | x :: l1' => rev_append l1' (x::l2)
    end.

Definition tr_rev {X} (l : list X) : list X :=
    rev_append l [].

Lemma rev_append_split : forall {X} (l1 l2 : list X),
    rev_append l1 l2 = rev l1 ++ l2.
Proof.
    intros X l1. induction l1 as [|h l1' IHl1'].
    {
        simpl. reflexivity.
    }
    {
        simpl. intros l2. rewrite <- app_assoc. simpl.
        apply IHl1'.
    }
Qed.

Theorem tr_rev_correct : forall X, @tr_rev X = @rev X.
Proof.
    intros X. apply functional_extensionality. intros x.
    unfold tr_rev.
    assert (H : forall {Y} (l : list Y), l = l ++ []).
    {
        intros Y l. rewrite app_nil_r. reflexivity.
    }
    rewrite H. apply rev_append_split.
Qed.

Theorem restricted_excluded_middle : forall P b,
    (P <-> b = true) -> P \/ ~P.
Proof.
    intros P b H. destruct b.
    left. rewrite H. reflexivity.
    right. unfold not. rewrite H. intros H1.
    discriminate H1.
Qed.

Theorem restricted_excluded_middle_eq : forall (n m : nat),
    n = m \/ n <> m.
Proof.
    intros n. induction n as [|n' IHn'].
    destruct m as [|m']. left. reflexivity.
    right. unfold not. intros contra. discriminate contra.
    intros m. destruct m as [|m']. right. unfold not. intros contra.
    discriminate contra. destruct (IHn' m') as [H1 | H2].
    left. f_equal. apply H1.
    right. unfold not. intros H. injection H as H. rewrite H in H2.
    unfold not in H2. apply H2. reflexivity.
Qed.

Theorem excluded_middle_irrefutable : forall (P : Prop),
    ~~(P \/ ~P).
Proof.
    unfold not at 1. intros P H. apply de_morgan_not_or in H.
    destruct H as [H1 H2]. unfold not in H2. unfold not in H1.
    apply H2. apply H1.
Qed.

Definition excluded_middle := forall (P : Prop),
    P \/ ~P.

Theorem not_exists_dist :
    excluded_middle ->
    forall (X : Type) (P : X -> Prop),
        ~(exists x, ~(P x)) -> (forall x, P x).
Proof.
    intros Axiom1 X P H x. destruct (Axiom1 (P x)) as [A1 | A2].
    apply A1. unfold not at 1 in H. destruct H. exists x. apply A2.
Qed.

Axiom excluded_middle_axiom : forall (P : Prop),
    P \/ ~P.

Theorem pierce : forall (P Q : Prop),
    ((P -> Q) -> P) -> P.
Proof.
    intros P. destruct (excluded_middle_axiom P) as [AP1 | AP2].
    intros Q.  
    intros H. apply AP1. 
    intros Q.
    destruct (excluded_middle_axiom Q) as [AQ1 | AQ2].
    intros H. apply H. intros H1. apply AQ1.
    intros H. apply H. intros HP. apply AP2 in HP.
    destruct HP.
Qed.

Theorem double_negation_elimination : forall (P : Prop),
    ~~P -> P.
Proof.
    intros P H. unfold not at 1 in H.
    destruct (excluded_middle_axiom P) as [AP1 | AP2].
    apply AP1.
    apply H in AP2. destruct AP2.
Qed.

Theorem de_morgan_not_and_not : forall (P Q : Prop),
    ~(~P /\ ~Q) -> P \/ Q.
Proof.
    intros P Q H. destruct (excluded_middle_axiom P) as [AP1 | AP2].
    left. apply AP1.
    unfold not at 1 in H.
    destruct (excluded_middle_axiom Q) as [AQ1 | AQ2].
    right. apply AQ1. destruct H. split. apply AP2. apply AQ2.
Qed.

Theorem implies_to_or : forall (P Q : Prop),
    (P -> Q) -> (~P \/ Q).
Proof.
    intros P Q H.
    destruct (excluded_middle_axiom P) as [AP1 | AP2].
    right. apply H. apply AP1.
    left. apply AP2.
Qed.

Theorem consequentia_mirabilis : forall (P : Prop),
    (~P -> P) -> P.
Proof.
    intros P H. destruct (excluded_middle_axiom P) as [AP1 | AP2].
    apply AP1. apply H. apply AP2.
Qed.

Axiom implies_to_or_axiom : forall (P Q : Prop),
    (P -> Q) -> (~P \/ Q).

Theorem excluded_middle' : forall (P : Prop),
    ~P \/ P.
Proof.
    intros P. apply (implies_to_or_axiom P P). intros HP. apply HP.
Qed.

Theorem In_app_iff : forall A l l' (a : A),
    In a (l++l') <-> In a l \/ In a l'.
Proof.
    intros A l. induction l as [|h l' IHl'].
    intros l' a. split.
    intros H. right. simpl in H. apply H.
    intros [H1 | H2]. simpl in H1. destruct H1.
    simpl. apply H2.
    intros l0 a.
    split. intros H. simpl in H. destruct H as [H1 | H2].
    left. simpl. left. apply H1.
    apply IHl' in H2. destruct H2 as [H1 | H2].
    left. simpl. right. apply H1. right. apply H2.
    intros H. simpl. destruct H as [[H1 | H2] | H3].
    left. apply H1. right. rewrite IHl'. left. apply H2.
    right. rewrite IHl'. right. apply H3.
Qed.

Fixpoint All {T : Type} (P : T -> Prop) (l : list T) : Prop :=
    match l with
    | [] => True
    | h :: t => P h /\ All P t
    end.

Theorem All_In : forall {T : Type} (P : T -> Prop) (l : list T),
    (forall x, In x l -> P x) <-> (All P l).
Proof.
    intros T P l. split. intros H.
    induction l as [|h l' IHl']. simpl. reflexivity.
    simpl. split. apply H. simpl. left. reflexivity.
    apply IHl'. intros x H1. apply H. simpl. right. apply H1.
    
    intros H. induction l as [|h l' IHl']. intros x H1. destruct H1. 
    intros x H1. destruct H1 as [H1 | H2]. simpl in H. destruct H as [H3 H4].
    rewrite H1 in H3. apply H3.
    apply IHl'. destruct H as [H3 H4]. apply H4. apply H2.
Qed.


     
     
        


    




    

    






    
    






