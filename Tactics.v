From LF Require Export Poly.
From LF Require Export Lists.

Theorem silly1 : forall (n m : nat),
n = m -> n = m.

Proof.
    intros n m eq. apply eq.
Qed.

Theorem silly2 : forall n m o p : nat,
    n = m -> (n = m -> [n;o] = [m;p])
    -> [n;o] = [m;p].
Proof.
    intros n m o p eq1 eq2. apply eq2. apply eq1.
Qed.

Theorem silly2a : forall (n m : nat),
    (n,n) = (m,m) ->
    (forall (q r : nat), (q,q) = (r,r) -> [q] = [r]) ->
    [n] = [m].
Proof.
    intros n m eq1 eq2.
    apply eq2. apply eq1.
Qed.

Theorem silly_ex : forall p,
    (forall n, even n = true -> even (S n) = false) ->
    (forall n, even n = false -> odd n = true) ->
    even p = true ->
    odd (S p) = true.
Proof.
    intros p H1 H2 H3.
    apply H2. apply H1. apply H3.
Qed.

Theorem silly3 : forall (n m : nat),
    n = m -> m = n.
Proof.
    intros n m H. symmetry. apply H. 
Qed.

Search rev.

Theorem rev_exercise1 : forall (l l' : list nat),
    l = rev l' -> l' = rev l.
Proof.
    intros l l' H. rewrite <- rev_involutive with (l:=l').
    rewrite <- H. reflexivity.
Qed.

Example trans_eq_example : forall (a b c d e f : nat),
    [a;b] = [c;d] ->
    [c;d] = [e;f] ->
    [a;b] = [e;f].
Proof.
    intros a b c d e f H1 H2.
    rewrite H1. apply H2.
Qed.

Theorem trans_eq : forall (X:Type) (x y z : X),
    x = y -> y = z -> x = z.
Proof.
    intros X x y z eq1 eq2.
    rewrite eq1. rewrite eq2.
    reflexivity.
Qed.

Example trans_eq_example' : forall (a b c d e f : nat),
    [a;b] = [c;d] ->
    [c;d] = [e;f] ->
    [a;b] = [e;f].
Proof.
    intros a b c d e f eq1 eq2. 
    apply trans_eq with (y:=[c;d]). apply eq1. apply eq2.
Qed.

Example trans_eq_example'' : forall (a b c d e f : nat),
    [a;b] = [c;d] ->
    [c;d] = [e;f] ->
    [a;b] = [e;f].
Proof.
    intros a b c d e f eq1 eq2.
    transitivity [c;d].
    {
        apply eq1.
    }
    {
        apply eq2.
    }
Qed.

Example trans_eq_exercise : forall (n m o p : nat),
    m = (minustwo o) ->
    (n + p) = m ->
    (n + p) = (minustwo o).
Proof.
    intros n m o p eq1 eq2. transitivity m.
    apply eq2. apply eq1.
Qed.

Theorem S_injective : forall (n m : nat),
    S n = S m -> n = m.
Proof.
    intros n m H1.
    assert (H2 : n = pred (S n)). { reflexivity. }
    rewrite H2. rewrite H1. simpl. reflexivity.
Qed.

Theorem S_injective' : forall (n m : nat),
    S n = S m -> n = m.
Proof.
    intros n m H. injection H as Hnm. apply Hnm.
Qed.

Theorem injection_ex1 : forall (n m o : nat),
    [n;m] = [o;o] -> n = m.
Proof.
    intros n m o H. injection H as H1 H2.
    rewrite H1. rewrite H2. reflexivity.
Qed.

Example injection_ex3 : forall (X : Type) (x y z : X) (l j : list X),
    x :: y :: l = z :: j ->
    j = z :: l ->
    x = y.
Proof.
    intros X x y z l j H1 H2.
    injection H1 as Hxz Hyj.
    rewrite -> Hxz. rewrite H2 in Hyj.
    injection Hyj as Hyz.
    symmetry. apply Hyz.
Qed.

Example discriminate_ex3 : forall (X : Type) (x y z : X) (l j : list X),
    x :: y :: l = [] ->
    x = z.
Proof.
    intros X x y z l j eq. discriminate eq.
Qed.

Theorem eqb_0_l : forall n, 0 =? n = true -> n = 0.
Proof.
    intros n H. destruct n as [|n'].
    {
        reflexivity.
    }
    {
        simpl. discriminate H. 
    }
Qed.

Theorem f_equal : forall (A B : Type) (f : A -> B) (x y : A),
    x = y -> f x = f y.
Proof.
    intros A B f x y eq. rewrite eq. reflexivity.
Qed.

Theorem eq_implies_succ_equal : forall (n m : nat),
    n = m -> (S n) = (S m).
Proof.
    intros n m H. apply f_equal. apply H.
Qed.

Theorem eq_implies_succ_equal' : forall (n m : nat),
    n = m -> (S n) = (S m).
Proof.
    intros n m H. f_equal. apply H.
Qed.

Theorem S_inj : forall (n m : nat) (b : bool),
    ((S n) =? (S m)) = b ->
    (n =? m) = b.
Proof.
    intros n m b H. simpl in H. apply H.
Qed.

Theorem silly4 : forall (n m p q : nat),
    (n = m -> p = q) ->
    m = n ->
    q = p.
Proof.
    intros n m p q eq H. symmetry in H. apply eq in H. symmetry in H.
    apply H.
Qed.

Theorem specialize_example : forall n, (forall m, m * n = 0) -> n = 0.
Proof.
    intros n H. specialize H with (m:=1). rewrite mult_1_l in H.
    apply H.
Qed.

Lemma nth_error_always_none : forall (l : list nat),
    (forall i, nth_error l i = None) -> l = [].
Proof.
    intros l H. 
    destruct l as [|h t].
    {
        reflexivity.
    }
    {
        specialize H with (i:=0). simpl in H. discriminate H.
    }
Qed.

Example trans_eq_example''' : forall (a b c d e f : nat),
    [a;b] = [c;d] ->
    [c;d] = [e;f] ->
    [a;b] = [e;f].
Proof.
    intros a b c d e f eq1 eq2.
    specialize trans_eq with (y:=[c;d]) as H.
    apply H. apply eq1. apply eq2.
Qed.

Theorem double_injective : forall n m, 
    double n = double m -> n = m.
Proof.
    intros n. induction n as [|n' IHn'].
    {
        intros m eq. destruct m as [|m'].
        {
            reflexivity.
        }
        {
            simpl in eq. discriminate eq.   
        }
    }
    {
        intros m eq. destruct m as [|m'].
        {
            simpl in eq. discriminate eq.   
        }
        {
            f_equal. apply IHn'. injection eq as goal. apply goal.
        }   
    }
Qed.

Theorem eqb_true : forall n m,
    (n =? m) = true -> n = m.
Proof.
    intros n. induction n as [|n' IHn'].
    {
        intros m H. destruct m as [|m'].
        {
            reflexivity.
        }
        {
            simpl in H. discriminate H.
        }
    }
    {
        intros m H. destruct m as [|m'].
        {
            simpl in H. discriminate H.   
        }
        {
            f_equal. simpl in H. apply IHn'. apply H.
        }   
    }
Qed.

Search plus.

Theorem plus_n_n_injective : forall n m,
    n + n = m + m -> n = m.
Proof.
    intros n. induction n as [|n' IHn'].
    {
        intros m H. destruct m as [|m'].
        {
            reflexivity.
        }
        {
            simpl in H. discriminate H.
        } 
    }
    {
        intros m H. destruct m as [|m'].
        {
            simpl in H. discriminate H.   
        }
        {
            f_equal. injection H as Hnm.
            rewrite <- plus_n_Sm in Hnm.
            rewrite <- plus_n_Sm in Hnm.
            injection Hnm as H.
            apply IHn'. apply H.
        }
    }
Qed.

Theorem double_injective_take2 : forall n m,
    double n = double m ->
    n = m.
Proof.
    intros n m.
    generalize dependent n.
    induction m as [|m' IHm'].
    {
        intros n H. destruct n as [|n'].
        {
            reflexivity.
        }
        {
            simpl in H. discriminate H.
        }
    }
    {
        intros n H. destruct n as [|n'].
        {
            simpl in H. discriminate H.   
        }
        {
            injection H as Hnm. f_equal.
            apply IHm'. apply Hnm.
        }
    }
Qed.

Search plus.

Lemma sub_add_leb : forall n m, n <=? m = true -> (m - n) + n = m.
Proof.
    intros n. induction n as [|n' IHn'].
    {
        intros m H. destruct m as [|m'].
        {
            simpl. reflexivity.
        }
        {
            simpl. f_equal. apply add_0_r.
        }
    }
    {
        intros m H. destruct m as [|m'].
        {
            simpl in H. discriminate H. 
        }
        {
            simpl in H. simpl. rewrite (add_comm (m'-n') (S n')).
            simpl. f_equal. rewrite (add_comm (n') (m'-n')).
            apply IHn'. apply H.
        }
    }
Qed.

Theorem nth_error_after_last : forall (n : nat) (X : Type) (l : list X),
    length l = n ->
    nth_error l n = None.
Proof.
    intros n X l H. 
    generalize dependent n. induction l as [|h l' IHl'].
    {
        destruct n as [|n'].
        {
            simpl. reflexivity.
        }
        {
            simpl. reflexivity. 
        }   
    }
    {
        intros n H. destruct n as [|n'].
        {
            simpl in H. discriminate H.
        }
        {
            simpl in H. injection H as H.
            simpl. apply IHl'. apply H.
        }
    }
Qed.

Search mult.

Definition square n := n * n.

Lemma square_mult : forall n m,
    square (n * m) = square n * square m.
Proof.
    intros n m. unfold square.
    replace (n * m * (n * m)) with (n * m * n * m).
    {
        rewrite (mul_comm (n*m) n). 
        assert (H : n * (n * m) = n * n * m).
        {
            rewrite mult_assoc. reflexivity.
        }
        rewrite H. rewrite mult_assoc. reflexivity.
    }
    {
        rewrite mult_assoc. reflexivity.   
    }
Qed.

Definition foo (x : nat) := 5.

Fact silly_fact_1 : forall m,
    foo m + 1 = foo (m + 1) + 1.

Proof.
    intros m. unfold foo. reflexivity.
Qed.

Definition sillyfun (n : nat) : bool :=
    if n =? 3 then false
    else if n =? 5 then false
    else false.

Theorem sillyfun_false : forall n : nat,
    sillyfun n = false.
Proof.
    intros n. unfold sillyfun.
    destruct (n =? 3) eqn:E1.
    - simpl. reflexivity.
    - destruct (n =? 5) eqn:E2.
        + reflexivity.
        + reflexivity.
Qed.

Fixpoint split {X Y : Type} (l : list (X * Y))
               : (list X) * (list Y) :=
  match l with
  | [] => ([], [])
  | (x, y) :: t =>
      match split t with
      | (lx, ly) => (x :: lx, y :: ly)
      end
  end.
    
Theorem combine_split : forall X Y (l : list (X * Y)) l1 l2,
    split l = (l1, l2) -> combine l1 l2 = l.
Proof.
    intros X Y l.
    induction l as [|[x y] t].
    {
        intros l1 l2 H. simpl in H. injection H as H1 H2.
        rewrite <- H1. rewrite <- H2. reflexivity.
    }
    {
        intros l1 l2 H. simpl in H.
        destruct (split t) as [lx ly] eqn:Heq.
        injection H as H1 H2.
        rewrite <- H1. rewrite <- H2.
        simpl. f_equal. apply IHt. reflexivity.
    }
Qed.

Definition sillyfun1 (n : nat) : bool :=
    if n =? 3 then true
    else if n =? 5 then true
    else false.

Theorem eqb_true1 : forall n m : nat,
    (n =? m) = true -> n = m.
Proof.
    intros n. induction n as [|n' IHn'].
    {
        intros m H. destruct m as [|m'].
        {
            reflexivity.   
        }
        {
            discriminate H.
        }
    }
    {
        intros m H. destruct m as [|m'].
        {
            discriminate H.   
        }
        {
            f_equal. simpl in H.
            apply IHn'. apply H.   
        }
    }
Qed.


Theorem sillyfun1_odd : forall n,
    sillyfun1 n = true ->
    odd n = true.
Proof.
    intros n eq. unfold sillyfun1 in eq.
    destruct (n =? 3) eqn:H3.
    {
        apply eqb_true in H3. rewrite H3.
        reflexivity.
    }
    {
        destruct (n =? 5) eqn:H5.
        {
            apply eqb_true in H5. rewrite H5.
            reflexivity.
        }
        {
            discriminate eq.   
        }
    }
Qed.

Theorem bool_fn_applied_thrice :
    forall (f : bool -> bool) (b : bool),
        f (f (f b)) = f b.
Proof.
    intros f b. destruct (f b) eqn:Efb.
    {
        destruct b eqn:Eb.
        {
            rewrite Efb. rewrite Efb. reflexivity.   
        }
        {
            destruct (f true) eqn:Eftrue.
            {
                apply Eftrue.   
            }
            {
                apply Efb.
            }   
        }   
    }
    {
        destruct b eqn:Eb.
        {
            destruct (f false) eqn:Effalse.
            {
                apply Efb.   
            }
            {
                apply Effalse.   
            }
        }
        {
            rewrite Efb. rewrite Efb.
            reflexivity.
        }
    }
Qed.

Theorem eqb_sym : forall n m : nat,
    (n =? m) = (m =? n).
Proof.
    intros n. induction n as [|n' IHn'].
    {
        destruct m as [|m'].
        {
            reflexivity.
        }
        {
            reflexivity.
        }
    }
    {
        intros m. destruct m as [|m'].
        {
            reflexivity.
        }
        {
            simpl. apply IHn'.
        }
    }
Qed.

Theorem eqb_trans : forall n m p,
    n =? m = true ->
    m =? p = true ->
    n =? p = true.
Proof.
    intros n m p eq1 eq2.
    destruct (n =? m) eqn:Enm.
    {
        apply eqb_true in Enm.
        rewrite Enm. apply eq2.   
    }
    {
        discriminate eq1.
    }
Qed.



Theorem split_combine_statement: 
    forall X Y (l : list (X * Y)) l1 l2,
    length l1 = length l2 -> combine l1 l2 = l -> 
    split l = (l1, l2).
Proof.
    intros X Y l. induction l as [|[x y] t IHl'].
    {
        intros l1 l2 H1 H2. 
        destruct l1 as [|h l1'] eqn:El1.
        {
            simpl in H1. destruct l2 as [|h l2'] eqn:El2.
            {
                simpl. reflexivity.   
            }
            {
                discriminate H1.   
            }
        }
        {
            destruct l2 as [|hl2 l2'] eqn:El2.
            {
                discriminate H1.
            }
            {
                simpl in H2. discriminate H2.
            }
        }
    }
    {
        intros l1 l2 H1 H2.
        destruct l1 as [|h1 t1] eqn:El1.
        {
            simpl in H2. destruct l2 as [|h2 t2] eqn:El2. 
            {
                discriminate H2.   
            }
            {
                discriminate H2.   
            }
        }
        {
            destruct l2 as [|h2 t2] eqn:El2.
            {
                discriminate H1.
            }   
            {
                simpl in H2. injection H2 as Hxh1 Hyh2 H2.
                simpl in H1. injection H1 as H1.
                simpl. destruct (split t) as [lx ly] eqn:Elxy.
                rewrite Hxh1. rewrite Hyh2.
                apply IHl' in H1. 
                {
                    injection H1 as Hlxt1 Hlyt2.
                    rewrite Hlxt1. rewrite Hlyt2.
                    reflexivity.
                }
                {
                    apply H2.
                }
            }
        }
        
    }
Qed.

Theorem filter_exercise : forall (X : Type) (test : X -> bool)
                                    (x : X) (l lf : list X),
            filter test l = x :: lf ->
            test x = true.
Proof.
    intros X test x l. generalize dependent x.
    induction l as [|h t IHt].
    {
        intros x lf H. discriminate H.
    }
    {
        intros x lf H.
        simpl in H. destruct (test h) eqn:Eh.
        {
            injection H as H1 H2. rewrite H1 in Eh. apply Eh.
        }
        {
            apply IHt in H. apply H.
        } 
    }
Qed.

Fixpoint forallb {X : Type} (test : X -> bool) (l : list X) : bool :=
    match l with
    | [] => true
    | h :: t =>
        if (test h) then (forallb test t)
        else false
    end.

Example test_forallb_1 : forallb odd [1;3;5;7;9] = true.
Proof. reflexivity. Qed.
Example test_forallb_2 : forallb negb [false;false] = true.
Proof. reflexivity. Qed.
Example test_forallb_3 : forallb even [0;2;4;5] = false.
Proof. reflexivity. Qed.
Example test_forallb_4 : forallb (eqb 5) [] = true.
Proof. reflexivity. Qed.

Fixpoint existsb {X : Type} (test : X -> bool) (l : list X) : bool :=
    match l with
    | [] => false
    | h :: t =>
        if (test h) then true
        else (existsb test t)
    end.

Example test_existsb_1 : existsb (eqb 5) [0;2;3;6] = false.
Proof. reflexivity. Qed.
Example test_existsb_2 : existsb (andb true) [true;true;false] = true.
Proof. reflexivity. Qed.
Example test_existsb_3 : existsb odd [1;0;0;0;0;3] = true.
Proof. reflexivity. Qed.
Example test_existsb_4 : existsb even [] = false.
Proof. reflexivity. Qed.

Definition existsb' {X : Type} (test : X -> bool) (l : list X) : bool :=
    negb (forallb (fun x => negb (test x)) l).

Example test_existsb'_1 : existsb' (eqb 5) [0;2;3;6] = false.
Proof. reflexivity. Qed.
Example test_existsb'_2 : existsb' (andb true) [true;true;false] = true.
Proof. reflexivity. Qed.
Example test_existsb'_3 : existsb' odd [1;0;0;0;0;3] = true.
Proof. reflexivity. Qed.
Example test_existsb'_4 : existsb' even [] = false.
Proof. reflexivity. Qed.

Theorem existsb_existsb' : forall (X : Type) (test : X -> bool) (l : list X),
    existsb test l = existsb' test l.
Proof.
    intros X test l. induction l as [|h t IHt].
    {
        simpl. reflexivity.
    }
    {
        simpl. destruct (test h) eqn:Eh.
        {
            unfold existsb'. simpl. rewrite Eh. simpl. reflexivity.
        }
        {
            unfold existsb'. simpl. rewrite Eh. simpl. unfold existsb' in IHt.
            apply IHt.
        }
    }
Qed.






 