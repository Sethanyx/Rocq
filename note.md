The difference between proposition P and boolean b is that P cannot be destructed as true or false while b can.

However, we have another way to deal with proposition. If we have a hypothesis H:P, then we know now P is true.

So, the excluded_middle tells us forall P : Prop, P \/ ~P. which means if we use excluded_middle as an axiom, then we use destruct P as [A1 | A2]. we can treat P with equivalent true or false.

```rust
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
```

Whenever we meet a hypothesis like this: 
```rust
H: ((P -> Q) -> P)
```
if we want to use it to prove P. then we can do
```rust
apply H. intros HP.  
```
Usually we have some hypothesis about Q then we are done.