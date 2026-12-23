import Canon.Published2.ManifoldPush

/-!
# Tests for the push of a finite family of manifolds

* the number of points of a member of the push is the sum of the numbers of points of the members
  sent to it (`natCard_push`), and a member to which nothing is sent is empty (`isEmpty_push`);
* the push along the identity has the same members (`nonempty_homeomorph_push_some`), and the push
  to one member is the disjoint union of all members (`nonempty_homeomorph_push_fold`);
* two copies of a non-empty manifold push to a manifold that is not connected
  (`not_connectedSpace_push`).
-/

namespace Published2.ManifoldPush.Sanity

universe u

open FactorizationHomology Topology

variable {n l : ℕ}

/-- The push along a map to `⟨l⟩` has `l` members. -/
theorem fst_push (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l)) : (push X α).1 = l := rfl

/-- If the members are finite, the number of points of the member `j` of the push is the sum of the
numbers of points of the members that are sent to `j`. -/
theorem natCard_push (X : MfldOp.Fam.{u} n) (hX : ∀ i, Finite (X.2 i))
    (α : Fin X.1 → Option (Fin l)) (j : Fin l) :
    Nat.card ((push X α).2 j) = ∑ i with α i = some j, Nat.card (X.2 i) := by
  have : Nat.card ((push X α).2 j) = Nat.card (Σ i : {i // α i = some j}, X.2 i) := rfl
  rw [this, Nat.card_sigma]
  exact (Finset.sum_subtype _ (fun i => by simp) fun i => Nat.card (X.2 i)).symm

/-- A member of the push to which no member is sent is empty. -/
theorem isEmpty_push (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l)) (j : Fin l)
    (h : ∀ i, α i ≠ some j) : IsEmpty ((push X α).2 j) :=
  ⟨fun x => h x.1.1 x.1.2⟩

/-- The push along the identity has the same members. -/
theorem nonempty_homeomorph_push_some (X : MfldOp.Fam.{u} n) (i : Fin X.1) :
    Nonempty ((push X some).2 i ≃ₜ X.2 i) :=
  ⟨((IsOpenEmbedding.sigmaMk (σ := fun k : {k // some k = some i} => (X.2 k : Type u))
    (i := ⟨i, rfl⟩)).toHomeomorphOfSurjective (by
      rintro ⟨⟨k, hk⟩, m⟩
      obtain rfl := Option.some_injective _ hk
      exact ⟨m, rfl⟩)).symm⟩

/-- The push to one member is the disjoint union of all members. -/
theorem nonempty_homeomorph_push_fold (X : MfldOp.Fam.{u} n) :
    Nonempty ((push X fun _ => some (0 : Fin 1)).2 (0 : Fin 1) ≃ₜ X.total) :=
  ⟨{ toFun := fun x => ⟨x.1.1, x.2⟩
     invFun := fun x => ⟨⟨x.1, rfl⟩, x.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     continuous_toFun := continuous_sigma fun _ =>
      continuous_sigmaMk (σ := fun i => (X.2 i : Type u))
     continuous_invFun := continuous_sigma fun i => continuous_sigmaMk (i := ⟨i, rfl⟩)
      (σ := fun k : {_k : Fin X.1 // some (0 : Fin 1) = some 0} => (X.2 k : Type u)) }⟩

/-- Two copies of a non-empty manifold push to a manifold that is not connected. -/
theorem not_connectedSpace_push (M : Mfld.{u} n) [Nonempty M] :
    ¬ ConnectedSpace ((push ⟨2, fun _ => M⟩ fun _ => some (0 : Fin 1)).2 (0 : Fin 1)) := by
  intro h
  obtain ⟨i, t, -, ht⟩ := Sigma.isConnected_iff.1 (connectedSpace_iff_univ.1 h)
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i.1 := exists_ne _
  obtain ⟨y, -, hy⟩ := ht.subset (Set.mem_univ ⟨⟨j, rfl⟩, x⟩)
  exact hj (congrArg (fun z => z.1.1) hy).symm

end Published2.ManifoldPush.Sanity
