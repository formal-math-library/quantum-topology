import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# Classes on disjoint unions of decorated surfaces

A class of a space restricts to the class of a disjoint union of decorated surfaces when it
restricts to the classes of the two parts.

## Main results

* `Canon.DecoratedSurface.map_eq_disjointUnion_omega`.
-/

noncomputable section

open Set Function

namespace Canon

/-- A map out of a disjoint union pulls a class back to the classes that its two parts pull
back. -/
theorem RelativeCohomologyOne.map_sumElim {X Y Z A : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [AddCommGroup A] {s : Set X} {t : Set Y} {u : Set Z}
    (f : C(X, Z)) (hf : MapsTo f s u) (g : C(Y, Z)) (hg : MapsTo g t u)
    (h : MapsTo (⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩ : C(X ⊕ Y, Z))
      (Sum.elim (· ∈ s) (· ∈ t)) u) (c : RelativeCohomologyOne Z A u) :
    map _ h c = sum (map f hf c) (map g hg c) := by
  obtain ⟨c, rfl⟩ := mk_surjective c
  refine congrArg mk (Subtype.ext (funext fun ν ↦ ?_))
  rcases exists_comp_eq ν with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · exact (sumCochain_inl (cochainPullback f 1 c.1) (cochainPullback g 1 c.1) τ).symm
  · exact (sumCochain_inr (cochainPullback f 1 c.1) (cochainPullback g 1 c.1) τ).symm

/-- A class restricts to the class of a disjoint union when it restricts to the classes of the
two parts. -/
theorem DecoratedSurface.map_eq_disjointUnion_omega {r : ℕ} [r.AtLeastTwo]
    {S T : DecoratedSurface r} {Z : Type} [TopologicalSpace Z] {u : Set Z}
    (c : RelativeCohomologyOne Z (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) u)
    (f : C((S.disjointUnion T).Punctured, Z)) (h : MapsTo f (S.disjointUnion T).baseSet u)
    (hS : ∀ (g : C(S.Punctured, Z)) (hg : MapsTo g S.baseSet u),
      (∀ x, ∃ hx, g x = f ⟨Sum.inl x.1, hx⟩) → RelativeCohomologyOne.map g hg c = S.omega)
    (hT : ∀ (g : C(T.Punctured, Z)) (hg : MapsTo g T.baseSet u),
      (∀ x, ∃ hx, g x = f ⟨Sum.inr x.1, hx⟩) → RelativeCohomologyOne.map g hg c = T.omega) :
    RelativeCohomologyOne.map f h c = (S.disjointUnion T).omega := by
  let fL : C(S.Punctured, Z) :=
    ⟨fun x ↦ f ⟨Sum.inl x.1, fun hm ↦ x.2 ((S.mem_range_sumPoint T (x := Sum.inl x.1)).1 hm)⟩,
      f.continuous.comp ((continuous_inl.comp continuous_subtype_val).subtype_mk _)⟩
  let fR : C(T.Punctured, Z) :=
    ⟨fun x ↦ f ⟨Sum.inr x.1, fun hm ↦ x.2 ((S.mem_range_sumPoint T (x := Sum.inr x.1)).1 hm)⟩,
      f.continuous.comp ((continuous_inr.comp continuous_subtype_val).subtype_mk _)⟩
  have hL : MapsTo fL S.baseSet u := fun x ⟨a, ha⟩ ↦
    h (show Sum.inl x.1 ∈ range (S.sumBasePoint T) from
      ⟨finSumFinEquiv (Sum.inl a), by simp [DecoratedSurface.sumBasePoint, ha]⟩)
  have hR : MapsTo fR T.baseSet u := fun x ⟨a, ha⟩ ↦
    h (show Sum.inr x.1 ∈ range (S.sumBasePoint T) from
      ⟨finSumFinEquiv (Sum.inr a), by simp [DecoratedSurface.sumBasePoint, ha]⟩)
  let F : C(S.Punctured ⊕ T.Punctured, Z) :=
    ⟨Sum.elim fL fR, fL.continuous.sumElim fR.continuous⟩
  have hF : MapsTo F (Sum.elim (· ∈ S.baseSet) (· ∈ T.baseSet)) u := by
    rintro (x | x) hx
    · exact hL hx
    · exact hR hx
  have e : f = F.comp (S.puncturedSplit T) :=
    ContinuousMap.ext fun ⟨x, hx⟩ ↦ by rcases x with x | x <;> rfl
  have key : ∀ (f' : C((S.disjointUnion T).Punctured, Z))
      (h' : MapsTo f' (S.disjointUnion T).baseSet u), f' = F.comp (S.puncturedSplit T) →
      RelativeCohomologyOne.map f' h' c = (S.disjointUnion T).omega := by
    rintro _ h' rfl
    refine (RelativeCohomologyOne.map_map (S.puncturedSplit T) (S.mapsTo_puncturedSplit T) F hF
      c).symm.trans ?_
    rw [RelativeCohomologyOne.map_sumElim fL hL fR hR hF,
      hS fL hL fun _ ↦ ⟨_, rfl⟩, hT fR hR fun _ ↦ ⟨_, rfl⟩]
    rfl
  exact key f h e

end Canon

end
