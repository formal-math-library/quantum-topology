import Canon.TangleGeneral.Higher.Proofs.Birth.OldLeg

/-!
# The old leg from a chain of deformations

Deformations of data joined end to end, the first starting at the identity, give one homotopy
class from the identity to the end of the last, and so do their restrictions to a part which they
keep.  So when the last ends in a part which all keep, the simplices of a subcomplex that lie in
the part include into it by a weak equivalence.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.mk_id_eq_of_chain`: a chain from the identity.
* `TangleGeneral.Higher.SimplexData.isWeakEquivalence_homOfLE_inf`: **the old leg from a chain.**
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Higher.SimplexData

variable {X : SSet.{0}}

/-- **A chain of deformations** leads from the identity to the end of its last. -/
theorem Stage.mk_id_eq_of_chain {S : SimplexData X} {N : ℕ} (Φ : Fin (N + 1) → S.Stage)
    (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ 0).deform (fun _ ↦ 0) D) = S.toSimplex D)
    (hjoin : ∀ (i : Fin N) (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ i.castSucc).deform (fun _ ↦ 1) D) =
        S.toSimplex ((Φ i.succ).deform (fun _ ↦ 0) D)) :
    HomotopyClass.mk (𝟙 X) = HomotopyClass.mk ((Φ (Fin.last N)).map 1) := by
  have key : ∀ i, HomotopyClass.mk (𝟙 X) = HomotopyClass.mk ((Φ i).map 1) := fun i ↦ by
    induction i using Fin.induction with
    | zero => rw [← (Φ 0).map_eq_id h₀, (Φ 0).mk_map]
    | succ i ih => rw [ih, (Φ i.castSucc).map_congr (Φ i.succ) (hjoin i), (Φ i.succ).mk_map]
  exact key _

/-- **The old leg from a chain.**  For data of the simplices of a subcomplex, let deformations
joined end to end start at the identity, keep the simplices in a second subcomplex and end in it.
Then the intersection includes into the first by a weak equivalence. -/
theorem isWeakEquivalence_homOfLE_inf {A B : X.Subcomplex} {S : SimplexData (A : SSet.{0})} {N : ℕ}
    (Φ : Fin (N + 1) → S.Stage)
    (hkeep : ∀ (i : Fin (N + 1)) (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ)
      (D : S.Data L), (S.toSimplex D).1 ∈ B.obj L →
        (S.toSimplex ((Φ i).deform w D)).1 ∈ B.obj L)
    (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ 0).deform (fun _ ↦ 0) D) = S.toSimplex D)
    (hjoin : ∀ (i : Fin N) (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ i.castSucc).deform (fun _ ↦ 1) D) =
        S.toSimplex ((Φ i.succ).deform (fun _ ↦ 0) D))
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      (S.toSimplex ((Φ (Fin.last N)).deform (fun _ ↦ 1) D)).1 ∈ B.obj L) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) := by
  have hι : Canon.IsWeakEquivalence (B.preimage A.ι).ι :=
    (Φ (Fin.last N)).isWeakEquivalence_ι (hkeep _) hend (Stage.mk_id_eq_of_chain Φ h₀ hjoin)
      (Stage.mk_id_eq_of_chain (fun i ↦ (Φ i).restrict (hkeep i))
        (fun L D ↦ Subtype.ext (h₀ L D.1)) fun i L D ↦ Subtype.ext (hjoin i L D.1))
  let g : ((A ⊓ B : X.Subcomplex) : SSet.{0}) ⟶ (B.preimage A.ι : SSet.{0}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE inf_le_left) (by
      rintro L _ ⟨x, rfl⟩
      exact x.2.2)
  have hg : ∀ L, Function.Bijective (g.app L) := fun L ↦
    ⟨fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h), fun x ↦ ⟨⟨x.1.1, x.1.2, x.2⟩, rfl⟩⟩
  have := fun L ↦ (isIso_iff_bijective (g.app L)).2 (hg L)
  have := NatIso.isIso_of_isIso_app g
  exact (Canon.IsWeakEquivalence.comp_iff_right (f := g) (g := (B.preimage A.ι).ι)
    (Canon.IsWeakEquivalence.of_isIso g)).2 hι

end TangleGeneral.Higher.SimplexData
