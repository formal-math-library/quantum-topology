import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReversePlanar

/-!
# Planar cobordisms seen in other coordinates of space

A map of space that keeps the orientation, the plane and the two half spaces beside the plane
`z = 0` and takes the field to the left of a vector of the plane to the field to the left makes a
planar cobordism planar again.

## Main results

* `Canon.DecoratedCobordism.IsPlanarIn.comp`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
  {D : Set E3} {ι : M.Carrier → E3} {Θ : E3 → E3}

/-- A planar cobordism followed by a change of coordinates of space is planar. -/
theorem IsPlanarIn.comp (hM : M.IsPlanarIn D ι) (hs : ∀ y ∈ D, ContDiffAt ℝ ∞ Θ y)
    (hinj : InjOn Θ D) (hd : ∀ y ∈ D, Injective (fderiv ℝ Θ y))
    (ho : ∀ y ∈ D, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) Θ y)
    (hplane : ∀ y ∈ D, y 1 = 0 → 0 < y 2 → Θ y 1 = 0 ∧ 0 < Θ y 2 ∧
      ∀ w : E3, w 1 = 0 → fderiv ℝ Θ y (planeFraming w) = planeFraming (fderiv ℝ Θ y w))
    (hlow : ∀ y ∈ D, Θ y 2 ≤ 0 → y 2 ≤ 0) :
    M.IsPlanarIn (Θ '' D) (Θ ∘ ι) := by
  have hmem : ∀ p, ι p ∈ D := fun p ↦ hM.2.2.2.2.1.subset ⟨p, rfl⟩
  refine ⟨fun p ↦ (hs _ (hmem p)).contMDiffAt.comp p (hM.1 p),
    fun p q e ↦ hM.2.1 (hinj (hmem p) (hmem q) e), fun p v w e ↦ ?_, fun p ↦ ?_, ?_, fun x hx ↦ ?_,
    fun e t ht ↦ ?_, fun p q γ hp hq hγ ↦ ?_⟩
  · exact hM.2.2.1 p (hd _ (hmem p) ((differential_comp_planar hM hs p v).symm.trans
      (e.trans (differential_comp_planar hM hs p w))))
  · exact PreservesOrientationAt.comp (g := Θ) (o' := standardOrientation 3)
      (ho _ (hmem p)) (hM.2.2.2.1 p) ((hs _ (hmem p)).contMDiffAt.mdifferentiableAt (by simp))
      (hM.1.mdifferentiableAt (by simp))
  · exact (range_comp Θ ι).trans (congrArg (Θ '' ·) hM.2.2.2.2.1)
  · obtain ⟨h1, h2⟩ := hM.2.2.2.2.2.1 x hx
    exact ⟨(hplane _ (hmem x) h1 h2).1, (hplane _ (hmem x) h1 h2).2.1⟩
  · obtain ⟨a, ha, he⟩ := hM.2.2.2.2.2.2.1 e t ht
    obtain ⟨h1, h2⟩ := hM.2.2.2.2.2.1 _ (Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
    refine ⟨a, ha, ?_⟩
    refine (differential_comp_planar hM hs _ _).trans ?_
    refine (congrArg (fderiv ℝ Θ _) he).trans ((map_smul _ _ _).trans (congrArg (a • ·) ?_))
    exact ((hplane _ (hmem _) h1 h2).2.2 _ (hM.velocity_apply_one e ht)).trans
      (congrArg planeFraming (differential_comp_planar hM hs _ _).symm)
  · exact hM.2.2.2.2.2.2.2 p q γ hp hq fun s ↦ hlow _ (hmem _) (hγ s)

end Canon.DecoratedCobordism

end
