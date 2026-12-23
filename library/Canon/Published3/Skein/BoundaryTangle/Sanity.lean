/-
Tests for the parametrised isotopies of the tangles of a surface.
-/
import Canon.Published3.Skein.BoundaryTangle
import Canon.Skein.BoundaryTangle.Sanity

/-!
# Tests for `Published3.IsBoundaryTangleIsotopy`

* Link: the isotopies of the stated tangles `Skein.StatedSurfaceTangle` are the parametrised
  isotopies that keep the states.
* Examples: the constant isotopy, the inverse of an isotopy, and an arc that moves up.
* Non-example: no isotopy turns an arc with the higher end on the left into the same arc with the
  higher end on the right.
-/

namespace Published3

namespace BoundaryTangleSanity

open scoped Manifold ContDiff
open Set Skein Published2.SurfaceTangle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- Link. Two stated tangles of `S` are isotopic exactly when an isotopy of parametrised
`∂S`-tangles leads from the one to the other, the ends keeping their states. -/
theorem isotopicB_iff (T T' : StatedSurfaceTangle I S) :
    StatedTangle.IsotopicB T T' ↔
      ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → S × ℝ) (a : ℝ → Fin m → ℝ × ℝ → S × ℝ)
        (σ : Fin m → Bool → ℤˣ), IsBoundaryTangleIsotopy I c a ∧
        T.1 = (bandSystemSet (c 0) (a 0), bandEnds (a 0) σ) ∧
        T'.1 = (bandSystemSet (c 1) (a 1), bandEnds (a 1) σ) := by
  constructor
  · rintro ⟨n, m, c, a, σ, h, h', hT, hT'⟩
    exact ⟨n, m, c, a, σ, ⟨h, h'⟩, hT, hT'⟩
  · rintro ⟨n, m, c, a, σ, h, hT, hT'⟩
    exact ⟨n, m, c, a, σ, h.1, h.2, hT, hT'⟩

end General

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n m : ℕ}

/-- Property. A tangle stays where it is under the constant isotopy. -/
theorem isBoundaryTangleIsotopy_const {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a) : IsBoundaryTangleIsotopy I (fun _ => c) fun _ => a :=
  ⟨TangleStack.isSmoothBandDeformation_const h.1, fun _ _ => h⟩

/-- Property. An isotopy run backwards is an isotopy. -/
theorem isBoundaryTangleIsotopy_reverse {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsBoundaryTangleIsotopy I c a) :
    IsBoundaryTangleIsotopy I (fun u => c (1 - u)) fun u => a (1 - u) :=
  ⟨HalfPlaneBand.isSmoothBandDeformation_reverse h.1,
    fun u hu => h.2 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩

/-- Example. An arc of the half-plane moves up by the distance `u` in the time `u`. -/
theorem isBoundaryTangleIsotopy_up :
    IsBoundaryTangleIsotopy (𝓡∂ 2) (fun _ (i : Fin 0) => i.elim0) fun u (_ : Fin 1) =>
      verticalBand (arch id) (fun t => 2 + u + (u - (2 + u)) * t) (1 / 2) := by
  refine ⟨⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => isTangleParam_uTurn (by norm_num)⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (HalfPlaneBand.band (fun p : ℝ × ℝ × ℝ => p.2.1 * (1 - p.2.1)) (fun p => p.2.1)
        (fun p => 2 + p.1 + (p.1 - (2 + p.1)) * p.2.1 + 1 / 2 * p.2.2)) (univ ×ˢ bandRect) :=
    HalfPlaneBand.contMDiffOn_band (by fun_prop) (by fun_prop) (by fun_prop)
      fun q hq => mul_nonneg hq.2.1.1 (by linarith [hq.2.1.2])
  exact hsm.congr fun p _ => Prod.ext (Subtype.ext (HalfPlaneBand.pt_val _ _).symm) rfl

/-- Non-example. No isotopy turns the arc whose left end is the higher one into the same arc with
the right end as the higher one: both ends lie over one boundary edge, and their heights may not
meet. -/
theorem not_isBoundaryTangleIsotopy_swap (a : ℝ → Fin 1 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
    (h₀ : a 0 = fun _ => verticalBand (arch id) (fun t => 2 + (0 - 2) * t) (1 / 2))
    (h₁ : a 1 = fun _ => verticalBand (arch id) (fun t => 0 + (2 - 0) * t) (1 / 2)) :
    ¬ IsBoundaryTangleIsotopy (𝓡∂ 2) (fun _ (i : Fin 0) => i.elim0) a := by
  intro h
  refine BoundaryTangleSanity.not_isotopic_uTurn_swap _ _ rfl rfl ⟨0, 1, fun _ i => i.elim0, a,
    fun _ b => bif b then -1 else 1, h.1, h.2, ?_, ?_⟩
  · rw [h₀]
    rfl
  · rw [h₁]
    rfl

end Isotopy

end BoundaryTangleSanity

end Published3
