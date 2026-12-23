/-
Tests for the coloured unknot and for ribbon graphs of space in the 3-sphere.
-/
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Published3.RibbonGraph.Unknot

/-!
# Tests for the coloured unknot

* The unknot runs counterclockwise through the points of a circle, its band is horizontal, and
  every point has its colour.
* It is isotopic to the closure of one strand, and for the unrolled quantum group the renormalised
  invariant of the unknot coloured by `V_α` is the modified dimension `d(α)`.
* A ribbon graph of space, seen in the 3-sphere, misses the pole, and surgery on the empty link
  presents it.
-/

namespace Published3.RibbonGraph.UnknotSanity

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of the unknot are those of a horizontal circle. -/
theorem mem_support_unknot (X : C) (p : ℝ × ℝ × ℝ) : p ∈ (unknot X).support ↔
    (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 = (1 / 4) ^ 2 ∧ p.2.2 = 1 / 2 := by
  have h : (unknot X).support = range roundStrand := Diagram.roundAnnulus_support X true
  rw [h]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨?_, rfl⟩
    simp only [roundStrand]
    linear_combination 1 / 16 * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, hc, hs⟩ : ∃ θ, Real.cos θ = 4 * (p.1 - 1 / 2) ∧ Real.sin θ = 4 * (p.2.1 - 1 / 2) := by
      have hz : ‖(⟨4 * (p.1 - 1 / 2), 4 * (p.2.1 - 1 / 2)⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_mk]
        linear_combination 16 * h1
      refine ⟨Complex.arg ⟨4 * (p.1 - 1 / 2), 4 * (p.2.1 - 1 / 2)⟩, ?_, ?_⟩
      · have := Complex.norm_mul_cos_arg ⟨4 * (p.1 - 1 / 2), 4 * (p.2.1 - 1 / 2)⟩
        rwa [hz, one_mul] at this
      · have := Complex.norm_mul_sin_arg ⟨4 * (p.1 - 1 / 2), 4 * (p.2.1 - 1 / 2)⟩
        rwa [hz, one_mul] at this
    have hθ : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    refine ⟨θ / (2 * Real.pi), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ h2.symm)
    · simp only [roundStrand, hθ, hc]
      ring
    · simp only [roundStrand, hθ, hs]
      ring

/-- Every point of the unknot has its colour; seen from the axis of the circle the knot runs
counterclockwise, and the normals to its band point up. -/
theorem of_mem_figure_unknot (X : C) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (unknot X).figure.1) :
    z.2.2.2 = X ∧ 0 < (z.1.1 - 1 / 2) * z.2.1.2.1 - (z.1.2.1 - 1 / 2) * z.2.1.1 ∧
      0 < z.2.2.1.2.2 := by
  obtain ⟨r, s, -, a, ha, b, hb, c, rfl⟩ := hz
  have hd : deriv ((unknot X).strand r) s = _ := deriv_roundStrand s
  refine ⟨rfl, ?_, ?_⟩
  · rw [hd]
    have h : 0 < a * (Real.pi / 8) := by positivity
    convert h using 1
    simp only [unknot, Diagram.roundAnnulus, annulusGraph, outward, Prod.smul_mk, smul_eq_mul]
    simp only [if_true]
    linear_combination a * Real.pi / 8 * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  · rw [hd]
    simpa [unknot] using hb

/-- The unknot is isotopic to the closure of one strand. -/
theorem exists_isomorphic_unknot (X : C) :
    ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true)) :
        RibbonDiagramB C _ _).closure.figure ∧ D.Isomorphic (unknot X) :=
  RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus X

/-- The renormalised invariant of the unknot coloured by the simple projective module `V_α` is the
modified dimension `d(α)`. -/
theorem isRenormalizedValue_unknot {r : ℕ} [NeZero r] (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    CGP.IsRenormalizedValue r (unknot (QuantumGroup.UnrolledSl2.typicalModule r α))
      (CGP.modifiedDim r α) :=
  CGP.isRenormalizedValue_roundAnnulus_typical hr hα

/-- The points of a ribbon graph of space in the 3-sphere are the images of its points. -/
theorem support_toSphere (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (toSphere D).support =
      (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) '' D.support :=
  sphereGraph_support D

/-- Surgery on the link without components presents the ribbon graph of the 3-sphere. -/
theorem isSurgeryPresentation_toSphere
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (κ : Fin 0 → Fin D.graph.ribbons) :
    CGP.IsSurgeryPresentation CGP.emptyTube id D κ (toSphere D) :=
  CGP.isSurgeryPresentation_sphereGraph D κ

end Published3.RibbonGraph.UnknotSanity
