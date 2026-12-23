/-
Tests for isotopy of homeomorphisms.
-/
import Canon.Topology.Isotopy
import Canon.Topology.IsotopyClasses
import Canon.Lemmas.Supplements.LevelPairs
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.CircleRotation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for `Homeomorph.IsotopicB`

Examples (rotations of the circle, translations of the line), non-examples (the reflections of
the line, of the unit interval and of the circle), and the first properties (equivalence relation,
compatibility with composition, isotopic implies homotopic, the effect on fundamental groups, the
Alexander trick), and the link with isotopy through a group of homeomorphisms.  Two homeomorphisms
joined by embeddings need not be isotopic, and the stages of an isotopy need not have inverses that
depend continuously on the time.
-/

namespace Homeomorph

section Properties

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Isotopy is an equivalence relation. -/
theorem isotopic_isEquivalence : Equivalence (IsotopicB (X := X) (Y := Y)) :=
  isotopic_equivalence

/-- Isotopy unfolded: a continuous family on `[0,1] × X`, from `f` to `g`, of homeomorphisms. -/
theorem isotopic_iff_exists_family {f g : X ≃ₜ Y} :
    f.IsotopicB g ↔ ∃ F : C(unitInterval × X, Y), (∀ x, F (0, x) = f x) ∧
      (∀ x, F (1, x) = g x) ∧ ∀ t : unitInterval, IsHomeomorph fun x => F (t, x) :=
  isotopic_iff

/-- Link with isotopy through a group of homeomorphisms: for self-homeomorphisms of one space,
isotopy through the group of all homeomorphisms is isotopy. -/
theorem isotopicThrough_top_iff_isotopic (f g : X ≃ₜ X) :
    IsotopicThrough ⊤ f g ↔ f.IsotopicB g := by
  rw [isotopicThrough_iff, isotopic_iff]
  constructor
  · rintro ⟨F, h0, h1, hF⟩
    refine ⟨F, h0, h1, fun t => ?_⟩
    obtain ⟨k, -, hk⟩ := hF t
    have h : (fun x => F (t, x)) = k := funext fun x => (hk x).symm
    rw [h]
    exact k.isHomeomorph
  · rintro ⟨F, h0, h1, hF⟩
    exact ⟨F, h0, h1, fun t => ⟨(hF t).homeomorph _, Subgroup.mem_top _, fun x => rfl⟩⟩

/-- Isotopic homeomorphisms are homotopic maps. -/
theorem homotopic_of_isotopic {f g : X ≃ₜ Y} (h : f.IsotopicB g) :
    ContinuousMap.Homotopic (f : C(X, Y)) (g : C(X, Y)) :=
  h.homotopic

/-- Property: isotopic homeomorphisms induce the same homomorphism of fundamental groups, up to
the change of base point along a path (the track of the base point under the isotopy). -/
theorem exists_path_map_eq_of_isotopic {f g : X ≃ₜ Y} (h : f.IsotopicB g) (x : X) :
    ∃ γ : Path (f x) (g x), ∀ p : FundamentalGroup X x,
      FundamentalGroup.map (g : C(X, Y)) x p =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (f : C(X, Y)) x p) := by
  obtain ⟨F⟩ := h.homotopic
  exact ⟨F.evalAt x, fun p => FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F x p⟩

/-- Composites of isotopic homeomorphisms are isotopic. -/
theorem isotopic_trans_of_isotopic {f g : X ≃ₜ Y} {f' g' : Y ≃ₜ Z} (h : f.IsotopicB g)
    (h' : f'.IsotopicB g') : (f.trans f').IsotopicB (g.trans g') :=
  h.trans_homeomorph h'

end Properties

section Examples

open Supplements

/-- Example: every rotation of the circle is isotopic to the identity. -/
theorem isotopic_refl_rotation (z : Circle) :
    (Homeomorph.refl Circle).IsotopicB (Homeomorph.mulLeft z) :=
  isotopic_refl_mulLeft (PathConnectedSpace.somePath 1 z)

/-- Example: the rotation of the circle by the angle `θ` is isotopic to the identity. -/
theorem isotopic_mulLeft_exp_refl (θ : ℝ) :
    (Homeomorph.mulLeft (Circle.exp θ)).IsotopicB (Homeomorph.refl Circle) :=
  isotopic_rotation_refl θ

/-- The stages of an isotopy from the identity to the rotation by `θ`: the rotations
`z ↦ exp (i t θ) z` by the angles `t θ`. -/
theorem exists_homotopyWith_rotation (θ : ℝ) :
    ∃ F : ContinuousMap.HomotopyWith (Homeomorph.refl Circle : C(Circle, Circle))
      (Homeomorph.mulLeft (Circle.exp θ) : C(Circle, Circle)) fun h => IsHomeomorph h,
      ∀ t z, (F (t, z) : ℂ) = Complex.exp (Complex.I * t * θ) * z := by
  obtain ⟨F, hF, h0, h1, hh⟩ := exists_rotation_family θ
  exact ⟨⟨⟨F, h0, h1⟩, hh⟩, hF⟩

/-- Example: every translation of the real line is isotopic to the identity. -/
theorem isotopic_refl_translation (a : ℝ) :
    (Homeomorph.refl ℝ).IsotopicB (Homeomorph.addLeft a) := by
  refine isotopic_iff.2 ⟨⟨fun p => (p.1 : ℝ) * a + p.2, by fun_prop⟩, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x
    simp
  · intro t
    exact (Homeomorph.addLeft ((t : ℝ) * a)).isHomeomorph

/-- Non-example: the reflection `x ↦ -x` of the real line is not isotopic to the identity. -/
theorem not_isotopic_neg_refl : ¬ (Homeomorph.neg ℝ).IsotopicB (Homeomorph.refl ℝ) := by
  intro h
  obtain ⟨F, h0, h1, hF⟩ := isotopic_iff.1 h
  have hc : Continuous fun t : unitInterval => F (t, 1) - F (t, 0) := by fun_prop
  have h0' : F (0, 1) - F (0, 0) ≤ 0 := by simp [h0]
  have h1' : 0 ≤ F (1, 1) - F (1, 0) := by simp [h1]
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc ⟨h0', h1'⟩
  have := (hF t).injective (sub_eq_zero.1 ht)
  norm_num at this

/-- Non-example: the flip `t ↦ 1 - t` of the unit interval is not isotopic to the identity. -/
theorem not_isotopic_symm_refl :
    ¬ unitInterval.symmHomeomorph.IsotopicB (Homeomorph.refl unitInterval) := by
  intro h
  obtain ⟨F, h0, h1, hF⟩ := isotopic_iff.1 h
  have hc : Continuous fun t : unitInterval => (F (t, 1) : ℝ) - F (t, 0) := by fun_prop
  have h0' : (F (0, 1) : ℝ) - F (0, 0) ≤ 0 := by simp [h0]
  have h1' : 0 ≤ (F (1, 1) : ℝ) - F (1, 0) := by simp [h1]
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc ⟨h0', h1'⟩
  have := (hF t).injective (Subtype.ext (sub_eq_zero.1 ht))
  exact zero_ne_one this.symm

/-- Non-example: the inversion `z ↦ z⁻¹` of the circle (complex conjugation, a reflection) is not
isotopic to the identity; it is not even homotopic to it, because it reverses winding numbers. -/
theorem not_isotopic_inv_refl : ¬ (Homeomorph.inv Circle).IsotopicB (Homeomorph.refl Circle) := by
  intro h
  have e1 : ((Homeomorph.inv Circle : Circle ≃ₜ Circle) : C(Circle, Circle)) =
      Circle.zpowMap (-1) := ContinuousMap.ext fun z => (zpow_neg_one z).symm
  have hh : (Circle.zpowMap (-1)).Homotopic (ContinuousMap.id Circle) := e1 ▸ h.homotopic
  have key := Circle.fundamentalGroupEquiv_map_eq_of_homotopic hh (Circle.exp 0)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))
  have k1 := Circle.fundamentalGroupEquiv_map_inv (Circle.exp 0)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))
  have k2 : Circle.fundamentalGroupEquiv (Circle.exp 0)
      (FundamentalGroup.map (ContinuousMap.id Circle) (Circle.exp 0)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))) =
      Circle.fundamentalGroupEquiv (Circle.exp 0)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) := by
    rw [FundamentalGroup.map_id_apply]
  have k3 := k1.symm.trans (key.trans k2)
  rw [Circle.fundamentalGroupEquiv_loop] at k3
  have : (-1 : ℤ) = 1 := congrArg Multiplicative.toAdd k3
  exact absurd this (by decide)

/-- Non-example: on pairs of points on the levels `0, 1, 2, …` a family of embeddings joins the
identity to the exchange of the two points of each level, but they are not isotopic: the stages of
an isotopy are onto. -/
theorem exists_embedding_family_not_isotopic :
    (∃ F : C(unitInterval × LevelPairs ℕ, LevelPairs ℕ), (∀ x, F (0, x) = x) ∧
      (∀ x, F (1, x) = LevelPairs.swap x) ∧ ∀ t, Topology.IsEmbedding fun x => F (t, x)) ∧
      ¬ (Homeomorph.refl (LevelPairs ℕ)).IsotopicB LevelPairs.swap :=
  ⟨LevelPairs.exists_embedding_family,
    fun h => LevelPairs.not_exists_homeomorph_family (isotopic_iff.1 h)⟩

/-- Example: with the integers as levels the two are isotopic, though no isotopy between them has
inverses that are continuous in the time and the point together. -/
theorem isotopic_not_exists_inverse_family :
    (Homeomorph.refl (LevelPairs ℤ)).IsotopicB LevelPairs.swap ∧
      ¬ ∃ F G : C(unitInterval × LevelPairs ℤ, LevelPairs ℤ), (∀ x, F (0, x) = x) ∧
        (∀ x, F (1, x) = LevelPairs.swap x) ∧ ∀ t x, G (t, F (t, x)) = x ∧ F (t, G (t, x)) = x :=
  ⟨isotopic_iff.2 LevelPairs.exists_homeomorph_family, LevelPairs.not_exists_inverse_family⟩

/-- Property (Alexander trick): a homeomorphism of the closed unit ball of a real normed space
that fixes the unit sphere pointwise is isotopic to the identity. -/
theorem isotopic_refl_of_fixes_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1)
    (hfix : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → h x = x) :
    (Homeomorph.refl (Metric.closedBall (0 : E) 1)).IsotopicB h :=
  isotopic_refl_of_forall_norm_eq_one h hfix

end Examples

end Homeomorph
