import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Avoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Moving graphs in space off curves in the sphere

The part in space of countably many smooth curves in the sphere is covered by countably many
smooth curves in space. So a ribbon graph in space, coupons included, is carried off a closed set
covered by such curves, for instance the cores of surgeries, by an isotopy of space supported in
any given neighbourhood of the graph.

## Main results

* `Canon.exists_curves_cover_preimage_toSphereThree`
* `Canon.SpaceRibbonGraph.exists_isIsotopicToIdIn_disjoint_sphere`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

/-- The part in space of countably many smooth curves in the sphere is covered by countably many
smooth curves in space. -/
theorem exists_curves_cover_preimage_toSphereThree {ι : Type*} [Countable ι]
    {k : ι → ℝ → SphereThree} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) :
    ∃ (s : Set (ι × ℚ × ℚ)) (l : s → ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ x, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (l x)) ∧
        toSphereThree ⁻¹' (⋃ j, range (k j)) ⊆ ⋃ x, range (l x) := by
  -- the bounds of an interval, run back and forth
  let γ : ℚ × ℚ → ℝ → ℝ := fun q t => (q.1 + q.2) / 2 + (q.2 - q.1) / 2 * Real.sin t
  refine ⟨{x | ∀ t, k x.1 (γ x.2 t) ≠ northPole}, fun x t => ofSphereThree (k x.1.1 (γ x.1.2 t)),
    fun x => contMDiffOn_ofSphereThree.comp_contMDiff
      ((hk _).comp (contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).contMDiff)
      fun t => x.2 t, fun p hp => ?_⟩
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hp
  have hU : IsOpen {u : ℝ | k j u ≠ northPole} := isOpen_ne_fun (hk j).continuous continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU u
    (hu.symm ▸ toSphereThree_ne_northPole p : k j u ≠ northPole)
  obtain ⟨a, ha, hau⟩ := exists_rat_btwn (show u - r < u by linarith)
  obtain ⟨b, hub, hb⟩ := exists_rat_btwn (show u < u + r by linarith)
  have hmem : ∀ t, k j (γ (a, b) t) ≠ northPole := fun t => hball <| by
    rw [Real.ball_eq_Ioo]
    have h₀ : (0 : ℝ) ≤ ((b : ℝ) - a) / 2 := by linarith
    have h₁ := mul_le_mul_of_nonneg_left (Real.sin_le_one t) h₀
    have h₂ := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin t) h₀
    constructor <;> simp only [γ] <;> linarith
  refine mem_iUnion.2 ⟨⟨(j, a, b), hmem⟩,
    Real.arcsin ((u - ((a : ℝ) + b) / 2) / (((b : ℝ) - a) / 2)), ?_⟩
  have hw : (0 : ℝ) < ((b : ℝ) - a) / 2 := by linarith
  show ofSphereThree (k j (γ (a, b) _)) = p
  simp only [γ]
  rw [Real.sin_arcsin (by rw [le_div_iff₀ hw]; linarith) (by rw [div_le_one hw]; linarith),
    mul_div_cancel₀ _ hw.ne', add_sub_cancel, hu, ofSphereThree_toSphereThree]

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo] (G : SpaceRibbonGraph r) {ι : Type*} [Countable ι]
  {k : ι → ℝ → SphereThree} {K : Set SphereThree} {V : Set (EuclideanSpace ℝ (Fin 3))}

/-- An isotopy of space supported near a graph carries all that it covers off a closed set in the
sphere covered by countably many curves. -/
theorem exists_isIsotopicToIdIn_disjoint_sphere (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hK : IsClosed K) (hKk : K ⊆ ⋃ j, range (k j)) (hV : IsOpen V) (hGV : G.1.image ⊆ V) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) V h ∧ Disjoint (toSphereThree '' (h '' G.1.image)) K := by
  obtain ⟨s, l, hl, hcov⟩ := exists_curves_cover_preimage_toSphereThree hk
  obtain ⟨h, hh, hd⟩ := G.1.exists_isIsotopicToIdIn_disjoint_image hl
    (hK.preimage continuous_toSphereThree) ((preimage_mono hKk).trans hcov) hV hGV
  exact ⟨h, hh, disjoint_image_left.2 hd⟩

end SpaceRibbonGraph

end Canon

end
