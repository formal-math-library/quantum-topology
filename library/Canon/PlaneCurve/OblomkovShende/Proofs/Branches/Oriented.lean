/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.SingularityLink
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Positively oriented links with the same image

Links with the same image have as many components, and two links in the 3-sphere with the same
image, both running positively, are equivalent.

## Main results

* `SkeinStructure.PlaneCurve.numComponents_eq_of_carrier_eq`.
* `SkeinStructure.PlaneCurve.equivalent_of_isPositiveCurve`.
-/

open Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve Knot

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A link has at most as many components as any link with the same carrier. -/
theorem numComponents_le_of_carrier_eq [T2Space M] {n n' : ℕ} (L : Link I M n) (L' : Link I M n')
    (h : L.carrier = L'.carrier) : n ≤ n' := by
  have h1 : ∀ i, ∃ j, Set.range (L' i) ⊆ Set.range (L j) := fun i =>
    L.exists_subset_range_of_subset_carrier (isPreconnected_range (L'.contMDiff i).continuous)
      (Set.range_nonempty _) (by
        rw [h]
        rintro x ⟨t, rfl⟩
        exact Link.apply_mem_carrier L' i t)
  choose g hg using h1
  have hsurj : Function.Surjective g := fun j => by
    obtain ⟨i, s, hs⟩ := Link.mem_carrier.1 (h ▸ Link.apply_mem_carrier L j 0)
    obtain ⟨t, ht⟩ := hg i ⟨s, rfl⟩
    exact ⟨i, (L.injective (ht.trans hs)).1⟩
  simpa using Fintype.card_le_of_surjective g hsurj

/-- Links with the same image have as many components. -/
theorem numComponents_eq_of_carrier_eq [T2Space M] {n n' : ℕ} (L : Link I M n) (L' : Link I M n')
    (h : L.carrier = L'.carrier) : n = n' :=
  le_antisymm (numComponents_le_of_carrier_eq L L' h) (numComponents_le_of_carrier_eq L' L h.symm)

/-- **Two positively running links with the same image in the 3-sphere are equivalent.** -/
theorem equivalent_of_isPositiveCurve {n : ℕ}
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : L.carrier = L'.carrier)
    (hL : ∀ i, IsPositiveCurve fun t => (L i t : EuclideanSpace ℝ (Fin 4)))
    (hL' : ∀ i, IsPositiveCurve fun t => (L' i t : EuclideanSpace ℝ (Fin 4))) :
    L.Equivalent L' := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨σ, hσ⟩ := Link.exists_perm_range_subset_of_carrier_eq L L' h
  set γ := fun (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) i (t : ℝ) =>
    (K i t : EuclideanSpace ℝ (Fin 4))
  have hsmooth : ∀ K i, ContDiff ℝ ∞ (γ K i) := fun K i =>
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (K.contMDiff i))
  have hper : ∀ K i, Function.Periodic (γ K i) (2 * Real.pi) := fun K i t =>
    congrArg Subtype.val (K.periodic i t)
  have hne : ∀ K i, IsPositiveCurve (γ K i) → ∀ t, deriv (γ K i) t ≠ 0 := fun K i hK t h0 => by
    have h' := hK t
    simp [h0, complexCoords, show (⟨0, 0⟩ : ℂ) = 0 from rfl, Fin.sum_univ_two] at h'
  have hinj : ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) i s t,
      γ K i s = γ K i t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun K i s t he =>
    (K.injective (Subtype.ext he)).2
  have hex : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, γ L' i t = γ L (σ i) (φ t) := by
    intro i
    have hr : Set.range (γ L' i) ⊆ Set.range (γ L (σ i)) := by
      rintro x ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hσ i ⟨t, rfl⟩
      exact ⟨s, congrArg Subtype.val hs⟩
    obtain ⟨t, c, hval, hc, hd⟩ := Link.exists_ne_zero_smul_deriv_of_range_subset (hsmooth L (σ i))
      (hper L (σ i)) (hne L _ (hL _)) (hinj L (σ i)) (hsmooth L' i) hr (hne L' i (hL' i) 0)
    refine Link.exists_reparam_of_range_subset (hsmooth L (σ i)) (hper L (σ i)) (hne L _ (hL _))
      (hinj L (σ i)) (hsmooth L' i) (hper L' i) (hne L' i (hL' i)) (hinj L' i) hr
      ⟨0, t, hval, c, ?_, hd⟩
    refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hc.symm
    have hp := hL (σ i) t
    have hp' := hL' i 0
    simp only [γ] at hval hd
    dsimp only at hp hp'
    rw [hd, hval] at hp'
    have e : (∑ j, conj (complexCoords (L (σ i) t : EuclideanSpace ℝ (Fin 4)) j) *
        complexCoords (c • deriv (fun t => (L (σ i) t : EuclideanSpace ℝ (Fin 4))) t) j).im =
        c * (∑ j, conj (complexCoords (L (σ i) t : EuclideanSpace ℝ (Fin 4)) j) *
          complexCoords (deriv (fun t => (L (σ i) t : EuclideanSpace ℝ (Fin 4))) t) j).im := by
      simp [complexCoords, Fin.sum_univ_two]
      ring
    rw [e] at hp'
    exact (mul_pos_iff.1 hp').elim (fun h => lt_asymm h.1 hneg) fun h => lt_asymm h.2 hp
  choose φ hφ hpos hφper hφL using hex
  exact ⟨σ, Link.isotopic_of_reparam φ hφ hpos hφper fun i t => Subtype.ext (hφL i t)⟩

end SkeinStructure.PlaneCurve
