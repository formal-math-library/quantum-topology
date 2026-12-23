/-
Tests for fibres of spaces that fibre over the circle.
-/
import Canon.Lemmas.Topology.MappingTorus.Fibre
import Canon.Published3.Topology.MappingTorusFibre
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for fibres

* The slice at height zero of a mapping torus is a fibre (`isFibre_slice`).  A space with a fibre is
  a fibre bundle over the circle (`exists_trivialization`).
* In the product of a space with the circle each slice is a fibre (`isFibre_prod_circle`).  The two
  points `1` and `-1` are a fibre of the circle, which is not a product with two points
  (`isFibre_pair`).
* Every point can be joined to a fibre (`exists_joined`).  A connected fibre does not separate the
  space (`isPreconnected_compl`), so that the unit sphere is not a fibre of Euclidean space
  (`not_isFibre_sphere`).
-/

namespace Published3.MappingTorus.FibreSanity

open Set MappingTorusB

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {S : Set M}

/-- The slice at height zero of every mapping torus is a fibre. -/
theorem isFibre_slice (φ : X ≃ₜ X) : IsFibre (range fun x : X => mk φ (x, 0)) :=
  (isPresentation_mk φ).isFibre

/-- A space with the fibre `S` is a fibre bundle over the circle, with `S` as the fibre over the
point `1`. -/
theorem exists_trivialization (h : IsFibre S) :
    ∃ p : M → Circle, p ⁻¹' {1} = S ∧ ∀ z, ∃ e : Bundle.Trivialization S p, z ∈ e.baseSet := by
  obtain ⟨φ, e, he⟩ := h
  have h := (isPresentation_mk φ).homeomorph_comp e
  have hp : ∀ a : S × ℝ, (proj φ ∘ e.symm) ((e ∘ mk φ) a) = Circle.exp (2 * Real.pi * a.2) :=
    fun a => congrArg (proj φ) (e.symm_apply_apply _)
  refine ⟨proj φ ∘ e.symm, ?_, h.exists_trivialization hp⟩
  have h1 := h.preimage_singleton_exp hp 0
  rw [mul_zero, Circle.exp_zero] at h1
  rw [h1]
  exact (congrArg range (funext he)).trans Subtype.range_coe

/-- In the product of a space with the circle the slice over `1` is a fibre. -/
theorem isFibre_prod_circle (X : Type*) [TopologicalSpace X] :
    IsFibre {a : X × Circle | a.2 = 1} := by
  convert (isPresentation_prod_circle X).isFibre
  ext ⟨x, z⟩
  simp [eq_comm]

/-- The circle is the mapping torus of the swap of two points, with the fibre `{1, -1}`. -/
theorem isFibre_pair : IsFibre ({1, -1} : Set Circle) := by
  convert isPresentation_boolNot.isFibre
  rw [Bool.range_eq]
  have h : Circle.exp Real.pi = -1 := Circle.ext (by simp)
  simp [h]

/-- Every point can be joined to the fibre. -/
theorem exists_joined (h : IsFibre S) (m : M) : ∃ x ∈ S, Joined x m := by
  obtain ⟨φ, e, he⟩ := h
  obtain ⟨⟨x, t⟩, hx⟩ := mk_surjective φ (e.symm m)
  exact ⟨x, x.2, ⟨⟨fun s => e (mk φ (x, s * t)), e.continuous.comp ((continuous_mk φ).comp
    (by fun_prop))⟩, by simpa using he x, by simpa using congrArg e hx⟩⟩

/-- A connected fibre does not separate the space. -/
theorem isPreconnected_compl (h : IsFibre S) (hS : IsPreconnected S) : IsPreconnected Sᶜ := by
  obtain ⟨φ, q, h, hq⟩ := isFibre_iff.1 h
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have key : Sᶜ = q '' (univ ×ˢ Ioo 0 1) := by
    ext m
    constructor
    · intro hm
      obtain ⟨⟨x, t⟩, ht, rfl⟩ := (h.bijOn_Ico 0).surjOn (mem_univ m)
      rw [zero_add] at ht
      refine ⟨(x, t), ⟨mem_univ x, ht.1.lt_of_ne ?_, ht.2⟩, rfl⟩
      rintro rfl
      exact hm ((hq x).symm ▸ x.2)
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ hm
      have h1 := h.injOn_Ico 0 (show t ∈ Ico 0 (0 + 1) from (zero_add (1 : ℝ)).symm ▸ ⟨ht.1.le, ht.2⟩)
        (show (0 : ℝ) ∈ Ico 0 (0 + 1) by simp) (hq ⟨_, hm⟩).symm
      exact ht.1.ne' (congrArg Prod.snd h1)
  rw [key]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image q h.continuous.continuousOn

/-- The unit sphere separates Euclidean space, and so it is not a fibre. -/
theorem not_isFibre_sphere :
    ¬ IsFibre (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h => by
  have h1 := (isPreconnected_compl h (isPreconnected_sphere
    (by simp [← Module.finrank_eq_rank]) 0 1)).image norm
    continuous_norm.continuousOn
  obtain ⟨x, hx, h2⟩ := h1.Icc_subset (a := 0) (b := 2) ⟨0, by simp, by simp⟩
    ⟨EuclideanSpace.single 0 2, by simp, by simp⟩ (by norm_num : (1 : ℝ) ∈ Icc 0 2)
  exact hx (by simpa using h2)

end Published3.MappingTorus.FibreSanity
