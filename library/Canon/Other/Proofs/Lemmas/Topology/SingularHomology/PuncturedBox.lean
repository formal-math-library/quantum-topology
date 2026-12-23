import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The lower part of a saddle in a box

In a product of two balls let a function lie below `c` on the first factor away from the centre,
not below on the second, and keep the region below `c` when moving straight to the first factor.
That region then retracts onto a sphere of the first factor, so its reduced homology is trivial
outside one degree, where it is cyclic.
-/

noncomputable section

open Metric Set Module

namespace Canon

variable {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : EuclideanSpace ℝ (Fin k) × F → ℝ} {r c : ℝ}

/-- The part of the box of radius `r` where the function is below `c`. -/
def boxSublevel (g : EuclideanSpace ℝ (Fin k) × F → ℝ) (r c : ℝ) :
    Set (EuclideanSpace ℝ (Fin k) × F) :=
  (ball 0 r ×ˢ ball 0 r) ∩ {z | g z < c}

/-- The hypotheses of a saddle in a box. -/
structure IsBoxSaddle (g : EuclideanSpace ℝ (Fin k) × F → ℝ) (r c : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- Below on the first factor away from the centre. -/
  lt_of_ne : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, x ≠ 0 → g (x, 0) < c
  /-- Not below on the second factor. -/
  le_of_fst_eq_zero : ∀ y ∈ ball (0 : F) r, c ≤ g (0, y)
  /-- Moving straight to the first factor stays below. -/
  le_max : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, ∀ y ∈ ball (0 : F) r,
    ∀ t ∈ Icc (0 : ℝ) 1, g (x, t • y) ≤ max (g (x, y)) (g (x, 0))

namespace IsBoxSaddle

variable (h : IsBoxSaddle g r c)

include h

theorem fst_ne_zero {z : EuclideanSpace ℝ (Fin k) × F} (hz : z ∈ boxSublevel g r c) :
    z.1 ≠ 0 := fun h0 ↦ by
  have := h.le_of_fst_eq_zero z.2 hz.1.2
  rw [← h0] at this
  exact not_lt.2 this hz.2

theorem mem_of_scale {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ ball 0 r) (hx0 : x ≠ 0) :
    (x, (0 : F)) ∈ boxSublevel g r c :=
  ⟨⟨hx, mem_ball_self h.pos⟩, h.lt_of_ne x hx hx0⟩

/-- The sphere of the first factor in the region. -/
def sphereMap : C(sphere (0 : EuclideanSpace ℝ (Fin k)) 1, boxSublevel g r c) :=
  ⟨fun u ↦ ⟨((r / 2) • (u : EuclideanSpace ℝ (Fin k)), 0), h.mem_of_scale (by
      rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos h.pos)]
      exact half_lt_self h.pos) (smul_ne_zero (half_pos h.pos).ne' (ne_zero_of_mem_unit_sphere u))⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The direction of the first coordinate. -/
def direction : C(boxSublevel g r c, sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  (unitSphereRetraction _).comp ⟨fun z ↦ ⟨z.1.1, h.fst_ne_zero z.2⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

/-- Flattening the second coordinate stays in the region. -/
theorem flatten_mem {z : EuclideanSpace ℝ (Fin k) × F} (hz : z ∈ boxSublevel g r c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (z.1, t • z.2) ∈ boxSublevel g r c :=
  ⟨⟨hz.1.1, (convex_ball (0 : F) r).smul_mem_of_zero_mem (mem_ball_self h.pos) hz.1.2 ht⟩,
    (h.le_max _ hz.1.1 _ hz.1.2 t ht).trans_lt
      (max_lt hz.2 (h.lt_of_ne _ hz.1.1 (h.fst_ne_zero hz)))⟩

theorem homotopic_id : (h.sphereMap.comp h.direction).Homotopic (ContinuousMap.id _) := by
  have hnorm : ∀ z : boxSublevel g r c, 0 < ‖z.1.1‖ := fun z ↦
    norm_pos_iff.2 (h.fst_ne_zero z.2)
  let mid : C(boxSublevel g r c, boxSublevel g r c) :=
    ⟨fun z ↦ ⟨(z.1.1, 0), h.mem_of_scale z.2.1.1 (h.fst_ne_zero z.2)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have h1 : mid.Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun p ↦ ⟨(p.2.1.1, (p.1 : ℝ) • p.2.1.2), h.flatten_mem p.2.2 p.1.2⟩
       continuous_toFun := Continuous.subtype_mk (by fun_prop) _
       map_zero_left := fun z ↦ Subtype.ext (by simp [mid])
       map_one_left := fun z ↦ Subtype.ext (by simp) }⟩
  have hc : Continuous fun z : boxSublevel g r c ↦ ‖z.1.1‖⁻¹ :=
    (by fun_prop : Continuous fun z : boxSublevel g r c ↦ ‖z.1.1‖).inv₀ fun z ↦ (hnorm z).ne'
  have hc' : Continuous fun p : unitInterval × boxSublevel g r c ↦ ‖p.2.1.1‖⁻¹ :=
    hc.comp continuous_snd
  have hscale : ∀ p : unitInterval × boxSublevel g r c,
      0 < (1 - (p.1 : ℝ)) * (r / 2 * ‖p.2.1.1‖⁻¹) + p.1 := fun p ↦ by
    have := mul_pos (half_pos h.pos) (inv_pos.2 (hnorm p.2))
    rcases p.1.2.1.eq_or_lt with ht | ht
    · simp [← ht, this]
    · linarith [mul_nonneg (sub_nonneg.2 p.1.2.2) this.le]
  have h2 : (h.sphereMap.comp h.direction).Homotopic mid := by
    refine ⟨{ toFun := fun p ↦ ⟨(((1 - (p.1 : ℝ)) * (r / 2 * ‖p.2.1.1‖⁻¹) + p.1) • p.2.1.1, 0),
        h.mem_of_scale ?_ ?_⟩
              continuous_toFun := Continuous.subtype_mk (by fun_prop) _
              map_zero_left := fun z ↦ Subtype.ext ?_
              map_one_left := fun z ↦ Subtype.ext (by simp [mid]) }⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hscale p)]
      have e : r / 2 * ‖p.2.1.1‖⁻¹ * ‖p.2.1.1‖ = r / 2 := by
        rw [mul_assoc, inv_mul_cancel₀ (hnorm p.2).ne', mul_one]
      rw [add_mul, mul_assoc, e]
      have := mem_ball_zero_iff.1 p.2.2.1.1
      nlinarith [p.1.2.1, p.1.2.2, h.pos, hnorm p.2]
    · exact smul_ne_zero (hscale p).ne' (h.fst_ne_zero p.2.2)
    · simp [sphereMap, direction, smul_smul, coe_unitSphereRetraction]
  exact h2.trans h1

theorem surjective_reducedMap (i : ℕ) :
    Function.Surjective (reducedMap h.sphereMap i) := fun a ↦
  ⟨reducedMap h.direction i a, by
    rw [← reducedMap_comp, reducedMap_eq_of_homotopic h.homotopic_id, reducedMap_id]⟩

/-- Outside the degree below the dimension of the first factor there is no reduced homology. -/
theorem subsingleton_reducedHomology {i : ℕ} (hi : i + 1 ≠ k) :
    Subsingleton (ReducedHomology (boxSublevel g r c) i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : IsEmpty (boxSublevel g r c) :=
      ⟨fun z ↦ h.fst_ne_zero z.2 (Subsingleton.elim _ _)⟩
    refine subsingleton_of_forall_eq 0 fun a ↦ ?_
    obtain ⟨z, rfl⟩ := reducedClass_surjective a
    have e : (Set.univ : Set (boxSublevel g r c)) = ∅ := Set.univ_eq_empty_iff.2 inferInstance
    have hz : z.1 = 0 := by
      have : z.1 ∈ chainsWithin (Set.univ : Set (boxSublevel g r c)) i := by
        rw [chainsWithin_univ]; exact AddSubgroup.mem_top _
      rwa [e, chainsWithin_empty, AddSubgroup.mem_bot] at this
    rw [show z = 0 from Subtype.ext hz, map_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have := (reducedHomology_sphere m (EuclideanSpace ℝ (Fin (m + 1)))
      finrank_euclideanSpace_fin).2 i (by omega)
    exact (h.surjective_reducedMap i).subsingleton

/-- In the degree below the dimension of the first factor the reduced homology is cyclic. -/
theorem isAddCyclic_reducedHomology {m : ℕ} (hm : m + 1 = k) :
    IsAddCyclic (ReducedHomology (boxSublevel g r c) m) := by
  subst hm
  obtain ⟨e⟩ := (reducedHomology_sphere m (EuclideanSpace ℝ (Fin (m + 1)))
    finrank_euclideanSpace_fin).1
  exact isAddCyclic_of_surjective ((reducedMap h.sphereMap m).comp e.symm.toAddMonoidHom)
    ((h.surjective_reducedMap m).comp e.symm.surjective)

end IsBoxSaddle

end Canon

end
