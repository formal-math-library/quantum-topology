import Canon.Lemmas.Links.Hyperbolic.CuspHoroball
import Canon.Lemmas.Links.Hyperbolic.Dilations
import Canon.Lemmas.Links.Hyperbolic.ModularGroup
import Canon.Published.Hyperbolic.CuspSystem

/-!
# Tests for cusp systems

The modular group has one cusp, at `∞`, with the horoball of the points above the height one; the
larger horoball above the height `1 / 2` meets its images. A group without cusps is one that acts
cocompactly. The trivial group and the group of all isometries have no cusp system.
-/

noncomputable section

open Filter Hyperbolic Topology
open scoped MatrixGroups UpperHalfPlane

namespace Published.Hyperbolic

namespace CuspSystemSanity

variable {n k : ℕ}

/-- The modular group has the cusp `∞` with the horoball of the points above the height one. -/
theorem isCuspSystem_modularIsometry :
    IsCuspSystem modularIsometry.range (fun _ : Fin 1 => OnePoint.infty)
      fun _ => point 0 1 one_pos where
  properlyDiscontinuous := properlyDiscontinuousSMul_modularIsometry
  eq_of_nonempty_inter := by
    rintro _ _ _ ⟨g, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨z, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective x
    have h1 : 1 < z.im := by
      rw [mem_horoball_infty, height_point] at hx
      exact hx
    rw [mem_horoball_infty, height_point, height_modularIsometry] at hy
    have hz := z.im_pos
    have hc : g 1 0 = 0 := by
      by_contra hc
      have h2 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
        exact_mod_cast Order.one_le_iff_pos.2 (sq_pos_of_ne_zero hc)
      have h3 : z.im ^ 2 ≤ (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 := by
        nlinarith [sq_nonneg (g 1 0 * z.re + g 1 1 : ℝ), sq_nonneg z.im]
      rw [one_lt_div (by positivity)] at hy
      nlinarith
    have hd : (g 1 1 : ℝ) ^ 2 = 1 := by
      have h2 := g.det_coe
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h2
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
    have h4 : ∀ x, (modularIsometry g x).height = x.height := fun x => by
      obtain ⟨w, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective x
      rw [height_modularIsometry, hc]
      simp [hd]
      rfl
    refine ⟨Subsingleton.elim _ _, Set.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (modularIsometry g).surjective y
    rw [(modularIsometry g).injective.mem_set_image, mem_horoball_infty, mem_horoball_infty, h4]
  exists_isCompact_horosphere _ := by
    obtain ⟨K, hK, h⟩ := exists_isCompact_modularIsometry_height one_pos
    exact ⟨K, hK, fun x hx => h x ((mem_horosphere_infty.1 hx).trans (height_point _ _))⟩
  exists_isCompact_cover := by
    obtain ⟨K, hK, h⟩ := exists_isCompact_modularIsometry_cover 1
    refine ⟨K, hK, fun x => ?_⟩
    obtain ⟨γ, hγ, hx⟩ := h x
    exact ⟨γ, hγ, hx.imp id fun hx => Set.mem_iUnion.2
      ⟨0, mem_horoball_infty.2 ((height_point _ _).trans_lt hx)⟩⟩

/-- The horoball of the points above the height `1 / 2` is too large for the modular group. -/
theorem not_isCuspSystem_modularIsometry :
    ¬ IsCuspSystem modularIsometry.range (fun _ : Fin 1 => OnePoint.infty)
      fun _ => point 0 (1 / 2) one_half_pos := by
  intro h
  have hS : ∀ {t : ℝ} (ht : 0 < t), (modularIsometry ModularGroup.S
      (upperHalfPlaneIsometryEquiv ⟨⟨0, t⟩, ht⟩)).height = t⁻¹ := fun {t} ht => by
    rw [height_modularIsometry]
    have h1 : (⟨⟨0, t⟩, ht⟩ : ℍ).re = 0 := rfl
    have h2 : (⟨⟨0, t⟩, ht⟩ : ℍ).im = t := rfl
    rw [h1, h2]
    simp [ModularGroup.S]
    field_simp
  have hB : ∀ {t : ℝ} (ht : 0 < t), upperHalfPlaneIsometryEquiv ⟨⟨0, t⟩, ht⟩ ∈
      horoball OnePoint.infty (point 0 (1 / 2) one_half_pos) ↔ 1 / 2 < t := fun {t} ht => by
    rw [mem_horoball_infty, height_point]
    rfl
  have h1 := (h.eq_of_nonempty_inter 0 0 _ ⟨ModularGroup.S, rfl⟩ ⟨_, ⟨_, (hB one_pos).2
    one_half_lt_one, rfl⟩, by
      rw [mem_horoball_infty, height_point, hS, inv_one]; exact one_half_lt_one⟩).2
  have h2 := h1.subset ⟨_, (hB two_pos).2 (by norm_num), rfl⟩
  rw [mem_horoball_infty, height_point, hS, one_div] at h2
  exact lt_irrefl _ h2

/-- A discrete group without cusps is one that acts cocompactly. -/
theorem isCuspSystem_zero_iff (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    [ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)]
    (p : Fin 0 → OnePoint (EuclideanSpace ℝ (Fin n))) (o : Fin 0 → HalfSpaceModel n) :
    IsCuspSystem Γ p o ↔ ∃ K, IsCompact K ∧ ∀ x, ∃ γ ∈ Γ, γ x ∈ K := by
  refine ⟨fun h => ?_, fun ⟨K, hK, h⟩ => ⟨inferInstance, isEmptyElim, isEmptyElim, K, hK,
    fun x => ?_⟩⟩
  · simpa using h.exists_isCompact_cover
  · simpa using h x

/-- The group of all isometries has no cusp system, as it is not discrete. -/
theorem not_isCuspSystem_top (p : Fin k → OnePoint (EuclideanSpace ℝ (Fin n)))
    (o : Fin k → HalfSpaceModel n) : ¬ IsCuspSystem ⊤ p o := fun h =>
  not_properlyDiscontinuousSMul_of_forall_mem (Γ := ⊤) (fun _ _ => trivial) h.properlyDiscontinuous

/-- The elements of the group that fix a cusp preserve its horoball, so that none of them is a
dilation. -/
theorem image_horoball_of_mem {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {p : Fin k → OnePoint (EuclideanSpace ℝ (Fin n))} {o : Fin k → HalfSpaceModel n}
    (h : IsCuspSystem Γ p o) (i : Fin k) {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hγ : γ ∈ stabilizerAtInfinity Γ (p i)) :
    γ '' horoball (p i) (o i) = horoball (p i) (o i) := by
  have h1 : boundaryMap γ (p i) = p i := hγ.2
  refine (h.eq_of_nonempty_inter i i γ hγ.1 ?_).2
  rw [image_horoball, h1]
  exact nonempty_horoball_inter _ _ _

/-- Different cusps are not equivalent under the group. -/
theorem eq_of_boundaryMap_eq {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {p : Fin k → OnePoint (EuclideanSpace ℝ (Fin n))} {o : Fin k → HalfSpaceModel n}
    (h : IsCuspSystem Γ p o) {i j : Fin k} {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hγ : γ ∈ Γ)
    (hij : boundaryMap γ (p i) = p j) : i = j := by
  refine (h.eq_of_nonempty_inter i j γ hγ ?_).1
  rw [image_horoball, hij]
  exact nonempty_horoball_inter _ _ _

/-- The trivial group has no cusp system, except on the hyperbolic line. -/
theorem not_isCuspSystem_bot (hn : n ≠ 0) (p : Fin k → OnePoint (EuclideanSpace ℝ (Fin n)))
    (o : Fin k → HalfSpaceModel n) : ¬ IsCuspSystem ⊥ p o := by
  intro h
  have : NeZero n := ⟨hn⟩
  -- a compact set does not contain a horizontal plane
  have hK : ∀ (K : Set (HalfSpaceModel n)) (o : HalfSpaceModel n), IsCompact K →
      ¬ horosphere OnePoint.infty o ⊆ K := fun K o hK hsub => by
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun x => x.1)
      continuous_subtype_val.continuousOn
    have ho : 0 < o.height := o.2
    let a : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (|R| + 1)
    have h1 := hR _ (hsub (mem_horosphere_infty.2 (height_point a ho)))
    have h2 : ‖a‖ ≤ ‖(point a o.height ho).1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_coe_sq, base_point]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h3 : ‖a‖ = |R| + 1 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    linarith [h2.trans h1, le_abs_self R]
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i⟩⟩
  · obtain ⟨K, hc, hcov⟩ := h.exists_isCompact_cover
    refine hK K (point 0 1 one_pos) hc fun x _ => ?_
    simpa using hcov x
  · obtain ⟨K, hc, hcov⟩ := h.exists_isCompact_horosphere i
    have hsub : horosphere (p i) (o i) ⊆ K := fun x hx => by
      obtain ⟨γ, hγ, hx⟩ := hcov x hx
      rwa [Subgroup.mem_bot.1 hγ.1] at hx
    obtain ⟨g, hg⟩ := exists_boundaryMap_eq_infty (p i)
    refine hK (g '' K) (g (o i)) (hc.image g.continuous) ?_
    rw [← hg, ← image_horosphere]
    exact Set.image_mono hsub

end CuspSystemSanity

end Published.Hyperbolic

end
