/-
Tests for the cancellation of two generators of a chain complex.
-/
import Canon.Published2.GaussianElimination
import Canon.Lemmas.Homology.Cancellation
import Canon.Published.Homology.GaussianElimination.Sanity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tests for the cancellation of two generators of a chain complex

The values on generators; the projection and the inclusion are chain maps and inverse to each other
up to the homotopy; the comparison with the cancellation of two summands, also in an additive
category; the degrees; a complex with a zigzag, and one whose two generators cannot be cancelled.
-/

noncomputable section

namespace Published2.GaussianElimination.Sanity

open Finsupp

variable {R ι : Type*} [Ring R] {d : (ι →₀ R) →ₗ[R] (ι →₀ R)} {x y : ι}

section Values

private theorem homotopy_apply (v : ι →₀ R) :
    homotopy d x y v = single x (v y * Ring.inverse (d (single x 1) y)) := by
  simp [homotopy]

private theorem apply_single (a : R) : d (single x a) = a • d (single x 1) := by
  rw [← map_smul, smul_single', mul_one]

/-- The homotopy sends `y` to a multiple of `x` in whose differential `y` has coefficient one. -/
theorem homotopy_single (hu : IsUnit (d (single x 1) y)) :
    ∃ u : R, homotopy d x y (single y 1) = single x u ∧ d (single x u) y = 1 := by
  refine ⟨Ring.inverse (d (single x 1) y), by simp [homotopy_apply], ?_⟩
  rw [apply_single, smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]

/-- The homotopy sends the generators other than `y` to zero. -/
theorem homotopy_single_of_ne {z : ι} (hz : z ≠ y) (a : R) : homotopy d x y (single z a) = 0 := by
  simp [homotopy_apply, single_eq_of_ne hz.symm]

private theorem reducedDifferential_apply (w : ({x, y}ᶜ : Set ι) →₀ R) (b : ({x, y}ᶜ : Set ι)) :
    reducedDifferential d x y w b =
      (d (mapDomain (↑) w) - d (homotopy d x y (d (mapDomain (↑) w)))) b := rfl

private theorem projection_apply (v : ι →₀ R) (b : ({x, y}ᶜ : Set ι)) :
    projection d x y v b = (v - d (homotopy d x y v)) b := rfl

private theorem inclusion_apply (w : ({x, y}ᶜ : Set ι) →₀ R) :
    inclusion d x y w = mapDomain (↑) w - homotopy d x y (d (mapDomain (↑) w)) := rfl

/-- The coefficients of the reduced differential: to the coefficient of `b` in `d a` comes, with the
opposite sign, the one along the zigzag from `a` to `y`, back to `x` and on to `b`. -/
theorem reducedDifferential_single (a b : ({x, y}ᶜ : Set ι)) :
    reducedDifferential d x y (single a 1) b = d (single (a : ι) 1) b -
      d (single (a : ι) 1) y * Ring.inverse (d (single x 1) y) * d (single x 1) b := by
  rw [reducedDifferential_apply, mapDomain_single, homotopy_apply, apply_single (d := d) (x := x)]
  rfl

end Values

section Equivalence

private theorem mapDomain_restrict (hxy : x ≠ y) (v : ι →₀ R) {w : ({x, y}ᶜ : Set ι) →₀ R}
    (hw : ∀ b, w b = v b) : mapDomain (↑) w = v - single x (v x) - single y (v y) := by
  ext z
  by_cases hz : z ∈ ({x, y}ᶜ : Set ι)
  · rw [mapDomain_apply Subtype.val_injective w ⟨z, hz⟩, hw]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    simp [single_eq_of_ne hz.1, single_eq_of_ne hz.2]
  · rw [mapDomain_of_notMem_range _ _ (by simpa using hz)]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hz
    rcases hz with rfl | rfl
    · simp [single_eq_of_ne hxy]
    · simp [single_eq_of_ne hxy.symm]

private theorem homotopy_d_single (hu : IsUnit (d (single x 1) y)) (a : R) :
    homotopy d x y (d (single x a)) = single x a := by
  rw [homotopy_apply, apply_single, smul_apply, smul_eq_mul, mul_assoc,
    Ring.mul_inverse_cancel _ hu, mul_one]

/-- The inclusion after the projection is homotopic to the identity. -/
theorem inclusion_comp_projection (hd : d ∘ₗ d = 0) (hxy : x ≠ y) (hu : IsUnit (d (single x 1) y)) :
    inclusion d x y ∘ₗ projection d x y =
      LinearMap.id - (d ∘ₗ homotopy d x y + homotopy d x y ∘ₗ d) := by
  refine LinearMap.ext fun v => ?_
  have h1 : (v - d (homotopy d x y v)) y = 0 := by
    rw [sub_apply, homotopy_apply, apply_single, smul_apply, smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ hu, mul_one, sub_self]
  have h2 : d (d (homotopy d x y v)) = 0 := LinearMap.congr_fun hd _
  change inclusion d x y (projection d x y v) =
    v - (d (homotopy d x y v) + homotopy d x y (d v))
  rw [inclusion_apply, mapDomain_restrict hxy _ (projection_apply v), h1, single_zero, sub_zero,
    map_sub, map_sub, homotopy_d_single hu, map_sub, h2, sub_zero]
  abel

/-- The projection after the inclusion is the identity. -/
theorem projection_comp_inclusion (hxy : x ≠ y) :
    projection d x y ∘ₗ inclusion d x y = LinearMap.id := by
  refine LinearMap.ext fun w => Finsupp.ext fun b => ?_
  have hb : x ≠ b ∧ y ≠ b := by
    have := b.2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
    exact ⟨Ne.symm this.1, Ne.symm this.2⟩
  have h1 : (inclusion d x y w) y = 0 := by
    rw [inclusion_apply, sub_apply, homotopy_apply, mapDomain_of_notMem_range _ _ (by simp),
      single_eq_of_ne hxy.symm, sub_zero]
  change projection d x y (inclusion d x y w) b = w b
  rw [projection_apply, homotopy_apply, h1, zero_mul, single_zero, map_zero, sub_zero,
    inclusion_apply, sub_apply, mapDomain_apply Subtype.val_injective, homotopy_apply,
    single_eq_of_ne hb.1.symm, sub_zero]

/-- The inclusion is a chain map. -/
theorem d_comp_inclusion (hd : d ∘ₗ d = 0) (hxy : x ≠ y) (hu : IsUnit (d (single x 1) y)) :
    d ∘ₗ inclusion d x y = inclusion d x y ∘ₗ reducedDifferential d x y := by
  refine LinearMap.ext fun w => ?_
  have h1 : reducedDifferential d x y w = projection d x y (d (mapDomain (↑) w)) := rfl
  have h2 := LinearMap.congr_fun (inclusion_comp_projection hd hxy hu) (d (mapDomain (↑) w))
  have h3 : d (d (mapDomain (↑) w)) = 0 := LinearMap.congr_fun hd _
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    h3, map_zero, add_zero] at h2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, inclusion_apply, map_sub]

private theorem inclusion_injective (hxy : x ≠ y) : Function.Injective (inclusion d x y) :=
  fun v w h => by
    have h1 : ∀ w, projection d x y (inclusion d x y w) = w :=
      LinearMap.congr_fun (projection_comp_inclusion (d := d) hxy)
    rw [← h1 v, h, h1]

/-- The projection is a chain map. -/
theorem projection_comp_d (hd : d ∘ₗ d = 0) (hxy : x ≠ y) (hu : IsUnit (d (single x 1) y)) :
    projection d x y ∘ₗ d = reducedDifferential d x y ∘ₗ projection d x y := by
  refine LinearMap.ext fun v => inclusion_injective (d := d) hxy ?_
  have h1 := inclusion_comp_projection hd hxy hu
  have h2 := LinearMap.congr_fun (d_comp_inclusion hd hxy hu) (projection d x y v)
  have h3 : ∀ v, d (d v) = 0 := LinearMap.congr_fun hd
  have h4 : ∀ v, inclusion d x y (projection d x y v) =
      v - (d (homotopy d x y v) + homotopy d x y (d v)) := LinearMap.congr_fun h1
  simp only [LinearMap.comp_apply] at h2 ⊢
  rw [← h2, h4, h4]
  simp [h3]

/-- The reduced differential is a differential. -/
theorem reducedDifferential_comp_self (hd : d ∘ₗ d = 0) (hxy : x ≠ y)
    (hu : IsUnit (d (single x 1) y)) :
    reducedDifferential d x y ∘ₗ reducedDifferential d x y = 0 := by
  refine LinearMap.ext fun w => inclusion_injective (d := d) hxy ?_
  have h1 : ∀ w, d (inclusion d x y w) = inclusion d x y (reducedDifferential d x y w) :=
    LinearMap.congr_fun (d_comp_inclusion hd hxy hu)
  have h2 : ∀ v, d (d v) = 0 := LinearMap.congr_fun hd
  rw [LinearMap.comp_apply, ← h1, ← h1, h2, LinearMap.zero_apply, map_zero]

/-- The reduced complex is exact exactly when the complex is. -/
theorem range_eq_ker_iff (hd : d ∘ₗ d = 0) (hxy : x ≠ y) (hu : IsUnit (d (single x 1) y)) :
    (reducedDifferential d x y).range = (reducedDifferential d x y).ker ↔ d.range = d.ker := by
  have h1 : ∀ v, projection d x y (d v) = reducedDifferential d x y (projection d x y v) :=
    LinearMap.congr_fun (projection_comp_d hd hxy hu)
  have h2 : ∀ w, d (inclusion d x y w) = inclusion d x y (reducedDifferential d x y w) :=
    LinearMap.congr_fun (d_comp_inclusion hd hxy hu)
  have h3 : ∀ v, inclusion d x y (projection d x y v) =
      v - (d (homotopy d x y v) + homotopy d x y (d v)) :=
    LinearMap.congr_fun (inclusion_comp_projection hd hxy hu)
  have h4 : ∀ w, projection d x y (inclusion d x y w) = w :=
    LinearMap.congr_fun (projection_comp_inclusion (d := d) hxy)
  constructor <;> intro h
  · refine le_antisymm (LinearMap.range_le_ker_iff.2 hd) fun v hv => ?_
    have h5 : projection d x y v ∈ (reducedDifferential d x y).ker := by
      rw [LinearMap.mem_ker, ← h1, LinearMap.mem_ker.1 hv, map_zero]
    obtain ⟨w, hw⟩ := h ▸ h5
    refine ⟨inclusion d x y w + homotopy d x y v, ?_⟩
    rw [map_add, h2, hw, h3, LinearMap.mem_ker.1 hv, map_zero]
    abel
  · refine le_antisymm (LinearMap.range_le_ker_iff.2 (reducedDifferential_comp_self hd hxy hu))
      fun w hw => ?_
    have h5 : inclusion d x y w ∈ d.ker := by
      rw [LinearMap.mem_ker, h2, LinearMap.mem_ker.1 hw, map_zero]
    obtain ⟨v, hv⟩ := h ▸ h5
    exact ⟨projection d x y v, by rw [← h1, hv, h4]⟩

end Equivalence

section Blocks

private theorem symm_apply {φ : R ≃ₗ[R] R} (hφ : ∀ r, φ r = d (single x r) y) (a : R) :
    φ.symm a = a * Ring.inverse (d (single x 1) y) := by
  have h1 : ∀ r, φ r = r * d (single x 1) y := fun r => by rw [hφ, apply_single]; rfl
  have h2 : φ.symm 1 * d (single x 1) y = 1 := by rw [← h1, φ.apply_symm_apply]
  have h3 : d (single x 1) y * φ.symm 1 = 1 := φ.injective (by
    rw [h1, h1, mul_assoc, h2, mul_one, one_mul])
  rw [φ.symm_apply_eq, h1, mul_assoc, Ring.inverse_mul_cancel _ ⟨⟨_, _, h3, h2⟩, rfl⟩, mul_one]

/-- **The cancellation lemma for summands.** The reduced differential is the one that remains when
two summands are cancelled that the differential maps isomorphically to each other, here the ones
spanned by `x` and by `y`. -/
theorem reducedDifferential_eq_redDiff (φ : R ≃ₗ[R] R) (hφ : ∀ r, φ r = d (single x r) y) :
    reducedDifferential d x y = Cancellation.redDiff φ (lapply y ∘ₗ d ∘ₗ lmapDomain R R (↑))
      (lsubtypeDomain {x, y}ᶜ ∘ₗ d ∘ₗ lsingle x)
      (lsubtypeDomain {x, y}ᶜ ∘ₗ d ∘ₗ lmapDomain R R (↑)) := by
  refine LinearMap.ext fun w => Finsupp.ext fun b => ?_
  rw [reducedDifferential_apply, homotopy_apply, ← symm_apply hφ]
  rfl

/-- The projection is the one of the cancellation lemma for summands. -/
theorem projection_eq_proj (φ : R ≃ₗ[R] R) (hφ : ∀ r, φ r = d (single x r) y)
    (v : ι →₀ R) :
    projection d x y v = Cancellation.proj φ (lsubtypeDomain {x, y}ᶜ ∘ₗ d ∘ₗ lsingle x)
      (v x, v y, v.subtypeDomain (· ∈ ({x, y}ᶜ : Set ι))) := by
  refine Finsupp.ext fun b => ?_
  rw [projection_apply, homotopy_apply, ← symm_apply hφ, Cancellation.proj_apply, zero_add,
    neg_add_eq_sub]
  rfl

/-- The inclusion is the one of the cancellation lemma for summands. -/
theorem inclusion_eq_incl (hxy : x ≠ y) (φ : R ≃ₗ[R] R) (hφ : ∀ r, φ r = d (single x r) y)
    (w : ({x, y}ᶜ : Set ι) →₀ R) :
    (inclusion d x y w x, inclusion d x y w y,
      (inclusion d x y w).subtypeDomain (· ∈ ({x, y}ᶜ : Set ι))) =
      Cancellation.incl φ (lapply y ∘ₗ d ∘ₗ lmapDomain R R (↑)) w := by
  rw [inclusion_apply, homotopy_apply, ← symm_apply hφ, Cancellation.incl_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Finsupp.ext fun b => ?_))
  · simp [mapDomain_of_notMem_range]
  · simp [mapDomain_of_notMem_range, single_eq_of_ne hxy.symm]
  · have hb := b.2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
    simp [mapDomain_apply Subtype.val_injective, single_eq_of_ne hb.1]

end Blocks

section Grading

variable {deg : ι → ℤ}

private theorem inverse_ne_zero {u : R} (h : Ring.inverse u ≠ 0) : u ≠ 0 := fun h0 => h (by
  rw [h0, Ring.inverse_zero])

/-- If the differential lowers the degree by one, so does the reduced differential. -/
theorem degree_reducedDifferential (hd : ∀ a b, d (single a 1) b ≠ 0 → deg b + 1 = deg a)
    {a b : ({x, y}ᶜ : Set ι)} (h : reducedDifferential d x y (single a 1) b ≠ 0) :
    deg b + 1 = deg a := by
  rw [reducedDifferential_single] at h
  by_cases h0 : d (single (a : ι) 1) b = 0
  · rw [h0, zero_sub, neg_ne_zero] at h
    have h1 := hd x b (right_ne_zero_of_mul h)
    have h2 := hd a y (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    have h3 := hd x y (inverse_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h)))
    lia
  · exact hd a b h0

/-- If the differential lowers the degree by one, the projection preserves it. -/
theorem degree_projection (hd : ∀ a b, d (single a 1) b ≠ 0 → deg b + 1 = deg a)
    {a : ι} {b : ({x, y}ᶜ : Set ι)} (h : projection d x y (single a 1) b ≠ 0) :
    deg b = deg a := by
  rw [projection_apply, sub_apply, homotopy_apply, apply_single, smul_apply, smul_eq_mul] at h
  by_cases hab : a = b
  · rw [hab]
  · rw [single_eq_of_ne (Ne.symm hab), zero_sub, neg_ne_zero] at h
    have h1 := hd x b (right_ne_zero_of_mul h)
    have h2 := left_ne_zero_of_mul h
    have h3 := hd x y (inverse_ne_zero (right_ne_zero_of_mul h2))
    have h4 : a = y := by
      by_contra h4
      exact h2 (by rw [single_eq_of_ne (Ne.symm h4), zero_mul])
    rw [h4]
    lia

/-- If the differential lowers the degree by one, the inclusion preserves it. -/
theorem degree_inclusion (hd : ∀ a b, d (single a 1) b ≠ 0 → deg b + 1 = deg a)
    {a : ({x, y}ᶜ : Set ι)} {b : ι} (h : inclusion d x y (single a 1) b ≠ 0) :
    deg b = deg a := by
  rw [inclusion_apply, mapDomain_single, sub_apply, homotopy_apply] at h
  by_cases hab : b = a
  · rw [hab]
  · rw [single_eq_of_ne hab, zero_sub, neg_ne_zero] at h
    have h1 : b = x := by
      by_contra h1
      exact h (single_eq_of_ne h1)
    rw [h1, single_eq_same] at h
    have h2 := hd a y (left_ne_zero_of_mul h)
    have h3 := hd x y (inverse_ne_zero (right_ne_zero_of_mul h))
    rw [h1]
    lia

end Grading

section Examples

/-- The complex of free abelian groups with generators `0`, `1`, `2`, `3` whose differential sends
`0` to the sum of `1` and `3`, and `2` to `1`. -/
def zigzag : (Fin 4 →₀ ℤ) →ₗ[ℤ] (Fin 4 →₀ ℤ) :=
  linearCombination ℤ ![single 1 1 + single 3 1, 0, single 1 1, 0]

/-- **Example.** Once `0` and `1` are cancelled, the differential sends `2` to the negative of
`3`. -/
theorem reducedDifferential_zigzag :
    zigzag ∘ₗ zigzag = 0 ∧ reducedDifferential zigzag 0 1 (single ⟨2, by simp⟩ 1) =
      -single ⟨3, by simp⟩ 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> simp [zigzag]
  · ext ⟨b, hb⟩
    rw [reducedDifferential_single]
    fin_cases b <;> simp [zigzag] at hb ⊢

/-- The projection sends `1` to the negative of `3`, as `1` is homologous to it. -/
theorem projection_zigzag :
    projection zigzag 0 1 (single 1 1) = -single ⟨3, by simp⟩ 1 := by
  ext ⟨b, hb⟩
  rw [projection_apply, homotopy_apply]
  fin_cases b <;> simp [zigzag] at hb ⊢

/-- The inclusion sends `2` to its difference with `0`, in whose differential `1` does not occur. -/
theorem inclusion_zigzag :
    inclusion zigzag 0 1 (single ⟨2, by simp⟩ 1) = single 2 1 - single 0 1 := by
  rw [inclusion_apply, mapDomain_single, homotopy_apply]
  simp [zigzag]

/-- **Example.** Over the rational numbers, where the differential sends `0` to the double of `1`,
the homotopy sends `1` to the half of `0`. -/
theorem homotopy_half : homotopy (linearCombination ℚ ![single 1 2, 0]) (0 : Fin 2) 1 (single 1 1) =
    single 0 (1 / 2) := by
  rw [homotopy_apply]
  simp

/-- The complex of free abelian groups with generators `0` and `1` whose differential sends `0` to
the double of `1`. -/
def double : (Fin 2 →₀ ℤ) →ₗ[ℤ] (Fin 2 →₀ ℤ) := linearCombination ℤ ![single 1 2, 0]

/-- The coefficient has to be a unit: a complex can be exact once the generators `0` and `1` are
dropped, though it was not, where `1` has coefficient two in the differential of `0`. -/
theorem not_exact_double :
    double ∘ₗ double = 0 ∧ double.range ≠ double.ker ∧
      (reducedDifferential double 0 1).range = (reducedDifferential double 0 1).ker := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · ext i j
    fin_cases i <;> simp [double]
  · have h1 : single 1 1 ∈ double.ker := by simp [double]
    obtain ⟨v, hv⟩ := h ▸ h1
    have h2 := DFunLike.congr_fun hv 1
    have h3 : double v 1 = v 0 * 2 := by
      simp [double, linearCombination_apply, sum_fintype, Fin.sum_univ_two]
    rw [h3, single_eq_same] at h2
    lia
  · have : IsEmpty ({0, 1}ᶜ : Set (Fin 2)) := ⟨fun ⟨b, hb⟩ => by fin_cases b <;> simp at hb⟩
    exact Subsingleton.elim _ _

end Examples

section Category

open CategoryTheory Limits

universe u

variable {R ι : Type u} [Ring R] {d : (ι →₀ R) →ₗ[R] (ι →₀ R)} {x y : ι}

variable (R) in
/-- The free module is the sum of the summands spanned by `x`, by `y` and by the other
generators. -/
def splitIso (hxy : x ≠ y) : ModuleCat.of R (ι →₀ R) ≅
    ModuleCat.of R R ⊞ ModuleCat.of R R ⊞ ModuleCat.of R (({x, y}ᶜ : Set ι) →₀ R) where
  hom := biprod.lift (ModuleCat.ofHom (lapply x)) (biprod.lift (ModuleCat.ofHom (lapply y))
    (ModuleCat.ofHom (lsubtypeDomain {x, y}ᶜ)))
  inv := biprod.desc (ModuleCat.ofHom (lsingle x)) (biprod.desc (ModuleCat.ofHom (lsingle y))
    (ModuleCat.ofHom (lmapDomain R R (↑))))
  hom_inv_id := by
    rw [biprod.lift_desc, biprod.lift_desc]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Finsupp.ext fun b => ?_)
    change (single x (v x) + (single y (v y) +
      mapDomain Subtype.val (lsubtypeDomain {x, y}ᶜ v))) b = v b
    rw [Finsupp.add_apply, Finsupp.add_apply]
    by_cases hb : b = x ∨ b = y
    · rw [mapDomain_of_notMem_range _ _ fun ⟨c, hc⟩ => c.2 (hc ▸ hb)]
      rcases hb with rfl | rfl
      · simp [hxy]
      · simp [hxy.symm]
    · rw [show b = (⟨b, hb⟩ : ({x, y}ᶜ : Set ι)) from rfl, mapDomain_apply Subtype.val_injective]
      rw [single_eq_of_ne (not_or.1 hb).1, single_eq_of_ne (not_or.1 hb).2, zero_add, zero_add]
      rfl
  inv_hom_id := by
    have h1 (b : ({x, y}ᶜ : Set ι)) : (b : ι) ≠ x ∧ (b : ι) ≠ y := not_or.1 b.2
    refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_))
      (biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_))
      (biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_)))
    all_goals simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
      biprod.lift_snd, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
      Category.comp_id, Category.assoc, zero_comp, comp_zero]
    all_goals refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    · exact single_eq_same
    · exact single_eq_of_ne hxy.symm
    · exact Finsupp.ext fun b => single_eq_of_ne (h1 b).1
    · exact single_eq_of_ne hxy
    · exact single_eq_same
    · exact Finsupp.ext fun b => single_eq_of_ne (h1 b).2
    · exact mapDomain_of_notMem_range _ _ (by simp)
    · exact mapDomain_of_notMem_range _ _ (by simp)
    · exact Finsupp.ext fun b => mapDomain_apply Subtype.val_injective _ b

/-- A module with a differential, as a complex with a single object. -/
def oneObject (hd : d ∘ₗ d = 0) :
    HomologicalComplex (ModuleCat.{u} R) (ComplexShape.refl PUnit.{1}) where
  X _ := ModuleCat.of R (ι →₀ R)
  d _ _ := ModuleCat.ofHom d
  shape i j h := (h (Subsingleton.elim i j)).elim
  d_comp_d' _ _ _ _ _ := by rw [← ModuleCat.ofHom_comp, hd]; rfl

/-- The complex is split into the summands spanned by `x`, by `y` and by the other generators. -/
def splitting (hd : d ∘ₗ d = 0) (hxy : x ≠ y) (hu : IsUnit (d (single x 1) y)) :
    Published.Homology.GaussianElimination (oneObject hd) where
  source _ := ModuleCat.of R R
  target _ := ModuleCat.of R R
  rest _ := ModuleCat.of R (({x, y}ᶜ : Set ι) →₀ R)
  split _ := splitIso R hxy
  isIso _ _ _ := by
    obtain ⟨u, hu⟩ := hu
    change IsIso (biprod.inl ≫ (splitIso R hxy).inv ≫ ModuleCat.ofHom d ≫ (splitIso R hxy).hom ≫ _)
    simp only [splitIso, biprod.inl_desc_assoc, biprod.lift_snd_assoc, biprod.lift_fst]
    have e (r s : R) : d (single x (r * s)) y = r * d (single x s) y := by
      rw [← smul_eq_mul, ← smul_single, map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton R R ((u⁻¹ : Rˣ) : R)), ?_, ?_⟩
    · refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
      change d (single x r) y * ((u⁻¹ : Rˣ) : R) = r
      rw [← mul_one r, e, ← hu, mul_assoc, Units.mul_inv]
    · refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
      change d (single x (r * ((u⁻¹ : Rˣ) : R))) y = r
      rw [← mul_one (r * _), e, ← hu, mul_assoc, Units.inv_mul, mul_one]
  isZero_source i h := (h i rfl).elim
  isZero_target i h := (h i rfl).elim

/-- **Gaussian elimination in an additive category.** The reduced differential is the one that the
elimination of the summands spanned by `x` and by `y` leaves in the category of modules. -/
theorem reducedDifferential_splitting (hd : d ∘ₗ d = 0) (hxy : x ≠ y)
    (hu : IsUnit (d (single x 1) y)) :
    (splitting hd hxy hu).reducedDifferential ⟨⟩ ⟨⟩ =
      ModuleCat.ofHom (reducedDifferential d x y) := by
  have h0 (w : ({x, y}ᶜ : Set ι) →₀ R) : inclusion d x y w = mapDomain (↑) w -
      single x (d (mapDomain (↑) w) y * Ring.inverse (d (single x 1) y)) := by
    rw [inclusion_apply, homotopy_apply]
  refine ((splitting hd hxy hu).eq_reducedDifferential rfl
    (ModuleCat.ofHom (inclusion d x y)) ?_ ?_).symm.trans ?_
  · change ModuleCat.ofHom (inclusion d x y) ≫ (splitIso R hxy).hom ≫ biprod.snd = biprod.inr
    rw [splitIso, biprod.lift_snd]
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, biprod.lift_fst, biprod.inr_fst]
      refine ModuleCat.hom_ext (LinearMap.ext fun w => (DFunLike.congr_fun (h0 w) y).trans ?_)
      rw [Finsupp.sub_apply, mapDomain_of_notMem_range _ _ (by simp), single_eq_of_ne hxy.symm,
        sub_zero]
      rfl
    · rw [Category.assoc, biprod.lift_snd, biprod.inr_snd]
      refine ModuleCat.hom_ext (LinearMap.ext fun w => Finsupp.ext fun b =>
        (DFunLike.congr_fun (h0 w) b.1).trans ?_)
      rw [Finsupp.sub_apply, mapDomain_apply Subtype.val_injective,
        single_eq_of_ne (not_or.1 b.2).1, sub_zero]
      rfl
  · change ModuleCat.ofHom (inclusion d x y) ≫ ModuleCat.ofHom d ≫ (splitIso R hxy).hom ≫
      biprod.snd ≫ biprod.fst = 0
    rw [splitIso, biprod.lift_snd_assoc, biprod.lift_fst]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    change d (inclusion d x y w) y = 0
    rw [h0, map_sub, apply_single, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ hu, mul_one, sub_self]
  · change ModuleCat.ofHom (inclusion d x y) ≫ ModuleCat.ofHom d ≫ (splitIso R hxy).hom ≫
      biprod.snd ≫ biprod.snd = _
    rw [splitIso, biprod.lift_snd_assoc, biprod.lift_snd]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => Finsupp.ext fun b => ?_)
    change d (_ - _) b = (d _ - d _) b
    rw [map_sub]
    rfl

end Category

end Published2.GaussianElimination.Sanity

end
