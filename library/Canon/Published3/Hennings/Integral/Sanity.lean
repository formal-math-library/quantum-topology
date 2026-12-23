import Canon.Published3.Hennings.Integral
import Canon.Hennings.BottomTangle
import Canon.Lemmas.Hennings.BottomTangle
import Canon.Lemmas.Hennings.CyclicThree
import Canon.Lemmas.Hennings.Examples
import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Lemmas.Hopf.NicholsTwoRibbon
import Canon.Lemmas.Hopf.SweedlerIntegral
import Canon.Lemmas.Hopf.TwistForm

/-!
# Tests for Hennings integrals

* They are the forms for which the Hennings invariant of 3-manifolds is taken in
  `Hennings.IsBottomTangleInvariant`, and the two invertible scalars give the unknots with framings
  `1` and `-1`, which present the 3-sphere, the value `1`.
* On a factorizable ribbon Hopf algebra of finite dimension over a field they are the left integrals
  other than `0`.
* Examples: the coefficient of the unit on the double of the group of order two; on Nichols' algebra
  `E(2)` with the ribbon element `1 - s x y` the multiples by `t` of the coordinate along `x y`,
  when `t` and `s` are invertible.
* On a group algebra with ribbon element `1` they are the invertible multiples of the coefficient of
  the unit.
* There are none for the ribbon element `g` of the group algebra of the group `{1, g}`, none for an
  element that is not invertible, and none on Sweedler's algebra over the rational numbers, where
  the left integrals are not invariant.
-/

namespace Published3.HenningsIntegralSanity

open TensorProduct

/-- An invariant integral is a left integral that is invariant under the adjoint action. -/
private theorem isInvariantIntegral_iff {k A : Type*} [CommSemiring k] [Semiring A]
    [HopfAlgebra k A] (χ : A →ₗ[k] k) :
    IsInvariantIntegral k χ ↔ Hopf.IsLeftIntegralOn k χ ∧ Hopf.IsAdInvariant k χ :=
  ⟨fun h => ⟨h.1, (Hopf.map_adjoint_eq_counit_smul_iff χ).2 h.2⟩,
    fun h => ⟨h.1, (Hopf.map_adjoint_eq_counit_smul_iff χ).1 h.2⟩⟩

section Ring

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The Hennings integrals for a ribbon element are the forms for which the Hennings invariant of
3-manifolds is taken. -/
theorem isSurgeryForm_iff (R : A ⊗[k] A) (v : A) (χ : A →ₗ[k] k) :
    Hennings.IsSurgeryForm k R v χ ↔ Hopf.IsRibbonElement k R v ∧ IsHenningsIntegral k v χ :=
  ⟨fun ⟨hv, had, hi, h, h'⟩ => ⟨hv, ⟨(isInvariantIntegral_iff χ).2 ⟨hi, had⟩, h, h'⟩⟩,
    fun ⟨hv, h⟩ => ⟨hv, ((isInvariantIntegral_iff χ).1 h.1).2, h.integral, h.2, h.3⟩⟩

/-- With a Hennings integral, the unknots with framings `1` and `-1`, which present the 3-sphere,
have the value `1`. -/
theorem surgeryValue_unknot (R : A ⊗[k] A) {v : A} {χ : A →ₗ[k] k} (h : IsHenningsIntegral k v χ)
    (ε : ℤˣ) :
    Hennings.surgeryValue k R v χ (Diagram.Sliced.BottomWord.trivial 1) (fun _ : Fin 1 => (ε : ℤ)) =
      1 := by
  rw [Hennings.surgeryValue, Diagram.Sliced.posInertia_trivial_one,
    Diagram.Sliced.negInertia_trivial_one,
    Hopf.piTensorForm_tprod_mul_universalInvariant_trivial_one]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [Hennings.zpowInverse_neg_one, Ring.inverse_mul_cancel _ h.isUnit_apply_inverse]
  · simp [Hennings.zpowInverse_one, Ring.inverse_mul_cancel _ h.isUnit_apply]

/-- An element for which there is a Hennings integral is invertible. -/
theorem isUnit [Nontrivial k] {v : A} {χ : A →ₗ[k] k} (h : IsHenningsIntegral k v χ) :
    IsUnit v := by
  by_contra hv
  have := h.isUnit_apply_inverse
  rw [Ring.inverse_non_unit v hv, map_zero] at this
  exact not_isUnit_zero this

end Ring

/-- On a factorizable ribbon Hopf algebra of finite dimension over a field the Hennings integrals
are the left integrals other than `0`. -/
theorem factorizable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v) (hR : Hopf.IsFactorizable k R)
    (χ : A →ₗ[k] k) :
    IsHenningsIntegral k v χ ↔ Hopf.IsLeftIntegralOn k χ ∧ χ ≠ 0 := by
  refine ⟨fun h => ⟨h.integral, ?_⟩, fun ⟨h, h0⟩ => ?_⟩
  · rintro rfl
    exact not_isUnit_zero h.isUnit_apply
  · obtain ⟨h1, h2, -⟩ := hv.exists_claspForm hR h h0
    exact ⟨(isInvariantIntegral_iff χ).2 ⟨h, hv.isAdInvariant_of_isLeftIntegralOn hR h⟩,
      isUnit_iff_ne_zero.2 h1, isUnit_iff_ne_zero.2 h2⟩

/-- The group algebra of `ℤ/2 × ℤ/2` with the R-matrix and the ribbon element of the double of the
group of order two: the coefficient of the unit is a Hennings integral. -/
theorem toric (k : Type*) [Field k] [Invertible (2 : k)] :
    IsHenningsIntegral k (Hennings.toricRibbon k) (Hopf.coeffOne k (ℤˣ × ℤˣ)) := by
  have h : IsUnit (Hopf.coeffOne k (ℤˣ × ℤˣ) (Hennings.toricRibbon k)) := by
    rw [Hennings.coeffOne_toricRibbon]
    exact isUnit_of_invertible _
  exact ⟨(isInvariantIntegral_iff _).2 ⟨Hopf.isLeftIntegralOn_coeffOne,
    Hopf.isAdInvariant_of_commutative _⟩, h, by rwa [Hennings.inverse_toricRibbon]⟩

section Nichols

open Hopf.NicholsTwo

/-- Nichols' algebra `E(2)` with its R-matrix `R_s` has the ribbon element `1 - s x y`. Its Hennings
integrals are the multiples by `t` of the coordinate along `x y` for which `s t` is invertible; they
vanish on `1`. -/
theorem nichols {k : Type*} [CommRing k] (s : k) (χ : Hopf.NicholsTwo k →ₗ[k] k) :
    IsHenningsIntegral k (1 - s • xy) χ ↔ ∃ t : k, IsUnit (s * t) ∧ χ = t • coeffXYLin := by
  have hinv : Ring.inverse ((1 : Hopf.NicholsTwo k) - s • xy) = 1 + s • xy :=
    Hopf.ringInverse_eq_of_mul_eq_one (by rw [one_sub_smul_xy_mul, one_add_smul_xy_mul_one_sub])
      (one_add_smul_xy_mul_one_sub s)
  constructor
  · intro h
    have h1 := eq_smul_coeffXYLin_of_rid_lTensor_comul h.integral
    refine ⟨_, ?_, h1⟩
    have h2 := h.isUnit_apply_inverse
    rw [hinv, h1] at h2
    simpa [and_comm] using h2
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨Hopf.IsLeftIntegralOn.smul rid_lTensor_coeffXYLin_comul t,
      fun a b => congrArg (t * ·) (coeffXY_mul a b)⟩, ?_, ?_⟩
    · simpa [mul_comm] using ht
    · rw [hinv]
      simpa [mul_comm] using ht

end Nichols

section GroupAlgebra

variable {k : Type*} [CommRing k]

/-- The Hennings integrals on a group algebra with ribbon element `1` are the multiples of the
coefficient of the unit by an invertible scalar. -/
theorem groupAlgebra {G : Type*} [Group G] (χ : MonoidAlgebra k G →ₗ[k] k) :
    IsHenningsIntegral k 1 χ ↔ ∃ c : k, IsUnit c ∧ χ = c • Hopf.coeffOne k G := by
  classical
  constructor
  · intro h
    refine ⟨χ 1, h.isUnit_apply, MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_⟩
    have h1 := (Hopf.isLeftIntegralOn_groupAlgebra_iff χ).1 h.integral g
    by_cases hg : g = 1
    · simp [hg, Hopf.coeffOne_single, MonoidAlgebra.one_def]
    · simp [Hopf.coeffOne_single, hg, h1 hg]
  · rintro ⟨c, hc, rfl⟩
    have h1 : Hopf.coeffOne k G 1 = 1 := by
      rw [MonoidAlgebra.one_def, Hopf.coeffOne_single, if_pos rfl]
    refine ⟨(isInvariantIntegral_iff _).2 ⟨Hopf.isLeftIntegralOn_coeffOne.smul c,
      Hopf.IsAdInvariant.smul ((Hopf.isAdInvariant_monoidAlgebra_iff _).2 fun g h => ?_) c⟩, ?_, ?_⟩
    · simp only [MonoidAlgebra.of_apply, Hopf.coeffOne_single, conj_eq_one_iff]
    · simpa [h1] using hc
    · simpa [h1] using hc

/-- The element `g` of the group algebra of the group `{1, g}` of order two is a ribbon element, and
there is no Hennings integral for it. -/
theorem not_cyclicTwo [Nontrivial k] (χ : MonoidAlgebra k ℤˣ →ₗ[k] k) :
    ¬ IsHenningsIntegral k (MonoidAlgebra.of k ℤˣ (-1)) χ := by
  intro h
  have h1 := (Hopf.isLeftIntegralOn_groupAlgebra_iff χ).1 h.integral (-1) (by decide)
  have h2 := h.isUnit_apply
  rw [MonoidAlgebra.of_apply, h1] at h2
  exact not_isUnit_zero h2

end GroupAlgebra

/-- The left integrals on Sweedler's algebra over the rational numbers are not invariant under the
adjoint action, and there is no Hennings integral. -/
theorem not_sweedler (v : Hopf.Sweedler ℚ) (χ : Hopf.Sweedler ℚ →ₗ[ℚ] ℚ) :
    ¬ IsHenningsIntegral ℚ v χ := by
  intro h
  obtain ⟨h1, h2, h3⟩ := (Hopf.Sweedler.forall_rid_lTensor_comul_iff χ).1 h.integral
  have h4 := h.apply_mul Hopf.Sweedler.x 1
  rw [mul_one, one_mul, Hopf.Sweedler.antipode_antipode_x, map_neg] at h4
  have h5 := h.isUnit_apply
  rw [Hopf.Sweedler.eq_sum v] at h5
  have h6 : χ Hopf.Sweedler.x = 0 := by linarith
  simp [h1, h2, h3, h6] at h5

end Published3.HenningsIntegralSanity
