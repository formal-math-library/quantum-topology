import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

noncomputable section

namespace PositiveDivisorExample

open CategoryTheory AlgebraicGeometry

/-- The Laurent polynomial ring `ℚ[ℤⁿ]`. -/
local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

/-- The coordinate `x` of `𝔾_m¹`. -/
local notation "𝕩" => AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ)

/-- The character `x^m ↦ (-1)^{m_0}` of the lattice `ℤ¹`. -/
def signChar : Multiplicative (Fin 1 →₀ ℤ) →* ℚ :=
  (Units.coeHom ℚ).comp (MonoidHom.mk' (fun m => (-1 : ℚˣ) ^ (m.toAdd 0)) (by
    intro a b
    simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, zpow_add]))

/-- Evaluation `ℚ[x, x⁻¹] → ℚ` at the point `x = -1`. -/
def evalMinusOne : 𝕃 1 →+* ℚ :=
  (AddMonoidAlgebra.lift ℚ ℚ (Fin 1 →₀ ℤ) signChar).toRingHom

/-- Evaluation at `x = -1` sends the monomial `r x^m` to `r (-1)^{m_0}`. -/
theorem evalMinusOne_single (m : Fin 1 →₀ ℤ) (r : ℚ) :
    evalMinusOne (AddMonoidAlgebra.single m r) = r * (((-1 : ℚˣ) ^ m 0 : ℚˣ) : ℚ) := by
  simp [evalMinusOne, AddMonoidAlgebra.lift_single, signChar]

/-- Evaluation at `x = -1` sends `x` to `-1`. -/
theorem evalMinusOne_x : evalMinusOne 𝕩 = -1 := by
  rw [evalMinusOne_single]
  simp

/-- Evaluation at `x = -1` sends `x⁻¹` to `-1`. -/
theorem evalMinusOne_x_inv :
    evalMinusOne (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (-1 : ℤ)) 1) = -1 := by
  rw [evalMinusOne_single]
  simp

/-- The Laurent polynomial `1 + x` on `𝔾_m¹`. -/
def onePlusX : 𝕃 1 := 1 + 𝕩

/-- The coefficients of `1 + x` are non-negative. -/
theorem coeff_onePlusX_nonneg (m : Fin 1 →₀ ℤ) : 0 ≤ onePlusX.coeff m := by
  simp only [onePlusX, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- `1 + x ≠ 0`: its constant coefficient is `1`. -/
theorem onePlusX_ne_zero : onePlusX ≠ 0 := by
  intro h
  have hx : Finsupp.single (0 : Fin 1) (1 : ℤ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have h0 := congrArg (fun p : 𝕃 1 => p.coeff 0) h
  simp [onePlusX, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, hx] at h0

/-- `1 + x` vanishes at `x = -1`. -/
theorem evalMinusOne_onePlusX : evalMinusOne onePlusX = 0 := by
  show evalMinusOne (1 + 𝕩) = 0
  rw [map_add, map_one, evalMinusOne_x]
  norm_num

/-- The kernel of evaluation at `x = -1` is the principal ideal `(1 + x)` of `ℚ[x, x⁻¹]`. -/
theorem ker_evalMinusOne : RingHom.ker evalMinusOne = Ideal.span {onePlusX} := by
  apply le_antisymm
  · intro p hp
    let π := Ideal.Quotient.mk (Ideal.span {onePlusX})
    have hx : π 𝕩 = -1 := by
      have h1 : π (1 + 𝕩) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self onePlusX)
      rw [map_add, map_one] at h1
      linear_combination h1
    have hxinv : π (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (-1 : ℤ)) 1) = -1 := by
      have h1 : π 𝕩 * π (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (-1 : ℤ)) 1) = 1 := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel,
          Finsupp.single_zero, mul_one, ← AddMonoidAlgebra.one_def, map_one]
      rw [hx] at h1
      linear_combination -h1
    have hk : ∀ k : ℤ, π (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) k) 1) =
        algebraMap ℚ _ (evalMinusOne (AddMonoidAlgebra.single (Finsupp.single 0 k) 1)) := by
      intro k
      induction k using Int.induction_on with
      | zero =>
        rw [Finsupp.single_zero, ← AddMonoidAlgebra.one_def, map_one, map_one, map_one]
      | succ k ih =>
        have e : (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) ((k : ℤ) + 1)) 1 : 𝕃 1) =
            AddMonoidAlgebra.single (Finsupp.single 0 (k : ℤ)) 1 * 𝕩 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one, Finsupp.single_add]
        rw [e, map_mul, map_mul, map_mul, ih, hx, evalMinusOne_x, map_neg, map_one]
      | pred k ih =>
        have e : (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (-(k : ℤ) - 1)) 1 : 𝕃 1) =
            AddMonoidAlgebra.single (Finsupp.single 0 (-(k : ℤ))) 1 *
              AddMonoidAlgebra.single (Finsupp.single 0 (-1)) 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one, ← Finsupp.single_add, sub_eq_add_neg]
        rw [e, map_mul, map_mul, map_mul, ih, hxinv, evalMinusOne_x_inv, map_neg, map_one]
    have key : π = (algebraMap ℚ _).comp evalMinusOne := by
      apply AddMonoidAlgebra.ringHom_ext
      · intro r
        have h2 : π (algebraMap ℚ (𝕃 1) r) = algebraMap ℚ _ r :=
          (Ideal.Quotient.mkₐ ℚ (Ideal.span {onePlusX})).commutes r
        rw [RingHom.comp_apply, evalMinusOne_single]
        simpa using h2
      · intro m
        rw [Finsupp.unique_single m]
        exact hk _
    have h3 := congrArg (fun φ : 𝕃 1 →+* _ => φ p) key
    simp only [RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact evalMinusOne_onePlusX

/-- The point `x = -1` of `𝔾_m¹`: the prime ideal `ker (x ↦ -1) = (1 + x)` of `ℚ[x, x⁻¹]`. -/
def pointMinusOne : standardTorus 1 :=
  (⟨RingHom.ker evalMinusOne, RingHom.ker_isPrime _⟩ : PrimeSpectrum (𝕃 1))

/-- The point `x = -1` has codimension one in `𝔾_m¹`: the prime `(1 + x)` has height one
(Krull's principal ideal theorem bounds it by one; it is not the zero ideal). -/
theorem coheight_pointMinusOne : Order.coheight pointMinusOne = 1 := by
  rw [← idealHeight_eq_coheight (.of (𝕃 1)) pointMinusOne]
  change (RingHom.ker evalMinusOne).height = 1
  have : (RingHom.ker evalMinusOne).IsPrime := RingHom.ker_isPrime _
  apply le_antisymm
  · have hp : RingHom.ker evalMinusOne ∈ (RingHom.ker evalMinusOne).minimalPrimes := by
      rw [Ideal.minimalPrimes_eq_subsingleton_self]
      rfl
    have : (RingHom.ker evalMinusOne).IsPrincipal := by
      rw [ker_evalMinusOne]
      exact ⟨⟨_, rfl⟩⟩
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
  · rw [Order.one_le_iff_ne_zero]
    intro h0
    rw [Ideal.height_eq_zero_iff_eq_bot] at h0
    have h1 : onePlusX ∈ RingHom.ker evalMinusOne := evalMinusOne_onePlusX
    rw [h0, Ideal.mem_bot] at h1
    exact onePlusX_ne_zero h1

/-- The divisor of `1 + x` is not the zero divisor: at the point `x = -1` (the prime `(1 + x)`)
the order of vanishing of `1 + x` is at least one.
Catalogue: qt-def-positive-divisor-in-a-split-torus. -/
theorem one_le_ord_onePlusX_pointMinusOne :
    1 ≤ Scheme.ord (algebraMap (𝕃 1) (standardTorus 1).functionField onePlusX)
      pointMinusOne := by
  have : IsFractionRing (𝕃 1) (standardTorus 1).functionField :=
    functionField_isFractionRing_of_affine (.of (𝕃 1))
  have hz := coheight_pointMinusOne
  have : Ring.KrullDimLE 1 ((standardTorus 1).presheaf.stalk pointMinusOne) :=
    krullDimLE_of_coheight_le hz.le
  have : Nonempty (⊤ : (standardTorus 1).Opens) := ⟨⟨pointMinusOne, trivial⟩⟩
  let s : (standardTorus 1).presheaf.stalk pointMinusOne :=
    (standardTorus 1).presheaf.germ ⊤ pointMinusOne trivial
      ((Scheme.ΓSpecIso _).inv.hom onePlusX)
  have hs : algebraMap _ (standardTorus 1).functionField s =
      algebraMap (𝕃 1) (standardTorus 1).functionField onePlusX := by
    refine (Scheme.algebraMap_germ_eq_germToFunctionField (X := standardTorus 1)
      (U := ⊤) (x := pointMinusOne) trivial _).trans ?_
    rfl
  have hf0 : algebraMap (𝕃 1) (standardTorus 1).functionField onePlusX ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝕃 1) _)]
    exact onePlusX_ne_zero
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hs
    exact hf0 hs.symm
  have hnu : ¬ IsUnit s := by
    intro hu
    have hmem : pointMinusOne ∈
        (standardTorus 1).basicOpen ((Scheme.ΓSpecIso _).inv.hom onePlusX) :=
      (Scheme.mem_basicOpen_top _ _ pointMinusOne).mpr hu
    rw [basicOpen_eq_of_affine] at hmem
    exact hmem evalMinusOne_onePlusX
  have hnzd : s ∈ nonZeroDivisors _ := mem_nonZeroDivisors_of_ne_zero hs0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnzd)
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hnu
    have h1 : Module.length _ (_ ⧸ Ideal.span {s}) = 0 := hn.symm
    rwa [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
      Ideal.span_singleton_eq_top] at h1
  have key : Scheme.ord (algebraMap (𝕃 1) (standardTorus 1).functionField onePlusX)
      pointMinusOne = n := by
    rw [Scheme.ord_eq_iff hz hf0, ← hs]
    unfold Scheme.ordHom
    rw [Ring.ordFrac_eq_ord _ hs0, Ring.ordMonoidWithZeroHom_eq_coe _ hnzd hn.symm]
  rw [key]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

end PositiveDivisorExample
