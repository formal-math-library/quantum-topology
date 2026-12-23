import Mathlib.Algebra.Ring.Aut
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap

open IsLocalRing

namespace TwistedLaurentSeries

variable (A : Type*) [CommRing A] (Φ : RingAut A)

/-- The Hahn series over `Module.End ℤ A` whose `n`-th coefficient is `Φ⁻ⁿ ∘ (a * ·)` for some
`a : A`: the image of the twisted Laurent series ring under `T^n a ↦ single n (Φ⁻ⁿ ∘ (a * ·))`.
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.1) The setting.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
def subring : Subring (HahnSeries ℤ (Module.End ℤ A)) where
  carrier := {f | ∀ n : ℤ, ∃ a : A, ∀ x : A, f.coeff n x = (Φ ^ (-n)) (a * x)}
  mul_mem' {f g} hf hg n := by
    choose a ha using hf
    choose b hb using hg
    refine ⟨∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support n,
      (Φ ^ ij.2) (a ij.1) * b ij.2, fun x => ?_⟩
    rw [HahnSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    obtain ⟨-, -, hn⟩ := Finset.mem_antidiagonal.1 hij
    rw [← hn, Module.End.mul_apply, hb, ha, neg_add, zpow_add, RingAut.mul_apply]
    congr 1
    rw [mul_assoc, map_mul (Φ ^ (-ij.2)) ((Φ ^ ij.2) (a ij.1)) (b ij.2 * x),
      ← RingAut.mul_apply (Φ ^ (-ij.2)) (Φ ^ ij.2), ← zpow_add, neg_add_cancel, zpow_zero,
      RingAut.one_apply]
  one_mem' n := ⟨if n = 0 then 1 else 0, fun x => by
    by_cases hn : n = 0 <;>
      simp only [hn, HahnSeries.coeff_one, ↓reduceIte, Module.End.one_apply, neg_zero,
        zpow_ofNat, pow_zero, one_mul, RingAut.one_apply, LinearMap.zero_apply, zpow_neg,
        zero_mul, map_zero]⟩
  add_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    refine ⟨a + b, fun x => ?_⟩
    rw [HahnSeries.coeff_add, LinearMap.add_apply, ha, hb, ← map_add, add_mul]
  zero_mem' n := ⟨0, fun x => by
    simp only [HahnSeries.coeff_zero, LinearMap.zero_apply, zpow_neg, zero_mul, map_zero]⟩
  neg_mem' {f} hf n := by
    obtain ⟨a, ha⟩ := hf n
    refine ⟨-a, fun x => ?_⟩
    rw [HahnSeries.coeff_neg, LinearMap.neg_apply, ha, ← map_neg, neg_mul]

/-- Hazewinkel's ring `𝔇` of twisted Laurent series `∑_{i ≥ n} T^i x_i`, `x_i ∈ A`, with
`x T = T Φ(x)`, for any commutative ring `A` and ring automorphism `Φ` of `A` (the standing
hypotheses of (28.4.1) are `TwistedLaurentSeries.StandingHypotheses`).
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.1) The setting.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
abbrev _root_.TwistedLaurentSeries : Type _ := subring A Φ

variable {A Φ}

/-- The constant series `x = T⁰ x`, as a ring homomorphism `A →+* 𝔇`.
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.1) The setting.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
noncomputable def C : A →+* TwistedLaurentSeries A Φ where
  toFun x := ⟨HahnSeries.single 0 (LinearMap.mulLeft ℤ x), fun n =>
    ⟨if n = 0 then x else 0, fun y => by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [HahnSeries.coeff_single_same]
        simp only [LinearMap.mulLeft_apply, neg_zero, zpow_ofNat, pow_zero, ↓reduceIte,
          RingAut.one_apply]
      · rw [HahnSeries.coeff_single_of_ne hn]
        simp only [LinearMap.zero_apply, zpow_neg, hn, ↓reduceIte, zero_mul, map_zero]⟩⟩
  map_one' := Subtype.ext <| by
    change HahnSeries.single 0 _ = HahnSeries.single 0 1
    congr 1; ext
    simp only [LinearMap.mulLeft_one, LinearMap.id_coe, id_eq, Module.End.one_apply]
  map_mul' x y := Subtype.ext <| by
    change HahnSeries.single 0 _ = HahnSeries.single 0 _ * HahnSeries.single 0 _
    rw [HahnSeries.single_mul_single, add_zero]
    congr 1; ext
    simp only [LinearMap.mulLeft_mul, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, Module.End.mul_apply]
  map_zero' := Subtype.ext <| by
    simp only [LinearMap.mulLeft_zero_eq_zero, map_zero, ZeroMemClass.coe_zero]
  map_add' x y := Subtype.ext <| by
    change HahnSeries.single 0 _ = HahnSeries.single 0 _ + HahnSeries.single 0 _
    rw [← HahnSeries.single_add]
    congr 1; ext
    simp only [LinearMap.mulLeft_apply, add_mul, LinearMap.add_apply]

/-- The variable `T`, realised as `single 1 Φ⁻¹`; it satisfies `x T = T Φ(x)`.
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.1) The setting.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
noncomputable def T : TwistedLaurentSeries A Φ :=
  ⟨HahnSeries.single 1 ((Φ⁻¹ : RingAut A) : A →+ A).toIntLinearMap, fun n =>
    ⟨if n = 1 then 1 else 0, fun y => by
      rcases eq_or_ne n 1 with rfl | hn
      · rw [HahnSeries.coeff_single_same]
        simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_coe, RingAut.inv_apply,
          Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, ↓reduceIte, one_mul]
      · rw [HahnSeries.coeff_single_of_ne hn]
        simp only [LinearMap.zero_apply, zpow_neg, hn, ↓reduceIte, zero_mul, map_zero]⟩⟩

/-- The coefficient `x_n ∈ A` of `η = ∑ T^i x_i`, read off as `Φⁿ(c_n 1)` from the `n`-th
Hahn coefficient `c_n = Φ⁻ⁿ ∘ (x_n * ·)`.
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.1) The setting.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
def coeff (η : TwistedLaurentSeries A Φ) (n : ℤ) : A :=
  (Φ ^ n) ((η : HahnSeries ℤ (Module.End ℤ A)).coeff n 1)

/-- Hazewinkel's `d(η)`: the smallest `n` with `x_n ≠ 0` (and `0` for `η = 0`).
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.1) The setting.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
noncomputable def order (η : TwistedLaurentSeries A Φ) : ℤ :=
  (η : HahnSeries ℤ (Module.End ℤ A)).order

variable (A Φ) in
/-- Hazewinkel's standing hypotheses (28.4.1): `A` is a complete discrete valuation ring whose
residue field is algebraically closed of characteristic `p > 0`, `π` is a uniformizer,
`q = p^r` (`r ≥ 1`), and `Φ(a) ≡ a^q mod π` for all `a ∈ A`, `Φ(π) = π`.
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.1) The setting.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
structure StandingHypotheses [IsDomain A] [IsDiscreteValuationRing A] (q : ℕ) (π : A) : Prop where
  isAdicComplete : IsAdicComplete (maximalIdeal A) A
  isAlgClosed : IsAlgClosed (ResidueField A)
  exists_charP : ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ q = p ^ r ∧ CharP (ResidueField A) p
  irreducible : Irreducible π
  frobenius_congr : ∀ a : A, Φ a - a ^ q ∈ Ideal.span {π}
  map_uniformizer : Φ π = π

/-- Hazewinkel's function `s : 𝔇 → ℕ ∪ {∞}`: the normalized valuation `v(x_n)` of the lowest
coefficient `x_n`, `n = d(η)`; for `η = 0` this is `v(0) = ∞`.
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.2)-(28.4.3), definition of s.
Catalogue: ht-def-the-function-s-on-the-twisted-laurent-series-ring. -/
noncomputable def lowestCoeffVal [IsDomain A] [IsDiscreteValuationRing A]
    (η : TwistedLaurentSeries A Φ) : ℕ∞ :=
  IsDiscreteValuationRing.addVal A (η.coeff η.order)

/-- An element `η ∈ 𝔇` is distinguished if `η = ∑_{i=0}^{h-1} T^i b_i + T^h` with `h ≥ 1` and all
`b_i ∈ πA`, the maximal ideal of `A`.
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.11).
Catalogue: ht-def-distinguished-element-of. -/
def IsDistinguished [IsLocalRing A] (η : TwistedLaurentSeries A Φ) : Prop :=
  ∃ (h : ℕ) (b : ℕ → A), 1 ≤ h ∧ (∀ i < h, b i ∈ maximalIdeal A) ∧
    η = ∑ i ∈ Finset.range h, T ^ i * C (b i) + T ^ h

end TwistedLaurentSeries
