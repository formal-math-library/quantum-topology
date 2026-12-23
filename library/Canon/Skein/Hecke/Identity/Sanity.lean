import Canon.Skein.Hecke.Identity
import Canon.Lemmas.Hecke.HeightMove
import Canon.Skein.Hecke.Basic.Sanity
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for the identities of the Hecke category

Every vertical graph over a framed set represents its identity, so on the empty set the empty
graph does. An identity stacked on itself is itself, and stacked on the graph of any separated
braid, on either side, it gives back the class of that graph. No identity is zero at `N = 1`,
whatever `x`, at `N = 2` over the field of four elements, and at `N = 3` with `x` a primitive eighth
root of unity.
-/

namespace IdentitySanity

open Homfly Homfly.SpecialRibbonGraph FramedPointsSanity RelationsSanity HeckeAlgebra

variable {k : Type*} [Field k] (x : kˣ)

/-- The identity of an object is the class of a vertical graph. -/
theorem id_eq_skeinClass (N : ℕ) (ℓ : FramedPoints) :
    ∃ R : SpecialRibbonGraph N ℓ ℓ, R.IsVertical ∧ HeckeCategory.id x N ℓ = skeinClass x R := by
  have h := SpecialRibbonGraph.exists_isVertical N ℓ
  exact ⟨h.choose, h.choose_spec, rfl⟩

/-- Every vertical graph of an object represents its identity, so the choice of the graph does
not matter. -/
theorem id_eq_of_isVertical (N : ℕ) {ℓ : FramedPoints} {R : SpecialRibbonGraph N ℓ ℓ}
    (hR : R.IsVertical) : HeckeCategory.id x N ℓ = skeinClass x R := by
  obtain ⟨R', hR', h⟩ := id_eq_skeinClass x N ℓ
  rw [h]
  exact skeinClass_eq_of_isotopic x (isotopic_of_isVertical hR' hR)

/-- At `N = 1` no identity is zero, whatever the framings and the signs of the points. -/
theorem id_ne_zero (ℓ : FramedPoints) : HeckeCategory.id x 1 ℓ ≠ 0 := by
  obtain ⟨R, -, h⟩ := id_eq_skeinClass x 1 ℓ
  rw [h]
  exact skeinClass_ne_zero_one x R

/-- The identity of the empty set is the class of the empty graph. -/
theorem id_empty (N : ℕ) {R : SpecialRibbonGraph N .empty .empty} (hb : R.bands = 0)
    (ha : R.annuli = 0) (hc : R.coupons = 0) : HeckeCategory.id x N .empty = skeinClass x R :=
  id_eq_of_isVertical x N ⟨ha, hc, fun b => Fin.elim0 (Fin.cast hb b)⟩

/-- Whatever stacking of a vertical graph on itself is taken, its class is the identity: the
identity composed with itself is itself. -/
theorem id_eq_of_isStacking (N : ℕ) {ℓ : FramedPoints} {R R' : SpecialRibbonGraph N ℓ ℓ}
    (hR : R.IsVertical) (h : R.IsStacking R R') : skeinClass x R' = HeckeCategory.id x N ℓ := by
  rw [id_eq_of_isVertical x N hR]
  exact skeinClass_eq_of_isStacking x h hR.isStacking

/-- The identity is the class of a graph that is a stacking of itself on itself. -/
theorem exists_isStacking_self (N : ℕ) (ℓ : FramedPoints) :
    ∃ R : SpecialRibbonGraph N ℓ ℓ,
      R.IsStacking R R ∧ HeckeCategory.id x N ℓ = skeinClass x R := by
  obtain ⟨R, hR, h⟩ := id_eq_skeinClass x N ℓ
  exact ⟨R, hR.isStacking, h⟩

/-- For `N = 2` and a primitive third root of unity `x` in characteristic two, so that `q = x ^ 4`
has the order `N + K = 3` of the level `K = 1`, the sum of the coefficients of every relation is
zero. -/
theorem sum_eq_zero_of_mem_relations_two [CharP k 2] {x : kˣ} (hx : (x : k) ^ 2 + x + 1 = 0)
    {ℓ₀ ℓ₁ : FramedPoints} (v : SpecialRibbonGraph 2 ℓ₀ ℓ₁ →₀ k) (hv : v ∈ relations x 2 ℓ₀ ℓ₁) :
    Finsupp.linearCombination k (fun _ => (1 : k)) v = 0 := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hinv : (x : k)⁻¹ = x ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination ((x : k) - 1) * hx)
  have hinv2 : ((x : k) ^ 2)⁻¹ = x :=
    inv_eq_of_mul_eq_one_right (by linear_combination ((x : k) - 1) * hx)
  have h3 : x ^ 3 = 1 := Units.ext (by push_cast; linear_combination ((x : k) - 1) * hx)
  have h1 : quantumInt x 2 1 = 1 := by simp [quantumInt]
  have hcirc : quantumInt x 2 2 = 1 := by
    simp only [quantumInt, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [zpow_neg, hinv2]
    linear_combination hx - h2
  have hcoupons : ∑ π, jonesWenzlCoeff x 2 2 π = 1 := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hlen : Garside.Perm.invCount (1 : Equiv.Perm (Fin 2)) = 0 ∧
        Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [jonesWenzlCoeff, permLength_eq_invCount, hlen.1, hlen.2, quantumFactorial,
      Finset.prod_range_succ, Finset.prod_range_zero, hcirc, h1]
    norm_num [hinv]
    linear_combination (-(x : k) ^ 2 + x + 1) * hx - (x + 1) * h2
  rcases hv with ((((⟨R, R', -, rfl⟩ | ⟨R, -, rfl⟩) | ⟨R, ε, hε, -, rfl⟩) | ⟨R, -, rfl⟩) |
    ⟨R, w, -, -, rfl⟩) | ⟨R, w, -, -, rfl⟩
  · simp
  · simp only [map_sub, map_smul, Finsupp.linearCombination_single, smul_eq_mul, hinv, hinv2,
      mul_one]
    linear_combination ((x : k) - x ^ 2) * h2
  · have he : ((x ^ (ε * (((2 : ℕ) : ℤ) ^ 2 - 1)) : kˣ) : k) = 1 := by
      rw [mul_comm, zpow_mul, show (((2 : ℕ) : ℤ) ^ 2 - 1) = ((3 : ℕ) : ℤ) by norm_num,
        zpow_natCast, h3, one_zpow, Units.val_one]
    rw [map_sub, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single, he]
    simp
  · simp [hcirc]
  · simp [map_sum, hcoupons]
  · simp [map_sum, hcoupons]

/-- At `N = 2` and such a root no identity is zero, whatever the object. -/
theorem id_two_ne_zero [CharP k 2] {x : kˣ} (hx : (x : k) ^ 2 + x + 1 = 0) (ℓ : FramedPoints) :
    HeckeCategory.id x 2 ℓ ≠ 0 := by
  obtain ⟨R, -, h⟩ := id_eq_skeinClass x 2 ℓ
  intro h0
  rw [h, skeinClass, Submodule.Quotient.mk_eq_zero] at h0
  have h1 : Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single R (1 : k)) = 0 :=
    (Submodule.span_le.2 fun v hv => LinearMap.mem_ker.2
      (sum_eq_zero_of_mem_relations_two hx v hv)) h0
  simp at h1

/-- The field of four elements has such a root, and then all identities at `N = 2` and the level
`K = 1` are nonzero. -/
theorem exists_id_two_ne_zero :
    ∃ x : (GaloisField 2 2)ˣ, IsPrimitiveRoot ((x : GaloisField 2 2) ^ (2 * 2)) (2 + 1) ∧
      ∀ ℓ : FramedPoints, HeckeCategory.id x 2 ℓ ≠ 0 := by
  have hcard : Nat.card (GaloisField 2 2)ˣ = 3 := by
    rw [Nat.card_units, GaloisField.card 2 2 two_ne_zero]
    norm_num
  have : Nontrivial (GaloisField 2 2)ˣ :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard]; norm_num)
  obtain ⟨x, hx⟩ := exists_ne (1 : (GaloisField 2 2)ˣ)
  have h3 : x ^ 3 = 1 := hcard ▸ pow_card_eq_one'
  have hx1 : (x : GaloisField 2 2) - 1 ≠ 0 := fun h => hx (Units.ext (sub_eq_zero.1 h))
  have h3' : (x : GaloisField 2 2) ^ 3 = 1 := by simpa using congrArg Units.val h3
  refine ⟨x, ?_, id_two_ne_zero (mul_left_cancel₀ hx1 (by linear_combination h3'))⟩
  have h4 : (x : GaloisField 2 2) ^ (2 * 2) = x := by linear_combination (x : GaloisField 2 2) * h3'
  have ho : orderOf x = 3 := orderOf_eq_prime h3 hx
  rw [h4]
  exact IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 ho)

/-- At `N = 3` and a primitive eighth root of unity no identity is zero, whatever the object. -/
theorem id_three_ne_zero {x : kˣ} (hx : (x : k) ^ 4 = -1) (h2 : (2 : k) ≠ 0) (ℓ : FramedPoints) :
    HeckeCategory.id x 3 ℓ ≠ 0 := by
  obtain ⟨R, -, h⟩ := id_eq_skeinClass x 3 ℓ
  rw [h]
  exact skeinClass_ne_zero_three hx h2 R

/-- Over `ℂ` such a root exists, and then `q = x ^ 6` has the order `N + K = 4` of the level
`K = 1`: all identities at `N = 3` and this level are nonzero. -/
theorem exists_id_three_ne_zero :
    ∃ x : ℂˣ, IsPrimitiveRoot ((x : ℂ) ^ (2 * 3)) (3 + 1) ∧
      ∀ ℓ : FramedPoints, HeckeCategory.id x 3 ℓ ≠ 0 := by
  have h : Complex.exp (Real.pi * Complex.I / 4) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  generalize hz : Units.mk0 _ (Complex.exp_ne_zero ((Real.pi : ℂ) * Complex.I / 4)) = x
  have hx : (x : ℂ) ^ 4 = -1 := by rw [← hz, Units.val_mk0]; exact h
  have h4 : (x : ℂ) ^ (2 * 3 * 2) = -1 := by linear_combination ((x : ℂ) ^ 8 - (x : ℂ) ^ 4 + 1) * hx
  refine ⟨x, IsPrimitiveRoot.mk_of_lt _ (by norm_num) ?_ ?_,
    fun ℓ => id_three_ne_zero hx two_ne_zero ℓ⟩
  · linear_combination ((x : ℂ) ^ (2 * 3 * 2) - 1) * h4
  · intro l hl0 hl h1
    have h2 : (x : ℂ) ^ (2 * 3 * 2) = 1 := by
      interval_cases l
      · linear_combination ((x : ℂ) ^ (2 * 3) + 1) * h1
      · linear_combination h1
      · exfalso
        have h6 : (x : ℂ) ^ 2 = 1 := by
          linear_combination h1 - ((x : ℂ) ^ 14 - (x : ℂ) ^ 10 + (x : ℂ) ^ 6 - (x : ℂ) ^ 2) * hx
        have := hx
        rw [show (x : ℂ) ^ 4 = ((x : ℂ) ^ 2) ^ 2 by ring, h6] at this
        norm_num at this
    rw [h2] at h4
    norm_num at h4

/-! ### The unit laws on graphs of braids -/

/-- The identity of the slots stacked below or above the graph of a separated braid gives the
class of that graph: the identity is a unit on these classes. -/
theorem id_unit_braidGraph (N : ℕ) {n : ℕ} {β : GeometricBraid n} (hβ : β.IsSeparated) :
    ∃ V : SpecialRibbonGraph N (slots n) (slots n), HeckeCategory.id x N (slots n) = skeinClass x V ∧
      (∃ T, V.IsStacking (braidGraph N β hβ) T) ∧ (∃ T, (braidGraph N β hβ).IsStacking V T) ∧
      ∀ T, V.IsStacking (braidGraph N β hβ) T ∨ (braidGraph N β hβ).IsStacking V T →
        skeinClass x T = skeinClass x (braidGraph N β hβ) := by
  obtain ⟨⟨T, hT, hi⟩, T', hT', hi'⟩ := isStacking_unit_braidGraph (N := N) hβ
  refine ⟨_, id_eq_of_isVertical x N (isVertical_braidGraph_refl N n), ⟨T, hT⟩, ⟨T', hT'⟩,
    fun S hS => hS.elim (fun h => ?_) fun h => ?_⟩
  · exact (skeinClass_eq_of_isStacking x h hT).trans (skeinClass_eq_of_isotopic x hi).symm
  · exact (skeinClass_eq_of_isStacking x h hT').trans (skeinClass_eq_of_isotopic x hi').symm

end IdentitySanity
