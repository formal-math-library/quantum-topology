/-
The ribbon element of the small quantum group of sl₂ in the central basis.
-/
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonQuotient
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonSeeds
import Canon.QuantumGroup.SmallSlTwo.Witnesses.CentralBasis

/-!
# The formula for the ribbon element

`r ^ (±1) = ∑ ζ ^ (±2 i (i+1)) (P_i ± (2i + 1 - ℓ) / [2i + 1] N_i ± ℓ / [2i + 1] N'_i)`, summed
over `2 i < ℓ`, with `x / 0 = 0`.  Both sides of the formula for `r⁻¹` are central, so it is
enough to compare their Cartan parts and their seeds in Harish-Chandra coordinates; the formula
for `r` follows by the product rules.

## Main results

* `QuantumGroup.SmallSlTwo.inverse_ribbonElement_eq_sum`: the formula for `r⁻¹`.
* `QuantumGroup.SmallSlTwo.ribbonElement_eq_sum`: the formula for `r`.
-/

noncomputable section

open Polynomial

universe u

namespace QuantumGroup

namespace SmallSlTwo

open scoped Classical
open HenningsSmall (weightIdem weightMon weightZeroElt IsHarishChandra rootExp cartanCoeff)
open UqSl2 (SmallU)

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)

/-- The coefficient `(2i + 1 - ℓ) / [2i + 1]` of `N_i` in the ribbon element. -/
def ribbonNilCoeff (i : ℕ) : k :=
  (2 * (i : k) + 1 - (ℓ : k)) / balancedInt ζ (2 * (i : ℤ) + 1)

/-- The coefficient `ℓ / [2i + 1]` of `N'_i` in the ribbon element. -/
def ribbonNilCoeff' (i : ℕ) : k :=
  (ℓ : k) / balancedInt ζ (2 * (i : ℤ) + 1)

variable [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)] [NeZero ℓ]

attribute [local instance] isSmallRoot

/-- A polynomial in the source's Casimir element as one in that of the quotient. -/
def rescale (f : k[X]) : k[X] :=
  f.comp (C ((ζ : k) - (ζ : k)⁻¹)⁻¹ * X)

omit hodd in
/-- `[2i + 1]` as a quantum number modulo `ℓ`. -/
theorem quantumNumber_two_mul_add_one (hℓ : 3 ≤ ℓ) (i : ℕ) :
    HenningsSmall.quantumNumber ζ (2 * (i : ZMod ℓ) + 1) =
      balancedInt ζ (2 * (i : ℤ) + 1) := by
  rw [show (2 * (i : ℤ) + 1) = ((2 * i + 1 : ℕ) : ℤ) by push_cast; ring,
    balancedInt_eq_quantumNumber hℓ]
  push_cast
  rfl

/-- `f (C)` as the image of an element of the quotient. -/
theorem ofQuotient_aeval_rescale (hℓ : 1 < ℓ) (f : k[X]) :
    ofQuotient ζ ℓ (aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ f)) =
      aeval (casimir ζ ℓ) f := by
  rw [← aeval_algHom_apply, ofQuotient_casimir ζ ℓ hℓ, rescale, aeval_comp, map_mul, aeval_C,
    aeval_X, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (sub_inv_ne_zero ζ ℓ hℓ), one_smul]

/-- The values and derivatives of a rescaled polynomial at the weights `2i` and `-2 - 2i`. -/
theorem rescale_eval (hℓ : 3 ≤ ℓ) (f : k[X]) (i : ℕ) :
    (rescale ζ f).eval (HenningsSmall.casimirValue ζ (2 * (i : ZMod ℓ))) =
        f.eval (centreNode ζ i) ∧
      (rescale ζ f).eval (HenningsSmall.casimirValue ζ (-2 - 2 * (i : ZMod ℓ))) =
        f.eval (centreNode ζ i) ∧
      (derivative (rescale ζ f)).eval (HenningsSmall.casimirValue ζ (2 * (i : ZMod ℓ))) *
          HenningsSmall.casimirDeriv ζ (2 * (i : ZMod ℓ)) =
        (derivative f).eval (centreNode ζ i) * balancedInt ζ (2 * (i : ℤ) + 1) ∧
      (derivative (rescale ζ f)).eval (HenningsSmall.casimirValue ζ (-2 - 2 * (i : ZMod ℓ))) *
          HenningsSmall.casimirDeriv ζ (-2 - 2 * (i : ZMod ℓ)) =
        -((derivative f).eval (centreNode ζ i) * balancedInt ζ (2 * (i : ℤ) + 1)) := by
  have hℓ1 : 1 < ℓ := by omega
  have hd := sub_inv_ne_zero ζ ℓ hℓ1
  rw [HenningsSmall.casimirValue_reflect, HenningsSmall.casimirDeriv_reflect,
    HenningsSmall.casimirDeriv_eq hζ.out hℓ, quantumNumber_two_mul_add_one ζ ℓ hℓ,
    casimirValue_two_mul ζ ℓ hℓ1]
  have e0 : (rescale ζ f).eval (((ζ : k) - (ζ : k)⁻¹) * centreNode ζ i) =
      f.eval (centreNode ζ i) := by
    simp [rescale, inv_mul_cancel_left₀ hd]
  have e1 : (derivative (rescale ζ f)).eval (((ζ : k) - (ζ : k)⁻¹) * centreNode ζ i) =
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ * (derivative f).eval (centreNode ζ i) := by
    simp [rescale, derivative_comp, inv_mul_cancel_left₀ hd]
  refine ⟨e0, e0, ?_, ?_⟩ <;>
    simp only [e1, mul_neg, mul_mul_mul_comm _ _ ((ζ : k) - (ζ : k)⁻¹),
      inv_mul_cancel₀ hd, one_mul]

omit hodd hζ in
/-- Every weight is `2i` or `-2 - 2i` with `2i < ℓ`. -/
theorem exists_weight_eq [Fact (Odd ℓ)] (h : ZMod ℓ) :
    ∃ i : ℕ, 2 * i < ℓ ∧ (h = 2 * (i : ZMod ℓ) ∨ h = -2 - 2 * (i : ZMod ℓ)) := by
  have ho : Odd ℓ := Fact.out
  set x := (((HenningsSmall.isUnit_two ho).unit⁻¹ : (ZMod ℓ)ˣ) * h : ZMod ℓ).val
  have hx : h = 2 * (x : ZMod ℓ) := by
    simp only [x, ZMod.natCast_zmod_val, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have hlt : x < ℓ := ZMod.val_lt _
  by_cases h2 : 2 * x < ℓ
  · exact ⟨x, h2, Or.inl hx⟩
  · refine ⟨ℓ - 1 - x, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, hx]
    push_cast
    ring

/-- The Cartan part of `r⁻¹` at `2i` and at `-2 - 2i`. -/
theorem rootExp_weight_eq (i : ℕ) :
    rootExp ζ (-(2 * (i : ZMod ℓ) + (2 : ZMod ℓ)⁻¹ * (2 * (i : ZMod ℓ)) * (2 * (i : ZMod ℓ)))) =
        ((ζ : k) ^ (2 * i * (i + 1)))⁻¹ ∧
      rootExp ζ (-(-2 - 2 * (i : ZMod ℓ) +
          (2 : ZMod ℓ)⁻¹ * (-2 - 2 * (i : ZMod ℓ)) * (-2 - 2 * (i : ZMod ℓ)))) =
        ((ζ : k) ^ (2 * i * (i + 1)))⁻¹ := by
  have hq := hζ.out.pow_eq_one
  have h2 := HenningsSmall.two_mul_inv (ℓ := ℓ) hodd.out
  rw [← HenningsSmall.rootExp_natCast (ℓ := ℓ) hq, ← HenningsSmall.rootExp_neg hq]
  push_cast
  constructor <;> congr 1
  · linear_combination (-2 * (i : ZMod ℓ) * (i : ZMod ℓ)) * h2
  · linear_combination (-2 * ((i : ZMod ℓ) + 1) * ((i : ZMod ℓ) + 1)) * h2

/-- The set of the weights `-2 i`, `j < i ≤ ℓ - 1 - j`, on which `T_j` is `1`. -/
def cartanWindow (j : ℕ) : Finset (ZMod ℓ) :=
  (Finset.Ioc j (ℓ - 1 - j)).image fun i : ℕ => -(2 * (i : ZMod ℓ))

omit hζ [NeZero ℓ] in
/-- `2 x` determines a natural number below `ℓ`. -/
theorem eq_of_two_mul_natCast_eq {a b : ℕ} (ha : a < ℓ) (hb : b < ℓ)
    (h : 2 * (a : ZMod ℓ) = 2 * (b : ZMod ℓ)) : a = b :=
  HenningsSmall.eq_of_natCast_eq hb (by omega)
    ((HenningsSmall.isUnit_two hodd.out).mul_left_cancel h)

/-- The image of a weight idempotent is the idempotent `π_i`. -/
theorem ofQuotient_weightIdem (i : ℕ) :
    ofQuotient ζ ℓ (weightIdem ζ (-(2 * (i : ZMod ℓ)))) = cartanIdem ζ ℓ i := by
  have hq := hζ.out.pow_eq_one
  rw [weightIdem, cartanIdem, map_smul, map_sum]
  congr 1
  refine Finset.sum_bij' (fun (b : ZMod ℓ) _ => b.val) (fun (n : ℕ) _ => (n : ZMod ℓ))
    (fun b _ => Finset.mem_range.2 (ZMod.val_lt b)) (fun n _ => Finset.mem_univ _)
    (fun b _ => ZMod.natCast_zmod_val b)
    (fun n hn => ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)) fun b _ => ?_
  rw [map_smul, map_pow, ofQuotient_gen]
  show _ • K ζ ℓ ^ b.val = _
  congr 1
  rw [← HenningsSmall.rootExp_natCast (ℓ := ℓ) hq]
  congr 1
  push_cast [ZMod.natCast_zmod_val]
  ring

omit hodd in
/-- A sum of weight idempotents times an element of weight zero. -/
theorem sum_weightIdem_mul (S : Finset (ZMod ℓ)) (p : ℕ → ZMod ℓ → k) :
    (∑ g ∈ S, weightIdem ζ g) * weightZeroElt ζ p =
      weightZeroElt ζ fun a h => if h - 2 * (a : ZMod ℓ) ∈ S then p a h else 0 := by
  have hq := hζ.out.pow_eq_one
  rw [weightZeroElt, weightZeroElt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_smul_comm, Finset.sum_mul, Finset.smul_sum]
  have e : ∀ g : ZMod ℓ, weightIdem ζ g * weightMon ζ a h a =
      if g = h - 2 * (a : ZMod ℓ) then weightMon ζ a h a else 0 := fun g => by
    simp only [weightMon, ← mul_assoc]
    rw [mul_assoc (weightIdem ζ g), HenningsSmall.F_pow_mul_weightIdem hq, ← mul_assoc,
      HenningsSmall.weightIdem_mul_weightIdem hζ.out]
    split_ifs <;> simp
  simp only [e, smul_ite, smul_zero, Finset.sum_ite_eq']
  split_ifs <;> simp

/-- The coefficient of `N_j` vanishes where the window misses one of the two weights of `j`. -/
theorem cartanCoeff_nilpotent_eq_zero (hℓ : 3 ≤ ℓ) {j : ℕ} (hj : 2 * j + 1 < ℓ) {m : ℕ}
    (hm : m = j ∨ m = ℓ - 1 - j) {a : ℕ} (ha : a < ℓ) (h : ZMod ℓ)
    (hw : ∀ t ≤ a, h - 2 * (t : ZMod ℓ) ≠ 2 * (m : ZMod ℓ)) :
    cartanCoeff ζ hζ.out
      (aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ (nilpotentPoly ζ ℓ j))) a h = 0 := by
  have hℓ1 : 1 < ℓ := by omega
  have hd := sub_inv_ne_zero ζ ℓ hℓ1
  set d := (ζ : k) - (ζ : k)⁻¹
  have hsym := centreNode_symm ζ ℓ (j := j) (by omega)
  have hfilter : (Finset.range ℓ).filter (fun i => centreNode ζ i ≠ centreNode ζ j) =
      ((Finset.range ℓ).erase m).erase (ℓ - 1 - m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    refine ⟨fun ⟨hi, hne⟩ => ⟨?_, ?_, hi⟩, fun ⟨h1, h2, hi⟩ => ⟨hi, fun e => ?_⟩⟩
    · intro e; subst e
      rcases hm with rfl | rfl
      · exact hne hsym
      · exact hne (by rw [show ℓ - 1 - (ℓ - 1 - j) = j by omega])
    · intro e; subst e
      rcases hm with rfl | rfl
      · exact hne rfl
      · exact hne hsym
    · rcases eq_or_eq_of_centreNode_eq ζ ℓ hℓ1 hi (by omega) e with e | e <;> omega
  have hb : centreNode ζ (ℓ - 1 - m) = centreNode ζ j := by
    rcases hm with rfl | rfl
    · exact hsym
    · rw [show ℓ - 1 - (ℓ - 1 - j) = j by omega]
  have hmem : ℓ - 1 - m ∈ (Finset.range ℓ).erase m :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
  have hprod : (X - C (centreNode ζ j)) * centrePoly ζ ℓ j =
      ∏ i ∈ (Finset.range ℓ).erase m, (X - C (centreNode ζ i)) := by
    rw [centrePoly, hfilter, ← hb, Finset.mul_prod_erase _ (fun i => X - C (centreNode ζ i)) hmem]
  have hbij : ∏ i ∈ (Finset.range ℓ).erase m,
      (X - C (HenningsSmall.casimirValue ζ (2 * (i : ZMod ℓ)))) =
      ∏ s ∈ (Finset.univ : Finset (ZMod ℓ)).erase (2 * (m : ZMod ℓ)),
        (X - C (HenningsSmall.casimirValue ζ s)) := by
    refine Finset.prod_bij (fun i _ => 2 * (i : ZMod ℓ)) (fun i hi => ?_)
      (fun i hi i' hi' e => ?_) (fun s hs => ?_) fun i _ => rfl
    · rw [Finset.mem_erase, Finset.mem_range] at hi
      exact Finset.mem_erase.2 ⟨fun e => hi.1 (eq_of_two_mul_natCast_eq ℓ hi.2 (by omega) e),
        Finset.mem_univ _⟩
    · rw [Finset.mem_erase, Finset.mem_range] at hi hi'
      exact eq_of_two_mul_natCast_eq ℓ hi.2 hi'.2 e
    · refine ⟨((((HenningsSmall.isUnit_two hodd.out).unit⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * s).val,
        Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_range.2 (ZMod.val_lt _)⟩, ?_⟩
      · refine (Finset.mem_erase.1 hs).1 ?_
        rw [← e, ZMod.natCast_zmod_val, ← mul_assoc]
        simp
      · rw [ZMod.natCast_zmod_val, ← mul_assoc]
        simp
  set α := ((centrePoly ζ ℓ j).eval (centreNode ζ j))⁻¹
  have hG : rescale ζ (nilpotentPoly ζ ℓ j) =
      C (α * d⁻¹ ^ ((Finset.range ℓ).erase m).card) *
        ∏ i ∈ (Finset.range ℓ).erase m,
          (X - C (HenningsSmall.casimirValue ζ (2 * (i : ZMod ℓ)))) := by
    rw [nilpotentPoly, hprod, rescale, mul_comp, C_comp, prod_comp, map_mul, mul_assoc, map_pow,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [casimirValue_two_mul ζ ℓ hℓ1, sub_comp, X_comp, C_comp, mul_sub, ← C_mul,
      inv_mul_cancel_left₀ hd]
  rw [hG, hbij, map_mul, aeval_C, ← Algebra.smul_def, HenningsSmall.cartanCoeff_smul,
    HenningsSmall.cartanCoeff_prod_eq_zero hζ.out hodd.out hℓ a ha _ h
      (fun t ht => Finset.mem_erase.2 ⟨hw t ht, Finset.mem_univ _⟩), mul_zero]

/-- The coefficients of `T_j N_j` satisfy the recursion of the centre. -/
theorem isHarishChandra_window (hℓ : 3 ≤ ℓ) {j : ℕ} (hj : 2 * j + 1 < ℓ) :
    IsHarishChandra ζ fun a h => if h - 2 * (a : ZMod ℓ) ∈ cartanWindow ℓ j then
      cartanCoeff ζ hζ.out
        (aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ (nilpotentPoly ζ ℓ j))) a h
      else 0 := by
  set z := aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ (nilpotentPoly ζ ℓ j))
  have hc : ∀ x, Commute z x := HenningsSmall.commute_aeval_casimir hζ.out hℓ _
  have hp : IsHarishChandra ζ (cartanCoeff ζ hζ.out z) := by
    refine IsHarishChandra.of_commute hζ.out hℓ ?_
    rw [← HenningsSmall.eq_weightZeroElt_cartanCoeff hζ.out hodd.out hc]
    exact (hc _).symm
  intro a ha h
  have e := hp a ha h
  simp only [Nat.cast_succ, show h - 2 * ((a : ZMod ℓ) + 1) = h - 2 - 2 * (a : ZMod ℓ) by ring]
  by_cases h1 : h - 2 - 2 * (a : ZMod ℓ) ∈ cartanWindow ℓ j <;>
    by_cases h2 : h - 2 * (a : ZMod ℓ) ∈ cartanWindow ℓ j <;> simp only [h1, h2, if_true, if_false]
  · exact e
  · -- the upper end of the window
    obtain ⟨i, hi, hih⟩ := Finset.mem_image.1 h1
    rw [Finset.mem_Ioc] at hi
    have hij : i = j + 1 := by
      by_contra hne
      exact h2 (Finset.mem_image.2 ⟨i - 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hih⟩)
    have hz : cartanCoeff ζ hζ.out z a h = 0 := by
      refine cartanCoeff_nilpotent_eq_zero ζ ℓ hℓ hj (Or.inr rfl) (by omega) h fun t ht e' => ?_
      have : 2 * (t : ZMod ℓ) = 2 * ((a + 1 : ℕ) : ZMod ℓ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self] at e'
        subst hij
        push_cast at hih e' ⊢
        linear_combination -e' - hih
      have := eq_of_two_mul_natCast_eq ℓ (by omega) ha this
      omega
    exact e.trans hz
  · -- the lower end of the window
    obtain ⟨i, hi, hih⟩ := Finset.mem_image.1 h2
    rw [Finset.mem_Ioc] at hi
    have hij : i = ℓ - 1 - j := by
      by_contra hne
      exact h1 (Finset.mem_image.2 ⟨i + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, by
        push_cast; linear_combination hih⟩)
    have hz : cartanCoeff ζ hζ.out z a h = 0 := by
      refine cartanCoeff_nilpotent_eq_zero ζ ℓ hℓ hj (Or.inl rfl) (by omega) h fun t ht e' => ?_
      have : 2 * (t : ZMod ℓ) = 2 * ((a + 1 : ℕ) : ZMod ℓ) := by
        subst hij
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self] at hih
        push_cast at hih e' ⊢
        linear_combination -e' - hih
      have := eq_of_two_mul_natCast_eq ℓ (by omega) ha this
      omega
    rw [hz]; ring
  · ring

/-- The formula for `r⁻¹` in the central basis. -/
theorem inverse_ribbonElement_eq_sum (hℓ : 1 < ℓ) (h2 : (2 : k) ≠ 0) :
    Ring.inverse (ribbonElement ζ ℓ) = ∑ i ∈ Finset.range ((ℓ + 1) / 2),
      ((ζ : k) ^ (2 * i * (i + 1)))⁻¹ • (centralP ζ ℓ i - ribbonNilCoeff ζ ℓ i • centralN ζ ℓ i -
        ribbonNilCoeff' ζ ℓ i • centralN' ζ ℓ i) := by
  obtain ⟨H, hH⟩ : ∃ H, ℓ = 2 * H + 1 := hodd.out
  have hℓ3 : 3 ≤ ℓ := by omega
  have hrange : (ℓ + 1) / 2 = H + 1 := by omega
  rw [inverse_ribbonElement_eq_ofQuotient, hrange]
  set θ : ℕ → k := fun i => ((ζ : k) ^ (2 * i * (i + 1)))⁻¹ with hθ
  set c₁ := ribbonNilCoeff ζ ℓ with hc₁
  set c₂ := ribbonNilCoeff' ζ ℓ with hc₂
  set FA : k[X] := ∑ i ∈ Finset.range (H + 1),
    (C (θ i) * projectionPoly ζ ℓ i - C (θ i * c₁ i) * nilpotentPoly ζ ℓ i) with hFA
  set FB : k[X] := FA - ∑ i ∈ Finset.range H, C (θ i * c₂ i) * nilpotentPoly ζ ℓ i with hFB
  -- the values of the two polynomials at the nodes
  have hA : ∀ i ≤ H, FA.eval (centreNode ζ i) = θ i ∧
      (i < H → (derivative FA).eval (centreNode ζ i) = -(θ i * c₁ i)) := by
    intro i hi
    refine ⟨?_, fun hlt => ?_⟩
    · rw [hFA, eval_finsetSum, Finset.sum_eq_single i (fun a ha hne => ?_)
        (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      · simp [(projectionPoly_eval ζ ℓ hℓ (i := i) (j := i) (by omega) (by omega)).1,
          (nilpotentPoly_eval ζ ℓ hℓ (i := i) (j := i) (by omega) (by omega)).1]
      · rw [Finset.mem_range] at ha
        simp [(projectionPoly_eval ζ ℓ hℓ (i := i) (j := a) (by omega) (by omega)).1,
          (nilpotentPoly_eval ζ ℓ hℓ (i := i) (j := a) (by omega) (by omega)).1, hne.symm]
    · rw [hFA, derivative_sum, eval_finsetSum, Finset.sum_eq_single i (fun a ha hne => ?_)
        (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      · simp [(projectionPoly_eval ζ ℓ hℓ (i := i) (j := i) (by omega) (by omega)).2 (by omega),
          (nilpotentPoly_eval ζ ℓ hℓ (i := i) (j := i) (by omega) (by omega)).2 (by omega)]
      · rw [Finset.mem_range] at ha
        simp [(projectionPoly_eval ζ ℓ hℓ (i := i) (j := a) (by omega) (by omega)).2 (by omega),
          (nilpotentPoly_eval ζ ℓ hℓ (i := i) (j := a) (by omega) (by omega)).2 (by omega),
          hne.symm]
  have hB : ∀ i ≤ H, FB.eval (centreNode ζ i) = θ i ∧
      (i < H → (derivative FB).eval (centreNode ζ i) = -(θ i * (c₁ i + c₂ i))) := by
    intro i hi
    refine ⟨?_, fun hlt => ?_⟩
    · rw [hFB, eval_sub, (hA i hi).1, eval_finsetSum, Finset.sum_eq_zero, sub_zero]
      intro a ha
      rw [Finset.mem_range] at ha
      simp [(nilpotentPoly_eval ζ ℓ hℓ (i := i) (j := a) (by omega) (by omega)).1]
    · rw [hFB, derivative_sub, eval_sub, (hA i hi).2 hlt, derivative_sum, eval_finsetSum,
        Finset.sum_eq_single i (fun a ha hne => ?_)
          (fun h => absurd (Finset.mem_range.2 hlt) h)]
      · simp [(nilpotentPoly_eval ζ ℓ hℓ (i := i) (j := i) (by omega) (by omega)).2 (by omega)]
        ring
      · rw [Finset.mem_range] at ha
        simp [(nilpotentPoly_eval ζ ℓ hℓ (i := i) (j := a) (by omega) (by omega)).2 (by omega),
          hne.symm]
  have hbal : ∀ i < H, balancedInt ζ (2 * (i : ℤ) + 1) ≠ 0 := fun i hi => by
    have e := balancedInt_ne_zero ζ ℓ (m := 2 * i + 1) (by omega) (by omega)
    simpa using e
  have hone : ∀ i < H,
      -(θ i * c₁ i) * balancedInt ζ (2 * (i : ℤ) + 1) = -θ i * (2 * (i : k) + 1 - (ℓ : k)) ∧
      -(θ i * (c₁ i + c₂ i)) * balancedInt ζ (2 * (i : ℤ) + 1) =
        -θ i * (2 * (i : k) + 1) := fun i hi => by
    have := hbal i hi
    simp only [hc₁, hc₂, ribbonNilCoeff, ribbonNilCoeff']
    constructor <;> field_simp
    ring
  -- the coordinates
  obtain ⟨v, hv, hveq, hv0, hvrec⟩ :=
    HenningsSmall.exists_ribbonV_jet (q := ζ) (ℓ := ℓ) hζ.out hodd.out hℓ3
  set zN : ℕ → SmallU ζ ℓ := fun j =>
    aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ (nilpotentPoly ζ ℓ j)) with hzN
  set pA := cartanCoeff ζ hζ.out (aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ FA)) with hpA
  set pN : ℕ → ℕ → ZMod ℓ → k := fun j => cartanCoeff ζ hζ.out (zN j) with hpN
  set w : ℕ → ZMod ℓ → k := fun a h => pA a h - ∑ j ∈ Finset.range H,
    (θ j * c₂ j) * (if h - 2 * (a : ZMod ℓ) ∈ cartanWindow ℓ j then pN j a h else 0) with hw
  have hC := HenningsSmall.commute_aeval_casimir (q := ζ) (ℓ := ℓ) hζ.out hℓ3
  have hpAHC : IsHarishChandra ζ pA := by
    refine IsHarishChandra.of_commute hζ.out hℓ3 ?_
    rw [hpA, ← HenningsSmall.eq_weightZeroElt_cartanCoeff hζ.out hodd.out (hC _)]
    exact (hC _ _).symm
  have hwHC : IsHarishChandra ζ w := by
    intro a ha h
    have e1 := hpAHC a ha h
    have e2 := Finset.sum_congr rfl fun j (hj : j ∈ Finset.range H) => congrArg
      (fun x => θ j * c₂ j * x) (isHarishChandra_window ζ ℓ hℓ3 (j := j)
        (by rw [Finset.mem_range] at hj; omega) a ha h)
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (θ _ * c₂ _),
      ← Finset.mul_sum] at e2
    simp only [hw]
    simp only [hpN, hzN]
    linear_combination e1 - e2
  -- the seeds
  have hseedB : ∀ (a : ℕ), a + 1 < ℓ → cartanCoeff ζ hζ.out
      (aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ FB)) (a + 1) (a : ZMod ℓ) =
        pA (a + 1) (a : ZMod ℓ) -
          ∑ j ∈ Finset.range H, θ j * c₂ j * pN j (a + 1) (a : ZMod ℓ) := fun a ha => by
    simp only [hFB, rescale, sub_comp, sum_comp, mul_comp, C_comp, map_sub, map_sum, map_mul,
      aeval_C, ← Algebra.smul_def, HenningsSmall.cartanCoeff_sub]
    simp only [hpA, hpN, hzN, rescale, cartanCoeff, map_sum, map_smul, smul_mul_assoc,
      ← Algebra.smul_def, smul_eq_mul, mul_assoc]
  have seed : ∀ (F : k[X]) (c : k) (a : ℕ), a + 1 < ℓ →
      (∀ i ≤ H, F.eval (centreNode ζ i) = θ i) →
      (∀ i < H, (derivative F).eval (centreNode ζ i) * balancedInt ζ (2 * (i : ℤ) + 1) =
        -θ i * (2 * (i : k) + 1 - c)) →
      (∀ t ≤ a + 1, ∃ i, i ≤ H ∧
        (((a : ZMod ℓ) - 2 * (t : ZMod ℓ) = 2 * (i : ZMod ℓ) ∧ i < H ∧
            ((a : k) + 1 - 2 * (t : k)) = 2 * (i : k) + 1 - c) ∨
          ((a : ZMod ℓ) - 2 * (t : ZMod ℓ) = -2 - 2 * (i : ZMod ℓ) ∧ i < H ∧
            ((a : k) + 1 - 2 * (t : k)) = -(2 * (i : k) + 1 - c)) ∨
          ((a : ZMod ℓ) - 2 * (t : ZMod ℓ) = 2 * (i : ZMod ℓ) ∧ i = H ∧
            ((a : k) + 1 - 2 * (t : k)) = 0))) →
      cartanCoeff ζ hζ.out (aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ F)) (a + 1)
        (a : ZMod ℓ) = v (a + 1) (a : ZMod ℓ) := by
    intro F c a ha hF0 hF1 hcls
    obtain ⟨p, D, hjet, hpe⟩ := HenningsSmall.exists_isJet hζ.out hℓ3 (rescale ζ F)
    rw [hpe, HenningsSmall.cartanCoeff_weightZeroElt hζ.out _ ha,
      show (a : ZMod ℓ) = ((a + 1 : ℕ) : ZMod ℓ) - 1 by push_cast; ring]
    refine hjet.seed_eq hζ.out hodd.out hℓ3 h2 ha hvrec fun t ht => ?_
    rw [show ((a + 1 : ℕ) : ZMod ℓ) - 1 - 2 * (t : ZMod ℓ) = (a : ZMod ℓ) - 2 * (t : ZMod ℓ) by
        push_cast; ring, hv0, show ((a + 1 : ℕ) : k) = (a : k) + 1 by push_cast; ring]
    obtain ⟨i, hi, hcase⟩ := hcls t ht
    obtain ⟨r0, r1, r2, r3⟩ := rescale_eval ζ ℓ hℓ3 F i
    obtain ⟨s0, s1⟩ := rootExp_weight_eq ζ ℓ i
    rcases hcase with ⟨e, hiH, ek⟩ | ⟨e, hiH, ek⟩ | ⟨e, hiH, ek⟩ <;> rw [e, ek]
    · refine ⟨by rw [r0, hF0 i hi, s0], ?_⟩
      rw [r2, hF1 i hiH, s0, hθ]; ring
    · refine ⟨by rw [r1, hF0 i hi, s1], ?_⟩
      rw [r3, hF1 i hiH, s1, hθ]; ring
    · refine ⟨by rw [r0, hF0 i hi, s0], ?_⟩
      rw [r2, hiH, show (2 * (H : ℤ) + 1) = ((ℓ : ℕ) : ℤ) by rw [hH]; push_cast; ring,
        balancedInt_eq_quantumNumber hℓ3, ZMod.natCast_self,
        HenningsSmall.quantumNumber_zero]
      ring
  have hzero : ∀ a < ℓ, ∀ h, v a h - w a h = 0 := by
    refine IsHarishChandra.eq_zero hζ.out hodd.out hℓ3 (p := fun a h => v a h - w a h)
      (fun a ha h => by linear_combination hv a ha h - hwHC a ha h) (fun h => ?_) fun a ha => ?_
    · obtain ⟨i, hi, hih⟩ := exists_weight_eq ℓ h
      have hn : ∀ j < H, pN j 0 h = 0 := fun j hj => by
        simp only [hpN, hzN, HenningsSmall.cartanCoeff_aeval hζ.out hodd.out hℓ3]
        obtain ⟨r0, r1, -, -⟩ := rescale_eval ζ ℓ hℓ3 (nilpotentPoly ζ ℓ j) i
        rcases hih with e | e <;> rw [e] <;> simp only [r0, r1] <;>
          exact (nilpotentPoly_eval ζ ℓ hℓ hi (by omega)).1
      have hA0 : pA 0 h = θ i := by
        simp only [hpA, HenningsSmall.cartanCoeff_aeval hζ.out hodd.out hℓ3]
        obtain ⟨r0, r1, -, -⟩ := rescale_eval ζ ℓ hℓ3 FA i
        rcases hih with e | e <;> rw [e] <;> simp only [r0, r1] <;> exact (hA i (by omega)).1
      simp only [hw, hA0, hv0]
      rw [Finset.sum_eq_zero fun j hj => by
        rw [hn j (Finset.mem_range.1 hj), ite_self, mul_zero]]
      obtain ⟨s0, s1⟩ := rootExp_weight_eq ζ ℓ i
      rcases hih with e | e <;> rw [e] <;> simp only [s0, s1, hθ, sub_zero, sub_self]
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' a
      · -- even levels see `N'_j` as `N_j`
        have hsum : ∑ j ∈ Finset.range H, θ j * c₂ j *
            (if ((2 * m : ℕ) : ZMod ℓ) - 2 * ((2 * m + 1 : ℕ) : ZMod ℓ) ∈ cartanWindow ℓ j then
              pN j (2 * m + 1) ((2 * m : ℕ) : ZMod ℓ) else 0) =
            ∑ j ∈ Finset.range H, θ j * c₂ j * pN j (2 * m + 1) ((2 * m : ℕ) : ZMod ℓ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          by_cases hjm : j ≤ m
          · have hmem : ((2 * m : ℕ) : ZMod ℓ) - 2 * ((2 * m + 1 : ℕ) : ZMod ℓ) ∈
                cartanWindow ℓ j :=
              Finset.mem_image.2 ⟨m + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, by
                push_cast; ring⟩
            rw [if_pos hmem]
          · have hz : pN j (2 * m + 1) ((2 * m : ℕ) : ZMod ℓ) = 0 :=
              cartanCoeff_nilpotent_eq_zero ζ ℓ hℓ3 (by omega) (Or.inr rfl) ha _ fun t ht e' => by
                have : 2 * (t : ZMod ℓ) = 2 * ((m + 1 + j : ℕ) : ZMod ℓ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self] at e'
                  push_cast at e' ⊢
                  linear_combination -e'
                have := eq_of_two_mul_natCast_eq ℓ (by omega) (by omega) this
                omega
            rw [hz, ite_self]
        simp only [hw]
        rw [hsum, ← hseedB _ ha, seed FB 0 _ ha (fun i hi => (hB i hi).1)
          (fun i hi => by rw [(hB i hi.le).2 hi, (hone i hi).2, sub_zero]) fun t ht => ?_, sub_self]
        by_cases htm : t ≤ m
        · refine ⟨m - t, by omega, Or.inl ⟨?_, by omega, ?_⟩⟩ <;>
            rw [Nat.cast_sub htm] <;> push_cast <;> ring
        · refine ⟨t - m - 1, by omega, Or.inr (Or.inl ⟨?_, by omega, ?_⟩)⟩ <;>
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] <;> push_cast <;> ring
      · -- odd levels do not see `N'_j`
        have hH0 : (2 * (H : ZMod ℓ) + 1) = 0 :=
          calc (2 * (H : ZMod ℓ) + 1) = ((2 * H + 1 : ℕ) : ZMod ℓ) := by push_cast; ring
            _ = ((ℓ : ℕ) : ZMod ℓ) := by rw [← hH]
            _ = 0 := ZMod.natCast_self ℓ
        have hsum : ∑ j ∈ Finset.range H, θ j * c₂ j *
            (if ((2 * m + 1 : ℕ) : ZMod ℓ) - 2 * ((2 * m + 1 + 1 : ℕ) : ZMod ℓ) ∈
                cartanWindow ℓ j then
              pN j (2 * m + 1 + 1) ((2 * m + 1 : ℕ) : ZMod ℓ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at hj
          split_ifs with hin
          · obtain ⟨i, hi, hih⟩ := Finset.mem_image.1 hin
            rw [Finset.mem_Ioc] at hi
            push_cast at hih
            have hHm : m + 1 < H := by
              by_contra hne
              have hm' : H = m + 1 := by omega
              subst hm'
              have : i = 0 := eq_of_two_mul_natCast_eq ℓ (by omega) (by omega) (by
                push_cast at hH0 ⊢; linear_combination -hih + hH0)
              omega
            have hi' : i = H + m + 2 := eq_of_two_mul_natCast_eq ℓ (by omega) (by omega) (by
              push_cast; linear_combination -hih - hH0)
            have hz : pN j (2 * m + 1 + 1) ((2 * m + 1 : ℕ) : ZMod ℓ) = 0 :=
              cartanCoeff_nilpotent_eq_zero ζ ℓ hℓ3 (by omega) (Or.inr rfl) ha _ fun t ht e' => by
                have : 2 * (t : ZMod ℓ) = 2 * ((H + m + 2 + j : ℕ) : ZMod ℓ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self] at e'
                  subst hi'
                  push_cast at e' hih ⊢
                  linear_combination -e' + hih
                have := eq_of_two_mul_natCast_eq ℓ (by omega) (by omega) this
                omega
            rw [hz, mul_zero]
          · rw [mul_zero]
        simp only [hw]
        rw [hsum, sub_zero, hpA, seed FA (ℓ : k) _ ha (fun i hi => (hA i hi).1)
          (fun i hi => by rw [(hA i hi.le).2 hi, (hone i hi).1]) fun t ht => ?_, sub_self]
        have hz := hH0
        have hk : (ℓ : k) = 2 * (H : k) + 1 := by rw [hH]; push_cast; ring
        rcases lt_trichotomy t (m + 1) with hlt | rfl | hgt
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt
          obtain ⟨i, hi⟩ : ∃ i, H = i + (r + 1) := ⟨H - (r + 1), by omega⟩
          refine ⟨i, by omega, Or.inr (Or.inl ⟨?_, by omega, ?_⟩)⟩
          · have e1 := congrArg (Nat.cast (R := ZMod ℓ)) hr
            have e2 := congrArg (Nat.cast (R := ZMod ℓ)) hi
            push_cast at e1 e2 ⊢
            linear_combination 2 * e1 + hz - 2 * e2
          · have e1 := congrArg (Nat.cast (R := k)) hr
            have e2 := congrArg (Nat.cast (R := k)) hi
            push_cast at e1 e2 ⊢
            linear_combination 2 * e1 - hk - 2 * e2
        · refine ⟨H, le_rfl, Or.inr (Or.inr ⟨?_, rfl, ?_⟩)⟩
          · push_cast; linear_combination -hz
          · push_cast; ring
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hgt
          obtain ⟨i, hi⟩ : ∃ i, H = i + (r + 1) := ⟨H - (r + 1), by omega⟩
          refine ⟨i, by omega, Or.inl ⟨?_, by omega, ?_⟩⟩
          · have e1 := congrArg (Nat.cast (R := ZMod ℓ)) hr
            have e2 := congrArg (Nat.cast (R := ZMod ℓ)) hi
            push_cast at e1 e2 ⊢
            linear_combination -2 * e1 - hz + 2 * e2
          · have e1 := congrArg (Nat.cast (R := k)) hr
            have e2 := congrArg (Nat.cast (R := k)) hi
            push_cast at e1 e2 ⊢
            linear_combination -2 * e1 + hk + 2 * e2
  have hvw : UqSl2.ribbonV ζ ℓ = weightZeroElt ζ w :=
    hveq.trans (HenningsSmall.weightZeroElt_congr fun a ha h => sub_eq_zero.1 (hzero a ha h))
  -- back to `u_ζ(sl₂)`
  have hwel : weightZeroElt ζ w = aeval (HenningsSmall.casimir ζ ℓ) (rescale ζ FA) +
      (-1 : k) • ∑ j ∈ Finset.range H, (θ j * c₂ j) •
        ((∑ g ∈ cartanWindow ℓ j, weightIdem ζ g) * zN j) := by
    rw [HenningsSmall.eq_weightZeroElt_cartanCoeff hζ.out hodd.out (hC (rescale ζ FA))]
    have e : ∀ j, (∑ g ∈ cartanWindow ℓ j, weightIdem ζ g) * zN j =
        weightZeroElt ζ fun a h =>
          if h - 2 * (a : ZMod ℓ) ∈ cartanWindow ℓ j then pN j a h else 0 := fun j => by
      rw [← sum_weightIdem_mul]
      congr 1
      exact HenningsSmall.eq_weightZeroElt_cartanCoeff hζ.out hodd.out (hC _)
    simp only [e, weightZeroElt, Finset.smul_sum, smul_smul, hw, ← hpA]
    rw [Finset.sum_comm (s := Finset.range H), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (s := Finset.range H), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_smul, ← add_smul]
    congr 1
    simp only [neg_mul, one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hwin : ∀ j, ofQuotient ζ ℓ (∑ g ∈ cartanWindow ℓ j, weightIdem ζ g) =
      cartanSum ζ ℓ j := fun j => by
    rw [map_sum, cartanWindow, Finset.sum_image fun x hx y hy e => ?_, cartanSum]
    · simp only [ofQuotient_weightIdem]
    · have hlt : ∀ z ∈ Finset.Ioc j (ℓ - 1 - j), z < ℓ := fun z hz => by
        rw [Finset.mem_Ioc] at hz; omega
      exact eq_of_two_mul_natCast_eq ℓ (hlt x hx) (hlt y hy) (neg_injective e)
  rw [hvw, hwel, map_add, map_smul, map_sum, ofQuotient_aeval_rescale ζ ℓ hℓ, hFA, map_sum]
  simp only [map_smul, map_mul, hwin, hzN, ofQuotient_aeval_rescale ζ ℓ hℓ, map_sub, aeval_C,
    ← Algebra.smul_def, ← centralP.eq_def, ← centralN.eq_def, ← centralN'.eq_def, smul_sub,
    smul_smul, Finset.smul_sum]
  rw [Finset.sum_range_succ _ H, Finset.sum_range_succ _ H,
    show c₂ H = 0 by
      rw [hc₂, ribbonNilCoeff', show (2 * (H : ℤ) + 1) = ((ℓ : ℕ) : ℤ) by
          rw [hH]; push_cast; ring,
        balancedInt_eq_quantumNumber hℓ3, ZMod.natCast_self, HenningsSmall.quantumNumber_zero,
        div_zero],
    mul_zero, zero_smul, sub_zero, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hθ, neg_mul, one_mul, neg_smul, sub_eq_add_neg, smul_mul_assoc, ← Algebra.smul_def,
      smul_smul]
  · simp only [hθ, smul_mul_assoc, ← Algebra.smul_def, smul_smul]

/-- The formula for `r` in the central basis. -/
theorem ribbonElement_eq_sum (hℓ : 1 < ℓ) (h2 : (2 : k) ≠ 0) :
    ribbonElement ζ ℓ = ∑ i ∈ Finset.range ((ℓ + 1) / 2),
      (ζ : k) ^ (2 * i * (i + 1)) • (centralP ζ ℓ i + ribbonNilCoeff ζ ℓ i • centralN ζ ℓ i +
        ribbonNilCoeff' ζ ℓ i • centralN' ζ ℓ i) := by
  set X' := ∑ i ∈ Finset.range ((ℓ + 1) / 2),
    (ζ : k) ^ (2 * i * (i + 1)) • (centralP ζ ℓ i + ribbonNilCoeff ζ ℓ i • centralN ζ ℓ i +
      ribbonNilCoeff' ζ ℓ i • centralN' ζ ℓ i) with hX
  suffices h : X' * Ring.inverse (ribbonElement ζ ℓ) = 1 by
    have e := congrArg (· * ribbonElement ζ ℓ) h
    simpa [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_ribbonElement ζ ℓ)] using e.symm
  rw [inverse_ribbonElement_eq_sum ζ ℓ hℓ h2, hX, Finset.sum_mul, ← sum_centralP ζ ℓ hℓ]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : ∀ a ∈ Finset.range ((ℓ + 1) / 2), 2 * a < ℓ := fun a ha => by
    rw [Finset.mem_range] at ha
    obtain ⟨t, rfl⟩ := hodd.out
    omega
  have key : ∀ a ∈ Finset.range ((ℓ + 1) / 2),
      (centralP ζ ℓ i + ribbonNilCoeff ζ ℓ i • centralN ζ ℓ i +
          ribbonNilCoeff' ζ ℓ i • centralN' ζ ℓ i) *
        (centralP ζ ℓ a - ribbonNilCoeff ζ ℓ a • centralN ζ ℓ a -
          ribbonNilCoeff' ζ ℓ a • centralN' ζ ℓ a) =
      if i = a then centralP ζ ℓ i else 0 := fun a ha => by
    have hi' := hlt i hi
    have ha' := hlt a ha
    have hP : ∀ f : k[X], Commute (aeval (casimir ζ ℓ) f) (centralP ζ ℓ a) := fun f =>
      (Commute.all f (projectionPoly ζ ℓ a)).map _
    have e1 : centralN ζ ℓ i * centralP ζ ℓ a = if a = i then centralN ζ ℓ i else 0 := by
      rw [centralN, (hP _).eq, ← centralN, centralP_mul_centralN ζ ℓ hℓ ha' hi']
    have e2 : centralN' ζ ℓ i * centralP ζ ℓ a = if a = i then centralN' ζ ℓ i else 0 := by
      rw [centralN', mul_assoc, e1, mul_ite, mul_zero]
    have e3 : centralN ζ ℓ i * centralN' ζ ℓ a = 0 := by
      rw [centralN', centralN, centralN, ← mul_assoc, ← (commute_cartanSum_aeval ζ ℓ a _).eq,
        mul_assoc, ← centralN, ← centralN, centralN_mul_centralN ζ ℓ hℓ hi' ha', mul_zero]
    obtain ⟨e4, e5⟩ := centralN'_mul_centralN ζ ℓ hℓ hi' ha'
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      centralP_mul_centralP ζ ℓ hℓ hi' ha', centralP_mul_centralN ζ ℓ hℓ hi' ha',
      centralP_mul_centralN' ζ ℓ hℓ hi' ha', centralN_mul_centralN ζ ℓ hℓ hi' ha', e1, e2, e3,
      e4, e5, smul_zero]
    rcases eq_or_ne i a with rfl | hne
    · simp only [if_true, add_zero]; abel_nf
    · simp [hne, hne.symm]
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun a ha hne => by
      rw [smul_mul_smul_comm, key a ha, if_neg hne.symm, smul_zero]) (fun h => absurd hi h),
    smul_mul_smul_comm, key i hi, if_pos rfl, mul_inv_cancel₀ (pow_ne_zero _ ζ.ne_zero), one_smul]

end SmallSlTwo

end QuantumGroup

end
