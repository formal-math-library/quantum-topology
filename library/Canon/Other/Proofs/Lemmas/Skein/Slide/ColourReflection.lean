import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.KirbyShell
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpaceTransparency
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.ThreadValue

/-!
# The colours below `M` and the even colours

At a primitive root of unity of order `2 (2 M + 1)` the colours `j` and `2 M - 1 - j` on a component
of a link in space have the same bracket and the same weight in the Kirby colour. Each colour
below `M` is so matched with one even colour below `2 M`, and the Kirby colour of the first `M`
colours has the brackets of the Kirby colour of even colours.

## Main results

* `Canon.Skein.SpaceBracket.threadValue_colour_reflect`
* `Canon.Skein.SpaceBracket.threadValue_kirbyPolynomial_eq_even`
-/

noncomputable section

open Function Polynomial
open scoped Manifold

namespace Canon.Skein.SpaceBracket

open SkeinModule (threadEach)
open Skein.Slide Skein.FrameParity

variable {A : ℂˣ} {M : ℕ} (hM : 1 ≤ M) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)))
  (L : FramedLink (𝓡 3) E3)

include hM hA

omit L in
private lemma sq_sub_regular : ∀ x : ℂ,
    (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * x = 0 → x = 0 :=
  fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => by
    refine hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by omega) ?_
    simp [zpow_neg, zpow_ofNat] at h
    field_simp at h
    linear_combination h

/-- The colour `2 M - 1 - j` of a component has the bracket of the colour `j`. -/
theorem threadValue_colour_reflect (i : Fin L.numComponents)
    (P : Fin L.numComponents → ℂ[X]) (j : ℤ) :
    threadValue A L (update P i (Chebyshev.S ℂ (2 * (M : ℤ) - 1 - j))) =
      threadValue A L (update P i (Chebyshev.S ℂ j)) := by
  have hreg := sq_sub_regular hM hA
  have hA4 : A ^ (4 * (2 * M + 1)) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, show 4 * (2 * M + 1) = 2 * (2 * M + 1) * 2 by ring, pow_mul,
      hA.pow_eq_one, one_pow, Units.val_one])
  set b : ℂ[X] → ℂ := fun Q =>
    spaceBracket A (threadEach (standardOrientation 3) A L (update P i Q))
  have hb : ∀ Q, threadValue A L (update P i Q) = b Q := fun Q =>
    (spaceBracket_threadEach A L _).symm
  have hadd : ∀ p q, b (p + q) = b p + b q := fun p q => by
    simp only [b, SkeinModule.threadEach_update_add, map_add]
  have hneg : ∀ p, b (-p) = -b p := fun p => by
    have h0 : b 0 = 0 := by simpa using hadd 0 0
    rw [eq_neg_iff_add_eq_zero, ← hadd, neg_add_cancel, h0]
  have hC : b (Chebyshev.C ℂ (2 * (M : ℤ) + 1) * Chebyshev.S ℂ j) = -2 * b (Chebyshev.S ℂ j) := by
    have := threadEach_chebyshev_mul_space (N := 2 * M + 1) ⟨M, rfl⟩ hA L i P (Chebyshev.S ℂ j)
    push_cast at this
    simp only [b, this, map_smul, smul_eq_mul]
  have hS : b (Chebyshev.S ℂ (2 * (M : ℤ)) * Chebyshev.C ℂ (j + 1)) = 0 := by
    have := spaceBracket_threadEach_colour_mul_eq_zero hreg (r := 2 * M + 1) (by omega) hA4
      (fun x hx => (mul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 (by omega))) L i P
      (Chebyshev.C ℂ (j + 1))
    rw [show ((2 * M + 1 : ℕ) : ℤ) - 1 = 2 * (M : ℤ) by push_cast; ring] at this
    exact this
  rw [chebyshevC_mul_S, hadd,
    show j - (2 * (M : ℤ) + 1) = -(2 * M - 1 - j) - 2 by ring, Chebyshev.S_neg_sub_two, hneg,
    show j + (2 * (M : ℤ) + 1) = 2 * M + (j + 1) by ring] at hC
  rw [mul_comm, chebyshevC_mul_S, hadd,
    show 2 * (M : ℤ) - (j + 1) = 2 * M - 1 - j by ring] at hS
  rw [hb, hb]
  linear_combination (hS - hC) / 2

/-- Threaded on every component, the Kirby colour of the first `M` colours has the bracket of the
Kirby colour of even colours. -/
theorem threadValue_kirbyPolynomial_eq_even :
    threadValue A L (fun _ => kirbyPolynomial A (M + 1)) =
      threadValue A L fun _ => ProductToSum.evenKirbyColour A M := by
  classical
  have hreg := sq_sub_regular hM hA
  have hA2 : A ^ (2 * (2 * M + 1)) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one])
  -- the colour below `M` that matches the even colour `2 a`
  let τ : Fin M → Fin M := fun a =>
    ⟨if 2 * (a : ℕ) < M then 2 * (a : ℕ) else 2 * M - 1 - 2 * (a : ℕ), by
      have := a.isLt
      split_ifs <;> omega⟩
  have hτ : Bijective τ := Finite.injective_iff_bijective.1 fun a b h => by
    have := a.isLt
    have := b.isLt
    have := congrArg Fin.val h
    simp only [τ] at this
    exact Fin.ext (by split_ifs at this <;> omega)
  have hval : ∀ a, ((τ a : ℕ) : ℤ) = 2 * ((a : ℕ) : ℤ) ∨
      ((τ a : ℕ) : ℤ) = 2 * (M : ℤ) - 1 - 2 * ((a : ℕ) : ℤ) := fun a => by
    have := a.isLt
    simp only [τ]
    split_ifs <;> omega
  have hw : ∀ a, ProductToSum.circleWeight A ((τ a : ℕ) : ℤ) =
      ProductToSum.circleWeight A (2 * ((a : ℕ) : ℤ)) := fun a => by
    rcases hval a with h | h <;> rw [h]
    exact ProductToSum.circleWeight_reflect hreg hA2 _
  have hΩ : kirbyPolynomial A (M + 1) = ∑ a : Fin M,
      ProductToSum.circleWeight A (2 * ((a : ℕ) : ℤ)) • Chebyshev.S ℂ ((τ a : ℕ) : ℤ) := by
    rw [kirbyPolynomial, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range,
      ← (Equiv.ofBijective τ hτ).sum_comp]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Equiv.ofBijective_apply, kirbyWeight_eq_circleWeight, hw]
  have hE : ProductToSum.evenKirbyColour A M = ∑ a : Fin M,
      ProductToSum.circleWeight A (2 * ((a : ℕ) : ℤ)) • Chebyshev.S ℂ (2 * ((a : ℕ) : ℤ)) := by
    simp only [ProductToSum.evenKirbyColour, ← smul_eq_C_mul, ← Fin.sum_univ_eq_sum_range]
  rw [hΩ, hE, threadValue_sum, threadValue_sum]
  refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
  -- match the components one at a time
  have key : ∀ s : Finset (Fin L.numComponents),
      threadValue A L (fun c => if c ∈ s then Chebyshev.S ℂ (2 * ((f c : ℕ) : ℤ))
        else Chebyshev.S ℂ ((τ (f c) : ℕ) : ℤ)) =
      threadValue A L fun c => Chebyshev.S ℂ ((τ (f c) : ℕ) : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      rw [← ih]
      set P : Fin L.numComponents → ℂ[X] := fun d =>
        if d ∈ s then Chebyshev.S ℂ (2 * ((f d : ℕ) : ℤ))
        else Chebyshev.S ℂ ((τ (f d) : ℕ) : ℤ)
      have e₁ : (fun d => if d ∈ insert c s then Chebyshev.S ℂ (2 * ((f d : ℕ) : ℤ))
          else Chebyshev.S ℂ ((τ (f d) : ℕ) : ℤ)) =
          update P c (Chebyshev.S ℂ (2 * ((f c : ℕ) : ℤ))) := funext fun d => by
        rcases eq_or_ne d c with rfl | hd
        · simp
        · simp [P, hd]
      have e₂ : update P c (Chebyshev.S ℂ ((τ (f c) : ℕ) : ℤ)) = P := funext fun d => by
        rcases eq_or_ne d c with rfl | hd
        · simp [P, hc]
        · simp [hd]
      rw [e₁]
      conv_rhs => rw [← e₂]
      rcases hval (f c) with h | h <;> rw [h]
      exact (threadValue_colour_reflect hM hA L c P _).symm
  simpa using (key Finset.univ).symm

end Canon.Skein.SpaceBracket

end
