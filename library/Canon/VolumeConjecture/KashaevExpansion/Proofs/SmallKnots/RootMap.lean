/-
A root of one integer relation as a polynomial in the root of another.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.LogRelation

/-!
# Changing the generator of the field

If a polynomial in a certified root `u` satisfies a second relation and its ball lies in the ball
of the second root, its value is that root; fractions of polynomials in the second root are then
fractions of polynomials in `u`.  A root known to more bits is one known to fewer, so the two
precisions can be made equal.

## Main definitions

* `VolumeConjecture.Expansion.RootData.mapTest`: the test.
* `VolumeConjecture.Expansion.RootData.mapElt`: a polynomial in the second root, in the first.
* `VolumeConjecture.Expansion.RootData.coarsen`: the data with fewer bits of precision.

## Main results

* `VolumeConjecture.Expansion.RootData.IsRoot.map`
* `VolumeConjecture.Expansion.RootData.IsRoot.fracValue_mapFrac`
* `VolumeConjecture.Expansion.RootData.IsRoot.coarsen`
-/

noncomputable section

namespace VolumeConjecture.Expansion.RootData

variable (R S : RootData) (g : List ℤ)

/-- The list of the value of a polynomial at the element with list `g`. -/
def mapElt (p : List ℤ) : List ℤ :=
  p.foldr (fun a acc => addCoeffs [a] (R.mulElt g acc)) []

/-- The fraction of the values of two polynomials at the element with list `g`. -/
def mapFrac (x : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (R.mapElt g x.1, R.mapElt g x.2)

/-- The test that the element with list `g` is the root of the second data. -/
def mapTest : Bool :=
  eqElt (R.powElt g S.rel.length) (R.mapElt g S.rel) &&
    decide (R.prec = S.prec ∧ ((R.eltBall g).re - S.centre.1).natAbs +
      ((R.eltBall g).im - S.centre.2).natAbs + (R.eltBall g).rad ≤ S.radius)

/-- The data with `k` fewer bits of precision and the radius given. -/
def coarsen (k radius : ℕ) : RootData :=
  ⟨R.rel, R.prec - k, (R.centre.1 / 2 ^ k, R.centre.2 / 2 ^ k), radius⟩

variable {R S g} {u : ℂ}

/-- A root is a root with fewer bits, in a wide enough ball. -/
theorem IsRoot.coarsen (h : R.IsRoot u) {k radius : ℕ} (hk : k ≤ R.prec)
    (hr : R.radius + 2 * 2 ^ k ≤ radius * 2 ^ k) : (R.coarsen k radius).IsRoot u := by
  refine ⟨h.rel_eq, ?_⟩
  have hm := h.mem
  simp only [RootData.coarsen, rootBall, scale, Ball.Contains] at hm ⊢
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hdiv : ∀ c : ℤ, ‖(c : ℂ) - 2 ^ k * ((c / 2 ^ k : ℤ) : ℂ)‖ ≤ 2 ^ k := fun c => by
    have e : (c : ℂ) - 2 ^ k * ((c / 2 ^ k : ℤ) : ℂ) = ((c % 2 ^ k : ℤ) : ℂ) := by
      conv_lhs => arg 1; rw [← Int.ediv_mul_add_emod c (2 ^ k)]
      push_cast
      ring
    have h0 : (0 : ℝ) ≤ ((c % 2 ^ k : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg c (pow_ne_zero k (two_ne_zero : (2 : ℤ) ≠ 0))
    rw [e, Complex.norm_intCast, abs_of_nonneg h0]
    exact_mod_cast (Int.emod_lt_of_pos c (pow_pos (two_pos : (0 : ℤ) < 2) k)).le
  have hr' : (R.radius : ℝ) + 2 * 2 ^ k ≤ radius * 2 ^ k := by exact_mod_cast hr
  refine le_of_mul_le_mul_left ?_ hK
  have hn : ‖((2 : ℂ) ^ k)‖ = 2 ^ k := by simp
  rw [← hn, ← norm_mul, hn, show ((2 : ℂ) ^ k) * (u * ((2 ^ (R.prec - k) : ℕ) : ℂ) -
      (((R.centre.1 / 2 ^ k : ℤ) : ℂ) + ((R.centre.2 / 2 ^ k : ℤ) : ℂ) * Complex.I)) =
      (u * ((2 ^ R.prec : ℕ) : ℂ) - ((R.centre.1 : ℂ) + (R.centre.2 : ℂ) * Complex.I)) +
        (((R.centre.1 : ℂ) - 2 ^ k * ((R.centre.1 / 2 ^ k : ℤ) : ℂ)) +
          ((R.centre.2 : ℂ) - 2 ^ k * ((R.centre.2 / 2 ^ k : ℤ) : ℂ)) * Complex.I) by
    push_cast
    rw [show (2 : ℂ) ^ R.prec = 2 ^ k * 2 ^ (R.prec - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    ring]
  have h1 := norm_add_le ((R.centre.1 : ℂ) - 2 ^ k * ((R.centre.1 / 2 ^ k : ℤ) : ℂ))
    (((R.centre.2 : ℂ) - 2 ^ k * ((R.centre.2 / 2 ^ k : ℤ) : ℂ)) * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one] at h1
  refine (norm_add_le _ _).trans ?_
  linarith [hdiv R.centre.1, hdiv R.centre.2]

/-- The value of a substituted list. -/
theorem IsRoot.coeffValue_mapElt (h : R.IsRoot u) :
    ∀ p, coeffValue u (R.mapElt g p) = coeffValue (coeffValue u g) p
  | [] => by simp [mapElt]
  | a :: p => by
    have ih := h.coeffValue_mapElt p
    simp only [mapElt] at ih
    simp [mapElt, coeffValue_addCoeffs, h.coeffValue_mulElt, ih]

/-- The value of a substituted fraction. -/
theorem IsRoot.fracValue_mapFrac (h : R.IsRoot u) (x : List ℤ × List ℤ) :
    fracValue u (R.mapFrac g x) = fracValue (coeffValue u g) x := by
  simp only [fracValue, mapFrac, h.coeffValue_mapElt]

/-- The tested element is the root of the second data. -/
theorem IsRoot.map (h : R.IsRoot u) (ht : R.mapTest S g = true) : S.IsRoot (coeffValue u g) := by
  simp only [mapTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨he, hp, hb⟩ := ht
  refine ⟨?_, ?_⟩
  · rw [← h.coeffValue_powElt, coeffValue_eq_of_eqElt he, h.coeffValue_mapElt]
  · have hc := h.contains_eltBall g
    have hS : S.scale = R.scale := by rw [scale, scale, hp]
    simp only [Ball.Contains, rootBall, hS] at hc ⊢
    set b := R.eltBall g
    set w := coeffValue u g * (R.scale : ℂ)
    have hd : ‖((b.re : ℂ) + b.im * Complex.I) - ((S.centre.1 : ℂ) + S.centre.2 * Complex.I)‖ ≤
        ((b.re - S.centre.1).natAbs + (b.im - S.centre.2).natAbs : ℕ) := by
      have e : ((b.re : ℂ) + b.im * Complex.I) - ((S.centre.1 : ℂ) + S.centre.2 * Complex.I) =
          ((b.re - S.centre.1 : ℤ) : ℂ) + ((b.im - S.centre.2 : ℤ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_intCast, Complex.norm_intCast]
      simp
    calc ‖w - ((S.centre.1 : ℂ) + S.centre.2 * Complex.I)‖
        ≤ ‖w - ((b.re : ℂ) + b.im * Complex.I)‖ +
          ‖((b.re : ℂ) + b.im * Complex.I) - ((S.centre.1 : ℂ) + S.centre.2 * Complex.I)‖ := by
          refine le_trans (le_of_eq ?_) (norm_add_le _ _)
          rw [sub_add_sub_cancel]
      _ ≤ (b.rad : ℝ) + ((b.re - S.centre.1).natAbs + (b.im - S.centre.2).natAbs : ℕ) :=
          add_le_add hc hd
      _ ≤ (S.radius : ℝ) := by
          exact_mod_cast (add_comm _ _).trans_le hb

end VolumeConjecture.Expansion.RootData

end
