import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Triangle

/-!
# The curves twisted along a band

The powers of the half twist about `(1, 0)` carry the loop around `(-1, -1)` and `(1, -1)` to a
sequence of curves, each meeting the loop around the band twice. Multiplying one of them by that
loop on either side gives its two neighbours in the sequence and a sum of two products of
peripheral loops that depends on the parity of the exponent.

## Main definitions

* `Canon.Skein.FourPuncturedSphere.twistedLoop`: the curves of the sequence.
* `Canon.Skein.FourPuncturedSphere.parityConst`: the peripheral term.

## Main results

* `Canon.Skein.FourPuncturedSphere.pairLoop_mul_twistedLoop`
* `Canon.Skein.FourPuncturedSphere.twistedLoop_mul_pairLoop`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.FourPuncturedSphere

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The loop around `(-1, -1)` and `(1, -1)` after `k` half twists about `(1, 0)`. -/
def twistedLoop (k : ℤ) : SkeinAlgebra orientation R A :=
  twistHom R A 1 k ((pairLoop 0).skein orientation R A)

/-- The sum of the two products of peripheral loops at the exponent `k`. -/
def parityConst (k : ℤ) : SkeinAlgebra orientation R A :=
  if Even k then (baseTriangle R A).2.2.const else (baseTriangle R A).1.const

variable {R A}

@[simp] lemma twistedLoop_zero : twistedLoop R A 0 = (pairLoop 0).skein orientation R A :=
  twistHom_zero 1 _

lemma twistedLoop_neg_one : twistedLoop R A (-1) = diagonalLoop.skein orientation R A :=
  twistHom_one_pairLoop_zero.1

lemma twistHom_twistedLoop (j k : ℤ) :
    twistHom R A 1 j (twistedLoop R A k) = twistedLoop R A (j + k) :=
  twistHom_comp 1 j k _

/-- The twists permute the peripheral terms by parity. -/
lemma twistHom_parityConst (j : ℤ) :
    twistHom R A 1 j (baseTriangle R A).2.2.const = parityConst R A j := by
  have step : ∀ {k : ℤ}, (k = 1 ∨ k = -1) → ∀ i : ℤ,
      twistHom R A 1 k (parityConst R A i) = parityConst R A (i + k) := fun {k} hk i => by
    obtain ⟨c₀, -, c₂⟩ := twistHom_const (R := R) (A := A) 1 hk
    have hp : Even (i + k) ↔ ¬Even i := by
      rcases hk with rfl | rfl <;> simp [parity_simps, ← sub_eq_add_neg]
    by_cases hi : Even i
    · simpa [parityConst, hp, hi] using c₂
    · simpa [parityConst, hp, hi] using c₀
  induction j using Int.induction_on with
  | zero => simp [parityConst, twistHom_zero]
  | succ i ih =>
    rw [add_comm (i : ℤ) 1, ← twistHom_comp, ih, step (.inl rfl), add_comm]
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm (-(i : ℤ)) (-1), ← twistHom_comp, ih, step (.inr rfl), add_comm]

/-- The loop around the band times a twisted loop. -/
theorem pairLoop_mul_twistedLoop (k : ℤ) :
    (pairLoop 1).skein orientation R A * twistedLoop R A k =
      ((A : R) * A) • twistedLoop R A (k + 1) + ((↑A⁻¹ : R) * ↑A⁻¹) • twistedLoop R A (k - 1) +
        parityConst R A k := by
  have h := congrArg (twistHom R A 1 k) (pairLoop_mul_pairLoop (R := R) (A := A)).2
  have hd : (baseTriangle R A).2.2.elem = twistedLoop R A (-1) := twistedLoop_neg_one.symm
  have hw : twistHom R A 1 1 ((pairLoop 0).skein orientation R A) = twistedLoop R A 1 := rfl
  rw [map_mul, map_add, map_add, map_smul, map_smul, twistHom_pairLoop, twistHom_parityConst,
    hd, hw, twistHom_twistedLoop, twistHom_twistedLoop] at h
  exact h

/-- A twisted loop times the loop around the band. -/
theorem twistedLoop_mul_pairLoop (k : ℤ) :
    twistedLoop R A k * (pairLoop 1).skein orientation R A =
      ((A : R) * A) • twistedLoop R A (k - 1) + ((↑A⁻¹ : R) * ↑A⁻¹) • twistedLoop R A (k + 1) +
        parityConst R A k := by
  have h := congrArg (twistHom R A 1 k) (pairLoop_mul_pairLoop (R := R) (A := A)).1
  have hd : (baseTriangle R A).2.2.elem = twistedLoop R A (-1) := twistedLoop_neg_one.symm
  have hw : twistHom R A 1 1 ((pairLoop 0).skein orientation R A) = twistedLoop R A 1 := rfl
  rw [map_mul, map_add, map_add, map_smul, map_smul, twistHom_pairLoop, twistHom_parityConst,
    hd, hw, twistHom_twistedLoop, twistHom_twistedLoop] at h
  exact h

end Canon.Skein.FourPuncturedSphere

end
