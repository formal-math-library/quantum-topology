import Canon.Published3.Grid.TModifiedGrading
import Canon.Lemmas.Grid.GradingRect
import Canon.Published3.Grid.InfinityComplex
import Canon.Published3.Grid.MonomialGrading
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the `t`-modified grading of a grid complex

Values on a diagram of the trefoil; the differential of the `t`-modified complex lowers the grading
by one; a monomial of the grid complex, in which every variable is read as `v^(2 - t)`, has the
grading `M - t A`; the half-planes that define the invariant `Υ` are given by the grading.
-/

namespace Published3.Grid.TModifiedGradingSanity

variable {n : ℕ} (G : Grid.Diagram n) (t α β : ℝ) (x : Grid.State n)

/-- The trefoil diagram with the `O`s on the diagonal and the `X`s two rows higher. -/
def trefoil : Grid.Diagram 5 := ⟨1, finRotate 5 ^ 2, by decide⟩

/-- On the trefoil diagram the state at the lower left corners of the `O`-squares has the Maslov
grading `-4` and the Alexander grading `-5`. -/
theorem trefoil_one : tModifiedGrading trefoil t 1 α = -4 + 5 * t - α := by
  have h1 : trefoil.maslov 1 = -4 := by decide +kernel
  have h2 : ∑ c, trefoil.alexander 1 c = -5 := by decide +kernel
  rw [tModifiedGrading, h1, h2]
  push_cast
  ring

/-- On the trefoil diagram the state at the lower left corners of the `X`-squares has the Maslov
grading `2` and the Alexander grading `1`. -/
theorem trefoil_rotate : tModifiedGrading trefoil t (finRotate 5 ^ 2) α = 2 - t - α := by
  have h1 : trefoil.maslov (finRotate 5 ^ 2) = 2 := by decide +kernel
  have h2 : ∑ c, trefoil.alexander (finRotate 5 ^ 2) c = 1 := by decide +kernel
  rw [tModifiedGrading, h1, h2]
  push_cast
  ring

/-- Multiplication by `v^β` lowers the grading by `β`. -/
theorem tModifiedGrading_add :
    tModifiedGrading G t x (α + β) = tModifiedGrading G t x α - β := by
  unfold tModifiedGrading
  ring

/-- For `t = 0` the grading is the Maslov grading. -/
theorem tModifiedGrading_zero : tModifiedGrading G 0 x 0 = G.maslov x := by
  simp [tModifiedGrading]

/-- **The differential lowers the grading by one**: an empty rectangle that contains `a` of the `X`s
and `b` of the `O`s contributes its final state with the coefficient `v^(t a + (2 - t) b)`. -/
theorem tModifiedGrading_tgt (r : Grid.EmptyRectB n) :
    tModifiedGrading G t r.tgt (α + (t * (∑ i, r.rect.chain (i, G.X i) : ℤ) +
        (2 - t) * (∑ i, r.rect.chain (i, G.O i) : ℤ))) = tModifiedGrading G t r.src α - 1 := by
  have h1 : (G.maslov r.src : ℝ) = G.maslov r.tgt + 1 - 2 * (∑ i, r.rect.chain (i, G.O i) : ℤ) := by
    rw [G.maslov_src r]
    push_cast
    ring
  have h2 : (∑ c, G.alexander r.src c : ℚ) = ∑ c, G.alexander r.tgt c +
      ((∑ i, r.rect.chain (i, G.X i) : ℤ) - (∑ i, r.rect.chain (i, G.O i) : ℤ)) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun c _ => G.alexander_src_sub_tgt r c]
    have h3 : ∑ c, ((∑ i ∈ G.columns c,
        (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) : ℤ) : ℚ) =
          ((∑ i, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) : ℤ) : ℚ) := by
      rw [← Int.cast_sum]
      exact congrArg _ (Finset.sum_fiberwise Finset.univ G.comp _)
    rw [h3, Finset.sum_sub_distrib, Int.cast_sub]
  unfold tModifiedGrading
  rw [h1, h2]
  push_cast
  ring

/-- **The gradings of the grid complex**: if every variable is read as `v^(2 - t)`, the grading of a
monomial is `M - t A`. -/
theorem tModifiedGrading_monomial (m : Fin n → ℕ) :
    tModifiedGrading G t x ((2 - t) * ∑ i, (m i : ℝ)) =
      monomialMaslov G x m - t * (monomialAlexander G x m : ℝ) := by
  have h : monomialAlexander G x m = ∑ c, G.alexander x c - ∑ i, (m i : ℚ) := by
    unfold monomialAlexander Grid.Diagram.generatorDegree
    rw [Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_fiberwise Finset.univ G.comp fun i => (m i : ℚ))
  rw [h]
  unfold tModifiedGrading monomialMaslov Grid.Diagram.generatorDegree
  push_cast
  ring

/-- **The half-planes of the invariant `Υ`**: on the monomials of Maslov grading zero the level of
the half-plane is minus one half of the `t`-modified grading of the state. -/
theorem halfPlaneLevel_eq (m : Fin n → ℤ) (h : G.maslov x = 2 * ∑ i, m i) :
    halfPlaneLevel G t (x, m) = -(tModifiedGrading G t x 0 / 2) := by
  unfold halfPlaneLevel tModifiedGrading
  rw [h]
  push_cast
  ring

end Published3.Grid.TModifiedGradingSanity
