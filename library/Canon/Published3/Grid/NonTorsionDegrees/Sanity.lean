/-
Tests for the Alexander gradings of non-torsion classes.
-/
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.NonTorsion
import Canon.Lemmas.Grid.NonTorsionExists
import Canon.Lemmas.Grid.TauMove
import Canon.Lemmas.Grid.TrefoilFiveMirror
import Canon.Lemmas.Grid.VariableHomotopy
import Canon.Published3.Grid.NonTorsionDegrees

/-!
# Alexander gradings of non-torsion classes, tested

For a grid diagram of a knot the set consists of the integers `≤ -τ`.  So these are the integers
`≤ 0` for a diagram of the unknot, those `≤ 1` for one of the left-handed trefoil and those `≤ -1`
for its mirror image, although that one has a non-zero class of Alexander grading `1`.  A grid move
between diagrams of knots does not change the set.
-/

namespace Published3.Grid.NonTorsionDegreesSanity

open _root_.Grid

variable {n : ℕ} (G : Diagram n)

/-- The invariant `τ` is minus the supremum of the Alexander gradings of the non-torsion classes. -/
theorem tau_eq : G.tau = -sSup (nonTorsionDegrees G) :=
  rfl

variable (hG : ∀ i j, G.comp i = G.comp j)
include hG

/-- For a diagram of a knot the variable `U` lowers the Alexander gradings of the non-torsion
classes by one. -/
theorem sub_one_mem (i₀ : Fin n) {a : ℤ} (ha : a ∈ nonTorsionDegrees G) :
    a - 1 ∈ nonTorsionDegrees G := by
  obtain ⟨d, ξ, hξ, h⟩ := ha
  refine ⟨d - 2, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) • ξ, ?_, fun i m h0 => ?_⟩
  · have h1 := G.X_smul_mem_minusHomologyPiece (ZMod 2) (fun _ => 1) i₀ hξ
    have h2 : ((fun _ => (a : ℚ)) - Pi.single (G.comp i₀) 1 : G.Component → ℚ) =
        fun _ => ((a - 1 : ℤ) : ℚ) := by
      funext c
      obtain ⟨i, rfl⟩ : ∃ i, G.comp i = c := Quotient.exists_rep c
      rw [Pi.sub_apply, ← hG i i₀, Pi.single_eq_same, Int.cast_sub, Int.cast_one]
    rwa [h2] at h1
  · rw [G.X_pow_smul_eq_X_pow_smul_of_comp_eq (ZMod 2) _ (hG i i₀), smul_smul, ← pow_succ] at h0
    exact h i₀ (m + 1) h0

/-- For a diagram of a knot the Alexander gradings of the non-torsion classes are the integers
`≤ -τ`. -/
theorem nonTorsionDegrees_eq_Iic (i₀ : Fin n) : nonTorsionDegrees G = Set.Iic (-G.tau) := by
  have h : IsGreatest (nonTorsionDegrees G) (-G.tau) := by
    rw [tau_eq, neg_neg]
    exact G.isGreatest_sSup_nonTorsion hG i₀
  refine Set.Subset.antisymm h.2 fun a ha => ?_
  induction a, (Set.mem_Iic.1 ha) using Int.leInductionDown with
  | base => exact h.1
  | pred a ha' ih => exact sub_one_mem G hG i₀ (ih ha')

omit hG in
/-- A grid move between diagrams of knots does not change the Alexander gradings of the non-torsion
classes. -/
theorem nonTorsionDegrees_eq_of_move {n n' : ℕ} {G : Diagram n} {G' : Diagram n'}
    (hG : ∀ i j, G.comp i = G.comp j) (hG' : ∀ i j, G'.comp i = G'.comp j) (i : Fin n) (i' : Fin n')
    (h : Diagram.Move G G') : nonTorsionDegrees G = nonTorsionDegrees G' := by
  rw [nonTorsionDegrees_eq_Iic G hG i, nonTorsionDegrees_eq_Iic G' hG' i', Diagram.tau_eq_of_move h]

omit hG in
/-- The values for a diagram of the unknot, for one of the left-handed trefoil and for its mirror
image. -/
theorem nonTorsionDegrees_values :
    nonTorsionDegrees Diagram.unknotTwo = Set.Iic 0 ∧
      nonTorsionDegrees Diagram.trefoilFive = Set.Iic 1 ∧
        nonTorsionDegrees Diagram.trefoilFiveMirror = Set.Iic (-1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nonTorsionDegrees_eq_Iic _ (by decide +kernel) 0, tau_eq, neg_neg]
    exact congrArg Set.Iic Diagram.unknotTwo_isGreatest_nonTorsion.csSup_eq
  · rw [nonTorsionDegrees_eq_Iic _ (by decide +kernel) 0, tau_eq, neg_neg]
    exact congrArg Set.Iic Diagram.trefoilFive_isGreatest_nonTorsion.csSup_eq
  · rw [nonTorsionDegrees_eq_Iic _ (by decide +kernel) 0, tau_eq, neg_neg]
    exact congrArg Set.Iic Diagram.trefoilFiveMirror_isGreatest_nonTorsion.csSup_eq

end Published3.Grid.NonTorsionDegreesSanity
