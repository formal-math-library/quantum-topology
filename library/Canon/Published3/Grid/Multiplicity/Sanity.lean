/-
Tests for the multiplicities of the decorations of a grid diagram in a domain.
-/
import Canon.Published3.Grid.Multiplicity
import Canon.Grid.Complex
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.GradingRect
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the multiplicities of the decorations in a domain

* Values on rectangles of the `5 × 5` diagram of the trefoil, and on a two-chain with nine different
  coefficients.
* The rows and the columns of the torus contain one `O` and one `X` each and are counted with the
  variable of this `O`; the monomial of a composite of two domains is the product of theirs.
* The places where the source uses these numbers: the differential of the grid complex and the
  changes of the Maslov and of the Alexander grading along a rectangle.
-/

namespace Published3.Grid

open Equiv

variable {n : ℕ}

/-- In the diagram of the trefoil with the `O` of each column `i` in the row `i + 1` and its `X` in
the row `i + 3`, the rectangle made of the columns `0, 1` and the rows `1, 2, 3` contains the `O`s
of the columns `0` and `1` and no other. -/
theorem oMultiplicity_trefoil :
    (fun i => oMultiplicity ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩
      (Grid.RectB.chain ⟨0, 2, 1, 4, by decide, by decide⟩) i) = ![1, 1, 0, 0, 0] := by
  decide

/-- The same rectangle contains the `X` of column `0`, which lies in row `3`, and no other. -/
theorem xMultiplicity_trefoil :
    (fun i => xMultiplicity ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩
      (Grid.RectB.chain ⟨0, 2, 1, 4, by decide, by decide⟩) i) = ![1, 0, 0, 0, 0] := by
  decide

/-- The rectangle made of the columns `3, 4, 0` and the rows `4, 0, 1`, which crosses the edges of
the fundamental square, contains the `O`s of all its three columns. -/
theorem oMultiplicity_trefoil_across :
    (fun i => oMultiplicity ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩
      (Grid.RectB.chain ⟨3, 1, 4, 2, by decide, by decide⟩) i) = ![1, 0, 0, 1, 1] := by
  decide

/-- That rectangle contains the `X` of the column `3` alone, in row `1`. -/
theorem xMultiplicity_trefoil_across :
    (fun i => xMultiplicity ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩
      (Grid.RectB.chain ⟨3, 1, 4, 2, by decide, by decide⟩) i) = ![0, 0, 0, 1, 0] := by
  decide

/-- On the `3 × 3` diagram with the `O`s in the rows `1, 2, 0` of the three columns, the
multiplicities at the `O`s of a two-chain with nine different coefficients. -/
theorem oMultiplicity_three :
    oMultiplicity (⟨finRotate 3, (finRotate 3)⁻¹, by decide⟩ : Grid.Diagram 3)
      (fun v => 3 * (v.1 : ℕ) + (v.2 : ℕ)) = ![1, 5, 6] := by
  decide

/-- On the `3 × 3` diagram with the `X`s in the rows `2, 0, 1` of the three columns, the
multiplicities at the `X`s of the same two-chain. -/
theorem xMultiplicity_three :
    xMultiplicity (⟨finRotate 3, (finRotate 3)⁻¹, by decide⟩ : Grid.Diagram 3)
      (fun v => 3 * (v.1 : ℕ) + (v.2 : ℕ)) = ![2, 3, 7] := by
  decide

/-- An `O` appears in an embedded rectangle once or not at all. -/
theorem oMultiplicity_rect (G : Grid.Diagram n) (r : Grid.RectB n) (i : Fin n) :
    oMultiplicity G r.chain i = 0 ∨ oMultiplicity G r.chain i = 1 := by
  simp only [oMultiplicity, Grid.RectB.chain]
  split_ifs <;> simp

/-- An `X` appears in an embedded rectangle once or not at all. -/
theorem xMultiplicity_rect (G : Grid.Diagram n) (r : Grid.RectB n) (i : Fin n) :
    xMultiplicity G r.chain i = 0 ∨ xMultiplicity G r.chain i = 1 := by
  simp only [xMultiplicity, Grid.RectB.chain]
  split_ifs <;> simp

/-- The annulus between two neighbouring vertical circles contains one `O`, that of its column. -/
theorem oMultiplicity_column (G : Grid.Diagram n) (c : Fin n) :
    oMultiplicity G (fun s => if s.1 = c then 1 else 0) = Pi.single c 1 := by
  funext i
  simp [oMultiplicity, Pi.single_apply]

/-- The annulus between two neighbouring horizontal circles contains one `O`, that of its row. -/
theorem oMultiplicity_row (G : Grid.Diagram n) (v : Fin n) :
    oMultiplicity G (fun s => if s.2 = v then 1 else 0) = Pi.single (G.O.symm v) 1 := by
  funext i
  simp [oMultiplicity, Pi.single_apply, Equiv.eq_symm_apply]

/-- The annulus between two neighbouring horizontal circles contains one `X`, that of its row. -/
theorem xMultiplicity_row (G : Grid.Diagram n) (v : Fin n) :
    xMultiplicity G (fun s => if s.2 = v then 1 else 0) = Pi.single (G.X.symm v) 1 := by
  funext i
  simp [xMultiplicity, Pi.single_apply, Equiv.eq_symm_apply]

/-- The multiplicity in a composite of two domains is the sum of the two multiplicities. -/
theorem oMultiplicity_add (G : Grid.Diagram n) (p q : Fin n × Fin n → ℤ) (i : Fin n) :
    oMultiplicity G (p + q) i = oMultiplicity G p i + oMultiplicity G q i := rfl

/-- Formula (4) of the source: along an empty rectangle `r` from `x` to `y` the Maslov function
changes by `M(x) - M(y) = 1 - 2 ∑ O_i(r)`. -/
theorem maslov_sub_maslov (G : Grid.Diagram n) (r : Grid.EmptyRectB n) :
    G.maslov r.src - G.maslov r.tgt = 1 - 2 * ∑ i, oMultiplicity G r.rect.chain i := by
  rw [G.maslov_src r]
  simp only [oMultiplicity]
  ring

/-- Along an empty rectangle `r` from `x` to `y` the Alexander function of the component `c`
changes by the sum of the numbers `X_i(r) - O_i(r)` over the columns `i` of `c`. -/
theorem alexander_sub_alexander (G : Grid.Diagram n) (r : Grid.EmptyRectB n) (c : G.Component) :
    G.alexander r.src c - G.alexander r.tgt c =
      ((∑ i ∈ G.columns c,
        (xMultiplicity G r.rect.chain i - oMultiplicity G r.rect.chain i) : ℤ) : ℚ) :=
  G.alexander_src_sub_tgt r c

/-! ### Monomials -/

variable (k : Type*) [CommRing k]

/-- The column `c` of the torus is counted with the variable of its `O`. -/
theorem uMonomial_column (G : Grid.Diagram n) (c : Fin n) :
    uMonomial k G (fun s => if s.1 = c then 1 else 0) = MvPolynomial.X c := by
  rw [uMonomial, oMultiplicity_column, Finset.prod_eq_single c]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The row `v` of the torus is counted with the variable of the `O` in this row. -/
theorem uMonomial_row (G : Grid.Diagram n) (v : Fin n) :
    uMonomial k G (fun s => if s.2 = v then 1 else 0) = MvPolynomial.X (G.O.symm v) := by
  rw [uMonomial, oMultiplicity_row, Finset.prod_eq_single (G.O.symm v)]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The monomial of a composite of two domains without negative multiplicities is the product of
their monomials. -/
theorem uMonomial_add (G : Grid.Diagram n) (p q : Fin n × Fin n → ℤ) (hp : ∀ s, 0 ≤ p s)
    (hq : ∀ s, 0 ≤ q s) : uMonomial k G (p + q) = uMonomial k G p * uMonomial k G q := by
  rw [uMonomial, uMonomial, uMonomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [oMultiplicity_add, Int.toNat_add (show 0 ≤ oMultiplicity G p i from hp _)
    (show 0 ≤ oMultiplicity G q i from hq _), pow_add]

/-- The differential of the grid complex sends a grid state `x` to the sum over the empty
rectangles `r` that start at `x`, each with its sign and the monomial `U_1^{O_1(r)} ⋯ U_n^{O_n(r)}`,
the exponents being those of the blocked grid complexes. -/
theorem gridDifferential_single (G : Grid.Diagram n) (S : Grid.SignAssignment n)
    (x : Perm (Fin n)) :
    G.gridDifferential k S.sign (Finsupp.single x 1) =
        ∑ r ∈ Finset.univ.filter (fun r : Grid.EmptyRectB n => r.src = x),
          Finsupp.single r.tgt ((((S.sign r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
            uMonomial k G r.rect.chain) ∧
      ∀ r : Grid.RectB n, uMonomial k G r.chain =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (G.rectExponent r)) 1 := by
  refine ⟨?_, fun r => ?_⟩
  · rw [G.gridDifferential_sign, Grid.Diagram.differential, Finsupp.linearCombination_single,
      one_smul]
    rfl
  · rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    rfl

end Published3.Grid
