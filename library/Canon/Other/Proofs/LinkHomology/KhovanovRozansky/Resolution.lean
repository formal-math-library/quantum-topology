import Canon.Other.Proofs.Knot.Diagram.Basic
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Koszul
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Polynomials
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Factorizations of the resolutions of a link diagram

A resolution of an oriented diagram replaces each crossing by its oriented smoothing or by a wide
edge. The resulting closed graph carries one mark on each edge between crossings and one on each
free circle, and its factorization is one Koszul factorization over the polynomial ring in the
marks. Its homology is finite-dimensional and graded by the quantum degree.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable (D : LinkDiagram)

/-- The marks on a diagram: one on each edge between crossings, named by the slot where the edge
leaves a crossing, and one on each free circle. -/
abbrev Mark : Type :=
  {x : Fin D.numCrossings × Fin 4 // D.isOutgoing x = true} ⊕ Fin D.numFreeCircles

/-- The ring `ℚ[xᵢ]` of polynomials in the marks; each variable has degree `2`. -/
abbrev MarkRing : Type := MvPolynomial (Mark D) ℚ

/-- The mark on the edge at a slot. -/
def markAt (x : Fin D.numCrossings × Fin 4) : Mark D :=
  if h : D.isOutgoing x = true then .inl ⟨x, h⟩
  else .inl ⟨D.edge x, by
    have := D.edge_outgoing x
    simp only [LinkDiagram.isOutgoing] at h ⊢
    rw [this]
    simpa using h⟩

/-- The slot in position `x₁, x₂, x₃, x₄` (top left, top right, bottom right, bottom left) at a
crossing turned so that both strands point up. -/
def cornerSlot (c : Fin D.numCrossings) : Fin 4 → Fin 4 :=
  if D.isPositive c then ![2, 1, 0, 3] else ![3, 2, 1, 0]

/-- The variable of the mark in position `x₁, x₂, x₃, x₄` at a crossing. -/
def cornerVariable (c : Fin D.numCrossings) (k : Fin 4) : MarkRing D :=
  MvPolynomial.X (markAt D (c, cornerSlot D c k))

/-- The rows of the Koszul factorization of a resolution: two for each crossing, then one for
each free circle. -/
abbrev numRows : ℕ := D.numCrossings * 2 + D.numFreeCircles

/-- The `t`-th row of the crossing `c`. -/
def crossingRow (c : Fin D.numCrossings) (t : Fin 2) : Fin (numRows D) :=
  Fin.castAdd _ (finProdFinEquiv (c, t))

variable (n : ℕ) (s : Finset (Fin D.numCrossings))

/-- The first column `a` of the factorization of the resolution whose wide edges are at the
crossings in `s`: `π₁₄, π₂₃` at an oriented smoothing, `u₁, u₂` at a wide edge and `π` at the
mark of a free circle. -/
def resolutionFirst : Fin (numRows D) → MarkRing D :=
  Fin.append
    (fun r =>
      let c := (finProdFinEquiv.symm r).1
      let x := cornerVariable D c
      (if c ∈ s then ![wideEdgeFirst n (x 0) (x 1) (x 2) (x 3),
          wideEdgeSecond n (x 0) (x 1) (x 2) (x 3)]
        else ![arcPolynomial n (x 0) (x 3), arcPolynomial n (x 1) (x 2)])
        (finProdFinEquiv.symm r).2)
    fun f => arcPolynomial n (MvPolynomial.X (.inr f)) (MvPolynomial.X (.inr f))

/-- The second column `b`: `x₁ - x₄, x₂ - x₃` at an oriented smoothing,
`x₁ + x₂ - x₃ - x₄, x₁ x₂ - x₃ x₄` at a wide edge and `0` at a free circle. -/
def resolutionSecond : Fin (numRows D) → MarkRing D :=
  Fin.append
    (fun r =>
      let c := (finProdFinEquiv.symm r).1
      let x := cornerVariable D c
      (if c ∈ s then ![x 0 + x 1 - x 2 - x 3, x 0 * x 1 - x 2 * x 3]
        else ![x 0 - x 3, x 1 - x 2])
        (finProdFinEquiv.symm r).2)
    fun _ => 0

/-- The chains of the factorization of a resolution, one polynomial for each set of rows. -/
abbrev ResolutionChain : Type := Finset (Fin (numRows D)) → MarkRing D

/-- The differential of `C(Γ)`, where `Γ` is the resolution of `D` with wide edges at the
crossings in `s` and oriented smoothings at the others: the tensor product of `C_t` over the
wide edges, of `L^i_j` over the arcs and of the loops.


-/
def resolutionDifferential : ResolutionChain D →ₗ[ℚ] ResolutionChain D :=
  (koszulDifferential (resolutionFirst D n s) (resolutionSecond D s)).restrictScalars ℚ

/-- The degree that a row adds to a basis vector containing it: `n + 1 - deg a`, that is
`1 - n`, or `3 - n` for the second row of a wide edge. -/
def rowDegree : Fin (numRows D) → ℤ :=
  Fin.append
    (fun r => if (finProdFinEquiv.symm r).1 ∈ s ∧ (finProdFinEquiv.symm r).2 = 1
      then 3 - (n : ℤ) else 1 - (n : ℤ))
    fun _ => 1 - (n : ℤ)

/-- The quantum degree of a basis vector of `C(Γ)`: the sum over its rows, lowered by one for
each wide edge. -/
def basisDegree (S : Finset (Fin (numRows D))) : ℤ := (∑ r ∈ S, rowDegree D n s r) - s.card

/-- The chains of parity `p` and quantum degree `j` of `C(Γ)`: a monomial of total degree `e` on
the vector of `S` has parity `|S|` and degree `2 e + deg S`. -/
def resolutionPart (p : ZMod 2) (j : ℤ) : Submodule ℚ (ResolutionChain D) where
  carrier := {f | ∀ S m, (f S).coeff m ≠ 0 →
    (S.card : ZMod 2) = p ∧ 2 * (m.degree : ℤ) + basisDegree D n s S = j}
  zero_mem' S m h := absurd (MvPolynomial.coeff_zero m) h
  add_mem' {f g} hf hg S m h := by
    by_cases h' : (f S).coeff m = 0
    · exact hg S m (by simpa [h'] using h)
    · exact hf S m h'
  smul_mem' c f hf S m h := hf S m fun h' => h (by simp [h'])

/-- The parity `p(Γ)` of a resolution of `D`: with each wide edge replaced by two arcs it is the
oriented smoothing, so it is the parity of the number of Seifert circles, for every resolution.

-/
def resolutionParity : ZMod 2 := D.numSeifertCircles

/-- The number of circles left when the wide edges of a resolution are removed, joining the two
oriented edges at each of their ends: a crossing with a wide edge gets the smoothing against the
orientation, the others the oriented one.

-/
def circlesWithoutWideEdges : ℕ :=
  D.stateCircles (Finset.univ.filter fun c => c ∈ s ↔ D.isPositive c = true)

/-- The cycles of parity `p(Γ)` and degree `j` of the factorization of a resolution. -/
def resolutionCycles (j : ℤ) : Submodule ℚ (ResolutionChain D) :=
  resolutionPart D n s (resolutionParity D) j ⊓ LinearMap.ker (resolutionDifferential D n s)

/-- The boundaries of parity `p(Γ)` and degree `j`; the differential has degree `n + 1`. -/
def resolutionBoundaries (j : ℤ) : Submodule ℚ (ResolutionChain D) :=
  (resolutionPart D n s (resolutionParity D + 1) (j - (n + 1))).map
    (resolutionDifferential D n s)

/-- `H(Γ)` in quantum degree `j`: the cohomology in degree `p(Γ)` of the factorization of the
resolution of `D` with wide edges at the crossings in `s`.


-/
def resolutionHomology (j : ℤ) : Type :=
  resolutionCycles D n s j ⧸
    (resolutionBoundaries D n s j).comap (resolutionCycles D n s j).subtype

instance (j : ℤ) : AddCommGroup (resolutionHomology D n s j) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (j : ℤ) : Module ℚ (resolutionHomology D n s j) :=
  inferInstanceAs (Module ℚ (_ ⧸ _))

end Canon.LinkHomology.KhovanovRozansky
