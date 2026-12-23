import Canon.Topology.Knot.Grid.Grading
import Canon.Topology.Knot.Grid.AlexanderGrading
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace Grid

variable {n : ℕ} (G : GridDiagram n)

def oCount (i : Fin n) (r : Rectangle n) : ℕ :=
  if (i, G.O i) ∈ r.squares then 1 else 0

noncomputable def weightedRectSum (k : Type*) [CommRing k]
    (w : ∀ x y : Equiv.Perm (Fin n), EmptyRect x y → k) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  Finsupp.linearCombination (MvPolynomial (Fin n) k) (fun x => ∑ y : Equiv.Perm (Fin n),
    ∑ᶠ r : EmptyRect x y, Finsupp.single y
      (MvPolynomial.C (w x y r) * ∏ i : Fin n, MvPolynomial.X i ^ oCount G i r.1))

abbrev GridModule {n : ℕ} (_ : GridDiagram n) : Type :=
  Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)

noncomputable def gridBoundary :
    GridModule G →ₗ[MvPolynomial (Fin n) (ZMod 2)] GridModule G :=
  weightedRectSum G (ZMod 2) (fun _ _ _ => 1)

/-- The Maslov degree `M(x) - 2 ∑ᵢ mᵢ` of the element `U₁^{m₁} ⋯ U_n^{m_n} · x` of the grid complex,
for a grid state `x` and exponents `m`. Here `M(x) = J(x - O, x - O) + 1` is the Maslov grading
of the state, written out as `I(x, x) - I(x, O) - I(O, x) + I(O, O) + 1`: the number
`I(A, B) = Grid.countI A B` counts the pairs of a point of `A` and a point of `B` such that both
coordinates of the first are strictly smaller, `x` stands for the points `Grid.statePoints x` of
the state in the fundamental square, which have integer coordinates, and `O` for the centres
`Grid.oPoints G` of the cells marked `O`, whose coordinates are half-integers. -/
def monomialMaslov (m : Fin n →₀ ℕ) (x : Equiv.Perm (Fin n)) : ℤ :=
  (countI (statePoints x) (statePoints x) : ℤ) - (countI (statePoints x) (oPoints G) : ℤ) -
    (countI (oPoints G) (statePoints x) : ℤ) + (countI (oPoints G) (oPoints G) : ℤ) + 1 -
    2 * ∑ i : Fin n, (m i : ℤ)

def monomialLevel (m : Fin n →₀ ℕ) (x : Equiv.Perm (Fin n)) :
    {k : G.Component // ∃ c : Fin n, G.componentOf c = k} → ℚ :=
  G.alexanderGrading x - ∑ i : Fin n, (m i : ℚ) • Pi.single ⟨G.componentOf i, i, rfl⟩ (1 : ℚ)

noncomputable def gridMaslovPiece (d : ℤ) : Submodule (ZMod 2) (GridModule G) :=
  Submodule.span (ZMod 2)
    {c | ∃ m x, monomialMaslov G m x = d ∧ c = Finsupp.single x (MvPolynomial.monomial m 1)}

noncomputable def gridFiltration (s : {k : G.Component // ∃ c : Fin n, G.componentOf c = k} → ℚ) :
    Submodule (MvPolynomial (Fin n) (ZMod 2)) (GridModule G) :=
  Submodule.span (MvPolynomial (Fin n) (ZMod 2))
    {c | ∃ m x, monomialLevel G m x ≤ s ∧ c = Finsupp.single x (MvPolynomial.monomial m 1)}

end Grid
