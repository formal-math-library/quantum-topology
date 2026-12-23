import Canon.Topology.Knot.Kontsevich.Wheeling.Basic
import Canon.Topology.Knot.Tangle.MorseBead
import Mathlib.RingTheory.MvPolynomial.Basic


noncomputable section

open JacobiDiagram (HalfEdge)
open scoped TensorProduct
local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace JacobiDiagram
variable (R : Type*) [CommRing R] {X : TangleSkeleton}
open Classical in
def degreePreimage {X' : TangleSkeleton} {Y Y' : Type*}
    (f : (JacobiDiagram X Y →₀ R) →ₗ[R] (JacobiDiagram X' Y' →₀ R)) (z : JacobiSpace R X' Y')
    (n : ℕ) : JacobiDiagram X Y →₀ R :=
  (Function.invFun (fun r => (Submodule.Quotient.mk (f r) : JacobiSpace R X' Y')) z).filter
    (·.degree = n)

def closeArc {Y Y' : Type*} (g : Y → Y') : HalfEdge (.twist 1) Y → HalfEdge 𝕎 Y'
  | .inner v k => .inner v k
  | .leg y n => .leg (g y) n
  | .foot _ t => .foot (.inl ⟨0, Nat.one_pos⟩) t

def enlargedCabling :
    (JacobiDiagram (.twist 0) Unit × ℕ →₀ R) →ₗ[R] (JacobiDiagram (.twist 0) Bool × ℕ →₀ R) :=
  Finsupp.linearCombination R fun p => ∑ f : p.1.legIndices () → Bool,
    Finsupp.mapDomain (·, p.2) (transport R (X' := .twist 0) (Y' := Bool) (fun
      | .inner v k => .inner v k | .foot j t => .foot j t
      | .leg _ n => .leg (if h : n ∈ p.1.legIndices () then f ⟨n, h⟩ else false) n) p.1)

def comb (n : ℕ) : JacobiDiagram (.twist 1) (Option Empty) →₀ R :=
  ofPairing R ((Finset.range n).image (HalfEdge.foot (.inr ⟨0, Nat.one_pos⟩)) ∪
    (Finset.range n).image (HalfEdge.leg none)) fun
    | .foot _ t => .leg none t | .leg _ t => .foot (.inr ⟨0, Nat.one_pos⟩) t | e => e
end JacobiDiagram

abbrev CombWheelAlgebra (R : Type*) [CommRing R] : Type _ := MvPolynomial (Option ℕ) R

namespace CombWheelAlgebra
variable (R : Type*) [CommRing R]
def comul : CombWheelAlgebra R →ₐ[R] CombWheelAlgebra R ⊗[R] CombWheelAlgebra R :=
  MvPolynomial.aeval fun i => MvPolynomial.X i ⊗ₜ 1 + 1 ⊗ₜ MvPolynomial.X i

def antipode : CombWheelAlgebra R →ₐ[R] CombWheelAlgebra R :=
  MvPolynomial.aeval fun i => -MvPolynomial.X i

def toDiagrams : CombWheelAlgebra R →ₗ[R] (JacobiDiagram (.twist 1) (Option Empty) →₀ R) :=
  (MvPolynomial.basisMonomials (Option ℕ) R).constr R fun s =>
    (Finsupp.toMultiset s).toList.foldr (fun i x => i.elim x fun m =>
      JacobiDiagram.juxtapose R (fun j => j.elim Fin.elim0 Fin.elim0) (fun _ => none)
        (fun j => (j, 0)) id (.single (JacobiDiagram.wheel (2 * m + 2)) 1) x)
      (JacobiDiagram.comb R (s none))
end CombWheelAlgebra
