import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic


noncomputable section

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I)

open scoped Classical in
/-- The Cartan matrix of a simple graph: `2` on the diagonal, `-1` at pairs of adjacent vertices
and `0` elsewhere.
See more: khovanov-lauda-i p.5
See more: khovanov-lauda-i p.6 -/
def cartanMatrix : Matrix I I ℤ :=
  Matrix.of fun i j => if i = j then 2 else if G.Adj i j then -1 else 0

/-- The Cartan form of a simple graph with vertex set `I`, finite or not: the bilinear form on the
free abelian group `I →₀ ℤ` whose matrix in the basis of vertices is the Cartan matrix.
See more: khovanov-lauda-i p.5
See more: khovanov-lauda-i p.6 -/
def cartanForm : LinearMap.BilinForm ℤ (I →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun i => Finsupp.linearCombination ℤ fun j => G.cartanMatrix i j

end SimpleGraph

/-- A Cartan datum on the finite set `I`: a symmetric integer-valued bilinear form on the free
abelian group `I →₀ ℤ` such that each basis vector pairs with itself to a positive even integer, and
for `i ≠ j` the quotient `-2 (i · j) / (i · i)` is a natural number.
See more: khovanov-lauda-iii p.6 -/
structure CartanDatum (I : Type*) where
  finite : Finite I
  form : LinearMap.BilinForm ℤ (I →₀ ℤ)
  isSymm : LinearMap.BilinForm.IsSymm form
  exists_form_single_self :
    ∀ i, ∃ k : ℕ, 0 < k ∧ form (Finsupp.single i 1) (Finsupp.single i 1) = 2 * k
  exists_d : ∀ i j, i ≠ j → ∃ n : ℕ,
    -2 * form (Finsupp.single i 1) (Finsupp.single j 1) =
      n * form (Finsupp.single i 1) (Finsupp.single i 1)

namespace CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The value `i · j` of the form of a Cartan datum on two basis vectors. -/
def pairing (i j : I) : ℤ := D.form (Finsupp.single i 1) (Finsupp.single j 1)

/-- The Cartan matrix of a Cartan datum, with entries `2 (i · j) / (i · i)`; the quotient is
exact. -/
def cartanMatrix : Matrix I I ℤ := Matrix.of fun i j => 2 * D.pairing i j / D.pairing i i

/-- The natural number `d_{ij} = -2 (i · j) / (i · i)` attached to two distinct elements `i ≠ j`
of a Cartan datum.
See more: khovanov-lauda-iii p.6
Convention: on the diagonal, where the source defines no `d_{ii}`, the value is `0`. -/
def d (i j : I) : ℕ := (-D.cartanMatrix i j).toNat

end CartanDatum

namespace QuantumGroup

variable {I : Type*}

def dividedPowerFactorial {R : Type*} [CommRing R] (q : Rˣ) (w : List (I × ℕ+)) : R :=
  (w.map fun p => balancedFactorial q p.2).prod

def dividedPowerExpand (w : List (I × ℕ+)) : List I :=
  w.flatMap fun p => List.replicate p.2 p.1

end QuantumGroup

end
