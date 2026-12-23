/-
The quantum affine algebra in the presentation of Drinfeld and Jimbo, with a square root of its
central element.
-/
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.QuantumAffine
import Canon.QuantumGroup.QuantumAffine.ExtendedDatum
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The quantum affine algebra of Drinfeld and Jimbo

Let `C` be the Cartan datum of a simple Lie algebra `𝔤` on the index set `I`, and `q` a nonzero
complex number.  The quantum affine algebra `U_q(ĝ)'` is the quantum group of the extended Cartan
matrix of `𝔤`, on the nodes `Î = I ⊔ {0}`.  For the null root `δ = ∑ a_i α_i` its element
`k_δ = ∏ k_i ^ a_i` is central.  The algebra `QuantumGroup.QuantumAffine C q` of Drinfeld's new
realisation contains a square root `c^{1/2}` of this element; so a central square root `t` of
`k_δ` is adjoined here.

## Main definitions

* `Affine`: the algebra `U_q(ĝ)'`.
* `CentralSqrt`: an algebra with a central square root of one of its elements adjoined.
* `AffineSqrt`: the algebra `U_q(ĝ)'` with the square root `t` of `k_δ`; its generators are
  `AffineSqrt.x`, `AffineSqrt.k` and `AffineSqrt.t`.
* `AgreeOnCommonGenerators`: a map from `QuantumGroup.QuantumAffine C q` and a map from
  `AffineSqrt hC q` agree on the generators that the two algebras have in common.
-/

noncomputable section

namespace ComparisonTheorems.DrinfeldJimbo

open QuantumGroup LaurentPolynomial

/-- The relation `T ^ 2 = z` on the Laurent polynomials over `A`, whose variable `T` is central. -/
def SqrtRel {A : Type*} [Ring A] (z : A) (f g : A[T;T⁻¹]) : Prop :=
  f = T 2 ∧ g = C z

/-- The algebra `A` with a central invertible element `t` adjoined subject to `t ^ 2 = z`: the
quotient of the Laurent polynomials over `A`, whose variable `T` is central, by `T ^ 2 = z`. -/
def CentralSqrt {A : Type*} [Ring A] (z : A) : Type _ :=
  RingQuot (SqrtRel z)
deriving Ring

namespace CentralSqrt

variable {A : Type*} [Ring A] [Algebra ℂ A] (z : A)

instance : Algebra ℂ (CentralSqrt z) :=
  inferInstanceAs (Algebra ℂ (RingQuot (SqrtRel z)))

/-- The map from `A`. -/
def of : A →ₐ[ℂ] CentralSqrt z :=
  (RingQuot.mkAlgHom ℂ (SqrtRel z)).comp AddMonoidAlgebra.singleZeroAlgHom

/-- The power `t ^ n` of the adjoined element, `n` an integer. -/
def t (n : ℤ) : CentralSqrt z :=
  RingQuot.mkAlgHom ℂ (SqrtRel z) (T n)

end CentralSqrt

variable {I : Type} [Fintype I] {C : CartanDatum I} (hC : C.IsSimple) (q : ℂˣ)

/-- The quantum affine algebra `U_q(ĝ)'`: the quantum group of the extended Cartan datum.  It is the
complex algebra on the generators `x_i^± = E_i, F_i` and `k_i^{±1}`, for `i ∈ Î`, with the relations
of Drinfeld and Jimbo.

See more: chari-a-n-pressley-quantum-affine-algebras p.7
Convention: this is the algebra, and the Hopf structure of the source is that of Uq (Uq.hopfAlgebra); any nonzero q is allowed; where q_i ^ 2 = 1, which the source excludes, the inverse of q_i - q_i⁻¹ in the relations is 0. -/
abbrev Affine : Type :=
  Uq ℂ q (RootDatum.rootLattice (extendedDatum hC))

/-- The quantum affine algebra `U_q(ĝ)'` with a central invertible element `t` adjoined subject to
`t ^ 2 = k_δ`, for the null root `δ = ∑ a_i α_i` and `k_δ = ∏ k_i ^ a_i`.

See more: standard notion (J. Beck, Braid group action and quantum affine algebras, where the central element has a square root) -/
abbrev AffineSqrt : Type :=
  CentralSqrt (A := Affine hC q) (Uq.K ℂ _ _ (nullRoot C))

/-- The ring structure, named for the search of instances. -/
instance : Ring (AffineSqrt hC q) :=
  inferInstance

/-- The algebra structure, named for the search of instances. -/
instance : Algebra ℂ (AffineSqrt hC q) :=
  inferInstance

namespace AffineSqrt

/-- The generator `x_i^±` of the quantum affine algebra, for a node `i ∈ Î` and a sign `s`.

See more: chari-a-n-pressley-quantum-affine-algebras p.7
See more: chari-a-n-pressley-quantum-affine-algebras p.6
Convention: the generator is read in the algebra with the square root of k_δ, which contains the quantum affine algebra. -/
def x (s : ℤˣ) (i : Option I) : AffineSqrt hC q :=
  CentralSqrt.of _ (if s = 1 then Uq.E ℂ _ _ i else Uq.F ℂ _ _ i)

/-- The generator `k_i^{±1}` of the quantum affine algebra, for a node `i ∈ Î` and a sign `s`. -/
def k (s : ℤˣ) (i : Option I) : AffineSqrt hC q :=
  CentralSqrt.of _ (Uq.K ℂ _ _ (Finsupp.single i (s : ℤ)))

/-- The adjoined square root `t` of `k_δ`, for `s = 1`, and its inverse, for `s = -1`. -/
def t (s : ℤˣ) : AffineSqrt hC q :=
  CentralSqrt.t _ s

end AffineSqrt

variable {hC q} in
/-- Let `φ` and `ψ` be maps to a complex algebra `B`, from the algebra of Drinfeld's new realisation
and from the quantum affine algebra with the square root `t` of `k_δ`.  They agree on the generators
that the two algebras have in common: `φ` takes `k_i^{±1}`, `x^±_{i,0}`, for `i ∈ I`, and `c^{±1/2}`
to the images under `ψ` of `k_i^{±1}`, `x_i^±` and `t^{±1}`.

See more: standard textbooks -/
structure AgreeOnCommonGenerators {B : Type*} [Ring B] [Algebra ℂ B]
    (φ : QuantumAffine C q →ₐ[ℂ] B) (ψ : AffineSqrt hC q →ₐ[ℂ] B) : Prop where
  /-- The images of `k_i^{±1}`. -/
  map_k (s : ℤˣ) (i : I) : φ (QuantumAffine.k C q s i) = ψ (AffineSqrt.k hC q s (some i))
  /-- The images of `x^±_{i,0}`. -/
  map_x (s : ℤˣ) (i : I) : φ (QuantumAffine.x C q s i 0) = ψ (AffineSqrt.x hC q s (some i))
  /-- The images of `c^{±1/2}`. -/
  map_cHalf (s : ℤˣ) : φ (QuantumAffine.cHalf C q s) = ψ (AffineSqrt.t hC q s)

end ComparisonTheorems.DrinfeldJimbo
