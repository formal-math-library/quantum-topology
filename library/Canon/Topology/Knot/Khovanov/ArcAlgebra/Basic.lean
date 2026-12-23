import Canon.Topology.Knot.Khovanov.GradedRing
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Canon.RingTheory.Frobenius.Basic
import Canon.Topology.Covering.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open scoped TensorProduct DirectSum

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A] {n : ℕ}

/-- The summand `_b(Aⁿ)_a = F_A(W(b)a) = A^{⊗k}` of the arc algebra, one tensor factor `A` for each
of the `k` circles of the closed diagram `W(b)a` obtained by gluing `a` and `b`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
abbrev ArcAlgebra.Summand (b a : CrossinglessMatching n) :=
  ⨂[R] _ : Quotient (a.circles b), A

variable (n) in
/-- The arc algebra `Aⁿ = ⊕_{a,b ∈ Bⁿ} _b(Aⁿ)_a` of a commutative Frobenius algebra `A` (`Hⁿ` for
Khovanov's `A = ℤ[X]/(X²)`), as an `R`-module; its product is `ArcAlgebra.mul`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
abbrev ArcAlgebra :=
  ⨁ p : CrossinglessMatching n × CrossinglessMatching n, ArcAlgebra.Summand R A p.1 p.2

namespace ArcAlgebra

open scoped Classical in
/-- The inclusion of the summand `_b(Aⁿ)_a` into `Aⁿ`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def single (b a : CrossinglessMatching n) : Summand R A b a →ₗ[R] ArcAlgebra R A n :=
  DirectSum.lof R _ (fun p : CrossinglessMatching n × CrossinglessMatching n =>
    Summand R A p.1 p.2) (b, a)

/-- The merge map along `f : ι → κ`, `⨂ᵢ xᵢ ↦ ⨂ₖ ∏_{f i = k} xᵢ`: the value of `F_A` on a union of
pairs of pants and cylinders joining the circles `f⁻¹(k)` to the circle `k`. For
`A = DualNumber R` it is `Khovanov.mulAlong` (same body).
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def mergeAlong {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) :
    (⨂[R] _ : ι, A) →ₗ[R] ⨂[R] _ : κ, A :=
  PiTensorProduct.lift <| (MultilinearMap.mkPiAlgebra R ι (⨂[R] _ : κ, A)).compLinearMap fun i =>
    (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i)).toLinearMap

variable {R A}

/-- The components of the contraction surface `Id_{W(c)} S(b) Id_a`: points of `Fin (2n)` joined
by an arc of `a`, `b` or `c`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def contractionComponents (c b a : CrossinglessMatching n) : Setoid (Fin (2 * n)) :=
  Relation.EqvGen.setoid fun i j => a.pair i = j ∨ b.pair i = j ∨ c.pair i = j

/-- The base circle of the component of the contraction surface through (a chosen point of) `x`:
the circle of `W(c)a` through the chosen point of that component.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def outCircle (c b a : CrossinglessMatching n) {s : Setoid (Fin (2 * n))} (x : Quotient s) :
    Quotient (a.circles c) :=
  Quotient.mk _ (Quotient.mk (contractionComponents c b a) x.out).out

/-- The genus `(2 + v/2 - k)/2` of the component `K` of `Id_{W(c)} S(b) Id_a` (inputs `W(c)b` and
`W(b')a`, `b' = b` in use), from `χ(K) = -v/2` with `v` points and `k` boundary circles.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def genus (c b b' a : CrossinglessMatching n) (K : Quotient (contractionComponents c b a)) : ℕ :=
  (2 + Nat.card {i // Quotient.mk _ i = K} / 2 -
    (Nat.card {x : Quotient (b.circles c) // Quotient.mk (contractionComponents c b a) x.out = K} +
      Nat.card
        {x : Quotient (a.circles b') // Quotient.mk (contractionComponents c b a) x.out = K} +
      Nat.card {x : Quotient (a.circles c) // Quotient.mk (contractionComponents c b a) x.out = K}))
    / 2

open scoped Classical in
/-- The element of `_c(Aⁿ)_a` by which the merged inputs are multiplied: on the base circle of each
component the handle `m(Δ 1)` to the genus, and `(Δ 1)` on (base circle, `o`) for each other
output circle `o`, so that the product is comultiplied onto all output circles.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def contractionElement (Δ : A →ₗ[R] A ⊗[R] A) (c b b' a : CrossinglessMatching n) :
    Summand R A c a :=
  ∏ o : Quotient (a.circles c), if outCircle c b a o = o then
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => A) o
        (LinearMap.mul' R A (Δ 1) ^ genus c b b' a (Quotient.mk _ o.out))
    else Algebra.TensorProduct.productMap
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ => A) (outCircle c b a o))
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ => A) o) (Δ 1)

open scoped Classical in
/-- The product `_c(Aⁿ)_b ⊗ _{b'}(Aⁿ)_a → _c(Aⁿ)_a`, `F_A(Id_{W(c)} S(b) Id_a)` (used at `b' = b`):
merge each component's inputs onto its base circle, then multiply by `contractionElement`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def mulSummand (Δ : A →ₗ[R] A ⊗[R] A) (c b b' a : CrossinglessMatching n) :
    Summand R A c b →ₗ[R] Summand R A b' a →ₗ[R] Summand R A c a :=
  ((LinearMap.mul R (Summand R A c a)).compl₁₂
      (mergeAlong R A (outCircle c b a (s := b.circles c)))
      (mergeAlong R A (outCircle c b a (s := a.circles b')))).compr₂
    (LinearMap.mulRight R (contractionElement Δ c b b' a))

open scoped Classical in
/-- The multiplication of `Aⁿ`: `x y = mulSummand x y ∈ _c(Aⁿ)_a` for `x ∈ _c(Aⁿ)_b`,
`y ∈ _b(Aⁿ)_a`, and `x y = 0` for `x ∈ _c(Aⁿ)_b`, `y ∈ _{b'}(Aⁿ)_a` with `b' ≠ b`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def mul (Δ : A →ₗ[R] A ⊗[R] A) : ArcAlgebra R A n →ₗ[R] ArcAlgebra R A n →ₗ[R] ArcAlgebra R A n :=
  DirectSum.toModule R _ _ fun p => LinearMap.flip <| DirectSum.toModule R _ _ fun q =>
    if q.1 = p.2 then ((mulSummand Δ p.1 p.2 q.1 q.2).compr₂ (single R A p.1 q.2)).flip else 0

variable (R A n) in
/-- The unit `1 = Σ_a 1_a` of `Aⁿ`, `1_a = 1 ⊗ ⋯ ⊗ 1 ∈ _a(Aⁿ)_a`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def one : ArcAlgebra R A n := ∑ᶠ a : CrossinglessMatching n, single R A a a 1

open scoped Classical in
/-- The trace `Tr : Aⁿ → R`: `0` on `_b(Aⁿ)_a` for `b ≠ a`, and `ε^{⊗n}` on `_a(Aⁿ)_a ≅ A^{⊗n}`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-def-nondegenerate-symmetric-trace-on-a-n. -/
def trace (ε : A →ₗ[R] R) : ArcAlgebra R A n →ₗ[R] R :=
  DirectSum.toModule R _ R fun p => if p.1 = p.2 then
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R _ R).compLinearMap fun _ => ε) else 0

/-- The pairing `_b(Aⁿ)_a ⊗ _a(Aⁿ)_b → R`, `(x, y) ↦ Tr(x y)`: the restriction of `Tr ∘ m`, equal to
`F_A` of the contraction of `W(b)aW(a)b` to the empty diagram.
See more: Khovanov, A functor-valued invariant of tangles, equation (37), in the proof of
Proposition 32.
Catalogue: qt-con-nondegenerate-bilinear-pairing-between-b-h-n-a-and-a-h-n-b. -/
def pairing (Δ : A →ₗ[R] A ⊗[R] A) (ε : A →ₗ[R] R) (a b : CrossinglessMatching n) :
    Summand R A b a →ₗ[R] Summand R A a b →ₗ[R] R :=
  ((mul Δ).compl₁₂ (single R A b a) (single R A a b)).compr₂ (trace ε)

end ArcAlgebra

/-- The trace `Tr : Hⁿ → ℤ` on Khovanov's ring `Hⁿ` (`A = ℤ[X]/(X²)`): `0` off the diagonal, and
`ε^{⊗n}` on `_a(Hⁿ)_a = A^{⊗n}` with `ε(1) = 0`, `ε(X) = 1`.
See more: Khovanov, A functor-valued invariant of tangles, §6.7, unnumbered.
Catalogue: qt-def-trace-map-tr-on-h-n. -/
def Khovanov.arcRingTrace (n : ℕ) : ArcAlgebra ℤ (DualNumber ℤ) n →ₗ[ℤ] ℤ :=
  ArcAlgebra.trace (Khovanov.counit ℤ)
