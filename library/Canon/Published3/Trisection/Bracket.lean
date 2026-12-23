/-
Involutory Hopf triplets and the trisection bracket of three systems of curves.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Links3.Trisection.CodeOfCurves
import Canon.Published3.Hopf.Cotrace
import Canon.Published3.Surface.Multicurve

/-!
# The trisection bracket of three systems of curves

A Hopf triplet gives a number to three systems of curves on an oriented surface, the trisection
bracket.  The curves need not form a trisection diagram, and the systems may have different numbers
of curves.  For an involutory triplet the bracket does not depend on the orientations of the curves.

## Main definitions

* `Published3.IsInvolutoryTriplet P Q R`: the pairings `P`, `Q`, `R` make three involutory Hopf
  algebras a Hopf triplet.
* `Published3.IsTrisectionBracket P Q R o α β κ z`: the number `z` is the bracket of the systems
  `α`, `β` and `κ` of curves.
-/

namespace Published3

open scoped Manifold ContDiff

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B] [Ring C]
  [HopfAlgebra k C]

/-- The pairings `P`, `Q` and `R` make the Hopf algebras `A`, `B` and `C` an **involutory Hopf
triplet**: they form a Hopf triplet and the antipode of each of the three algebras is an involution.
The trisection bracket takes from each algebra its cotrace `Published3.cotrace`, which is then a
cointegral.

See more: ccc-4-manifold-invariants p.16 ; ccc-4-manifold-invariants p.9
Convention: the order of the algebras and of the arguments of the pairings is that of `Hopf.IsTriplet`. -/
structure IsInvolutoryTriplet (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) : Prop where
  /-- The pairings form a Hopf triplet. -/
  isTriplet : Hopf.IsTriplet P Q R
  /-- The first algebra is involutory. -/
  isInvolutory_fst : Hopf.IsInvolutory k A
  /-- The second algebra is involutory. -/
  isInvolutory_snd : Hopf.IsInvolutory k B
  /-- The third algebra is involutory. -/
  isInvolutory_trd : Hopf.IsInvolutory k C

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {gA gB gC : ℕ}

/-- The number `z` is the **trisection bracket** of the systems `α`, `β` and `κ` of curves on the
oriented surface `S` for the pairings `P`, `Q` and `R` of three Hopf algebras.  Each system consists
of disjoint embedded circles, and curves of different systems cross transversally, no three in one
point.  Each curve carries the iterated coproduct of the cotrace of the algebra of its system, with
one factor for every crossing on the curve, in the order in which the curve runs through them.  At
each crossing the two factors are paired, after the antipode is applied to the first one if the sign
is `-1`.  The bracket is the scalar that remains.

See more: ccc-4-manifold-invariants p.31 ; ccc-4-manifold-invariants p.52
Convention: the curves are oriented by their parametrisations; a generalisation: the systems need not form a trisection diagram, may have different numbers of curves, and the pairings need not form a triplet; a relation, as there is no bracket when curves touch. -/
def IsTrisectionBracket (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (o : Manifold.Orientation (𝓡 2) S) (α : Fin gA → Circle → S) (β : Fin gB → Circle → S)
    (κ : Fin gC → Circle → S) (z : k) : Prop :=
  IsMulticurve ∞ (𝓡 2) α ∧ IsMulticurve ∞ (𝓡 2) β ∧ IsMulticurve ∞ (𝓡 2) κ ∧
    ∃ (nAB nBC nCA : ℕ)
      (L : HandleCalculus.TripleCode gA gB gC (Fin nAB) (Fin nBC) (Fin nCA)),
      L.IsCodeOf o α β κ ∧ z = L.value P Q R (cotrace k A) (cotrace k B) (cotrace k C)

end Published3
