/-
The Chekhov–Fock algebra of an ideal triangulation given on the Farey set of a surface.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Skein.QuantumTorus.FractionField
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# The Chekhov–Fock algebra of an ideal triangulation

Let `T` be an ideal triangulation of a surface, with edges indexed by a finite type `ι`, given by
its lift to the Farey set of the surface.  Its adjacency matrix `σ = T.adjacency` is
antisymmetric.  The Chekhov–Fock algebra of `T` over a commutative ring `R` with a unit `q` has
an invertible generator `X i` for every edge and the relations
`X i * X j = q ^ (2 * σ i j) • (X j * X i)`.  It is realised here as the quantum torus of the
lattice `ι → ℤ` of integer weights on the edges with the biadditive form of matrix `σ`, whose
basis vectors are the monomials in the generators in their Weyl ordering.  Over a domain it has
a skew field of fractions, between which the coordinate changes of quantum Teichmüller theory
act.

## Main definitions

* `FareySet.IdealTriangulation.edgeForm`: the biadditive form with matrix `σ`.
* `FareySet.IdealTriangulation.ChekhovFock R q T`: the Chekhov–Fock algebra.
* `FareySet.IdealTriangulation.ChekhovFock.gen q T i`: the generator attached to the edge `i`.
* `FareySet.IdealTriangulation.FractionAlgebra R q T`: the skew field of fractions of the
  Chekhov–Fock algebra.
* `FareySet.IdealTriangulation.fractionGen q T i`: the generator of the edge `i` in the fraction
  algebra.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

noncomputable section

/-- The *edge form* of an ideal triangulation `T` with edges indexed by a finite type `ι`: the
biadditive integer form on weights `a b : ι → ℤ` with matrix `σ = T.adjacency`, that is, the sum
of `σ i j * (a i * b j)` over all pairs of indices.  Its value on the basis weights of two edges
`i` and `j` is `σ i j = a i j - a j i`, where `a i j` is the number of corners of faces in which
the edge `i` comes first counterclockwise and the edge `j` second. -/
def edgeForm (T : IdealTriangulation G p cusp ι) : (ι → ℤ) →+ (ι → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun b => ∑ i, ∑ j, T.adjacency i j * (a i * b j))
      (fun b c => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring))
    (fun a b => by
      ext c
      simp only [Pi.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)

/-- The *Chekhov–Fock algebra* of an ideal triangulation `T` with edges indexed by `ι`, over a
commutative ring `R` with a unit `q`: the quantum torus of the lattice `ι → ℤ` of integer weights
on the edges with the edge form of `T`.  It has a generator `X i = ChekhovFock.gen q T i` for
every edge, boundary edges included; the generators are invertible and satisfy
`X i * X j = q ^ (2 * σ i j) • (X j * X i)` with `σ = T.adjacency`.  The basis vector attached to
a weight `k` is the monomial in the generators with exponents `k`, in its Weyl ordering.

See more: bonahon-wong-quantum-traces p.7 ; bonahon-liu-quantum-teichmuller-representations p.6
Convention: the algebra is presented on Weyl ordered monomials `e k`, `k : ι → ℤ`, with `e k * e l = q ^ (∑ i j, σ i j * k i * l j) • e (k + l)`; the generator of the edge `i` is `e` of the basis weight of `i`. -/
abbrev ChekhovFock (R : Type*) [CommRing R] (q : Rˣ) (T : IdealTriangulation G p cusp ι) : Type _ :=
  Skein.QuantumTorus R q T.edgeForm

/-- The generator `X i` of the Chekhov–Fock algebra of the triangulation `T` attached to the
edge of index `i`: the basis vector of the quantum torus attached to the weight that is `1` on
`i` and `0` on the other edges. -/
def ChekhovFock.gen [DecidableEq ι] {R : Type*} [CommRing R] (q : Rˣ)
    (T : IdealTriangulation G p cusp ι) (i : ι) : T.ChekhovFock R q :=
  Skein.QuantumTorus.e _ _ (Pi.single i 1)

/-- The *fraction algebra* of the Chekhov–Fock algebra of an ideal triangulation `T`, over a
commutative domain `R` with a unit `q`: the skew field of fractions of `T.ChekhovFock R q`.  It is
a division ring and an `R`-algebra; its elements are the non-commutative rational fractions in
the generators `X i = T.fractionGen q i`, subject to
`X i * X j = q ^ (2 * σ i j) • (X j * X i)` with `σ = T.adjacency`.

See more: bonahon-liu-quantum-teichmuller-representations p.18 ; hiatt-quantum-traces p.5 -/
def FractionAlgebra (R : Type*) [CommRing R] [IsDomain R] (q : Rˣ)
    (T : IdealTriangulation G p cusp ι) : Type _ :=
  OreLocalization (nonZeroDivisors (T.ChekhovFock R q)) (T.ChekhovFock R q)
deriving DivisionRing, Algebra R

/-- The generator `X i` attached to the edge of index `i`, as an element of the fraction algebra
of the Chekhov–Fock algebra of the triangulation `T` over a commutative domain `R`: the image of
`ChekhovFock.gen q T i` under the embedding of the algebra into its skew field of fractions.

See more: bonahon-liu-quantum-teichmuller-representations p.18 ; hiatt-quantum-traces p.5 -/
def fractionGen [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
    (T : IdealTriangulation G p cusp ι) (i : ι) : T.FractionAlgebra R q :=
  Skein.QuantumTorus.toFractionField _ _ (ChekhovFock.gen q T i)

end

end IdealTriangulation

end FareySet
