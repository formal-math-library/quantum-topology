/-
The chain complex of a simplicial set with a group action, with twisted coefficients.
-/
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Chains with twisted coefficients

Let a group `G` act on a simplicial set `L` and let `A` be a representation of `G` over a
commutative ring `k`.  The chains of `L` with coefficients in `k` are a complex of
representations of `G`, and tensoring it with `A` over the group ring gives the complex of the
chains of `L` with coefficients twisted by `A`.

## Main definition

* `Published3.twistedChains A L`: the chain complex of `L` with coefficients twisted by `A`.
-/

universe u

open CategoryTheory

noncomputable section

namespace Published3

variable {k G : Type u} [CommRing k] [Group G]

/-- The *chain complex of a simplicial set `L` with an action of a group `G`, with coefficients
twisted by a representation `A`* of `G` over the commutative ring `k`: the complex
`C_*(L) ⊗_{k[G]} A`.  Here `C_n(L)` is the free `k`-module on the `n`-simplices of `L`, with the
alternating sum of the faces as differential.  In the tensor product the class of `g x ⊗ g a`
is the class of `x ⊗ a`, for `g` in `G`, an `n`-simplex `x` and `a` in `A`: its term of degree `n`
is the module of coinvariants of `G` on `A ⊗ C_n(L)`.  For the simplicial set of the singular
simplices of the universal cover of a space `X`, with the deck transformations, this is the
complex whose homology is the homology of `X` with local coefficients in `A`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.111.
See more: Seong, A Torres formula for twisted Reidemeister torsion, arXiv:2412.00080, Definition 2.1;
Friedl, Nagel, Orson and Powell, A survey of the foundations of four-manifold theory in the
topological category, arXiv:1910.07372, Definition A.2
Convention: L is any simplicial set with an action, the singular simplices of the universal cover being the usual case; G acts on the left, the corresponding right action is x g = g⁻¹ x; k is any commutative ring, a standard treatment has k = ℤ. -/
def twistedChains (A : Rep.{u} k G) (L : SimplicialObject (Action (Type u) G)) :
    ChainComplex (ModuleCat.{u} k) ℕ :=
  ((AlgebraicTopology.alternatingFaceMapComplex (Rep.{u} k G)).obj
    (L ⋙ Rep.linearization k G)).coinvariantsTensorObj A

end Published3

end
