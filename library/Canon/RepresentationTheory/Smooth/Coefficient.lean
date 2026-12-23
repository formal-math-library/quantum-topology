import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs

universe u

namespace Matrix.GeneralLinearGroup

variable (n : Type*) [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The principal congruence subgroup of level `I`: the matrices `g ∈ GL_n(R)` with
`g ≡ 1 mod I`, i.e. the kernel of reduction `GL_n(R) → GL_n(R/I)`. For a non-archimedean local
field `F` with ring of integers `𝒪` and maximal ideal `𝔪`, `K_N = congruenceSubgroup n (𝔪 ^ N)`
(`N > 0`); these form a base of neighbourhoods of `1` in `GL_n(F)`.
See more: frenkel-langlands-loop-groups, §1.1.2, unnumbered.
Catalogue: rt-def-congruence-subgroup. -/
def congruenceSubgroup (I : Ideal R) : Subgroup (GL n R) :=
  (map (Ideal.Quotient.mk I)).ker

end Matrix.GeneralLinearGroup

namespace CategoryTheory.Functor

/-- The congruence subgroup of level `I` of a group-valued functor of points `G` (an affine group
scheme over a base, restricted to commutative rings): the kernel of `G(R) → G(R/I)` induced by
the quotient map. For `G = GL_n` it is `Matrix.GeneralLinearGroup.congruenceSubgroup n I`; with
`R = 𝒪_x`, `I = 𝔪_x^m` it is Ginzburg's `L^m`, and with `R = A[[t]]`, `I = (t^m)` Zhu's `L⁺G(m)`.
See more: frenkel-langlands-loop-groups, §1.1.2, unnumbered.
Catalogue: rt-def-congruence-subgroup. -/
def congruenceSubgroup (G : CommRingCat.{u} ⥤ GrpCat.{u}) (R : CommRingCat.{u}) (I : Ideal R) :
    Subgroup (G.obj R) :=
  (G.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).hom.ker

end CategoryTheory.Functor

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The convolution action `f ⋆ v = ∫_G f(h) π(h) v dh` of the Hecke algebra `H(G, K)` on the
`K`-invariant vectors of `π`, for the Haar measure normalised by `vol(K) = 1`. For `f` right
`K`-invariant and `v ∈ V^K` the integrand `h ↦ f(h) π(h) v` is constant on each coset `hK`, so
the integral is `Σ_{hK ∈ G/K} f(h) π(h) v` (cosets represented by `Quotient.out`); for `f`
compactly supported and `K` open the sum is finite (an infinite sum is read as `0`). The
representatives matter only outside these hypotheses. The source's `f(g h⁻¹)` has a free `g`;
`f(h)` is the reading for which `(f₁ ⋆ f₂) ⋆ v = f₁ ⋆ (f₂ ⋆ v)` with `(10.2-1)`.
See more: frenkel-langlands-loop-groups, §10.2.1, unnumbered, formula (10.2-2).
Catalogue: rt-con-convolution-action-h-k-space-k-invariant-vectors. -/
noncomputable def heckeAct (ρ : Representation k G V) (K : Subgroup G) (f : G → k) (v : V) : V :=
  ∑ᶠ y : G ⧸ K, f y.out • ρ y.out v

end Representation

namespace LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The trace of a finite-rank endomorphism `T` (`T.HasFiniteRange`): the trace of `T` restricted
to its range `T(V)`, which `T` maps into itself. On finite-dimensional `V` this is
`LinearMap.trace k V T`; unlike `LinearMap.trace` it does not vanish on infinite-dimensional `V`.
It is `0` when the range is infinite-dimensional (not a finite-rank operator).
See more: laumon-1987-fourier-weil, p. 181-182, prose (introducing f_u before the Godement-Jacquet
zeta integral).
Catalogue: rt-def-matrix-coefficient-admissible-representation. -/
noncomputable def finiteRankTrace (T : V →ₗ[k] V) : k :=
  LinearMap.trace k (LinearMap.range T) (T.restrict fun x _ => LinearMap.mem_range_self T x)

end LinearMap

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- The coefficient `f_u(g) = Tr(u ∘ π(g))` of a representation `π` attached to a finite-rank
endomorphism `u ∈ End_f(V)` (`u.HasFiniteRange`), the trace being `LinearMap.finiteRankTrace`.
For `u = v ⊗ λ` it is the matrix coefficient `g ↦ λ(π(g) v)`. The source takes `π` admissible
irreducible over `Q_ℓ`; the formula needs neither hypothesis, nor `Q_ℓ`.
See more: laumon-1987-fourier-weil, p. 181-182, prose (introducing f_u before the Godement-Jacquet
zeta integral).
Catalogue: rt-def-matrix-coefficient-admissible-representation. -/
noncomputable def coefficient (ρ : Representation k G V) (u : Module.End k V) (g : G) : k :=
  (u ∘ₗ ρ g).finiteRankTrace

end Representation
