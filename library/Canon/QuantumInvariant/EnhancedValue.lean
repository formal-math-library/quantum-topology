/-
The quantum invariant of a link for a semisimple Lie algebra and an irreducible representation,
through the enhanced Yang–Baxter operator of the quantum group.
-/
import Canon.Braid.Closure
import Canon.QuantumInvariant.LinkValue
import Canon.YangBaxter.Invariant

/-!
# The quantum `(g, V)` invariant of a link

Let `g` be a semisimple complex Lie algebra, given by a Cartan datum `C` of finite type, and `V`
its irreducible representation of highest weight `wt`. The representation deforms to a module
of the quantum group `U_q(g)`, and the quantum group gives an enhanced Yang–Baxter operator
`(R, μ, a, b)` on `V`: `R` is the braiding of the module with itself, the action of the universal
`R`-matrix followed by the flip; `μ` is the action of the group-like element of the quantum
trace; `b = 1`; and `a` is the scalar by which the partial trace of `R (id ⊗ μ)` acts. The
quantum `(g, V)` invariant of an oriented link is the invariant `T_{R, μ, a, b}` that Turaev
attaches to this operator: the value `a ^ (-w(β)) b ^ (-n) Tr (Φ(β) μ^{⊗ n})` on any braid `β`
whose closure is the link.

As in `Canon.QuantumInvariant.LinkValue`, the quantum group has the parameter `v = s ^ D`, where
`D` is the determinant of the Cartan matrix and `s` is a unit of `ℂ` that is not a root of
unity, a module is given by matrices, and the invariant is given as a relation between links
and numbers.

## Main definitions

* `QuantumInvariant.IsEnhancedValue C s wt L x`: the complex number `x` is the value of the
  quantum `(g, V)` invariant of the oriented link `L` in `ℝ³`.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

/-- The complex number `x` is the value of the quantum `(g, V)` invariant of the oriented link
`L` in `ℝ³`: here `g` is the semisimple complex Lie algebra of the Cartan datum `C` of finite
type, `V` is its irreducible representation of highest weight `wt`, deformed to a module of the
quantum group `U_q(g)` with parameter `v = s ^ D`, and the unit `s` of `ℂ` is not a root of
unity. Further:

* `ρ` is the module `V`, given by matrices of a size `N ≠ 0`: an irreducible module of highest
  weight `wt` (`IsLinkValue.IsHighestWeightSum` with the single colour `wt`), and `w₀` is a
  reduced word of the longest element of the Weyl group;
* `E = (R, μ, a, b)` is an enhanced Yang–Baxter operator on `ℂ^N`; the matrix of `R` in the
  basis `e_i ⊗ e_j` is the braiding `braiding C s ρ ρ w₀` of the module with itself, which is
  the action of the universal `R`-matrix followed by the flip; the matrix of `μ` is the matrix
  of the group-like element `K_{-2ρ}` on the module; and `b = 1`, so that `a` is the number with
  `Tr₂ (R (id ⊗ μ)) = a • id`;
* `L` is a closure of a braid `β` on some number `n` of strands, and
  `x = T_{R, μ, a, b} (β) = a ^ (-w(β)) b ^ (-n) Tr (Φ(β) μ^{⊗ n})` is the invariant of `β` for
  the operator `E`, where `w(β)` is the exponent sum of `β` and `Φ` the representation of the
  braid group on the `n`-th tensor power given by `R`.

Every link has exactly one value when `wt` is dominant, and no value otherwise, nor when `C` is
not of finite type or `s` is a root of unity: the value does not depend on the module, on the
word `w₀` or on the braid.

Convention: a relation, not a function; μ acts as K_{-2ρ}, which is the K_{2δ} of the source in the conventions of `QuantumGroup.Uq`, where ΔE_i = E_i ⊗ 1 + K_i ⊗ E_i; s stands for q^(1/(2D)), D the determinant of the Cartan matrix, so that v = s^D and q = v²; links are oriented links in ℝ³.
See more: murakami-intro-volume-conjecture p.8
See more: cdm-vassiliev-book p.51 -/
def IsEnhancedValue {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : ℂˣ)
    (wt : I → ℤ) {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (x : ℂ) : Prop :=
  C.IsFiniteType ∧ ¬ IsOfFinOrder s ∧
    ∃ (N : ℕ) (ρ : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ)
      (w₀ : List I) (E : YangBaxter.EnhancedYangBaxterOperator (Fin N → ℂ)) (n : ℕ)
      (β : Braid.BraidGroup n),
      N ≠ 0 ∧ IsLinkValue.IsHighestWeightSum C s ρ (fun _ => wt) ∧ C.IsLongestWord w₀ ∧
        LinearMap.toMatrix ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
            ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) E.R.toLinearMap =
          braiding C s ρ ρ w₀ ∧
        LinearMap.toMatrix' E.μ.toLinearMap =
          ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) ∧
        E.b = 1 ∧ Braid.IsClosure β L ∧ x = E.invariant β

end QuantumInvariant
