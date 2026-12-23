/-
The class that an orientation induces on the boundary of a codimension zero subset.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation

/-!
# The boundary orientation in singular homology

Let `M` be an oriented manifold of dimension `n + 1` and `U ⊆ M` a compact subset which, with its
subspace topology, is a manifold of the same dimension, with boundary `S`.  By invariance of domain
the orientation of `M` restricts to `U ∖ S` and so gives a fundamental class
`[U] ∈ H_{n+1}(U, S)`.  The orientation that it induces on the closed manifold `S` is the one with
fundamental class `∂[U]`, for the connecting map `∂ : H_{n+1}(U, S) → H_n(S)` of the pair.  For
`U = M` compact this is the orientation of `∂M`.  Two such subsets which meet in their common
boundary from opposite sides induce opposite classes on it.

## Main definitions

* `TopManifold.IsBoundaryClass o U S s`: the class `s` of `H_n(S)` is the one induced on the
  boundary `S` of `U` by the orientation `o`.
-/

open AlgebraicTopology CategoryTheory Set

universe u

namespace TopManifold

/-- The class `s` of `H_n(S) = H_n(S, ∅)` is the **boundary class** of the subset `U` of the
oriented manifold `M` of dimension `n + 1`: the set `U` is compact and is, with its subspace
topology, a manifold of dimension `n + 1`, the set `S` is its boundary `∂U`, and `s` is the image
under the connecting map `H_{n+1}(U, ∂U) → H_n(∂U)` of a class which restricts at every point `x`
of `U ∖ ∂U` to the local orientation `μ_x` of `M`, compared in `H_{n+1}(M, M ∖ {x})` by the maps
induced by inclusions; such points lie in the interior of `M` by invariance of domain.  So `s` is
the fundamental class of `∂U` for the orientation induced on it as the boundary of `U`; with
`U = M` it is that of `∂M`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.173.
See more: fnop-foundations-four-manifolds p.145; Friedl, Algebraic Topology I–VI (lecture notes),
Proposition 87.27(1); May, A Concise Course in Algebraic Topology; Michel–Weber, Michel Kervaire
work on knots in higher dimensions, arXiv:1409.0704, 10.1
Convention: an orientation is a fundamental class and the boundary is oriented by ∂[U] = [∂U], ∂ the connecting map of singular homology, with no sign; integer coefficients; the manifold is taken inside an oriented M, whose orientation it inherits, the source's case being U = M. -/
def IsBoundaryClass {n : ℕ} {M : Type u} [TopologicalSpace M] (o : Orientation (n + 1) M)
    (U S : Set M) (s : relativeHomology ℤ S ∅ (empty_subset S) n) : Prop :=
  IsCompact U ∧ IsTopologicalManifold (n + 1) U ∧ Subtype.val '' boundary (n + 1) U = S ∧
    ∃ (h : S ⊆ U) (z : relativeHomology ℤ U S h (n + 1)),
    (relativeHomology.fromAbsolute ℤ S ∅ (empty_subset S) n).hom
        ((relativeHomology.boundary ℤ U S h n).hom z) = s ∧
      ∀ (x : ↥(manifoldInterior (n + 1) M)) (_ : (x : M) ∈ U) (hxS : (x : M) ∉ S),
        (relativeHomology.map ℤ (ContinuousMap.id M) h (subset_univ ({(x : M)}ᶜ : Set M))
          (mapsTo_univ _ _) (fun _ hy hyx => hxS (mem_singleton_iff.1 hyx ▸ hy)) (n + 1)).hom z =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior (n + 1) M), M))
          (subset_univ ({x}ᶜ : Set ↥(manifoldInterior (n + 1) M)))
          (subset_univ ({(x : M)}ᶜ : Set M))
          (mapsTo_univ _ _) (fun _ hy hyx => hy (Subtype.ext hyx)) (n + 1)).hom (o.toFun x).val

end TopManifold
