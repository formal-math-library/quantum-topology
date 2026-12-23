/-
The Spin^c structure of a generator of a balanced diagram.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Sutured.Diagram

/-!
# The `Spin^c` structure of a generator

A generator of a balanced diagram is a point of `T_α ∩ T_β`, an unordered tuple of crossings that
uses every circle once.  Through each crossing runs a trajectory of the gradient-like field from a
zero of index one to a zero of index two.  Changing the field in balls about these trajectories
removes all zeros, and the class of the result is the `Spin^c` structure of the generator.

## Main definitions

* `Sutured.BalancedDiagram.Generator D`: the points of `T_α ∩ T_β`.
* `Sutured.BalancedDiagram.IsGeneratorSpinc D x s`: the structure `s` is `s(x)`.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The symmetric product `Sym^d` of the interior of the surface, which carries the Floer theory.

See more: juhasz-holomorphic-discs-sutured p.10 -/
abbrev SymProduct : Type :=
  SymmetricProductSpace D.Surface D.size

/-- The generators of the diagram: the points of `T_α ∩ T_β` in `Sym^d` of the surface.

See more: juhasz-holomorphic-discs-sutured p.17 -/
abbrev Generator : Type :=
  ↥(HeegaardFloer.torus (Set.range ∘ D.lower) ∩ HeegaardFloer.torus (Set.range ∘ D.upper))

/-- The fields `u` and `w` agree outside the sets `B k`. -/
def AgreeOutside {ι : Sort*} {X : Type*} {F : X → Type*} (u w : ∀ q, F q) (B : ι → Set X) : Prop :=
  ∀ q ∉ ⋃ k, B k, u q = w q

/-- The set `B` is a closed ball of a smooth chart in the interior of `M`. -/
def IsInteriorBall (B : Set M) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, ∃ (c : EuclideanHalfSpace 3) (r : ℝ),
    0 < r ∧ r < c.1 0 ∧ {z | dist z.1 c.1 ≤ r} ⊆ e.target ∧ B = e.symm '' {z | dist z.1 c.1 ≤ r}

/-- The class `s` in `Spin^c(M, γ)` is the structure `s(x)` of the generator `x`: it is the class
of a field without zeros that agrees with the gradient-like field of the diagram outside disjoint
balls in the interior, one around the trajectory through each of the `d` crossings that make up
`x`.

See more: juhasz-holomorphic-discs-sutured p.14
Convention: a relation, with the diagram's own gradient-like field and the regular neighbourhood made of closed chart balls; that every generator has exactly one such s is a fact of the source. -/
def IsGeneratorSpinc (x : D.Generator) (s : γ.Spinc) : Prop :=
  ∃ (p : Fin D.size → D.Surface) (B : Fin D.size → Set M) (c : Fin D.size → ℝ → M),
    SymmetricProductSpace.mk p = (x : D.SymProduct) ∧
      (∀ k, IsInteriorBall (B k)) ∧ Pairwise (fun k l => Disjoint (B k) (B l)) ∧
      (∀ k, IsMIntegralCurve (c k) D.field ∧ c k 0 = D.inclusion (p k) ∧
        closure (range (c k)) ⊆ interior (B k)) ∧
      ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (hv : γ.IsBoundaryCompatible v),
        AgreeOutside v D.field B ∧ SuturedManifold.Spinc.mk γ v hv = s

end Sutured.BalancedDiagram
