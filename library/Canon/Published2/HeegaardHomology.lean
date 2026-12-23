/-
The first homology group of a Heegaard diagram.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Published2.Homology.Hurewicz

/-!
# The first homology group of a Heegaard diagram

A Heegaard diagram `(Σ, α, β)` presents a three-manifold `Y`, and `H₁(Y; ℤ)` is the quotient of
`H₁(Σ; ℤ)` by the classes of the `α`- and the `β`-circles.  So `Y` is an integral homology sphere
when these classes span `H₁(Σ; ℤ)`.

## Main definitions

* `Published2.HeegaardHomology.diagramHomology α β`: the group `H₁(Σ; ℤ) / ([αᵢ], [βⱼ])`.
-/

universe u

open AlgebraicTopology FundamentalGroup

namespace Published2.HeegaardHomology

/-- The **first homology group of a Heegaard diagram** `(Σ, α, β)`: the quotient
`H₁(Σ; ℤ) / ([α₁], …, [α_g], [β₁], …, [β_g])` by the subgroup which the homology classes of the
`α`- and the `β`-circles generate.  It is isomorphic to `H₁(Y; ℤ)` for the three-manifold `Y` of the
diagram, and it is trivial when the circles span `H₁(Σ; ℤ)`.

See more: ozsvath-szabo-holomorphic-disks p.11
Convention: the quotient makes sense for any two families of closed curves in any space `Σ`; the class of a closed curve is that of the loop `t ↦ γ (exp (2πit))`, and the direction of a curve does not matter. -/
abbrev diagramHomology {S : Type u} [TopologicalSpace S] {ι κ : Type*} (α : ι → C(Circle, S))
    (β : κ → C(Circle, S)) : Type u :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of S) : ModuleCat ℤ) ⧸ AddSubgroup.closure (Set.range fun k : ι ⊕ κ =>
      (Homology.hurewiczMap (Sum.elim α β k 1)
        (fromPath (.mk (circleLoop (Sum.elim α β k))))).toAdd)

end Published2.HeegaardHomology
