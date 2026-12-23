/-
Regular spines of handlebodies and the shift of the degree `d` colourings, after Blanchet,
Costantino, Geer and Patureau-Mirand.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.DGGPR.SpineHandlebody
import Canon.FundamentalGroup.FreeLoop
import Canon.RibbonGraph.Meridian

/-!
# Regular spines of handlebodies

## Main definitions

* `QuantumSl2.parityShift`: the shift `ε` between the weights on the two sides of a vertex
  carrying a new edge coloured by `V₀`.
* `RibbonSpine.IsRegular`: a trivalent spine of a handlebody such that a given class of the
  boundary surface takes no value in `ℤ/2ℤ` on the meridians of its edges.
-/

open AlgebraicTopology CategoryTheory DGGPR RibbonGraphB Set

noncomputable section

/-- The shift `ε`: `0` for odd `r` and `1` for even `r`. -/
def QuantumSl2.parityShift (r : ℕ) : ℤ := if r % 2 = 1 then 0 else 1

namespace RibbonSpine

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

/-- The ribbon graph `G` in the handlebody `H` is an `ω`-regular spine, for a class `ω` in
`H¹(Σ; ℂ/2ℤ)` of the connected boundary surface `Σ` without marked points: it is a spine of `H`,
three edge ends meet at each of its vertices, and no edge gets a value in the subgroup `ℤ/2ℤ` of
`ℂ/2ℤ`.  The value of an edge is that of `ω` on its meridians, read in `Σ`: on a closed curve of
`Σ` that is freely homotopic to a meridian of the edge in the complement of `G`.

See more: bcgp-non-semisimple-tqft p.42
See more: bcgp-non-semisimple-tqft p.43
Convention: the colours of `G` play no role; a vertex is a coupon; `T` is `G` as a ribbon graph of the manifold `H`; a circle without vertices, the spine of a solid torus, is trivalent. -/
def IsRegular {H : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := S) H)
    (ω : singularCohomologyB ℤ S.surface.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  ConnectedSpace S.surface.carrier ∧ S.marks = ∅ ∧ G.IsSpine ∧
    (∀ c, (G.diagram.graph.legs c true).length = 3) ∧
    ∀ (T : InManifold C H.orientation) (e : Set H.carrier) (μ ν : C(Circle, ↥(T.support)ᶜ))
      (γ : C(Circle, S.surface.carrier)), T.figure = G.figure → T.IsMeridian e μ →
      μ.Homotopic ν → (∀ z, (ν z : H.carrier) = H.outEnd (γ z)) →
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop γ) ω ∉
            range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

end RibbonSpine
