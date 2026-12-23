import Canon.Topology.MilnorJoin

/-!
# The Borel construction and homotopy fixed points as sections

For a topological group `G` acting continuously on a space `X`, the Borel construction
`EG ×_G X` is the orbit space of the diagonal action of `G` on `EG × X`, where `EG` is Milnor's
infinite join of `G`. It maps to the classifying space `BG = EG / G`, with fibre `X` over the
base point. A homotopy fixed point of the action is a section of this map.

## Main definitions

* `MulAction.borelSpace G X`: the orbit space `EG ×_G X`, with the quotient topology, an object
  of `TopCat`; `MulAction.BorelConstruction.mk`, the class of a pair, and
  `MulAction.BorelConstruction.proj`, the projection to `BG`.
* `MulAction.HomotopyFixedPoint G X`: the sections of the projection `EG ×_G X → BG`.
-/

universe u v

namespace MulAction

/-- The relation on `EG × X` whose classes are the orbits of the diagonal action of `G`: a pair
`(e, x)` is related to its translates `(g • e, g • x)`. -/
def BorelConstruction.Rel (G : Type u) (X : Type v) [Group G] [MulAction G X]
    (p q : MilnorJoin.Point G × X) : Prop :=
  ∃ g : G, q = (g • p.1, g • p.2)

/-- The Borel construction, or homotopy orbit space, `EG ×_G X` of an action of a topological
group `G` on a space `X`, as a space: the orbit space of the diagonal action
`g • (e, x) = (g • e, g • x)` on the product of Milnor's infinite join `EG` with `X`, with the
quotient topology of the product topology.

See more: standard textbooks
Convention: `G` acts on both factors from the left, so the classes are those of `(e, x) ~ (g • e, g • x)`; `EG` is Milnor's infinite join; `G` and `X` may be any spaces with an action, continuous or not. -/
def borelSpace (G : Type u) (X : Type v) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] : TopCat.{max u v} :=
  TopCat.of (Quot (BorelConstruction.Rel G X))

/-- The class `[e, x]` in `EG ×_G X` of a pair. -/
def BorelConstruction.mk {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] (e : MilnorJoin.Point G) (x : X) : borelSpace G X :=
  Quot.mk _ (e, x)

/-- The projection `EG ×_G X → BG` of the Borel construction onto the orbit space of `EG`,
sending the class of `(e, x)` to the class of `e`. -/
noncomputable def BorelConstruction.proj {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] : borelSpace G X → MilnorJoin.Base G :=
  Quot.lift (fun p => MilnorJoin.proj G p.1) fun p q h => by
    obtain ⟨g, rfl⟩ := h
    exact Quotient.sound ⟨g⁻¹, inv_smul_smul g p.1⟩

/-- A homotopy fixed point of a continuous action of a topological group `G` on a space `X`: a
section of the projection `p : EG ×_G X → BG` of the Borel construction, that is, a continuous
map `s : BG → EG ×_G X` with `p ∘ s = id`.

See more: brochier-jordan-snyder-dualizability p.12
Convention: an action BG → BAut(X) is taken in its strict form, a continuous action of G on the space X (every action is one, up to an equivalence of X), whose classified fibration is the Borel construction EG ×_G X that the source names; EG is Milnor's infinite join of G, BG its orbit space. -/
structure HomotopyFixedPoint (G : Type u) (X : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] where
  /-- The section `s : BG → EG ×_G X`. -/
  toFun : C(MilnorJoin.Base G, borelSpace G X)
  /-- The section property `p ∘ s = id`. -/
  proj_toFun : ∀ b, BorelConstruction.proj (toFun b) = b

end MulAction
