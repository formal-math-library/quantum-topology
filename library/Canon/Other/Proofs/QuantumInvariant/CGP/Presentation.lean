import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Knot.Tangle.MapColours
import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.CGP.Triple
import Canon.Other.Proofs.QuantumInvariant.ClosedRibbonGraph
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Surgery presentations of triples

A surgery link together with a coloured ribbon graph in its complement in space is drawn by one
closed sliced diagram whose strands are labelled either by a component number of the link or by
a colour. Surgery on the link presents a triple when it carries the graph to that of the triple;
the meridians of the link then receive degrees from the class.

## Main definitions

* `Canon.SurgeryRibbonDiagram`: diagrams of a link and a coloured graph, with `colour`.
* `Canon.SurgeryRibbonDiagram.Presents`: presentation of a triple, with the induced colouring.
* `Canon.SurgeryRibbonDiagram.IsComputable`: computable presentations.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

universe u v

/-- The coupons allowed in a diagram of a link and a coloured graph: those of the graph, whose
ends are all strands of the graph and none of the link. In the diagrams below the family of boxes
is `CouponColour`, so that a box carries a morphism of the category of colours. -/
inductive GraphCoupon (n : ℕ) {κ : Type u}
    (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) :
    List (TangleEnd (Fin n ⊕ κ)) → List (TangleEnd (Fin n ⊕ κ)) → Type (max u v) where
  /-- A coupon of the graph. -/
  | mk {s t : List (TangleEnd κ)} (box : Coupon s t) :
    GraphCoupon n Coupon (s.map (Prod.map Sum.inr id)) (t.map (Prod.map Sum.inr id))

/-- What a coupon of the graph carries, read in the diagram of link and graph. -/
def GraphCoupon.label (n : ℕ) {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} (a : CouponLabel κ Coupon) :
    CouponLabel (Fin n ⊕ κ) (GraphCoupon n Coupon) :=
  ⟨_, _, .mk a.box⟩

variable (r : ℕ) [r.AtLeastTwo]

/-- A diagram of a framed link with numbered components together with a coloured ribbon graph in
its complement: a closed sliced diagram in which a strand carries either the number of a
component of the link or the colour of a strand of the graph, and the strands carrying the
number of one component form that one component.
-/
structure SurgeryRibbonDiagram where
  /-- The number of components of the link. -/
  numSurgery : ℕ
  /-- The diagram. -/
  diagram : SlicedTangle (Fin numSurgery ⊕ UnrolledWeightModule r)
    (GraphCoupon numSurgery (CouponColour (UnrolledWeightModule r)))
    ([] : List ((Fin numSurgery ⊕ UnrolledWeightModule r) × Bool))
    ([] : List ((Fin numSurgery ⊕ UnrolledWeightModule r) × Bool))
  /-- The strands that carry one number draw one closed curve: a component of the link. -/
  isConnected_component : ∀ j : Fin numSurgery,
    IsConnected {p | ∃ v, ((Sum.inl j : Fin numSurgery ⊕ UnrolledWeightModule r), p, v) ∈
      diagram.drawnStrands}

variable {r}

namespace SurgeryRibbonDiagram

variable (D : SurgeryRibbonDiagram r)

/-- Giving the colours `c` to the components does not change the ends of a coupon of the graph. -/
lemma map_elim_map_inr (c : Fin D.numSurgery → UnrolledWeightModule r)
    (s : List (TangleEnd (UnrolledWeightModule r))) :
    (s.map (Prod.map Sum.inr id)).map (Prod.map (Sum.elim c id) id) = s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih, Prod.map]

/-- A coupon of the graph, read after colouring the link. -/
def colourCoupon (c : Fin D.numSurgery → UnrolledWeightModule r)
    {s t : List (TangleEnd (Fin D.numSurgery ⊕ UnrolledWeightModule r))} :
    GraphCoupon D.numSurgery (CouponColour (UnrolledWeightModule r)) s t →
      CouponColour (UnrolledWeightModule r) (s.map (Prod.map (Sum.elim c id) id))
        (t.map (Prod.map (Sum.elim c id) id))
  | .mk box => eqToHom (congrArg (endsObject id) (D.map_elim_map_inr c _)) ≫ box ≫
      eqToHom (congrArg (endsObject id) (D.map_elim_map_inr c _).symm)

/-- The coloured ribbon graph in space obtained by giving component `i` of the link the colour
`c i`.
-/
def colour (c : Fin D.numSurgery → UnrolledWeightModule r) :
    ClosedRibbonGraphDiagram (UnrolledWeightModule r) :=
  D.diagram.mapColours (Sum.elim c id) (D.colourCoupon c)

/-- The closed graph `G` consists of the components of the framed link `L`, each in the colour of
its number, and of the strands and coupons of `T`, read in the colours of the diagram. -/
def IsUnionGraph (L : SpatialFramedLink) (num : Fin L.numComponents ≃ Fin D.numSurgery)
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (G : ClosedEmbeddedRibbonGraph (Fin D.numSurgery ⊕ UnrolledWeightModule r)
      (GraphCoupon D.numSurgery (CouponColour (UnrolledWeightModule r)))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (eL : Fin L.numComponents ⊕ Fin T.numLoops ≃ Fin G.1.numLoops)
    (eE : Fin T.numEdges ≃ Fin G.1.numEdges) (eC : Fin T.numCoupons ≃ Fin G.1.numCoupons),
    (∀ i, G.1.loopColour (eL i) = Sum.map num T.loopColour i) ∧
    (∀ i, G.1.edgeColour (eE i) = Sum.inr (T.edgeColour i)) ∧
    (∀ c, G.1.label (eC c) = GraphCoupon.label D.numSurgery (T.label c)) ∧
    (∀ i t, G.1.loop (eL i) t = Sum.elim (fun i => ⟨L.curve i t, L.framing i t⟩)
      (fun i => T.loop i t) i) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G.1.edge (eE i) t = T.edge i t) ∧
    ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.1.coupon (eC c) p = T.coupon c p

/-- The diagram is one of the framed link `L`, its components numbered by `num`, and the closed
graph `T` in its complement: the two together are isotopic to a graph of which it is a drawing. -/
def Depicts (L : SpatialFramedLink) (num : Fin L.numComponents ≃ Fin D.numSurgery)
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  T.numEnds = 0 ∧ ∃ G G', D.IsUnionGraph L num T G ∧ G.IsIsotopic G' ∧
    Skein.IsDrawing (Skein.RibbonPicture.ofGraph G'.1) D.diagram

/-- The diagram presents the triple, inducing the degrees `g` on the components of the link, with
`L` the link: it is a diagram of `L` with a graph in its complement, up to isotopy, surgery on `L`
with its framing numbers gives the manifold, carrying the graph to that of the triple, and `g` is the value of the class on the meridians of the
components.

-/
def Presents (X : ColouredTriple r)
    (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (L : SpatialFramedLink) : Prop :=
  ∃ (num : Fin L.numComponents ≃ Fin D.numSurgery)
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : SphereThree → X.manifold.carrier)
    (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier),
    D.Depicts L num T ∧ L.toLink.HasTubeFramings τ L.framingNumber ∧
    L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧
    EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) T X.graph ∧
    ∀ (i : Fin L.numComponents) (γ : C(Circle, ↥(L.toLink.image ∪ T.image)ᶜ))
      (γ' : C(Circle, ↥X.graph.imageᶜ)),
      IsMeridianLoop (standardOrientation 3) (L.toLink.image ∪ T.image) (L.curve i) univ γ →
      (∀ w, (γ' w : X.manifold.carrier) = ψ (toSphereThree (γ w))) →
      g (num i) = X.omega (loopHomologyClass γ')

/-- The diagram is a computable presentation of the triple: it presents the triple inducing the
degrees `g`, and either the link is non-empty and no degree is integral, or the link is empty and
a strand of the graph is coloured by a projective module.
-/
def IsComputable (X : ColouredTriple r)
    (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  (∃ L, D.Presents X g L) ∧
    ((D.numSurgery ≠ 0 ∧ ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)) ∨
      (D.numSurgery = 0 ∧ X.HasProjectiveEdge))

end SurgeryRibbonDiagram

end Canon

end
