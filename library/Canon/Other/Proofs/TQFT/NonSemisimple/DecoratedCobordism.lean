import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface
import Canon.Other.Proofs.TQFT.Weighted.WeightedBordism

/-!
# Decorated cobordisms of the non-semisimple topological field theory

A decorated cobordism between decorated surfaces is a weighted bordism with a coloured ribbon
graph that ends at the marked points and a class in the first cohomology of the complement of
the graph relative to the base points, which restricts to the classes of the two surfaces and
gives the degrees of the colours. Every component that misses the incoming surface must be
admissible.

## Main definitions

* `Canon.DecoratedCobordism S T`;
* `Canon.DecoratedCobordism.IsDiffeomorphic`: diffeomorphisms of decorated cobordisms.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The parametrisation of the incoming boundary. -/
def inFace (x : X.carrier) : W.carrier := W.inCollar (x, 0)

/-- The parametrisation of the outgoing boundary. -/
def outFace (y : Y.carrier) : W.carrier := W.outCollar (y, 0)

lemma continuous_inFace : Continuous W.inFace :=
  W.isOpenEmbedding_inCollar.continuous.comp (continuous_id.prodMk continuous_const)

lemma continuous_outFace : Continuous W.outFace :=
  W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const)

lemma injective_inFace : Function.Injective W.inFace := fun _ _ h ↦
  congrArg Prod.fst (W.isOpenEmbedding_inCollar.injective h)

lemma injective_outFace : Function.Injective W.outFace := fun _ _ h ↦
  congrArg Prod.fst (W.isOpenEmbedding_outCollar.injective h)

lemma inFace_ne_outFace (x : X.carrier) (y : Y.carrier) : W.inFace x ≠ W.outFace y := fun h ↦
  disjoint_left.1 W.disjoint_collars ⟨_, rfl⟩ ⟨_, h.symm⟩

lemma inFace_mem_boundary (x : X.carrier) :
    W.inFace x ∈ (collarModel d).boundary W.carrier :=
  W.boundary_eq ▸ Or.inl ⟨(x, 0), rfl, rfl⟩

lemma outFace_mem_boundary (y : Y.carrier) :
    W.outFace y ∈ (collarModel d).boundary W.carrier :=
  W.boundary_eq ▸ Or.inr ⟨(y, 0), rfl, rfl⟩

end Bordism

section End

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold (collarModel 2) ∞ W]
  {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- The end `b` of the arc `i` of a graph lies at the image under `face` of a framed point of a
boundary surface with sign `s` and colour `c`: it has that colour, crosses the boundary, and its
framing vector is a positive multiple of the image of the tangent vector times the sign. -/
def IsMarkedEnd (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) W) (face : X → W)
    (p : TangentBundle (𝓡 2) X) (s : Bool) (c : κ) (i : Fin G.numEdges) (b : Fin 2) : Prop :=
  G.edgeColour i = c ∧ (G.edge i ((b : ℕ) : ℝ)).proj = face p.proj ∧
    G.velocity (Sum.inr i) ((b : ℕ) : ℝ) ∉
      range (differential (𝓡 2) (collarModel 2) face p.proj) ∧
    ∃ a : ℝ, 0 < a ∧ (G.edge i ((b : ℕ) : ℝ)).2 =
      a • differential (𝓡 2) (collarModel 2) face p.proj ((if s then (1 : ℝ) else -1) • p.2)

end End

variable {r : ℕ} [r.AtLeastTwo]

/-- A decorated cobordism `(M, T, f, ω, n)` from `S` to `T`: a weighted bordism of the surfaces; a
ribbon graph coloured by weight modules that meets the boundary exactly in the marked points,
each an end of an arc of the same colour; a class of the complement of the graph relative to the
base points that restricts to the classes of the two surfaces and gives the meridian of every
strand the degree of its colour. Every component that misses the incoming surface is admissible:
it holds a strand with a projective colour, or a closed curve off the graph on which the class is
not integral.

-/
structure DecoratedCobordism (S T : DecoratedSurface r) extends
    WeightedBordism S.toExtendedSurface T.toExtendedSurface where
  /-- The ribbon graph. -/
  graph : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) bordism.carrier
  /-- The free ends of the graph as the marked points. -/
  endEquiv : Fin graph.numEnds ≃ Fin S.numPoints ⊕ Fin T.numPoints
  isMarkedEnd : ∀ i b e, graph.endpoint (i, b) = Sum.inr e →
    Sum.elim
      (fun p ↦ IsMarkedEnd graph bordism.inFace (S.point p) (S.sign p) (S.colour p) i b ∧
        decide (b = 1) = S.sign p)
      (fun p ↦ IsMarkedEnd graph bordism.outFace (T.point p) (T.sign p) (T.colour p) i b ∧
        decide (b = 0) = T.sign p)
      (endEquiv e)
  image_inter_boundary : graph.image ∩ (collarModel 2).boundary bordism.carrier =
    bordism.inFace '' S.points ∪ bordism.outFace '' T.points
  /-- The cohomology class. -/
  omega : RelativeCohomologyOne ↥graph.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' (bordism.inFace '' range S.basePoint ∪ bordism.outFace '' range T.basePoint))
  omega_inFace : ∀ (f : C(S.Punctured, ↥graph.imageᶜ))
    (h : MapsTo f S.baseSet (Subtype.val ⁻¹'
      (bordism.inFace '' range S.basePoint ∪ bordism.outFace '' range T.basePoint))),
    (∀ x, (f x : bordism.carrier) = bordism.inFace x) →
      RelativeCohomologyOne.map f h omega = S.omega
  omega_outFace : ∀ (f : C(T.Punctured, ↥graph.imageᶜ))
    (h : MapsTo f T.baseSet (Subtype.val ⁻¹'
      (bordism.inFace '' range S.basePoint ∪ bordism.outFace '' range T.basePoint))),
    (∀ y, (f y : bordism.carrier) = bordism.outFace y) →
      RelativeCohomologyOne.map f h omega = T.omega
  omega_meridian : ∀ (e : graph.Strand) (γ : C(Circle, ↥graph.imageᶜ)),
    IsMeridianLoop bordism.orientation graph.image (graph.curve e) (graph.domain e) γ →
      UnrolledWeightModule.weightDegree
        (RelativeCohomologyOne.toHomologyHom omega (loopHomologyClass γ)) (graph.strandColour e)
  admissible : ∀ x : bordism.carrier, Disjoint (connectedComponent x) bordism.inBoundary →
    (∃ e, Projective (graph.strandColour e) ∧ graph.curve e 0 ∈ connectedComponent x) ∨
      ∃ γ : C(Circle, ↥graph.imageᶜ), (γ 1 : bordism.carrier) ∈ connectedComponent x ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom omega (loopHomologyClass γ) ≠
          QuotientAddGroup.mk (m : ℂ)

namespace DecoratedCobordism

variable {S T : DecoratedSurface r} (M N : DecoratedCobordism S T)

/-- The underlying manifold of a decorated cobordism. -/
abbrev Carrier : Type := M.bordism.carrier

/-- The base points on the boundary. -/
abbrev basePoints : Set M.Carrier :=
  M.bordism.inFace '' range S.basePoint ∪ M.bordism.outFace '' range T.basePoint

/-- The complement of the graph. -/
abbrev Complement : Type := ↥M.graph.imageᶜ

lemma inFace_notMem_image {x : S.surface.carrier} (hx : x ∉ S.points) :
    M.bordism.inFace x ∉ M.graph.image := fun h ↦ by
  rcases (Set.ext_iff.1 M.image_inter_boundary _).1 ⟨h, M.bordism.inFace_mem_boundary x⟩ with
      ⟨p, hp, e⟩ | ⟨q, -, e⟩
  · exact hx (M.bordism.injective_inFace e ▸ hp)
  · exact M.bordism.inFace_ne_outFace x q e.symm

lemma outFace_notMem_image {y : T.surface.carrier} (hy : y ∉ T.points) :
    M.bordism.outFace y ∉ M.graph.image := fun h ↦ by
  rcases (Set.ext_iff.1 M.image_inter_boundary _).1 ⟨h, M.bordism.outFace_mem_boundary y⟩ with
      ⟨p, -, e⟩ | ⟨q, hq, e⟩
  · exact M.bordism.inFace_ne_outFace p y e
  · exact hy (M.bordism.injective_outFace e ▸ hq)

/-- The incoming surface without its points, inside the complement of the graph. -/
def inPunctured : C(S.Punctured, M.Complement) :=
  ⟨fun x ↦ ⟨M.bordism.inFace x, M.inFace_notMem_image x.2⟩,
    (M.bordism.continuous_inFace.comp continuous_subtype_val).subtype_mk _⟩

/-- The outgoing surface without its points, inside the complement of the graph. -/
def outPunctured : C(T.Punctured, M.Complement) :=
  ⟨fun y ↦ ⟨M.bordism.outFace y, M.outFace_notMem_image y.2⟩,
    (M.bordism.continuous_outFace.comp continuous_subtype_val).subtype_mk _⟩

lemma mapsTo_inPunctured :
    MapsTo M.inPunctured S.baseSet (Subtype.val ⁻¹' M.basePoints) :=
  fun _ hx ↦ Or.inl ⟨_, hx, rfl⟩

lemma mapsTo_outPunctured :
    MapsTo M.outPunctured T.baseSet (Subtype.val ⁻¹' M.basePoints) :=
  fun _ hy ↦ Or.inr ⟨_, hy, rfl⟩

/-- The class restricts to that of the incoming surface. -/
lemma map_inPunctured_omega :
    RelativeCohomologyOne.map M.inPunctured M.mapsTo_inPunctured M.omega = S.omega :=
  M.omega_inFace _ _ fun _ ↦ rfl

/-- The class restricts to that of the outgoing surface. -/
lemma map_outPunctured_omega :
    RelativeCohomologyOne.map M.outPunctured M.mapsTo_outPunctured M.omega = T.omega :=
  M.omega_outFace _ _ fun _ ↦ rfl

/-- A diffeomorphism of decorated cobordisms exists between `M` and `N`: an orientation-preserving
diffeomorphism of the manifolds that commutes with the parametrisations of the boundary, carries
the graph to the graph and pulls the class of `N` back to that of `M`; and the weights agree.

-/
def IsDiffeomorphic : Prop :=
  M.weight = N.weight ∧
    ∃ φ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.Carrier,
      IsOrientationPreserving M.bordism.orientation N.bordism.orientation φ ∧
      (∀ x, φ (M.bordism.inFace x) = N.bordism.inFace x) ∧
      (∀ y, φ (M.bordism.outFace y) = N.bordism.outFace y) ∧
      EmbeddedRibbonGraph.IsCarriedBy φ M.graph N.graph ∧
      ∃ (f : C(M.Complement, N.Complement))
        (h : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' N.basePoints)),
        (∀ p, (f p : N.Carrier) = φ p) ∧ RelativeCohomologyOne.map f h N.omega = M.omega

end DecoratedCobordism

end Canon

end
