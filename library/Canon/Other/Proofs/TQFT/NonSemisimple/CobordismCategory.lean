import Canon.Other.Proofs.Manifold.RibbonGraphCover
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# The category of decorated cobordisms

Composites, disjoint unions and cylinders of decorated cobordisms, as relations that determine
them up to diffeomorphism. In a composite the graphs are glued end to end and the class is the
restriction of the class relative to all three sets of base points that restricts to the two
given ones. Two kinds of cylinders are singled out: the mapping cylinders of diffeomorphisms and
the degree cylinders.

## Main definitions

* `Canon.DecoratedCobordism.IsComposite`, with the strict `Canon.DecoratedCobordism.IsGluing`;
* `Canon.DecoratedCobordism.IsDisjointUnion`;
* `Canon.DecoratedCobordism.IsMappingCylinder`, `Canon.DecoratedCobordism.IsDegreeCylinder`,
  `Canon.DecoratedCobordism.IsIdentity`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T U S' T' : DecoratedSurface r}

/-- `M` is obtained by gluing `M₂` to `M₁` along their common surface: the two are embedded in it
with common image that surface and together fill it, respecting orientations and the outer
boundary; the graph is the union of the two; the class comes from one relative to the base points
of all three surfaces that restricts to the two classes; the weight is `n₁ + n₂ - μ`, with the
Maslov index of the Lagrangian of the middle surface and those pushed to it from the two ends.
Strands are compared point by point with colour, framing vector and direction, so the two halves
must already fit smoothly; `IsComposite` allows diffeomorphic representatives. -/
def IsGluing (M₁ : DecoratedCobordism S T) (M₂ : DecoratedCobordism T U)
    (M : DecoratedCobordism S U) : Prop :=
  M.weight = M₁.weight + M₂.weight - maslovIndex T.surface.cupForm
      (M₁.bordism.pushLagrangian S.lagrangian) T.lagrangian
      (M₂.bordism.pullLagrangian U.lagrangian) ∧
    ∃ (j₁ : M₁.Carrier → M.Carrier) (j₂ : M₂.Carrier → M.Carrier),
      (ContMDiff (collarModel 2) (collarModel 2) ∞ j₁ ∧ Function.Injective j₁ ∧
        (∀ x, Function.Injective (differential (collarModel 2) (collarModel 2) j₁ x)) ∧
        IsOrientationPreserving M₁.bordism.orientation M.bordism.orientation j₁) ∧
      (ContMDiff (collarModel 2) (collarModel 2) ∞ j₂ ∧ Function.Injective j₂ ∧
        (∀ x, Function.Injective (differential (collarModel 2) (collarModel 2) j₂ x)) ∧
        IsOrientationPreserving M₂.bordism.orientation M.bordism.orientation j₂) ∧
      (range j₁ ∪ range j₂ = univ) ∧ (range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary) ∧
      (∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y)) ∧
      (∀ x, j₁ (M₁.bordism.inFace x) = M.bordism.inFace x) ∧
      (∀ z, j₂ (M₂.bordism.outFace z) = M.bordism.outFace z) ∧
      M.graph.image = j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image ∧
      M.graph.couponsAlong id = M₁.graph.couponsAlong j₁ ∪ M₂.graph.couponsAlong j₂ ∧
      M.graph.strandsAlong (collarModel 2) id univ =
        M₁.graph.strandsAlong (collarModel 2) j₁ univ ∪
          M₂.graph.strandsAlong (collarModel 2) j₂ univ ∧
      ∃ c : RelativeCohomologyOne M.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (Subtype.val ⁻¹' (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))),
        (∃ f h, (∀ p : M₁.Complement, (f p : M.Carrier) = j₁ p.1) ∧
          RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M₁.basePoints) f h c = M₁.omega) ∧
        (∃ f h, (∀ p : M₂.Complement, (f p : M.Carrier) = j₂ p.1) ∧
          RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M₂.basePoints) f h c = M₂.omega) ∧
        RelativeCohomologyOne.map (ContinuousMap.id _)
          (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id M.Complement)
            (Subtype.val ⁻¹' M.basePoints) _) c = M.omega

/-- `M` is a composite `M₂ ∘ M₁`: some cobordism diffeomorphic to it is glued from cobordisms
diffeomorphic to `M₁` and `M₂`.

-/
def IsComposite (M₁ : DecoratedCobordism S T) (M₂ : DecoratedCobordism T U)
    (M : DecoratedCobordism S U) : Prop :=
  ∃ (N₁ : DecoratedCobordism S T) (N₂ : DecoratedCobordism T U) (N : DecoratedCobordism S U),
    M₁.IsDiffeomorphic N₁ ∧ M₂.IsDiffeomorphic N₂ ∧ M.IsDiffeomorphic N ∧ IsGluing N₁ N₂ N

/-- `K` is the disjoint union `M ⊔ N`: manifold, graph and class are those of the two parts side by
side and the weights add up.
-/
def IsDisjointUnion (M : DecoratedCobordism S T) (N : DecoratedCobordism S' T')
    (K : DecoratedCobordism (S.disjointUnion S') (T.disjointUnion T')) : Prop :=
  K.weight = M.weight + N.weight ∧
    ∃ φ : K.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (M.bordism.sum N.bordism).carrier,
      IsOrientationPreserving K.bordism.orientation (M.bordism.sum N.bordism).orientation φ ∧
      (∀ x, φ (K.bordism.inFace x) = (M.bordism.sum N.bordism).inFace x) ∧
      (∀ y, φ (K.bordism.outFace y) = (M.bordism.sum N.bordism).outFace y) ∧
      φ '' K.graph.image = Sum.inl '' M.graph.image ∪ Sum.inr '' N.graph.image ∧
      K.graph.couponsAlong φ =
        M.graph.couponsAlong (Sum.inl : M.Carrier → M.Carrier ⊕ N.Carrier) ∪
          N.graph.couponsAlong (Sum.inr : N.Carrier → M.Carrier ⊕ N.Carrier) ∧
      K.graph.strandsAlong (collarModel 2) φ univ =
        M.graph.strandsAlong (collarModel 2) (Sum.inl : M.Carrier → M.Carrier ⊕ N.Carrier) univ ∪
          N.graph.strandsAlong (collarModel 2) (Sum.inr : N.Carrier → M.Carrier ⊕ N.Carrier) univ ∧
      (∃ j h, (∀ p : M.Complement, φ (j p).1 = Sum.inl p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M.basePoints)
          (t := Subtype.val ⁻¹' K.basePoints) j h K.omega = M.omega) ∧
      ∃ j h, (∀ p : N.Complement, φ (j p).1 = Sum.inr p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' N.basePoints)
          (t := Subtype.val ⁻¹' K.basePoints) j h K.omega = N.omega

/-- `ψ` identifies `M` with the product of `S` with the interval, entered by the identity and left
by `f⁻¹`; `M` has weight zero and as graph the vertical strands at the marked points, framed by
their vectors. -/
def IsProductVia (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : IsOrientationPreserving S.surface.orientation T.surface.orientation f)
    (M : DecoratedCobordism S T)
    (ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (Bordism.cylinder f hf).carrier) : Prop :=
  M.weight = 0 ∧ M.graph.numLoops = 0 ∧ M.graph.numCoupons = 0 ∧
    IsOrientationPreserving M.bordism.orientation (Bordism.cylinder f hf).orientation ψ ∧
    (∀ x, ψ (M.bordism.inFace x) = (Bordism.cylinder f hf).inFace x) ∧
    (∀ y, ψ (M.bordism.outFace y) = (Bordism.cylinder f hf).outFace y) ∧
    ψ '' M.graph.image =
      (Prod.fst : S.surface.carrier × Icc (0 : ℝ) 1 → S.surface.carrier) ⁻¹' S.points ∧
    ∀ e, ∀ t ∈ M.graph.domain e, ∀ p,
      (ψ (M.graph.curve e t)).1 = (S.point p).proj → ∃ a : ℝ, 0 < a ∧
        differential (collarModel 2) (collarModel 2) ψ (M.graph.curve e t) (M.graph.band e t).2 =
          a • (((if S.sign p then (1 : ℝ) else -1) • (S.point p).2 : EuclideanSpace ℝ (Fin 2)),
            (0 : EuclideanSpace ℝ (Fin 1)))

/-- `f` carries the decorations of `S` other than the Lagrangian to those of `T`: each marked point
with its sign, colour and vector up to a positive factor, the base points, and the class. -/
def CarriesDecorations (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) : Prop :=
  f '' S.points = T.points ∧
    (∀ p, ∃ q, (T.point q).proj = f (S.point p).proj ∧ T.sign q = S.sign p ∧
      T.colour q = S.colour p ∧ ∃ a : ℝ, 0 < a ∧
        (T.point q).2 = a • differential (𝓡 2) (𝓡 2) f (S.point p).proj (S.point p).2) ∧
    f '' range S.basePoint = range T.basePoint ∧
    ∀ (g : C(T.Punctured, S.Punctured)) (h : MapsTo g T.baseSet S.baseSet),
      (∀ y, (g y : S.surface.carrier) = f.symm y) →
        RelativeCohomologyOne.map g h S.omega = T.omega

/-- `M` is the mapping cylinder of `f`, a diffeomorphism that carries the decorations of `S` to
those of `T`: the product with the interval, with vertical strands, weight zero and the class
pulled back along the projection. The Lagrangians may differ, so for `f` the identity this is
also the cylinder that changes the Lagrangian.

-/
def IsMappingCylinder (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : IsOrientationPreserving S.surface.orientation T.surface.orientation f)
    (M : DecoratedCobordism S T) : Prop :=
  CarriesDecorations f ∧ ∃ ψ, IsProductVia f hf M ψ ∧
    ∃ (π : C(M.Complement, S.Punctured))
      (hπ : MapsTo π (Subtype.val ⁻¹' M.basePoints) S.baseSet),
      (∀ p, (π p : S.surface.carrier) = (ψ p.1).1) ∧
      M.omega = RelativeCohomologyOne.map π hπ S.omega

/-- `M` is the degree cylinder `Id^ϕ` of `S`: the product with the interval, with vertical strands,
weight zero and, as class, the one pulled back along the projection plus the coboundary of the
function that is zero on the incoming base points and `ϕ` on the outgoing ones.

-/
def IsDegreeCylinder (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M : DecoratedCobordism S S) : Prop :=
  ∃ ψ, IsProductVia (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _) M ψ ∧
    ∃ (π : C(M.Complement, S.Punctured))
      (hπ : MapsTo π (Subtype.val ⁻¹' M.basePoints) S.baseSet)
      (g : LocallyConstant ↥(Subtype.val ⁻¹' M.basePoints : Set M.Complement)
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))),
      (∀ p, (π p : S.surface.carrier) = (ψ p.1).1) ∧
      (∀ p i, p.1.1 = M.bordism.inFace (S.basePoint i) → g p = 0) ∧
      (∀ p i, p.1.1 = M.bordism.outFace (S.basePoint i) → g p = ϕ i) ∧
      M.omega = RelativeCohomologyOne.map π hπ S.omega + RelativeCohomologyOne.connecting g

/-- `I` is an identity of the surface: the mapping cylinder of the identity map.
-/
def IsIdentity (I : DecoratedCobordism S S) : Prop :=
  I.IsMappingCylinder (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)

end Canon.DecoratedCobordism

end
