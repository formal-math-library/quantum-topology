import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Weights
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Class
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong

/-!
# Composition of decorated cobordisms is associative

Three cobordisms with adapted collars are glued in either order along the collars. The two
results have one manifold, by associativity of gluing along collars, one graph, one class, as a
class relative to all four sets of base points restricts to those of both gluings, and one
weight, by the cocycle identity of the Maslov index. So, if composites are unique up to
diffeomorphism, the composites of three cobordisms in the two orders are diffeomorphic.

## Main results

* `Canon.DecoratedCobordism.IsCollarGluing.exists_assoc`;
* `Canon.DecoratedCobordism.IsComposite.isDiffeomorphic_assoc`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {X Y : ClosedOrientedManifold 2}

/-- Equivalent bordisms push a subspace to the same one. -/
theorem IsEquivalent.pushLagrangian_eq {W W' : Bordism X Y} (h : W.IsEquivalent W')
    (L : Submodule ℝ (RealFirstCohomology X.carrier)) :
    W.pushLagrangian L = W'.pushLagrangian L := by
  rw [Bordism.pushLagrangian_eq, Bordism.pushLagrangian_eq, h.boundaryRelation_eq]

/-- Equivalent bordisms pull a subspace to the same one. -/
theorem IsEquivalent.pullLagrangian_eq {W W' : Bordism X Y} (h : W.IsEquivalent W')
    (L : Submodule ℝ (RealFirstCohomology Y.carrier)) :
    W.pullLagrangian L = W'.pullLagrangian L := by
  rw [Bordism.pullLagrangian_eq, Bordism.pullLagrangian_eq, h.boundaryRelation_eq]

end Bordism

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T U V : DecoratedSurface r}

/-- Equal maps pull a relative class back to one class. -/
private lemma map_congr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {s : Set A}
    {t : Set B} {G : Type} [AddCommGroup G] {f f' : C(A, B)} (e : f = f') (h : MapsTo f s t)
    (h' : MapsTo f' s t) (c : RelativeCohomologyOne B G t) :
    RelativeCohomologyOne.map f h c = RelativeCohomologyOne.map f' h' c := by
  subst e
  rfl

/-- Two cobordisms lie as halves in a third: closed pieces that fill it and meet in the middle
surface, with the outer boundary and the graph those of the third. -/
private structure Laid {S T U : DecoratedSurface r} (M₁ : DecoratedCobordism S T)
    (M₂ : DecoratedCobordism T U) (C : DecoratedCobordism S U) (j₁ : M₁.Carrier → C.Carrier)
    (j₂ : M₂.Carrier → C.Carrier) : Prop where
  continuous₁ : Continuous j₁
  continuous₂ : Continuous j₂
  injective₁ : Injective j₁
  injective₂ : Injective j₂
  union : range j₁ ∪ range j₂ = univ
  inter : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary
  face : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y)
  inFace : ∀ x, j₁ (M₁.bordism.inFace x) = C.bordism.inFace x
  outFace : ∀ z, j₂ (M₂.bordism.outFace z) = C.bordism.outFace z
  image : C.graph.image = j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image

private lemma IsCollarGluing.laid {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {C : DecoratedCobordism S U} {φ} (h : IsCollarGluing M₁ M₂ C φ) :
    Laid M₁ M₂ C (φ ∘ (M₁.bordism.gluing M₂.bordism).inl)
      (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) :=
  ⟨(IsCollarGluing.contMDiff_left φ).continuous, (IsCollarGluing.contMDiff_right φ).continuous,
    φ.injective.comp (M₁.bordism.gluing M₂.bordism).inl_injective,
    φ.injective.comp (M₁.bordism.gluing M₂.bordism).inr_injective, IsCollarGluing.range_union φ,
    IsCollarGluing.range_inter φ,
    fun y ↦ congrArg φ ((M₁.bordism.gluing M₂.bordism).inl_collar_zero y),
    fun x ↦ (h.inCollar (x, 0)).symm, fun z ↦ (h.outCollar (z, 0)).symm, h.image⟩

/-- The classes of two gluings, the second laid into a third, give one of the other bracketing:
there is a class relative to all four sets of base points. -/
private lemma exists_class_assoc {W : DecoratedCobordism S T} {M : DecoratedCobordism T U}
    {N : DecoratedCobordism U V} {P : DecoratedCobordism S U} {Q : DecoratedCobordism T V}
    {X : DecoratedCobordism S V} {u₁ : W.Carrier → P.Carrier} {u₂ : M.Carrier → P.Carrier}
    {k₁ : M.Carrier → Q.Carrier} {k₂ : N.Carrier → Q.Carrier} {a : W.Carrier → X.Carrier}
    {b : Q.Carrier → X.Carrier} {J₁ : P.Carrier → X.Carrier} {J₂ : N.Carrier → X.Carrier}
    (hP : Laid W M P u₁ u₂) (hX : Laid W Q X a b) (hJ : Laid P N X J₁ J₂)
    (g₁ : J₁ ∘ u₁ = a) (g₂ : J₁ ∘ u₂ = b ∘ k₁) (g₃ : J₂ = b ∘ k₂)
    (hcP : ∃ c : RelativeCohomologyOne P.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' (P.basePoints ∪ u₁ '' (W.bordism.outFace '' range T.basePoint))),
      (∃ f h, (∀ p : W.Complement, (f p : P.Carrier) = u₁ p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' W.basePoints) f h c = W.omega) ∧
      (∃ f h, (∀ p : M.Complement, (f p : P.Carrier) = u₂ p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M.basePoints) f h c = M.omega) ∧
      RelativeCohomologyOne.map (ContinuousMap.id _)
        (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id P.Complement)
          (Subtype.val ⁻¹' P.basePoints) _) c = P.omega)
    (hcQ : ∃ c : RelativeCohomologyOne Q.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' (Q.basePoints ∪ k₁ '' (M.bordism.outFace '' range U.basePoint))),
      (∃ f h, (∀ p : M.Complement, (f p : Q.Carrier) = k₁ p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M.basePoints) f h c = M.omega) ∧
      (∃ f h, (∀ p : N.Complement, (f p : Q.Carrier) = k₂ p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' N.basePoints) f h c = N.omega) ∧
      RelativeCohomologyOne.map (ContinuousMap.id _)
        (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id Q.Complement)
          (Subtype.val ⁻¹' Q.basePoints) _) c = Q.omega)
    (hcX : ∃ c : RelativeCohomologyOne X.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' (X.basePoints ∪ a '' (W.bordism.outFace '' range T.basePoint))),
      (∃ f h, (∀ p : W.Complement, (f p : X.Carrier) = a p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' W.basePoints) f h c = W.omega) ∧
      (∃ f h, (∀ p : Q.Complement, (f p : X.Carrier) = b p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' Q.basePoints) f h c = Q.omega) ∧
      RelativeCohomologyOne.map (ContinuousMap.id _)
        (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id X.Complement)
          (Subtype.val ⁻¹' X.basePoints) _) c = X.omega) :
    ∃ c : RelativeCohomologyOne X.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' (X.basePoints ∪ J₁ '' (P.bordism.outFace '' range U.basePoint))),
      (∃ f h, (∀ p : P.Complement, (f p : X.Carrier) = J₁ p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' P.basePoints) f h c = P.omega) ∧
      (∃ f h, (∀ p : N.Complement, (f p : X.Carrier) = J₂ p.1) ∧
        RelativeCohomologyOne.map (s := Subtype.val ⁻¹' N.basePoints) f h c = N.omega) ∧
      RelativeCohomologyOne.map (ContinuousMap.id _)
        (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id X.Complement)
          (Subtype.val ⁻¹' X.basePoints) _) c = X.omega := by
  obtain ⟨cP, ⟨fW, hfW, vW, rW⟩, ⟨fM, hfM, vM, rM⟩, rP⟩ := hcP
  obtain ⟨cQ, ⟨gM, hgM, wM, sM⟩, ⟨gN, hgN, wN, sN⟩, rQ⟩ := hcQ
  obtain ⟨cX, ⟨qW, hqW, xW, tW⟩, ⟨qQ, hqQ, xQ, tQ⟩, rX⟩ := hcX
  have hsub : Q.basePoints ⊆ Q.basePoints ∪ k₁ '' (M.bordism.outFace '' range U.basePoint) :=
    subset_union_left
  have hQT : RelativeCohomologyOne.map Q.inPunctured
      (fun _ h ↦ hsub (Q.mapsTo_inPunctured h)) cQ = T.omega := by
    rw [← Q.map_inPunctured_omega, ← rQ]
    exact (RelativeCohomologyOne.map_map Q.inPunctured Q.mapsTo_inPunctured
      (ContinuousMap.id Q.Complement) (fun _ h ↦ Or.inl h) cQ).symm
  obtain ⟨s, hs⟩ : ∃ s : Set X.Carrier, s = a '' W.basePoints ∪
      b '' (Q.basePoints ∪ k₁ '' (M.bordism.outFace '' range U.basePoint)) := ⟨_, rfl⟩
  obtain ⟨aW, haW, bQ, hbQ, vaW, vbQ, d, dW, dQ⟩ :=
    W.exists_class_of_halves_extended Q (s := s) hX.continuous₁ hX.injective₁ hX.continuous₂
      hX.injective₂ hX.union hX.inter hX.face hX.image
      ((((finite_range _).image _).union ((finite_range _).image _)).union
        (((finite_range _).image _).image _)) hsub hs hQT
  have hXs : X.basePoints ∪ a '' (W.bordism.outFace '' range T.basePoint) ⊆ s := by
    subst hs
    rintro p ((⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨x, hx, rfl⟩, hX.inFace x⟩
    · exact Or.inr ⟨_, Or.inl (Or.inr ⟨z, hz, rfl⟩), hX.outFace z⟩
    · exact Or.inl ⟨q, Or.inr hq, rfl⟩
  have hXm : MapsTo (ContinuousMap.id X.Complement)
      (Subtype.val ⁻¹' (X.basePoints ∪ a '' (W.bordism.outFace '' range T.basePoint)))
      (Subtype.val ⁻¹' s) := fun _ h ↦ hXs h
  have hX' : RelativeCohomologyOne.map (ContinuousMap.id X.Complement) hXm d = cX := by
    refine eq_of_restrict_halves hX.continuous₁ hX.injective₁ hX.continuous₂ hX.injective₂
      hX.union hX.inter hX.face hX.inFace hX.outFace hX.image
      _ _ qW xW hqW qQ xQ hqQ ?_ ?_
    · rw [tW, RelativeCohomologyOne.map_map, ← dW]
      obtain rfl : qW = aW :=
        ContinuousMap.ext fun p ↦ Subtype.ext ((xW p).trans (vaW p).symm)
      rfl
    · refine (RelativeCohomologyOne.map_map qQ hqQ _ hXm d).trans ?_
      rw [tQ, ← rQ, ← dQ]
      refine Eq.trans ?_ (RelativeCohomologyOne.map_map (ContinuousMap.id Q.Complement)
        (fun _ h ↦ Or.inl h) bQ hbQ d).symm
      exact map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ((xQ p).trans (vbQ p).symm)) _ _ d
  have hS : X.basePoints ∪ J₁ '' (P.bordism.outFace '' range U.basePoint) ⊆ s := by
    rintro p (h | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact hXs (Or.inl h)
    · rw [hs]
      refine Or.inr ⟨_, Or.inr ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      show b (k₁ (M.bordism.outFace y)) = J₁ (P.bordism.outFace y)
      rw [← hP.outFace y]
      exact (congrFun g₂ _).symm
  have hmem : ∀ p, J₁ p ∈ X.graph.image ↔ p ∈ P.graph.image := fun p ↦ by
    rw [hJ.image]
    exact apply_left_mem_iff hJ.injective₁ hJ.injective₂ hJ.inter hJ.face
  have hmem' : ∀ q, J₂ q ∈ X.graph.image ↔ q ∈ N.graph.image := fun q ↦ by
    rw [hJ.image]
    exact apply_right_mem_iff hJ.injective₁ hJ.injective₂ hJ.inter hJ.face
  let F₁ : C(P.Complement, X.Complement) := ⟨fun p ↦ ⟨J₁ p.1, fun h ↦ p.2 ((hmem p.1).1 h)⟩,
    (hJ.continuous₁.comp continuous_subtype_val).subtype_mk _⟩
  let F₂ : C(N.Complement, X.Complement) := ⟨fun q ↦ ⟨J₂ q.1, fun h ↦ q.2 ((hmem' q.1).1 h)⟩,
    (hJ.continuous₂.comp continuous_subtype_val).subtype_mk _⟩
  have hF₁ : MapsTo F₁ (Subtype.val ⁻¹' P.basePoints)
      (Subtype.val ⁻¹' (X.basePoints ∪ J₁ '' (P.bordism.outFace '' range U.basePoint))) := by
    rintro p (⟨x, hx, e⟩ | h)
    · exact Or.inl (Or.inl ⟨x, hx, (hJ.inFace x).symm.trans (congrArg J₁ e)⟩)
    · exact Or.inr ⟨_, h, rfl⟩
  have hF₂ : MapsTo F₂ (Subtype.val ⁻¹' N.basePoints)
      (Subtype.val ⁻¹' (X.basePoints ∪ J₁ '' (P.bordism.outFace '' range U.basePoint))) := by
    rintro q (⟨y, hy, e⟩ | ⟨z, hz, e⟩)
    · exact Or.inr ⟨_, ⟨y, hy, rfl⟩,
        (hJ.face y).trans (congrArg J₂ e)⟩
    · exact Or.inl (Or.inr ⟨z, hz, (hJ.outFace z).symm.trans (congrArg J₂ e)⟩)
  have hSm : MapsTo (ContinuousMap.id X.Complement)
      (Subtype.val ⁻¹' (X.basePoints ∪ J₁ '' (P.bordism.outFace '' range U.basePoint)))
      (Subtype.val ⁻¹' s) := fun _ h ↦ hS h
  refine ⟨RelativeCohomologyOne.map (ContinuousMap.id X.Complement) hSm d,
    ⟨F₁, hF₁, fun _ ↦ rfl, ?_⟩, ⟨F₂, hF₂, fun _ ↦ rfl, ?_⟩, ?_⟩
  · -- relative to the first seam the class is that of `W` and `M`
    have hFs : MapsTo F₁
        (Subtype.val ⁻¹' (P.basePoints ∪ u₁ '' (W.bordism.outFace '' range T.basePoint)))
        (Subtype.val ⁻¹' s) := by
      rintro p (h | ⟨_, ⟨y, hy, rfl⟩, e⟩)
      · exact hS (hF₁ h)
      · show (F₁ _).1 ∈ s
        rw [hs]
        exact Or.inl ⟨_, Or.inr ⟨y, hy, rfl⟩, (congrFun g₁ _).symm.trans (congrArg J₁ e)⟩
    have heP : RelativeCohomologyOne.map F₁ hFs d = cP := by
      refine eq_of_restrict_halves hP.continuous₁ hP.injective₁ hP.continuous₂ hP.injective₂
        hP.union hP.inter hP.face hP.inFace hP.outFace hP.image
        _ _ fW vW hfW fM vM hfM ?_ ?_
      · rw [rW, ← dW, RelativeCohomologyOne.map_map]
        obtain rfl : aW = F₁.comp fW := ContinuousMap.ext fun p ↦ Subtype.ext
          ((vaW p).trans ((congrFun g₁ p.1).symm.trans (congrArg J₁ (vW p)).symm))
        rfl
      · rw [rM, ← sM, ← dQ, RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map]
        have e : F₁.comp fM = bQ.comp gM := ContinuousMap.ext fun p ↦ Subtype.ext
          ((congrArg J₁ (vM p)).trans
            ((congrFun g₂ p.1).trans ((congrArg b (wM p)).symm.trans (vbQ _).symm)))
        simp only [e]
    rw [← rP, ← heP]
    refine (RelativeCohomologyOne.map_map F₁ hF₁ _ hSm d).trans ?_
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map (ContinuousMap.id P.Complement)
      (fun _ h ↦ Or.inl h) F₁ hFs d).symm
    rfl
  · refine (RelativeCohomologyOne.map_map F₂ hF₂ _ hSm d).trans ?_
    rw [← sN, ← dQ]
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map gN hgN bQ hbQ d).symm
    refine map_congr (ContinuousMap.ext fun q ↦ Subtype.ext ?_) _ _ d
    exact (congrFun g₃ q.1).trans ((congrArg b (wN q)).symm.trans (vbQ _).symm)
  · rw [← rX, ← hX']
    exact (RelativeCohomologyOne.map_map _ _ _ hSm d).trans
      (RelativeCohomologyOne.map_map _ _ _ hXm d).symm

namespace IsCollarGluing

/-- The bordism of a collar gluing is equivalent to the composite of the bordisms. -/
theorem isEquivalent {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {C : DecoratedCobordism S U} {φ} (h : IsCollarGluing M₁ M₂ C φ) :
    (M₁.bordism.comp M₂.bordism).IsEquivalent C.bordism :=
  ⟨φ, h.isOrientationPreserving, fun _ ↦ Eventually.of_forall fun p ↦ (h.inCollar p).symm,
    fun _ ↦ Eventually.of_forall fun p ↦ (h.outCollar p).symm⟩

section Three

variable {W : DecoratedCobordism S T} {M : DecoratedCobordism T U} {N : DecoratedCobordism U V}
  {P : DecoratedCobordism S U} {Q : DecoratedCobordism T V} {X : DecoratedCobordism S V}
  {φP : (W.bordism.comp M.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ P.Carrier}
  {φQ : (M.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ Q.Carrier}
  {φX : (W.bordism.comp Q.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ X.Carrier}
  (hP : IsCollarGluing W M P φP) (hQ : IsCollarGluing M N Q φQ) (hX : IsCollarGluing W Q X φX)
include hP hQ hX

/-- The manifold glued in the other order maps onto the same manifold, compatibly with all three
pieces and the outer collars. -/
lemma exists_diffeomorph_assoc :
    ∃ Ψ : (P.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ X.Carrier,
      IsOrientationPreserving (P.bordism.comp N.bordism).orientation X.bordism.orientation Ψ ∧
      (∀ p, X.bordism.inCollar p = Ψ ((P.bordism.comp N.bordism).inCollar p)) ∧
      (∀ p, X.bordism.outCollar p = Ψ ((P.bordism.comp N.bordism).outCollar p)) ∧
      (∀ w, Ψ ((P.bordism.gluing N.bordism).inl (φP ((W.bordism.gluing M.bordism).inl w))) =
        φX ((W.bordism.gluing Q.bordism).inl w)) ∧
      (∀ m, Ψ ((P.bordism.gluing N.bordism).inl (φP ((W.bordism.gluing M.bordism).inr m))) =
        φX ((W.bordism.gluing Q.bordism).inr (φQ ((M.bordism.gluing N.bordism).inl m)))) ∧
      ∀ n, Ψ ((P.bordism.gluing N.bordism).inr n) =
        φX ((W.bordism.gluing Q.bordism).inr (φQ ((M.bordism.gluing N.bordism).inr n))) := by
  let A := W.bordism.comp M.bordism
  let B := M.bordism.comp N.bordism
  have hA : Manifold.CollarGluing.AssocData (W.bordism.gluing M.bordism)
      (M.bordism.gluing N.bordism) (A.gluing N.bordism) (W.bordism.gluing B) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, M.bordism.disjoint_collars⟩
  have hl₁ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      φP.symm ((P.bordism.gluing N.bordism).collar₁ p) = (A.gluing N.bordism).collar₁ p :=
    fun _ ↦ Eventually.of_forall fun p ↦ φP.symm_apply_eq.2 (hP.outCollar p)
  have hl₂ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      Diffeomorph.refl (collarModel 2) N.Carrier ∞ ((P.bordism.gluing N.bordism).collar₂ p) =
        (A.gluing N.bordism).collar₂ p := fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hr₁ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      Diffeomorph.refl (collarModel 2) W.Carrier ∞ ((W.bordism.gluing B).collar₁ p) =
        (W.bordism.gluing Q.bordism).collar₁ p := fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hr₂ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      φQ ((W.bordism.gluing B).collar₂ p) = (W.bordism.gluing Q.bordism).collar₂ p :=
    fun _ ↦ Eventually.of_forall fun p ↦ (hQ.inCollar p).symm
  let γ : (P.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (A.comp N.bordism).carrier := Manifold.CollarGluing.congr hl₁ hl₂
  let α : (A.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (W.bordism.comp B).carrier := hA.diffeomorph
  let β : (W.bordism.comp B).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (W.bordism.comp Q.bordism).carrier := Manifold.CollarGluing.congr hr₁ hr₂
  have hγ : IsOrientationPreserving (P.bordism.comp N.bordism).orientation
      (A.comp N.bordism).orientation γ :=
    Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := P.bordism.isOrientationPreserving_gluing₁ N.bordism)
      (hc₂ := P.bordism.isOrientationReversing_gluing₂ N.bordism)
      (hc₁' := A.isOrientationPreserving_gluing₁ N.bordism)
      (hc₂' := A.isOrientationReversing_gluing₂ N.bordism)
      hl₁ hl₂ hP.isOrientationPreserving.symm_diffeomorph (isOrientationPreserving_id _)
  have hα : IsOrientationPreserving (A.comp N.bordism).orientation
      (W.bordism.comp B).orientation α :=
    hA.isOrientationPreserving_diffeomorph
      (a₁ := W.bordism.isOrientationPreserving_gluing₁ M.bordism)
      (a₂ := W.bordism.isOrientationReversing_gluing₂ M.bordism)
      (b₁ := M.bordism.isOrientationPreserving_gluing₁ N.bordism)
      (b₂ := M.bordism.isOrientationReversing_gluing₂ N.bordism)
      (d₁ := A.isOrientationPreserving_gluing₁ N.bordism)
      (d₂ := A.isOrientationReversing_gluing₂ N.bordism)
      (e₁ := W.bordism.isOrientationPreserving_gluing₁ B)
      (e₂ := W.bordism.isOrientationReversing_gluing₂ B)
  have hβ : IsOrientationPreserving (W.bordism.comp B).orientation
      (W.bordism.comp Q.bordism).orientation β :=
    Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := W.bordism.isOrientationPreserving_gluing₁ B)
      (hc₂ := W.bordism.isOrientationReversing_gluing₂ B)
      (hc₁' := W.bordism.isOrientationPreserving_gluing₁ Q.bordism)
      (hc₂' := W.bordism.isOrientationReversing_gluing₂ Q.bordism)
      hr₁ hr₂ (isOrientationPreserving_id _) hQ.isOrientationPreserving
  have key₁ : ∀ w, φX (β (α (γ ((P.bordism.gluing N.bordism).inl
      (φP ((W.bordism.gluing M.bordism).inl w)))))) = φX ((W.bordism.gluing Q.bordism).inl w) :=
    fun w ↦ (congrArg (fun q ↦ φX (β (α ((A.gluing N.bordism).inl q))))
      (φP.symm_apply_apply ((W.bordism.gluing M.bordism).inl w))).trans rfl
  refine ⟨((γ.trans α).trans β).trans φX,
    hX.isOrientationPreserving.comp
      (hβ.comp (hα.comp hγ (α.mdifferentiable (by simp)) (γ.mdifferentiable (by simp)))
        (β.mdifferentiable (by simp)) ((γ.trans α).mdifferentiable (by simp)))
      (φX.mdifferentiable (by simp)) (((γ.trans α).trans β).mdifferentiable (by simp)),
    fun p ↦ ?_, fun p ↦ ?_, key₁, fun m ↦ ?_, fun n ↦ rfl⟩
  · refine (hX.inCollar p).trans (Eq.trans ?_ (key₁ (W.bordism.inCollar p)).symm |>.trans ?_)
    · rfl
    · exact congrArg (fun q ↦ φX (β (α (γ ((P.bordism.gluing N.bordism).inl q)))))
        (hP.inCollar p).symm
  · refine (hX.outCollar p).trans ?_
    exact congrArg (fun q ↦ φX ((W.bordism.gluing Q.bordism).inr q)) (hQ.outCollar p)
  · exact (congrArg (fun q ↦ φX (β (α ((A.gluing N.bordism).inl q))))
      (φP.symm_apply_apply ((W.bordism.gluing M.bordism).inr m))).trans rfl

/-- The weights of the two orders agree. -/
lemma weight_assoc : X.weight = P.weight + N.weight - maslovIndex U.surface.cupForm
    (P.bordism.pushLagrangian S.lagrangian) U.lagrangian
    (N.bordism.pullLagrangian V.lagrangian) := by
  have e := WeightedBordism.weight_comp_assoc W.toWeightedBordism M.toWeightedBordism
    N.toWeightedBordism
  rw [hX.weight, hQ.weight, hP.weight, ← hP.isEquivalent.pushLagrangian_eq S.lagrangian,
    ← hQ.isEquivalent.pullLagrangian_eq V.lagrangian]
  exact e.symm

/-- A collar gluing of `W` with one of `M` and `N` is one of `P` and `N`, where `P` is one of
`W` and `M`. -/
theorem exists_assoc : ∃ Ψ, IsCollarGluing P N X Ψ := by
  obtain ⟨Ψ, hΨ, hin, hout, e₁, e₂, e₃⟩ := exists_diffeomorph_assoc hP hQ hX
  set u₁ : W.Carrier → P.Carrier := φP ∘ (W.bordism.gluing M.bordism).inl
  set u₂ : M.Carrier → P.Carrier := φP ∘ (W.bordism.gluing M.bordism).inr
  set k₁ : M.Carrier → Q.Carrier := φQ ∘ (M.bordism.gluing N.bordism).inl
  set k₂ : N.Carrier → Q.Carrier := φQ ∘ (M.bordism.gluing N.bordism).inr
  set a : W.Carrier → X.Carrier := φX ∘ (W.bordism.gluing Q.bordism).inl
  set b : Q.Carrier → X.Carrier := φX ∘ (W.bordism.gluing Q.bordism).inr
  set J₁ : P.Carrier → X.Carrier := Ψ ∘ (P.bordism.gluing N.bordism).inl
  set J₂ : N.Carrier → X.Carrier := Ψ ∘ (P.bordism.gluing N.bordism).inr
  have g₁ : J₁ ∘ u₁ = a := funext e₁
  have g₂ : J₁ ∘ u₂ = b ∘ k₁ := funext e₂
  have g₃ : J₂ = b ∘ k₂ := funext e₃
  have dJ₁ : MDifferentiable (collarModel 2) (collarModel 2) J₁ :=
    (contMDiff_left Ψ).mdifferentiable (by simp)
  have db : MDifferentiable (collarModel 2) (collarModel 2) b :=
    (contMDiff_right φX).mdifferentiable (by simp)
  have du₁ : MDifferentiable (collarModel 2) (collarModel 2) u₁ :=
    (contMDiff_left φP).mdifferentiable (by simp)
  have du₂ : MDifferentiable (collarModel 2) (collarModel 2) u₂ :=
    (contMDiff_right φP).mdifferentiable (by simp)
  have dk₁ : MDifferentiable (collarModel 2) (collarModel 2) k₁ :=
    (contMDiff_left φQ).mdifferentiable (by simp)
  have dk₂ : MDifferentiable (collarModel 2) (collarModel 2) k₂ :=
    (contMDiff_right φQ).mdifferentiable (by simp)
  have himg : X.graph.image = J₁ '' P.graph.image ∪ J₂ '' N.graph.image := by
    rw [hX.image, hP.image, hQ.image, image_union, image_union, ← image_comp, ← image_comp,
      ← image_comp, ← image_comp, g₁, g₂, g₃, union_assoc]
  refine ⟨Ψ, hΨ, hin, hout, weight_assoc hP hQ hX, himg, ?_, ?_, ?_⟩
  · show X.graph.couponsAlong id = P.graph.couponsAlong J₁ ∪ N.graph.couponsAlong J₂
    have hXc : X.graph.couponsAlong id = W.graph.couponsAlong a ∪ Q.graph.couponsAlong b :=
      hX.coupons
    have hPp : P.graph.couponsAlong id = W.graph.couponsAlong u₁ ∪ M.graph.couponsAlong u₂ :=
      hP.coupons
    have hQq : Q.graph.couponsAlong id = M.graph.couponsAlong k₁ ∪ N.graph.couponsAlong k₂ :=
      hQ.coupons
    have hPc : P.graph.couponsAlong J₁ = (fun c ↦ (c.1, J₁ ∘ c.2)) '' P.graph.couponsAlong id :=
      P.graph.couponsAlong_comp id J₁
    have hQc : Q.graph.couponsAlong b = (fun c ↦ (c.1, b ∘ c.2)) '' Q.graph.couponsAlong id :=
      Q.graph.couponsAlong_comp id b
    rw [hXc, hPc, hQc, hPp, hQq, image_union, image_union,
      ← EmbeddedRibbonGraph.couponsAlong_comp, ← EmbeddedRibbonGraph.couponsAlong_comp,
      ← EmbeddedRibbonGraph.couponsAlong_comp, ← EmbeddedRibbonGraph.couponsAlong_comp, g₁, g₂,
      g₃, union_assoc]
  · show X.graph.strandsAlong (collarModel 2) id univ = P.graph.strandsAlong (collarModel 2) J₁
      univ ∪ N.graph.strandsAlong (collarModel 2) J₂ univ
    have hXc : X.graph.strandsAlong (collarModel 2) id univ =
        W.graph.strandsAlong (collarModel 2) a univ ∪
          Q.graph.strandsAlong (collarModel 2) b univ := hX.strands
    have hPp : P.graph.strandsAlong (collarModel 2) id univ =
        W.graph.strandsAlong (collarModel 2) u₁ univ ∪
          M.graph.strandsAlong (collarModel 2) u₂ univ := hP.strands
    have hQq : Q.graph.strandsAlong (collarModel 2) id univ =
        M.graph.strandsAlong (collarModel 2) k₁ univ ∪
          N.graph.strandsAlong (collarModel 2) k₂ univ := hQ.strands
    have hPc : P.graph.strandsAlong (collarModel 2) J₁ univ =
        EmbeddedRibbonGraph.pushStrand (collarModel 2) J₁ ''
          P.graph.strandsAlong (collarModel 2) id univ :=
      P.graph.strandsAlong_comp mdifferentiable_id dJ₁
    have hQc : Q.graph.strandsAlong (collarModel 2) b univ =
        EmbeddedRibbonGraph.pushStrand (collarModel 2) b ''
          Q.graph.strandsAlong (collarModel 2) id univ :=
      Q.graph.strandsAlong_comp mdifferentiable_id db
    rw [hXc, hPc, hQc, hPp, hQq, image_union, image_union,
      ← W.graph.strandsAlong_comp du₁ dJ₁, ← M.graph.strandsAlong_comp du₂ dJ₁,
      ← M.graph.strandsAlong_comp dk₁ db, ← N.graph.strandsAlong_comp dk₂ db, g₁, g₂, g₃,
      union_assoc]
  exact exists_class_assoc (laid hP) (laid hX)
    ⟨(contMDiff_left Ψ).continuous, (contMDiff_right Ψ).continuous,
      Ψ.injective.comp (P.bordism.gluing N.bordism).inl_injective,
      Ψ.injective.comp (P.bordism.gluing N.bordism).inr_injective, range_union Ψ, range_inter Ψ,
      fun y ↦ congrArg Ψ ((P.bordism.gluing N.bordism).inl_collar_zero y),
      fun x ↦ (hin (x, 0)).symm, fun z ↦ (hout (z, 0)).symm, himg⟩
    g₁ g₂ g₃ hP.exists_class hQ.exists_class hX.exists_class

end Three

end IsCollarGluing

open IsCollarGluing in
/-- Associativity of composition: when composites are unique up to diffeomorphism, the composites
of `W`, `M` and `N` in the two orders are diffeomorphic. -/
theorem IsComposite.isDiffeomorphic_assoc
    (hU : ∀ {A B D : DecoratedSurface r} {M₁ : DecoratedCobordism A B}
      {M₂ : DecoratedCobordism B D} {C C' : DecoratedCobordism A D},
        IsComposite M₁ M₂ C → IsComposite M₁ M₂ C' → C.IsDiffeomorphic C')
    {W : DecoratedCobordism S T} {M : DecoratedCobordism T U} {N : DecoratedCobordism U V}
    {P : DecoratedCobordism S U} {Q : DecoratedCobordism T V} {C C' : DecoratedCobordism S V}
    (hP : IsComposite W M P) (hC : IsComposite P N C) (hQ : IsComposite M N Q)
    (hC' : IsComposite W Q C') : C.IsDiffeomorphic C' := by
  obtain ⟨W₀, eW, hW, -⟩ := W.exists_adaptedCollars
  obtain ⟨M₀, eM, hM, hM'⟩ := M.exists_adaptedCollars
  obtain ⟨N₀, eN, -, hN'⟩ := N.exists_adaptedCollars
  obtain ⟨P₀, φP, gP⟩ := exists_isCollarGluing W₀ M₀ hW hM'
  obtain ⟨Q₀, φQ, gQ⟩ := exists_isCollarGluing M₀ N₀ hM hN'
  obtain ⟨X, φX, gX⟩ := exists_isCollarGluing W₀ Q₀ hW (gQ.hasAdaptedInCollar hM')
  obtain ⟨Ψ, gX'⟩ := exists_assoc gP gQ gX
  have self : ∀ {A B D : DecoratedSurface r} {M₁ : DecoratedCobordism A B}
      {M₂ : DecoratedCobordism B D} {K : DecoratedCobordism A D} {φ}
      (_ : IsCollarGluing M₁ M₂ K φ), IsComposite M₁ M₂ K := fun {_ _ _} {M₁ M₂ K} {_} h ↦
    ⟨M₁, M₂, K, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
      h.isGluing⟩
  have eP : P.IsDiffeomorphic P₀ :=
    hU (hP.of_isDiffeomorphic eW eM (isDiffeomorphic_refl P)) (self gP)
  have eQ : Q.IsDiffeomorphic Q₀ :=
    hU (hQ.of_isDiffeomorphic eM eN (isDiffeomorphic_refl Q)) (self gQ)
  exact (hU (hC.of_isDiffeomorphic eP eN (isDiffeomorphic_refl C)) (self gX')).trans
    (hU (hC'.of_isDiffeomorphic eW eQ (isDiffeomorphic_refl C')) (self gX)).symm

end DecoratedCobordism

end Canon

end
