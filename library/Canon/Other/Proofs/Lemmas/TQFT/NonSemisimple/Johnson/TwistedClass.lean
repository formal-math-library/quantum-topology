import Canon.Other.Proofs.Lemmas.Manifold.InverseOn
import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyArcs
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Image
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Class
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SplitData
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel

/-!
# Twists of the sublevel of a split triple and the class they glue

A map that on the sublevel of a split triple is a diffeomorphism extending a relabelling of the
surface and fixes the graph pushes the graph forward. The class of the state, moved along the map,
and that of the test glue to a class off the new graph. It agrees with the old class on loops in
either half that the map fixes, and differs on loops through both by what the relabelling does to
paths from the base points.

## Main definitions

* `Canon.ColouredTriple.IsSublevelTwist`

## Main results

* `Canon.ColouredTriple.IsSplitState.exists_twistedClass`
* `Canon.ColouredTriple.IsSplitState.toHomologyHom_twistedClass_arcs`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] (X : ColouredTriple r) {S : DecoratedSurface r}
  (f : X.manifold.carrier → ℝ) (e : S.surface.carrier → X.manifold.carrier)

/-- The map `t` is on an open neighbourhood `V` of the sublevel of `f` and of the graph an
injective orientation-preserving local diffeomorphism, keeps the sublevel, is `φ` on the level,
fixes the graph and is the identity near the graph in the superlevel. -/
structure IsSublevelTwist (φ : S.surface.carrier → S.surface.carrier)
    (t : X.manifold.carrier → X.manifold.carrier) (V : Set X.manifold.carrier) : Prop where
  isOpen : IsOpen V
  sublevel_subset : {x | f x ≤ 0} ⊆ V
  image_subset : X.graph.image ⊆ V
  injOn : InjOn t V
  isLocalDiffeomorphAt : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ t x
  preservesOrientationAt : ∀ x ∈ V,
    PreservesOrientationAt X.manifold.orientation X.manifold.orientation t x
  image_sublevel : t '' {x | f x ≤ 0} = {x | f x ≤ 0}
  apply_param : ∀ y, t (e y) = e (φ y)
  apply_of_mem_image : ∀ x ∈ X.graph.image, t x = x
  eventuallyEq_id : ∀ x ∈ X.graph.image, 0 ≤ f x → t =ᶠ[𝓝 x] id

variable {X f e} {c : X.LevelClass S e} {W : DecoratedCobordism (DecoratedSurface.empty r) S}
  {N : DecoratedCobordism S (DecoratedSurface.empty r)}
  {jW : W.Carrier → X.manifold.carrier} {jN : N.Carrier → X.manifold.carrier}

namespace IsSublevelTwist

variable {φ : S.surface.carrier → S.surface.carrier} {t : X.manifold.carrier → X.manifold.carrier}
  {V : Set X.manifold.carrier} (ht : X.IsSublevelTwist f e φ t V)
include ht

lemma continuousAt {x : X.manifold.carrier} (hx : x ∈ V) : ContinuousAt t x :=
  (ht.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt

lemma nonpos_iff {x : X.manifold.carrier} (hx : x ∈ V) : f (t x) ≤ 0 ↔ f x ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ht.image_sublevel.subset ⟨x, h, rfl⟩⟩
  obtain ⟨y, hy, he⟩ := ht.image_sublevel.superset h
  exact ht.injOn (ht.sublevel_subset hy) hx he ▸ hy

lemma apply_mem_image_iff {x : X.manifold.carrier} (hx : x ∈ V) :
    t x ∈ X.graph.image ↔ x ∈ X.graph.image := by
  refine ⟨fun h ↦ ?_, fun h ↦ (ht.apply_of_mem_image x h).symm ▸ h⟩
  rw [← ht.injOn (ht.image_subset h) hx (ht.apply_of_mem_image _ h)]
  exact h

lemma mfderiv_eq_id {x : X.manifold.carrier} (hx : x ∈ X.graph.image) (hf : 0 ≤ f x) (v : E3) :
    (differential (𝓡 3) (𝓡 3) t x v : E3) = v := by
  rw [differential, (ht.eventuallyEq_id x hx hf).mfderiv_eq, mfderiv_id]
  rfl

/-- The image of the graph of the triple under the twist: a closed graph at the same points,
covering exactly what the first covers along the twist. -/
theorem exists_graph :
    ∃ G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier,
      G.numEnds = 0 ∧ G.image = X.graph.image ∧
        EmbeddedRibbonGraph.IsCarriedBy t X.graph G ∧
        G.couponsAlong id = X.graph.couponsAlong t ∧
        G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ := by
  obtain ⟨G, hn, him, hcar, hcp, hst⟩ := X.graph.exists_image_of_injOn ht.isOpen ht.injOn
    (fun x hx ↦ (ht.isLocalDiffeomorphAt x hx).contMDiffAt.contMDiffWithinAt)
    (fun x hx ↦ (bijective_differential (ht.isLocalDiffeomorphAt x hx) (by simp)).injective)
    ht.image_subset
  exact ⟨G, hn.trans X.isClosed,
    him.trans ((image_congr ht.apply_of_mem_image).trans (image_id' _)), hcar, hcp, hst⟩

/-- The inverse of the twist on the image of its neighbourhood. -/
lemma exists_inverse :
    ∃ u : X.manifold.carrier → X.manifold.carrier, IsOpen (t '' V) ∧ (∀ x ∈ V, u (t x) = x) ∧
      (∀ y ∈ t '' V, t (u y) = y) ∧ MapsTo u (t '' V) V ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ u (t '' V) ∧
      (∀ y ∈ t '' V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ u y) ∧
      ∀ p ∈ X.graph.image, u p = p := by
  rcases isEmpty_or_nonempty X.manifold.carrier with hX | hX
  · exact ⟨id, isOpen_discrete _, isEmptyElim, isEmptyElim, isEmptyElim, fun y ↦ isEmptyElim y,
      isEmptyElim, isEmptyElim⟩
  have hu : ∀ x ∈ V, invFunOn t V (t x) = x := fun x hx ↦ ht.injOn.leftInvOn_invFunOn hx
  have hU : IsOpen (t '' V) :=
    IsLocalDiffeomorphOn.isOpen_image (fun x ↦ ht.isLocalDiffeomorphAt x.1 x.2) ht.isOpen
      subset_rfl
  have hus : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFunOn t V) (t '' V) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (map_nhds_and_contMDiffAt_invFunOn ht.isOpen
      (fun y hy ↦ (ht.isLocalDiffeomorphAt y hy).contMDiffAt.contMDiffWithinAt) ht.injOn hx
      (bijective_differential (I := 𝓡 3) (J := 𝓡 3) (f := t) (ht.isLocalDiffeomorphAt x hx)
        (by simp))).2.contMDiffWithinAt
  have hmaps : MapsTo (invFunOn t V) (t '' V) V := fun y hy ↦ invFunOn_mem hy
  have hr : ∀ y ∈ t '' V, t (invFunOn t V y) = y := fun y hy ↦ invFunOn_eq hy
  exact ⟨invFunOn t V, hU, hu, hr, hmaps, hus, fun y hy ↦
    InvOn.isLocalDiffeomorphAt (g := t) ⟨fun z hz ↦ hr z hz, fun z hz ↦ hu z hz⟩ hU ht.isOpen
      hmaps (mapsTo_image t V) hus
      (fun z hz ↦ (ht.isLocalDiffeomorphAt z hz).contMDiffAt.contMDiffWithinAt) hy,
    fun p hp ↦ (congrArg (invFunOn t V) (ht.apply_of_mem_image p hp).symm).trans
      (hu p (ht.image_subset hp))⟩

end IsSublevelTwist

/-! ### The halves of a split triple -/

namespace IsSplitState

variable (hW : X.IsSplitState S f e c W jW)
include hW

lemma apply_nonpos (p : W.Carrier) : f (jW p) ≤ 0 :=
  hW.range_eq.subset ⟨p, rfl⟩

lemma apply_mem_image_iff (p : W.Carrier) : jW p ∈ X.graph.image ↔ p ∈ W.graph.image := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hW.image_graph.subset ⟨p, h, rfl⟩).1⟩
  obtain ⟨q, hq, he⟩ := hW.image_graph.superset ⟨h, hW.apply_nonpos p⟩
  exact hW.injective he ▸ hq

/-- A map into the complement of the graph with values in the sublevel lifts to the state. -/
lemma exists_lift {Z : Type} [TopologicalSpace Z] (g : C(Z, ↥X.graph.imageᶜ))
    (hg : ∀ z, f (g z) ≤ 0) :
    ∃ g' : C(Z, W.Complement), ∀ z, jW (g' z) = g z := by
  choose u hu using fun z ↦ hW.range_eq.superset (hg z)
  have hc : Continuous u :=
    (hW.contMDiff.continuous.isClosedEmbedding hW.injective).isEmbedding.continuous_iff.2
      ((continuous_subtype_val.comp g.continuous).congr fun z ↦ (hu z).symm)
  exact ⟨⟨fun z ↦ ⟨u z, fun h ↦ (g z).2 (hu z ▸ (hW.apply_mem_image_iff _).2 h)⟩,
    hc.subtype_mk _⟩, hu⟩

/-- The inclusion of the state off the graph, with the class of the state. -/
lemma exists_map_class : ∃ (k : C(W.Complement, ↥X.graph.imageᶜ))
    (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
    (∀ p, (k p : X.manifold.carrier) = jW p.1) ∧ RelativeCohomologyOne.map k h c = W.omega := by
  let k : C(W.Complement, ↥X.graph.imageᶜ) :=
    ⟨fun p ↦ ⟨jW p.1, fun h ↦ p.2 ((hW.apply_mem_image_iff p.1).1 h)⟩,
      (hW.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (Subtype.val ⁻¹' W.basePoints)
      (Subtype.val ⁻¹' (e '' range S.basePoint)) := by
    rintro p (⟨x, -, -⟩ | ⟨y, hy, hp⟩)
    · exact Empty.elim x
    · exact ⟨y, hy, (hW.apply_outFace y).symm.trans (congrArg jW hp)⟩
  exact ⟨k, hk, fun _ ↦ rfl, hW.map_class k hk fun _ ↦ rfl⟩

end IsSplitState

namespace IsSplitTest

variable (hN : X.IsSplitTest S f e c N jN)
include hN

lemma apply_nonneg (p : N.Carrier) : 0 ≤ f (jN p) :=
  hN.range_eq.subset ⟨p, rfl⟩

lemma apply_mem_image_iff (p : N.Carrier) : jN p ∈ X.graph.image ↔ p ∈ N.graph.image := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hN.image_graph.subset ⟨p, h, rfl⟩).1⟩
  obtain ⟨q, hq, he⟩ := hN.image_graph.superset ⟨h, hN.apply_nonneg p⟩
  exact hN.injective he ▸ hq

/-- A map into the complement of the graph with values in the superlevel lifts to the test. -/
lemma exists_lift {Z : Type} [TopologicalSpace Z] (g : C(Z, ↥X.graph.imageᶜ))
    (hg : ∀ z, 0 ≤ f (g z)) :
    ∃ g' : C(Z, N.Complement), ∀ z, jN (g' z) = g z := by
  choose u hu using fun z ↦ hN.range_eq.superset (hg z)
  have hc : Continuous u :=
    (hN.contMDiff.continuous.isClosedEmbedding hN.injective).isEmbedding.continuous_iff.2
      ((continuous_subtype_val.comp g.continuous).congr fun z ↦ (hu z).symm)
  exact ⟨⟨fun z ↦ ⟨u z, fun h ↦ (g z).2 (hu z ▸ (hN.apply_mem_image_iff _).2 h)⟩,
    hc.subtype_mk _⟩, hu⟩

/-- The inclusion of the test off the graph, with the class of the test. -/
lemma exists_map_class : ∃ (k : C(N.Complement, ↥X.graph.imageᶜ))
    (h : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
    (∀ p, (k p : X.manifold.carrier) = jN p.1) ∧ RelativeCohomologyOne.map k h c = N.omega := by
  let k : C(N.Complement, ↥X.graph.imageᶜ) :=
    ⟨fun p ↦ ⟨jN p.1, fun h ↦ p.2 ((hN.apply_mem_image_iff p.1).1 h)⟩,
      (hN.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (Subtype.val ⁻¹' N.basePoints)
      (Subtype.val ⁻¹' (e '' range S.basePoint)) := by
    rintro p (⟨y, hy, hp⟩ | ⟨x, -, -⟩)
    · exact ⟨y, hy, (hN.apply_inFace y).symm.trans (congrArg jN hp)⟩
    · exact Empty.elim x
  exact ⟨k, hk, fun _ ↦ rfl, hN.map_class k hk fun _ ↦ rfl⟩

end IsSplitTest

/-! ### The twisted class -/

variable {L : DecoratedSurface.Relabelling S S} {t : X.manifold.carrier → X.manifold.carrier}
  {V : Set X.manifold.carrier}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}

/-- The class of the twisted triple: on the sublevel, read along the twist, that of the state, on
the superlevel that of the test. -/
theorem IsSplitState.exists_twistedClass (hs : X.IsSplit S f e)
    (hW : X.IsSplitState S f e c W jW) (hN : X.IsSplitTest S f e c N jN)
    (ht : X.IsSublevelTwist f e L.toDiffeomorph t V) (him : G.image = X.graph.image) :
    ∃ c' : RelativeCohomologyOne ↥G.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' (e '' range S.basePoint)),
      (∃ (k : C(W.Complement, ↥G.imageᶜ))
        (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
        (∀ p, (k p : X.manifold.carrier) = t (jW p.1)) ∧
          RelativeCohomologyOne.map k h c' = W.omega) ∧
      ∃ (k : C(N.Complement, ↥G.imageᶜ))
        (h : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
        (∀ p, (k p : X.manifold.carrier) = jN p.1) ∧
          RelativeCohomologyOne.map k h c' = N.omega := by
  have hV : ∀ p, jW p ∈ V := fun p ↦ ht.sublevel_subset (hW.apply_nonpos p)
  have hi : Injective (t ∘ jW) := fun p q h ↦ hW.injective (ht.injOn (hV p) (hV q) h)
  have hcj : Continuous (t ∘ jW) := continuous_iff_continuousAt.2 fun p ↦
    (ht.continuousAt (hV p)).comp hW.contMDiff.continuous.continuousAt
  have hr : range (t ∘ jW) = {x | f x ≤ 0} := by
    rw [range_comp, hW.range_eq, ht.image_sublevel]
  have hface : ∀ y, t (jW ((W.relabel L).bordism.outFace y)) = e y := fun y ↦ by
    rw [show (W.relabel L).bordism.outFace y =
      W.bordism.outFace (L.toDiffeomorph.symm y) from rfl, hW.apply_outFace, ht.apply_param,
      L.toDiffeomorph.apply_symm_apply]
  let j₁ : (W.relabel L).Carrier → X.manifold.carrier := t ∘ jW
  have hout : j₁ '' (W.relabel L).bordism.outBoundary = range e :=
    (range_comp j₁ (W.relabel L).bordism.outFace).symm.trans (congrArg range (funext hface))
  obtain ⟨f₁, h₁, f₂, h₂, hf₁, hf₂, c', hc₁, hc₂⟩ :=
    DecoratedCobordism.exists_class_of_halves (W.relabel L) N (K := G.image)
      (s := e '' range S.basePoint) (j₁ := j₁) (j₂ := jN) hcj hi hN.contMDiff.continuous
      hN.injective (by erw [hr, hN.range_eq]; exact eq_univ_of_forall fun x ↦ le_total (f x) 0)
      (by erw [hr, hN.range_eq, hout, hs.range_param]; ext x; exact
        (le_antisymm_iff (a := f x) (b := 0)).symm)
      (fun y ↦ (hface y).trans (hN.apply_inFace y).symm)
      (by
        rw [him, hN.image_graph]
        show _ = (t ∘ jW) '' W.graph.image ∪ _
        rw [image_comp, hW.image_graph,
          (image_congr fun x hx ↦ ht.apply_of_mem_image x hx.1).trans (image_id' _),
          ← inter_union_distrib_left]
        exact (inter_eq_self_of_subset_left fun x _ ↦ le_total (f x) 0).symm)
      (by
        have hE : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
          inferInstanceAs (IsEmpty Empty)
        simp only [DecoratedCobordism.basePoints, eq_empty_of_isEmpty (range
          (DecoratedSurface.empty r).basePoint), image_empty, empty_union, union_empty,
          ← image_comp]
        rw [show j₁ ∘ (W.relabel L).bordism.outFace = e from funext hface,
          show jN ∘ N.bordism.inFace = e from funext hN.apply_inFace, union_self])
  refine ⟨c', ⟨f₁, fun p hp ↦ h₁ ((DecoratedCobordism.postcomp_basePoints W.bordism L).superset
    hp), hf₁, ?_⟩, f₂, h₂, hf₂, hc₂⟩
  have hid : MapsTo (ContinuousMap.id W.Complement) (Subtype.val ⁻¹' W.basePoints)
      (Subtype.val ⁻¹' (W.relabel L).basePoints) :=
    fun _ h ↦ (DecoratedCobordism.postcomp_basePoints W.bordism L).superset h
  exact ((RelativeCohomologyOne.map_map _ hid f₁ h₁ c').symm.trans
    (congrArg (RelativeCohomologyOne.map _ hid) hc₁)).trans
    ((RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_id W.omega))

/-- The twisted class takes on the twist of a loop in the state the value the class takes on the
loop. -/
lemma IsSplitState.toHomologyHom_twistedClass (hW : X.IsSplitState S f e c W jW)
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    {c' : RelativeCohomologyOne ↥G.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (e '' range S.basePoint))}
    (hc' : ∃ (k : C(W.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = t (jW p.1)) ∧
        RelativeCohomologyOne.map k h c' = W.omega)
    (γ₀ : C(Circle, W.Complement)) (γ : C(Circle, ↥X.graph.imageᶜ))
    (γ' : C(Circle, ↥G.imageᶜ)) (hγ : ∀ w, (γ w : X.manifold.carrier) = jW (γ₀ w))
    (hγ' : ∀ w, (γ' w : X.manifold.carrier) = t (jW (γ₀ w))) :
    RelativeCohomologyOne.toHomologyHom c' (loopHomologyClass γ') =
      X.omega (loopHomologyClass γ) := by
  obtain ⟨k', h', hk', he'⟩ := hc'
  obtain ⟨k, h, hk, he⟩ := hW.exists_map_class
  rw [← hc, show γ' = k'.comp γ₀ from ContinuousMap.ext fun w ↦
      Subtype.ext ((hγ' w).trans (hk' (γ₀ w)).symm),
    show γ = k.comp γ₀ from ContinuousMap.ext fun w ↦
      Subtype.ext ((hγ w).trans (hk (γ₀ w)).symm), ← singularHomologyMap_loopHomologyClass,
    ← singularHomologyMap_loopHomologyClass, ← RelativeCohomologyOne.toHomologyHom_map k' h',
    ← RelativeCohomologyOne.toHomologyHom_map k h, he', he]

/-- The twisted class takes on a loop in the test the value the class takes on it. -/
lemma IsSplitTest.toHomologyHom_twistedClass (hN : X.IsSplitTest S f e c N jN)
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    {c' : RelativeCohomologyOne ↥G.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (e '' range S.basePoint))}
    (hc' : ∃ (k : C(N.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = jN p.1) ∧ RelativeCohomologyOne.map k h c' = N.omega)
    (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥G.imageᶜ))
    (hγ : ∀ w, 0 ≤ f (γ w)) (hγ' : ∀ w, (γ' w : X.manifold.carrier) = γ w) :
    RelativeCohomologyOne.toHomologyHom c' (loopHomologyClass γ') =
      X.omega (loopHomologyClass γ) := by
  obtain ⟨k', h', hk', he'⟩ := hc'
  obtain ⟨k, h, hk, he⟩ := hN.exists_map_class
  obtain ⟨γ₀, hγ₀⟩ := hN.exists_lift γ hγ
  rw [← hc, show γ' = k'.comp γ₀ from ContinuousMap.ext fun w ↦
      Subtype.ext ((hγ' w).trans ((hγ₀ w).symm.trans (hk' (γ₀ w)).symm)),
    show γ = k.comp γ₀ from ContinuousMap.ext fun w ↦
      Subtype.ext ((hγ₀ w).symm.trans (hk (γ₀ w)).symm), ← singularHomologyMap_loopHomologyClass,
    ← singularHomologyMap_loopHomologyClass, ← RelativeCohomologyOne.toHomologyHom_map k' h',
    ← RelativeCohomologyOne.toHomologyHom_map k h, he', he]

/-- The two classes on a loop of an arc in the test and an arc in the state fixed by the twist. -/
theorem IsSplitState.toHomologyHom_twistedClass_arcs
    (hW : X.IsSplitState S f e c W jW) (hN : X.IsSplitTest S f e c N jN)
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    (ht : X.IsSublevelTwist f e L.toDiffeomorph t V)
    {c' : RelativeCohomologyOne ↥G.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (e '' range S.basePoint))}
    (hcW : ∃ (k : C(W.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = t (jW p.1)) ∧
        RelativeCohomologyOne.map k h c' = W.omega)
    (hcN : ∃ (k : C(N.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = jN p.1) ∧ RelativeCohomologyOne.map k h c' = N.omega)
    (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥G.imageᶜ))
    (hγ' : ∀ w, (γ' w : X.manifold.carrier) = γ w)
    (hup : ∀ w : Circle, 0 ≤ (w : ℂ).im → 0 ≤ f (γ w))
    (hdown : ∀ w : Circle, (w : ℂ).im ≤ 0 → f (γ w) ≤ 0 ∧ t (γ w) = γ w)
    (x₀ x₁ b₀ b₁ : S.Punctured) (h₀ : b₀ ∈ S.baseSet) (h₁ : b₁ ∈ S.baseSet)
    (hx₀ : (γ 1 : X.manifold.carrier) = e x₀)
    (hx₁ : (γ (Circle.exp Real.pi) : X.manifold.carrier) = e x₁)
    (δ₀ : Path b₀ x₀) (δ₁ : Path b₁ x₁) (k₀ : L.punctured x₀ = x₀) (k₁ : L.punctured x₁ = x₁) :
    RelativeCohomologyOne.toHomologyHom c' (loopHomologyClass γ') =
      X.omega (loopHomologyClass γ) +
        (RelativeCohomologyOne.pathValue
            (((δ₁.map L.punctured.continuous).cast rfl k₁.symm).trans δ₁.symm)
            (L.mapsTo_punctured h₁) h₁ S.omega -
          RelativeCohomologyOne.pathValue
            (((δ₀.map L.punctured.continuous).cast rfl k₀.symm).trans δ₀.symm)
            (L.mapsTo_punctured h₀) h₀ S.omega) := by
  obtain ⟨kW', hW', hkW', heW'⟩ := hcW
  obtain ⟨kN', hN', hkN', heN'⟩ := hcN
  obtain ⟨kW, hkW₀, hkW, heW⟩ := hW.exists_map_class
  obtain ⟨kN, hkN₀, hkN, heN⟩ := hN.exists_map_class
  have hexp1 : Circle.exp (Real.pi * (1 + 1)) = 1 := by
    rw [show Real.pi * (1 + 1) = 2 * Real.pi by ring]; exact Circle.exp_two_pi
  let up : C(unitInterval, ↥X.graph.imageᶜ) :=
    γ.comp ⟨fun u ↦ Circle.exp (Real.pi * u), by fun_prop⟩
  let down : C(unitInterval, ↥X.graph.imageᶜ) :=
    γ.comp ⟨fun u ↦ Circle.exp (Real.pi * (1 + u)), by fun_prop⟩
  have him_up : ∀ u : unitInterval, 0 ≤ (Circle.exp (Real.pi * u) : ℂ).im := fun u ↦ by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le u.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le u.2.2)
  have him_down : ∀ u : unitInterval, (Circle.exp (Real.pi * (1 + u)) : ℂ).im ≤ 0 := fun u ↦ by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show Real.pi * (1 + u) = Real.pi * u + Real.pi by ring, Real.sin_add_pi, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le u.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le u.2.2)
  obtain ⟨αN, hαN⟩ := hN.exists_lift up fun u ↦ hup _ (him_up u)
  obtain ⟨βW, hβW⟩ := hW.exists_lift down fun u ↦ (hdown _ (him_down u)).1
  let α : Path (N.inPunctured x₀) (N.inPunctured x₁) :=
    { toContinuousMap := αN
      source' := Subtype.ext (hN.injective <| (hαN 0).trans <|
        (congrArg (fun w ↦ (γ w : X.manifold.carrier)) (by simp)).trans <|
          hx₀.trans (hN.apply_inFace x₀.1).symm)
      target' := Subtype.ext (hN.injective <| (hαN 1).trans <|
        (congrArg (fun w ↦ (γ w : X.manifold.carrier)) (by simp)).trans <|
          hx₁.trans (hN.apply_inFace x₁.1).symm) }
  let β : Path (W.outPunctured x₁) (W.outPunctured x₀) :=
    { toContinuousMap := βW
      source' := Subtype.ext (hW.injective <| (hβW 0).trans <|
        (congrArg (fun w ↦ (γ w : X.manifold.carrier)) (by simp)).trans <|
          hx₁.trans (hW.apply_outFace x₁.1).symm)
      target' := Subtype.ext (hW.injective <| (hβW 1).trans <|
        (congrArg (fun w ↦ (γ w : X.manifold.carrier))
          (by simp only [ContinuousMap.coe_mk, Set.Icc.coe_one]; exact hexp1)).trans <|
          hx₀.trans (hW.apply_outFace x₀.1).symm) }
  rw [← hc]
  refine (RelativeCohomologyOne.toHomologyHom_eq_add_of_arcs (a := kW) (a' := kW') (b := kN)
    (b' := kN') (i := W.outPunctured) (i' := N.inPunctured) (τ := L.punctured) hkW₀ hW' hkN₀ hN'
    W.mapsTo_outPunctured N.mapsTo_inPunctured L.mapsTo_punctured (fun y ↦ Subtype.ext ?_)
    (fun y ↦ Subtype.ext ?_) c c' (heW'.trans heW.symm) (heN'.trans heN.symm) γ γ' h₀ h₁ α β
    (fun u ↦ Subtype.ext ((hkN (α u)).trans (hαN u)))
    (fun u ↦ Subtype.ext ((hkN' (α u)).trans ((hαN u).trans (hγ' _).symm)))
    (fun u ↦ Subtype.ext ((hkW (β u)).trans (hβW u)))
    (fun u ↦ Subtype.ext ((hkW' (β u)).trans ((congrArg t (hβW u)).trans
      ((hdown _ (him_down u)).2.trans (hγ' _).symm))))
    δ₀ δ₁ k₀ k₁).trans ?_
  · exact (hkW (W.outPunctured y)).trans ((hW.apply_outFace y.1).trans
      ((hN.apply_inFace y.1).symm.trans (hkN (N.inPunctured y)).symm))
  · rw [hkW', hkN']
    show t (jW (W.bordism.outFace (L.toDiffeomorph.symm y.1))) = jN (N.bordism.inFace y.1)
    rw [hW.apply_outFace, ht.apply_param, L.toDiffeomorph.apply_symm_apply, hN.apply_inFace]
  · rw [heW, W.map_outPunctured_omega]


end Canon.ColouredTriple

end
