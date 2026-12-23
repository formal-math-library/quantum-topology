/-
Two modular functors with the same spheres of boxes agree in genus zero.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Components
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutDisjoint
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.GenusZero.Shift

/-!
# Genus zero from the spheres of boxes

Two modular functors with box data agree on all surfaces of rank zero once the glueing
isomorphisms of one are rescaled label by label: the normalised comparison of the spheres has one
factor for each label, and every glueing with a connected result of rank zero joins two spheres.

The declarations lie in `FarTopology.ConformalBlocks.SkeinVacua`, so that they can be used
together with the existence of vacua modular functors.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.exists_split_of_glueing_rankZero`: the two spheres.
* `FarTopology.ConformalBlocks.SkeinVacua.exists_isComparisonOn_zero`: genus zero.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology Set Topology
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks.SkeinVacua

/-- **A glueing with a connected result of rank zero joins two spheres**, the first point on
one and the second on the other. -/
theorem exists_split_of_glueing_rankZero {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (hS' : IsSphere S') :
    ∃ (A B : MarkedSurface) (φ : Morphism.MarkedDiffeo (A.union B) S) (a : A.points) (b : B.points),
      IsSphere A ∧ IsSphere B ∧ φ.1 (Sum.inl a.1) = p ∧ φ.1 (Sum.inr b.1) = q := by
  have := hS'.1
  have hS : ¬ ConnectedSpace S.surface.carrier := fun hc => by
    obtain ⟨β, -, hβ⟩ := exists_class_crossing_seam G
    have := hS'.subsingleton_cohomology
    exact hβ (Subsingleton.elim _ _)
  have hq := snd_notMem_connectedComponent_fst G hS
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨A, B, φ, hA, hB, -⟩ := Comparison.exists_union_markedDiffeo S (connectedComponent p.1)
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  -- there is no third component
  have hcompl : (connectedComponent p.1)ᶜ = connectedComponent q.1 := by
    refine subset_antisymm (fun z hz => ?_) fun z hz hzp => hq ?_
    · have := CurveGlueing.t2Space_pinch (p : S.surface.carrier) (q : S.surface.carrier)
      set n := pinchMap (p : S.surface.carrier) q
      set U := connectedComponent p.1 ∪ connectedComponent q.1
      have hUo : IsOpen U := isOpen_connectedComponent.union isOpen_connectedComponent
      have hU : IsClopen (n '' U) :=
        ⟨((isClosed_connectedComponent.union isClosed_connectedComponent).isCompact.image
            n.continuous).isClosed,
          isOpen_image_pinchMap hUo (iff_of_true (Or.inl mem_connectedComponent)
            (Or.inr mem_connectedComponent))⟩
      have hu := (hU.preimage G.continuous_pinch).eq_univ
        ⟨G.seam (S.ray p), _, Or.inl mem_connectedComponent,
          congrArg n (G.collapse_seam _).symm⟩
      obtain ⟨y, hy⟩ := surjective_pinchMap_collapse G (n z)
      obtain ⟨x, hx, hxy⟩ : n (G.collapse y) ∈ n '' U := hu.ge (mem_univ y)
      rcases (pinchMap_eq_iff _ _ _ _).1 (hxy.trans hy) with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hx.resolve_left hz, mem_connectedComponent, absurd mem_connectedComponent hz]
    · rw [connectedComponent_eq hzp, ← connectedComponent_eq hz]
      exact mem_connectedComponent
  have hconn : ∀ (T : MarkedSurface) (i : T.surface.carrier → S.surface.carrier) (s : S.points),
      IsInducing i → range i = connectedComponent s.1 → ConnectedSpace T.surface.carrier := by
    intro T i s hi hr
    refine connectedSpace_iff_univ.2 ⟨?_, hi.isPreconnected_image.1 ?_⟩
    · obtain ⟨x, -⟩ := hr.ge mem_connectedComponent
      exact ⟨x, mem_univ _⟩
    · rw [image_univ, hr]
      exact isPreconnected_connectedComponent
  have hrank := hasRankLE_of_glueing G hS'.2
  obtain ⟨hA0, hB0⟩ := Comparison.hasRankLE_of_union ((hasRankLE_iff φ 0).2 hrank)
  obtain ⟨u, hu⟩ := hA.ge mem_connectedComponent
  obtain ⟨v, hv⟩ : q.1 ∈ range (φ.1 ∘ Sum.inr) := by
    rw [hB, hcompl]
    exact mem_connectedComponent
  refine ⟨A, B, φ, ⟨u, ?_⟩, ⟨v, ?_⟩, ⟨hconn A _ p ?_ hA, hA0⟩,
    ⟨hconn B _ q ?_ (hB.trans hcompl), hB0⟩, hu, hv⟩
  · exact Finset.inl_mem_disjSum.1 ((φ.2.apply_mem_points_iff (Sum.inl u)).1
      ((congrArg (· ∈ S.points) hu).mpr p.2))
  · exact Finset.inr_mem_disjSum.1 ((φ.2.apply_mem_points_iff (Sum.inr v)).1
      ((congrArg (· ∈ S.points) hv).mpr q.2))
  · exact φ.1.toHomeomorph.isInducing.comp IsEmbedding.inl.isInducing
  · exact φ.1.toHomeomorph.isInducing.comp IsEmbedding.inr.isInducing

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ} {β : Λ}

/-- The components of a rescaled functor. -/
theorem pairComponent_rescale (u : Λ → ℂˣ) {A B Z : Labeled Λ} {a : A.toMarkedSurface.points}
    {b : B.toMarkedSurface.points} {c : _}
    {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
      Z.toMarkedSurface} (h : IsPairLabelling G) (x : W.obj Z) :
    pairComponent (rescale u W) h x = (u (A.label a) : ℂ) • pairComponent W h x := by
  show W.unionIso A B (W.map (pairHom h)
    (scaleComponents u _ (W.glueIso G Z.label x) (A.label a))) = _
  rw [scaleComponents_apply, map_smul, map_smul]
  rfl

/-- **Genus zero**: box data give a comparison on the surfaces of rank zero with a rescaled
functor. -/
theorem exists_isComparisonOn_zero (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W)
    (D : BoxData V W β) (hβ : β ≠ LabelSet.one) :
    ∃ (a : Λ → ℂˣ) (I : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] (rescale a W).obj X),
      IsComparisonOn V (rescale a W) (HasRankLE 0) I := by
  obtain ⟨D', J, e, hJ, hdisc⟩ := exists_normalised hV hW D hβ
  have hJs := isSphereFamily_of_clusterExtension hJ
  obtain ⟨u, hu⟩ := exists_labelFactor hV hW hJ hβ fun X q hX =>
    hasFactor_of_boxy_right hV hW hJ (isBoxy_unitDisc β).1 hdisc X q hX
  have hall : ∀ (A : Labeled Λ) a, IsSphere A.toMarkedSurface → ∀ (B : Labeled Λ) b,
      IsSphere B.toMarkedSurface → HasFactor J A a B b (u (A.label a)) := fun A a hA =>
    hasFactor_of_boxy_left hJ (μ := A.label a) (fun A' a' hA' hl =>
      hasFactor_of_boxy_right hV hW hJ hA'.1 fun B b hB => hl ▸ hu A' a' hA' B b hB) A a hA rfl
  refine ⟨fun μ => (u μ)⁻¹, ?_⟩
  set W' := rescale (fun μ => (u μ)⁻¹) W
  obtain ⟨I, hIJ, hIu, hIb, hIn, hIg⟩ :=
    Comparison.exists_isComparisonOn_of_connected (W := W') hV hW 0 J
      (fun A hc h0 => hJs.bijective A ⟨hc, h0⟩)
      (fun A B f hc h0 x => hJs.natural A B f ⟨hc, h0⟩ (by
        obtain ⟨φ, -⟩ := Quot.exists_rep f.toMorphism.isotopyClass
        exact IsSphere.of_markedDiffeo φ ⟨hc, h0⟩) x)
  refine ⟨I, hIb, fun A B f hA _ => hIn A B f hA, hIu, fun G l hS hS' => ?_⟩
  refine @hIg 0 (fun {S S'} {p q} {c} G l hc hS hS' => ?_) _ _ _ _ _ G l hS hS'
  have hsph : IsSphere S' := ⟨hc, hS'⟩
  obtain ⟨A, B, φ, a, b, hA, hB, hp, hq⟩ := exists_split_of_glueing_rankZero G hsph
  have := hsph.subsingleton_cohomology
  obtain ⟨p', q', c', G₂, hp', hq', hG₂⟩ :=
    exists_glueing_of_source_markedDiffeo G ⟨φ.1.symm, φ.2.symm⟩
  obtain rfl : p' = sumInl A B a :=
    Subtype.ext (hp'.symm.trans ((φ.1.toEquiv.symm_apply_eq).2 hp.symm))
  obtain rfl : q' = sumInr A B b :=
    Subtype.ext (hq'.symm.trans ((φ.1.toEquiv.symm_apply_eq).2 hq.symm))
  have hglued : G₂.IsGluedMorphism G ⟨Quot.mk _ φ, 0⟩ (Morphism.id S') :=
    ⟨rfl, φ, ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩, rfl, rfl, hp, hq,
      fun y _ => ((congrArg φ.1 (hG₂ y)).trans (φ.1.apply_symm_apply _)).symm⟩
  have h0 : HasRankLE 0 (A.union B) := hA.2.union hB.2
  suffices key : I (Labeled.mk S' l) = glueTransport V W' I G₂ l by
    refine LinearMap.ext fun x => ?_
    have e := glueTransport_natural (W := W') I G₂ G (l := l) (l₂ := l) (𝟙 _) _ hglued
      (fun m m₂ f => hIn _ _ f h0) x
    rw [V.map_id, W'.map_id] at e
    exact (LinearMap.congr_fun key x).trans e.symm
  refine LinearMap.ext fun x => (W'.glueIso G₂ l).injective (DFinsupp.ext fun μ => ?_)
  refine Eq.trans ?_ (glueIso_glueTransport_apply I G₂ l x μ).symm
  let A' : Labeled Λ := Labeled.mk A fun z => G₂.label l μ (sumInl A B z)
  let B' : Labeled Λ := Labeled.mk B fun z => G₂.label l μ (sumInr A B z)
  have hμ : A'.label a = μ := G₂.label_left l μ
  have h : IsPairLabelling (A := A') (B := B') (Z := Labeled.mk S' l) G₂ := fun z => by
    show G₂.label l (A'.label a) z = _
    rw [hμ]
    obtain ⟨(u | u), hu⟩ := z <;> rfl
  have hfac : pairComponent W' h (I (Labeled.mk S' l) x) =
      TensorProduct.map (I A') (I B') (pairComponent V h x) := by
    rw [hIJ (Labeled.mk S' l) hc hS', hIJ A' hA.1 hA.2, hIJ B' hB.1 hB.2]
    refine (pairComponent_rescale (W := W) (fun μ => (u μ)⁻¹) h (J (Labeled.mk S' l) x)).trans ?_
    refine (congrArg _ (hall A' a hA B' b hB (Labeled.mk S' l) c' G₂ h hsph x)).trans ?_
    exact (smul_smul _ _ _).trans ((congrArg (· • _) (Units.inv_mul _)).trans (one_smul ℂ _))
  have hkey : W'.glueIso G₂ l (I (Labeled.mk S' l) x) (A'.label a) =
      I (Labeled.mk (A.union B) (G₂.label l (A'.label a)))
        (V.glueIso G₂ l x (A'.label a)) := by
    refine (bijective_map W' (pairHom h)).injective ((W'.unionIso A' B').injective ?_)
    refine hfac.trans ((hIu A' B' hA.2 hB.2 _).symm.trans (congrArg (W'.unionIso A' B') ?_))
    exact hIn _ _ (pairHom h) h0 _
  generalize A'.label a = ν at hμ hkey
  subst hμ
  exact hkey

end FarTopology.ConformalBlocks.SkeinVacua
