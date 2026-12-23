import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Local
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Thickening
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ComponentPairing

/-!
# The local form of asymptotic faithfulness for surfaces with several components

A diffeomorphism of a closed oriented surface that moves a class moves one that comes from a
single component. Put that component in the first handlebody. If the component is preserved, the
difference of the class and its image lives on it; otherwise the image lives on the other
components and pairs there like a scalar. So separation by pairings for connected surfaces gives
it for moved classes of every closed surface.

## Main results

* `Canon.QuantumRep.exists_isPairingSeparated_moved`: a moved class with separated difference;
* `Canon.QuantumRep.exists_forall_quantumRepresentation_ne_one_of_connected`: a moved class is
  seen at all large levels, given separation for connected surfaces.
* `Canon.QuantumRep.eventually_quantumRepresentation_ne_one_of_connected`: the local form of
  asymptotic faithfulness, given separation for connected surfaces.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'} {R : Type*} [CommRing R] {A : Rˣ}

/-- Equal embeddings induce the same map of skein algebras. -/
lemma map_apply_congr {f g : F → F'} (hf : ContMDiff I J ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o o' f) (hg : ContMDiff I J ∞ g) (hgi : Injective g)
    (hgo : IsOrientationPreserving o o' g) (h : f = g) (x : SkeinAlgebra o R A) :
    inducedMap R A hf hfi hfo x = inducedMap R A hg hgi hgo x := by
  subst h
  rfl

/-- A self-embedding that maps one open set into another carries the skeins of the first to those
of the second. -/
lemma exists_map_mapOpens {f : F → F} (hf : ContMDiff I I ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o f) {U W : Opens F} (h : ∀ x ∈ U, f x ∈ W)
    (y : SkeinAlgebra (o.restrict U) R A) :
    ∃ y' : SkeinAlgebra (o.restrict W) R A,
      inducedMap R A hf hinj ho (mapOpens o R A U y) = mapOpens o R A W y' := by
  have hv : ∀ (V : Opens F), ContMDiff I I ∞ (Subtype.val : V → F) := fun V =>
    contMDiff_subtype_val
  let ψ : U → W := fun x => ⟨f x, h x x.2⟩
  have hψ : ContMDiff I I ∞ ψ := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ ψ univ x).1 ((hf.comp (hv U)) x)
  have hψo : IsOrientationPreserving (o.restrict U) (o.restrict W) ψ := fun x =>
    PreservesOrientationAt.of_comp_left (o'' := o) (g := Subtype.val)
      (o.isOrientationPreserving_restrict W (ψ x))
      ((ho.comp (o.isOrientationPreserving_restrict U) (hf.mdifferentiable (by simp))
        ((hv U).mdifferentiable (by simp))) x)
      ((hv W).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
  have hψi : Injective ψ := fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))
  refine ⟨inducedMap R A hψ hψi hψo y, ?_⟩
  rw [mapOpens, mapOpens, ← map_map hf hinj ho (hv U) Subtype.val_injective
      (o.isOrientationPreserving_restrict U),
    ← map_map (hv W) Subtype.val_injective (o.isOrientationPreserving_restrict W) hψ hψi hψo]

/-- An embedding that moves a skein moves one that comes from a single component. -/
lemma exists_component_moved [LocallyConnectedSpace F] {f : F → F} (hf : ContMDiff I I ∞ f)
    (hinj : Injective f) (ho : IsOrientationPreserving o o f)
    (hx : ∃ x, inducedMap R A hf hinj ho x ≠ x) :
    ∃ (p : F) (y : SkeinAlgebra (o.restrict ⟨connectedComponent p, isOpen_connectedComponent⟩) R A),
      inducedMap R A hf hinj ho (mapOpens o R A _ y) ≠ mapOpens o R A _ y := by
  obtain ⟨L, hL⟩ := exists_map_mk_ne hf hinj ho hx
  by_contra! h
  have hle : (⨆ p : F,
      (mapOpens o R A ⟨connectedComponent p, isOpen_connectedComponent⟩).range) ≤
        AlgHom.equalizer (inducedMap R A hf hinj ho) (AlgHom.id R _) :=
    iSup_le fun p => by
      rintro _ ⟨y, rfl⟩
      exact h p y
  exact hL (hle (mk_mem_adjoin_components R A L))

end SkeinAlgebra

namespace IsBoundaryCollar

open Skein.SpaceBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [IsManifold I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {oG : ManifoldOrientation I G} {o : ManifoldOrientation J F} {R : Type*} [CommRing R] {A : Rˣ}
  {genera : List ℕ} {d : G × openUnitInterval → standardHandlebodyUnion genera}
  (hd : IsBoundaryCollar (Skein.thickeningOrientation oG)
    (standardHandlebodyOrientation genera) d)

/-- The pairing of a skein moved by an embedding is its bracket along the composite. -/
lemma pairing_map {e : F → G} (he : ContMDiff J I ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving o oG e)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image
      (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))))
    (x : SkeinAlgebra o R A) :
    pairing hd K hK (SkeinAlgebra.inducedMap R A he hei heo x) =
      spaceBracket A (SkeinModule.unionMap R A
        (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK
        (SkeinModule.map R A (hd.contMDiff_upperEmbedding he) (hd.injective_upperEmbedding hei)
          (hd.isOrientationPreserving_upperEmbedding he heo) x)) := by
  refine LinearMap.congr_fun
    (f := (pairing hd K hK).comp (SkeinAlgebra.inducedMap R A he hei heo).toLinearMap)
    (g := (spaceBracket A).comp ((SkeinModule.unionMap R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K
      hK).comp
      (SkeinModule.map R A (hd.contMDiff_upperEmbedding he) (hd.injective_upperEmbedding hei)
        (hd.isOrientationPreserving_upperEmbedding he heo)))) (SkeinModule.hom_ext fun L => ?_) x
  show pairing hd K hK (SkeinAlgebra.inducedMap R A he hei heo (SkeinAlgebra.mk o R A L)) = _
  rw [SkeinAlgebra.inducedMap_mk, pairing_mk]
  refine Eq.trans ?_ (congrArg (spaceBracket A) ((congrArg _ (SkeinModule.map_mk ..)).trans
    (BHMVPlanar.unionMap_eq_joinClass A _ K hK))).symm
  rw [FramedLink.map_map_comp]
  exact congrArg (fun M => spaceBracket A (Skein.joinClass R A (BHMVPlanar.inSpace M) K))
    (L.map_congr rfl)

end IsBoundaryCollar

namespace QuantumRep

open SkeinAlgebra Skein.SpaceBracket

variable {S : ClosedOrientedManifold 2}
  (hconn : ∀ Y : ClosedOrientedManifold 2, ConnectedSpace Y.carrier →
    ∀ z : SkeinAlgebra Y.orientation ℂ[T;T⁻¹] genericParameter, z ≠ 0 →
      ∃ (g : ℕ) (c : Y.carrier × openUnitInterval → standardHandlebodyUnion [g])
        (hc : IsBoundaryCollar (Skein.thickeningOrientation Y.orientation)
          (standardHandlebodyOrientation [g]) c)
        (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint K.image
          (range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))),
        IsBoundaryCollar.pairing hc K hK z ≠ 0)

include hconn in
/-- If a diffeomorphism of a closed oriented surface moves a generic skein, it moves one whose
difference with its image is separated by pairings. -/
theorem exists_isPairingSeparated_moved
    (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (hφ : ∃ x, SkeinAlgebra.inducedMap ℂ[T;T⁻¹] genericParameter φ.2.1.1
      (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 x ≠ x) :
    ∃ x, IsPairingSeparated (SkeinAlgebra.inducedMap ℂ[T;T⁻¹] genericParameter φ.2.1.1
      (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 x - x) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  set f : S.carrier ≃ₜ S.carrier := (φ : S.carrier ≃ₜ S.carrier)
  obtain ⟨p, y, hy⟩ := exists_component_moved φ.2.1.1 f.injective φ.2.2.1 hφ
  let U : Opens S.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let V : Opens S.carrier := ⟨(connectedComponent p)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hU : IsClosed (U : Set S.carrier) := isClosed_connectedComponent
  have hV : IsClosed (V : Set S.carrier) := isOpen_connectedComponent.isClosed_compl
  obtain ⟨e, hev, heo⟩ := S.exists_diffeomorph_parts hU hV isCompl_compl
  obtain ⟨l, c', hc'⟩ := StandardCollar.exists_isBoundaryCollar_closedSurface (S.part V hV)
  have hY : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hi : ∀ u : U, e.symm (u : S.carrier) = Sum.inl u := fun u => by
    refine e.injective ?_
    show e (e.symm _) = e _
    rw [e.apply_symm_apply, hev]
    rfl
  have hr : ∀ v : V, e.symm (v : S.carrier) = Sum.inr v := fun v => by
    refine e.injective ?_
    show e (e.symm _) = e _
    rw [e.apply_symm_apply, hev]
    rfl
  have hinl : ∀ w, SkeinAlgebra.inducedMap ℂ[T;T⁻¹] genericParameter e.symm.contMDiff e.symm.injective
      heo.symm_diffeomorph (mapOpens S.orientation _ genericParameter U w) =
      SkeinAlgebra.inducedMap ℂ[T;T⁻¹] genericParameter ContMDiff.inl Sum.inl_injective
        ((S.orientation.restrict U).isOrientationPreserving_inl (S.orientation.restrict V)) w :=
    fun w => (map_map _ _ _ _ _ _ w).symm.trans (map_apply_congr _ _ _ _ _ _ (funext hi) w)
  have hinr : ∀ w, SkeinAlgebra.inducedMap ℂ[T;T⁻¹] genericParameter e.symm.contMDiff e.symm.injective
      heo.symm_diffeomorph (mapOpens S.orientation _ genericParameter V w) =
      SkeinAlgebra.inducedMap ℂ[T;T⁻¹] genericParameter ContMDiff.inr Sum.inr_injective
        ((S.orientation.restrict U).isOrientationPreserving_inr (S.orientation.restrict V)) w :=
    fun w => (map_map _ _ _ _ _ _ w).symm.trans (map_apply_congr _ _ _ _ _ _ (funext hr) w)
  have himg : ∀ x ∈ U, f x ∈ connectedComponent (f p) := fun x hx =>
    f.continuous.image_connectedComponent_subset p ⟨x, hx, rfl⟩
  suffices hsuff : ∃ (a : SkeinAlgebra (S.orientation.restrict U) ℂ[T;T⁻¹] genericParameter)
      (b : SkeinAlgebra (S.orientation.restrict V) ℂ[T;T⁻¹] genericParameter),
      SkeinAlgebra.inducedMap ℂ[T;T⁻¹] genericParameter φ.2.1.1 f.injective φ.2.2.1
          (mapOpens S.orientation _ genericParameter U y) -
        mapOpens S.orientation _ genericParameter U y =
        mapOpens S.orientation _ genericParameter U a +
          mapOpens S.orientation _ genericParameter V b ∧
        a + IsBoundaryCollar.pairing hc' _ (IsBoundaryCollar.disjoint_image_empty _) b • 1 ≠ 0 by
    obtain ⟨a, b, hab, hne⟩ := hsuff
    obtain ⟨g, c, hc, K, hK, hp⟩ := hconn (S.part U hU) hY _ hne
    obtain ⟨K', hK', hpair⟩ :=
      IsBoundaryCollar.exists_pairing_sum hc hc' (BHMVPlanar.spanSpace _ _) b a K hK
    refine ⟨mapOpens S.orientation _ genericParameter U y,
      (S.part U hU).disjointUnion (S.part V hV), g :: l, _, hc.union hc', e.symm,
      e.symm.contMDiff, e.symm.injective, heo.symm_diffeomorph, K', hK', ?_⟩
    intro h
    refine hp (hpair.symm.trans ?_)
    rw [← hinl, ← hinr, ← map_add, ← hab]
    exact (IsBoundaryCollar.pairing_map (hc.union hc') e.symm.contMDiff e.symm.injective
      heo.symm_diffeomorph K' hK' _).trans h
  by_cases hfp : f p ∈ connectedComponent p
  · obtain ⟨a, ha⟩ := exists_map_mapOpens φ.2.1.1 f.injective φ.2.2.1 (W := U)
      (fun x hx => by
        show f x ∈ connectedComponent p
        rw [connectedComponent_eq hfp]
        exact himg x hx) y
    refine ⟨a - y, 0, by rw [ha, map_sub, map_zero, add_zero], ?_⟩
    rw [map_zero, zero_smul, add_zero, sub_ne_zero]
    exact fun h => hy (ha.trans (congrArg _ h))
  · obtain ⟨b, hb⟩ := exists_map_mapOpens φ.2.1.1 f.injective φ.2.2.1 (U := U) (W := V)
      (fun x hx hxU => hfp (connectedComponent_eq hxU ▸
        connectedComponent_eq (himg x hx) ▸ mem_connectedComponent)) y
    refine ⟨-y, b, by rw [hb, map_neg, sub_eq_neg_add], fun h => hy ?_⟩
    rw [neg_add_eq_zero] at h
    rw [h, map_smul, map_smul, map_one, map_one]

include hconn in
/-- A diffeomorphism that moves an element at some specialisation of the generic parameter acts
non-trivially at the primitive roots of unity of all large orders divisible by four, given
separation by pairings for connected surfaces. -/
theorem exists_forall_quantumRepresentation_ne_one_of_connected
    (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    {T : Type*} [CommRing T] (ρ : ℂ →+* T) (A : Tˣ)
    (hφ : ∃ x, SkeinAlgebra.inducedMap T A φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 x ≠ x) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (4 * r) →
      quantumRepresentation S.orientation ℂ a (MappingClassGroup.mk S.orientation ∅ φ) ≠ 1 := by
  obtain ⟨L, hL⟩ := exists_generic_ne_zero_of_moved φ.2.1.1
    (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 ρ A hφ
  obtain ⟨x, G, genera, c, hc, e, he, hei, heo, K, hK, hx⟩ :=
    exists_isPairingSeparated_moved hconn φ ⟨_, fun h => hL (sub_eq_zero.2 h)⟩
  obtain ⟨r₀, hr₀⟩ := exists_forall_specialize_notMem_nullSkeinIdeal hc he hei heo hK hx
  refine ⟨r₀, fun r hr a ha => quantumRepresentation_ne_one_of_notMem φ
    (x := SkeinAlgebra.specialize (RingHom.id ℂ) a x) ?_⟩
  rw [← SkeinAlgebra.specialize_map, ← map_sub]
  exact hr₀ r hr a ha

include hconn in
/-- The local form of asymptotic faithfulness for every closed oriented surface, given separation
by pairings for connected ones. -/
theorem eventually_quantumRepresentation_ne_one_of_connected
    (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (hφ : ∃ x, SkeinAlgebra.inducedMap (PowerSeries ℂ) formalParameter φ.2.1.1
      (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 x ≠ x) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      quantumRepresentation S.orientation ℂ (-levelRoot k)
        (MappingClassGroup.mk S.orientation ∅ φ) ≠ 1 := by
  obtain ⟨r₀, h⟩ := exists_forall_quantumRepresentation_ne_one_of_connected hconn φ
    PowerSeries.C formalParameter hφ
  exact ⟨r₀, fun k hk => h (k + 2) (by omega) _ (isPrimitiveRoot_neg_levelRoot k)⟩

end QuantumRep

end Canon

end
