import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.GluedRelation
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureVertical
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Blowup

/-!
# The relation of the exterior of tubes is Lagrangian

For tubes inside a bordism with empty source the classes of the complement of the cores are those
of the blown up bordism from the tori, so their relation is Lagrangian. Filling along meridians or
longitudes and composing then give its images and preimages exactly.

## Main results

* `Canon.Bordism.isLagrangian_exteriorRelation`
* `Canon.Bordism.relationImage_exteriorRelation_ker_fst`
* `Canon.Bordism.IsSurgeryAlong.relationImage_exteriorRelation_ker_snd`
* `Canon.Bordism.relationPreimage_exteriorRelation_comp`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- Every subspace of a trivial space is Lagrangian. -/
theorem IsLagrangian.of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V] [Subsingleton V]
    (b : LinearMap.BilinForm ℝ V) (L : Submodule ℝ V) : IsLagrangian b L :=
  Subsingleton.elim _ _

namespace TubeExterior

open Canon.Manifold (halfLineCoord halfLineMk)

/-- Radial projection of the punctured open unit disc, along the circle, to the unit circle. -/
def normalize (p : Circle × ℂ) : Circle × ℂ := (p.1, p.2 / ((min 1 ‖p.2‖ : ℝ) : ℂ))

theorem continuousAt_normalize {p : Circle × ℂ} (hp : p.2 ≠ 0) : ContinuousAt normalize p := by
  have h0 : (min 1 ‖p.2‖ : ℝ) ≠ 0 := (lt_min one_pos (norm_pos_iff.2 hp)).ne'
  have : ContinuousAt (fun q : Circle × ℂ => ((min 1 ‖q.2‖ : ℝ) : ℂ)) p := by fun_prop
  exact continuousAt_fst.prodMk (continuousAt_snd.div this (by exact_mod_cast h0))

theorem normalize_snd_ne_zero {p : Circle × ℂ} (hp : p.2 ≠ 0) : (normalize p).2 ≠ 0 :=
  div_ne_zero hp (by exact_mod_cast (lt_min one_pos (norm_pos_iff.2 hp)).ne')

theorem normalize_of_one_le {p : Circle × ℂ} (hp : 1 ≤ ‖p.2‖) : normalize p = p := by
  refine Prod.ext rfl ?_
  simp [normalize, min_eq_left hp]

theorem normalize_tubePolar (x : FlatTorus.Space 2) {t : EuclideanHalfSpace 1}
    (ht : 0 < halfLineCoord t) :
    normalize (tubePolar (x, t)) = tubePolar (x, halfLineMk (max 1 (halfLineCoord t))) := by
  rcases le_total 1 (halfLineCoord t) with h1 | h1
  · rw [normalize_of_one_le (by rw [norm_tubePolar_snd]; exact h1), max_eq_right h1,
      Manifold.halfLineMk_coord]
  · refine Prod.ext rfl ?_
    show (tubePolar (x, t)).2 / ((min 1 ‖(tubePolar (x, t)).2‖ : ℝ) : ℂ) = _
    rw [norm_tubePolar_snd, min_eq_right h1, max_eq_left h1]
    have : (halfLineCoord t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp [tubePolar, Complex.real_smul]
    field_simp

variable {k : ℕ} {X Y : ClosedOrientedManifold 2} (W : Bordism X Y) {ι : Type*} (e : Fin k ≃ ι)
  {τ : ι → Circle × ℂ → W.carrier} (h : IsFramedLinkTubes W.orientation τ)

open Classical in
/-- The complement of the cores pushed out of the open unit tubes, inside the whole space. -/
def pushPoint (w : W.carrier) : W.carrier :=
  if hw : ∃ i p, τ i p = w then τ hw.choose (normalize hw.choose_spec.choose) else w

include h in
theorem pushPoint_tube (i : ι) (p : Circle × ℂ) :
    pushPoint W (τ := τ) (τ i p) = τ i (normalize p) := by
  have hw : ∃ j q, τ j q = τ i p := ⟨i, p, rfl⟩
  rw [pushPoint, dif_pos hw]
  have he := hw.choose_spec.choose_spec
  generalize hw.choose_spec.choose = q at he ⊢
  generalize hw.choose = j at he ⊢
  obtain rfl : j = i := by
    by_contra hji
    exact disjoint_left.1 (h.disjoint hji) ⟨q, rfl⟩ ⟨p, he.symm⟩
  rw [(h.tube j).isOpenEmbedding.injective he]

theorem pushPoint_of_notMem {w : W.carrier} (hw : ∀ i, w ∉ range (τ i)) :
    pushPoint W (τ := τ) w = w :=
  dif_neg fun ⟨i, p, hp⟩ => hw i ⟨p, hp⟩

include h in
theorem pushPoint_mem {w : W.carrier} (hw : w ∈ coresExterior τ) :
    pushPoint W (τ := τ) w ∈ coresExterior τ := by
  by_cases ht : ∃ i, w ∈ range (τ i)
  · obtain ⟨i, p, rfl⟩ := ht
    rw [pushPoint_tube W h]
    exact h.isEmbeddedTubeFamily.mem_coresExterior_iff.2
      (normalize_snd_ne_zero (h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 hw))
  · rwa [pushPoint_of_notMem W (not_exists.1 ht)]

include h in
theorem continuousAt_pushPoint {w : W.carrier} (hw : w ∈ coresExterior τ) :
    ContinuousAt (pushPoint W (τ := τ)) w := by
  by_cases ht : ∃ i, w ∈ range (τ i)
  · obtain ⟨i, p, rfl⟩ := ht
    rw [← (h.tube i).isOpenEmbedding.continuousAt_iff,
      show pushPoint W (τ := τ) ∘ τ i = τ i ∘ normalize from funext (pushPoint_tube W h i)]
    exact (h.tube i).isOpenEmbedding.continuous.continuousAt.comp
      (continuousAt_normalize (h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 hw))
  · have hu : w ∉ unitTubes τ := fun hu => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hu
      exact ht ⟨i, p, hp⟩
    refine continuousAt_id.congr ?_
    filter_upwards [(isCompact_unitTubes W h).isClosed.isOpen_compl.mem_nhds hu] with x hx
    by_cases hxt : ∃ i, x ∈ range (τ i)
    · obtain ⟨i, p, rfl⟩ := hxt
      rw [id, pushPoint_tube W h, normalize_of_one_le]
      exact (lt_of_not_ge fun hp => hx (mem_iUnion.2 ⟨i, p, hp, rfl⟩)).le
    · exact (pushPoint_of_notMem W (not_exists.1 hxt)).symm

/-- The complement of the cores pushed out of the open unit tubes. -/
def push : C(exterior W h, coresExterior τ) :=
  ⟨fun a => ⟨pushPoint W (τ := τ) a, pushPoint_mem W h a.2⟩,
    (continuous_iff_continuousAt.2 fun a =>
      (continuousAt_pushPoint W h a.2).comp continuous_subtype_val.continuousAt).subtype_mk _⟩

/-- The collar of the tori pushed to the heights at least one, in the complement of the cores. -/
def pushCollar : C((tori k).Collar, coresExterior τ) :=
  ⟨fun b => polarMap W e h (b.1, halfLineMk (max 1 (halfLineCoord b.2))),
    continuous_iff_continuousAt.2 fun b =>
      ContinuousAt.comp (f := fun b : (tori k).Collar =>
          (b.1, halfLineMk (max 1 (halfLineCoord b.2))))
        (continuousAt_polarMap W e h (b := (b.1, halfLineMk (max 1 (halfLineCoord b.2))))
          (show 0 < halfLineCoord (halfLineMk _) by simp))
        (continuous_fst.prodMk (Manifold.continuous_halfLineMk.comp
          (continuous_const.max (Manifold.continuous_halfLineCoord.comp
            continuous_snd)))).continuousAt⟩

variable [Nonempty ι]

theorem push_gluingMap {b : (tori k).Collar} (hb : b ∈ positivePart k) :
    push W h (gluingMap W e h b) = pushCollar W e h b := by
  induction b using forall_collar with | h i p t => ?_
  refine Subtype.ext ?_
  show pushPoint W (τ := τ) (polarMap W e h (toriIncl i p, t)).1 =
    (polarMap W e h (toriIncl i p, halfLineMk (max 1 (halfLineCoord t)))).1
  rw [coe_polarMap_toriIncl W e h i p hb, coe_polarMap_toriIncl W e h i p (by simp),
    pushPoint_tube W h, normalize_tubePolar p hb]

/-- The retraction of the blown up space onto the complement of the cores. -/
def retract : C(OpenGluing (gluingMap W e h), coresExterior τ) :=
  ⟨Sum.elim (push W h) fun b => pushCollar W e h b.1, by
    refine continuous_coinduced_dom.2 ?_
    refine (((push W h).continuous.sumElim (pushCollar W e h).continuous)).congr fun x => ?_
    obtain a | b := x
    · rfl
    · show pushCollar W e h b = Sum.elim _ _ (OpenGluing.right (gluingMap W e h) b)
      by_cases hb : b ∈ (gluingMap W e h).source
      · rw [OpenGluing.right_of_mem hb]
        exact (push_gluingMap W e h hb).symm
      · rw [OpenGluing.right_of_notMem hb]
        rfl⟩

theorem retract_right_zero (q : (tori k).carrier) :
    retract W e h (OpenGluing.right _ (q, 0)) = pushCollar W e h (q, 0) := by
  show Sum.elim _ _ (OpenGluing.right _ _) = _
  rw [OpenGluing.right_of_notMem (by simp [gluingMap_source, positivePart])]
  rfl

omit [Nonempty ι] in
theorem polarMap_one (i : Fin k) (p : FlatTorus.Space 2) :
    polarMap W e h (toriIncl i p, halfLineMk 1) = h.isEmbeddedTubeFamily.torus (e i) p := by
  refine Subtype.ext ((coe_polarMap_toriIncl W e h i p (by simp)).trans ?_)
  rw [IsEmbeddedTubeFamily.coe_torus_apply]
  exact congrArg (τ (e i)) (Prod.ext rfl (by simp [tubePolar]))

/-- The complement of the cores inside the blown up space. -/
def exteriorIncl : C(coresExterior τ, OpenGluing (gluingMap W e h)) :=
  ⟨fun a => OpenGluing.left _ (⟨a.1, a.2⟩ : exterior W h),
    OpenGluing.isOpenEmbedding_left.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

variable (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier) [IsEmpty X.carrier]

/-- The torus about a core is isotopic to that at the end of the blown up bordism. -/
theorem homotopic_torus (i : Fin k) :
    ((FiniteGauge.inInclusion (blowup W e h hint)).comp (toriIncl i)).Homotopic
      ((exteriorIncl W e h).comp (h.isEmbeddedTubeFamily.torus (e i))) := by
  refine ⟨{ toFun := fun q => OpenGluing.right (gluingMap W e h)
              (toriIncl i q.2, halfLineMk (q.1 : ℝ))
            continuous_toFun := OpenGluing.isOpenEmbedding_right.continuous.comp
              (((toriIncl i).continuous.comp continuous_snd).prodMk
                (Manifold.continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)))
            map_zero_left := fun p => ?_
            map_one_left := fun p => ?_ }⟩
  · refine Eq.trans ?_ (blowup_inInclusion_toriIncl W e h hint i p).symm
    simp [Manifold.halfLineMk_of_nonpos le_rfl]
    rfl
  · show OpenGluing.right (gluingMap W e h) (toriIncl i p, halfLineMk 1) = _
    rw [OpenGluing.right_of_mem (show (toriIncl i p, halfLineMk 1) ∈ (gluingMap W e h).source by
      simp [gluingMap_source, positivePart]), gluingMap_apply, polarMap_one]
    rfl

/-- The values on the tori of the blown up bordism, indexed by the tubes. -/
def indexedValues : RealFirstCohomology (tori k).carrier →ₗ[ℝ] (ι → ℝ) × (ι → ℝ) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ e.symm).prodCongr
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm)).toLinearMap.comp (toriValues k)

omit [Nonempty ι] in
theorem bijective_indexedValues : Bijective (indexedValues e) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ e.symm).prodCongr
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm)).bijective.comp (bijective_toriValues k)

omit [Nonempty ι] in
theorem tubesForm_indexedValues [Fintype ι] (u v : RealFirstCohomology (tori k).carrier) :
    tubesForm ι (indexedValues e u) (indexedValues e v) = (tori k).cupForm u v := by
  rw [cupForm_tori, tubesForm_apply, tubesForm_apply]
  simp only [indexedValues, dotProduct, LinearMap.comp_apply]
  exact congrArg₂ (· - ·) (e.symm.sum_comp fun i => (toriValues k u).1 i * (toriValues k v).2 i)
    (e.symm.sum_comp fun i => (toriValues k u).2 i * (toriValues k v).1 i)

/-- The values on the inner end of a class of the blown up bordism are those of its restriction to
the complement of the cores. -/
theorem indexedValues_inInclusion
    (v : RealFirstCohomology (blowup W e h hint).carrier) :
    indexedValues e (RealFirstCohomology.map (FiniteGauge.inInclusion (blowup W e h hint)) v) =
      h.isEmbeddedTubeFamily.values (RealFirstCohomology.map (exteriorIncl W e h) v) := by
  have key : ∀ (i : ι) (x : singularHomology 1 (FlatTorus.Space 2)),
      singularHomologyMap 1 (FiniteGauge.inInclusion (blowup W e h hint))
          (singularHomologyMap 1 (toriIncl (e.symm i)) x) =
        singularHomologyMap 1 (exteriorIncl W e h)
          (singularHomologyMap 1 (h.isEmbeddedTubeFamily.torus i) x) := fun i x => by
    rw [← singularHomologyMap_comp, ← singularHomologyMap_comp,
      Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic
        (homotopic_torus W e h hint (e.symm i)), e.apply_symm_apply]
    rfl
  exact Prod.ext (funext fun i => congrArg v (key i _)) (funext fun i => congrArg v (key i _))

theorem indexedValues_retract (u : RealFirstCohomology (coresExterior τ)) :
    indexedValues e (RealFirstCohomology.map (FiniteGauge.inInclusion (blowup W e h hint))
      (RealFirstCohomology.map (retract W e h) u)) = h.isEmbeddedTubeFamily.values u := by
  have hc : ∀ i, (retract W e h).comp
      ((FiniteGauge.inInclusion (blowup W e h hint)).comp (toriIncl (e.symm i))) =
        h.isEmbeddedTubeFamily.torus i := fun i => ContinuousMap.ext fun p => by
    refine (congrArg (retract W e h) (blowup_inInclusion_toriIncl W e h hint _ p)).trans ?_
    rw [retract_right_zero]
    show polarMap W e h (toriIncl (e.symm i) p, halfLineMk (max 1 (halfLineCoord 0))) = _
    rw [Manifold.halfLineCoord_zero, max_eq_left zero_le_one, polarMap_one, e.apply_symm_apply]
  have key : ∀ (i : ι) (x : singularHomology 1 (FlatTorus.Space 2)),
      singularHomologyMap 1 (retract W e h)
          (singularHomologyMap 1 (FiniteGauge.inInclusion (blowup W e h hint))
            (singularHomologyMap 1 (toriIncl (e.symm i)) x)) =
        singularHomologyMap 1 (h.isEmbeddedTubeFamily.torus i) x := fun i x =>
    (((congrArg (fun f => singularHomologyMap 1 f x) (hc i).symm).trans
      (singularHomologyMap_comp (retract W e h) _ x)).trans
        (congrArg _ (singularHomologyMap_comp _ _ x))).symm
  exact Prod.ext (funext fun i => congrArg u (key i _)) (funext fun i => congrArg u (key i _))

theorem exteriorRelation_eq_map :
    W.exteriorRelation h.isEmbeddedTubeFamily hint =
      (blowup W e h hint).boundaryRelation.map
        ((indexedValues e).prodMap LinearMap.id) := by
  have hout : (exteriorIncl W e h).comp (W.outExteriorInclusion hint) =
      FiniteGauge.outInclusion (blowup W e h hint) :=
    ContinuousMap.ext fun y => (blowup_outInclusion W e h hint y).symm
  have hret : (retract W e h).comp (FiniteGauge.outInclusion (blowup W e h hint)) =
      W.outExteriorInclusion hint := ContinuousMap.ext fun y => by
    refine (congrArg (retract W e h) (blowup_outInclusion W e h hint y)).trans (Subtype.ext ?_)
    refine pushPoint_of_notMem W fun i hi => disjoint_left.1
      (collarModel 2).disjoint_interior_boundary (hint i hi) ?_
    rw [W.boundary_eq]
    exact Or.inr ⟨(y, 0), rfl, rfl⟩
  refine le_antisymm ?_ ?_
  · rintro ⟨p, q⟩ hpq
    obtain ⟨u, hu, hu'⟩ := (W.mem_exteriorRelation _ _).1 hpq
    refine ⟨(RealFirstCohomology.map (FiniteGauge.inInclusion (blowup W e h hint))
      (RealFirstCohomology.map (retract W e h) u), q), Bordism.mem_boundaryRelation.2
        ⟨RealFirstCohomology.map (retract W e h) u, rfl, ?_⟩, ?_⟩
    · exact (RealFirstCohomology.map_map _ _ u).trans
        ((congrArg (fun f => RealFirstCohomology.map f u) hret).trans hu')
    · exact Prod.ext ((indexedValues_retract W e h hint u).trans hu) rfl
  · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨v, hv, hv'⟩ := Bordism.mem_boundaryRelation.1 hab
    refine (W.mem_exteriorRelation _ _).2 ⟨RealFirstCohomology.map (exteriorIncl W e h) v, ?_, ?_⟩
    · exact (indexedValues_inInclusion W e h hint v).symm.trans (congrArg (indexedValues e) hv)
    · exact (RealFirstCohomology.map_map _ _ v).trans
        ((congrArg (fun f => RealFirstCohomology.map f v) hout).trans hv')

end TubeExterior

namespace Bordism

open TubeExterior

variable {X Y Z : ClosedOrientedManifold 2} [IsEmpty X.carrier] (W : Bordism X Y) {ι : Type*}
  [Fintype ι] {τ : ι → Circle × ℂ → W.carrier}

/-- The relation of the exterior of tubes inside a bordism with empty source is Lagrangian. -/
theorem isLagrangian_exteriorRelation (h : IsFramedLinkTubes W.orientation τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier) :
    IsLagrangian (relationForm (tubesForm ι) Y.cupForm)
      (W.exteriorRelation h.isEmbeddedTubeFamily hint) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hN : W.exteriorRelation h.isEmbeddedTubeFamily hint =
        Submodule.prod ⊤ (W.pushLagrangian ⊥) := by
      ext ⟨p, q⟩
      rw [W.mem_exteriorRelation, Submodule.mem_prod]
      refine ⟨fun ⟨u, _, hu⟩ => ⟨trivial, ?_⟩, fun ⟨_, hq⟩ => ?_⟩
      · let j : C(W.carrier, coresExterior τ) :=
          ⟨fun w => ⟨w, fun hw => isEmptyElim (mem_iUnion.1 hw).choose⟩,
            continuous_id.subtype_mk _⟩
        exact ⟨RealFirstCohomology.map j u, Submodule.mem_comap.2 ((Submodule.mem_bot ℝ).2
          (Subsingleton.elim _ _)), (RealFirstCohomology.map_map _ _ u).trans hu⟩
      · obtain ⟨u, -, rfl⟩ := hq
        exact ⟨RealFirstCohomology.map (subtypeInclusion _) u, Subsingleton.elim _ _,
          RealFirstCohomology.map_map _ _ u⟩
    rw [hN]
    exact (IsLagrangian.of_subsingleton _ _).prod
      (W.isLagrangian_pushLagrangian (IsLagrangian.of_subsingleton _ _))
  · set e := (Fintype.equivFin ι).symm
    rw [exteriorRelation_eq_map W e h hint]
    refine (blowup W e h hint).isLagrangian_boundaryRelation.map_of_bijective
      ((bijective_indexedValues e).prodMap bijective_id) fun a b => ?_
    rw [relationForm_apply, relationForm_apply, ← tubesForm_indexedValues e a.1 b.1]
    rfl

/-- The classes without values on the meridians restrict to what extends over the bordism. -/
theorem relationImage_exteriorRelation_ker_fst (h : IsFramedLinkTubes W.orientation τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier)
    (L : Submodule ℝ (RealFirstCohomology X.carrier)) :
    relationImage (W.exteriorRelation h.isEmbeddedTubeFamily hint)
      (LinearMap.ker (LinearMap.fst ℝ (ι → ℝ) (ι → ℝ))) = W.pushLagrangian L :=
  ((W.isLagrangian_pushLagrangian (IsLagrangian.of_subsingleton _ L)).eq_of_le
    (IsLagrangian.relationImage tubesForm_isAlt Y.cupForm_isAlt tubesForm_nondegenerate
      Y.cupForm_nondegenerate (W.isLagrangian_exteriorRelation h hint) isLagrangian_ker_fst)
    (W.pushLagrangian_le_relationImage_ker_fst _ hint L)).symm

variable {W}

/-- The classes without values on the longitudes restrict to what extends over the surgered
bordism. -/
theorem IsSurgeryAlong.relationImage_exteriorRelation_ker_snd {W' : Bordism X Y}
    {σ : ι → Circle × ℂ → W'.carrier} {ψ : W.carrier → W'.carrier}
    (h : IsSurgeryAlong W W' τ σ ψ) (L : Submodule ℝ (RealFirstCohomology X.carrier)) :
    relationImage (W.exteriorRelation h.gluing.link.isEmbeddedTubeFamily h.range_subset)
      (LinearMap.ker (LinearMap.snd ℝ (ι → ℝ) (ι → ℝ))) = W'.pushLagrangian L :=
  ((W'.isLagrangian_pushLagrangian (IsLagrangian.of_subsingleton _ L)).eq_of_le
    (IsLagrangian.relationImage tubesForm_isAlt Y.cupForm_isAlt tubesForm_nondegenerate
      Y.cupForm_nondegenerate (W.isLagrangian_exteriorRelation h.gluing.link h.range_subset)
      isLagrangian_ker_snd)
    (h.pushLagrangian_le_relationImage_ker_snd L)).symm

variable (W) (V : Bordism Y Z)

/-- The preimage of a Lagrangian under the exterior in a composite is the preimage of the pulled
Lagrangian under the exterior in the first factor. -/
theorem relationPreimage_exteriorRelation_comp (h : IsFramedLinkTubes W.orientation τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier)
    {L : Submodule ℝ (RealFirstCohomology Z.carrier)} (hL : IsLagrangian Z.cupForm L) :
    relationPreimage ((W.comp V).exteriorRelation
        (isFramedLinkTubes_compTubes V h hint).isEmbeddedTubeFamily
        (W.range_compTubes_subset hint V)) L =
      relationPreimage (W.exteriorRelation h.isEmbeddedTubeFamily hint) (V.pullLagrangian L) :=
  (IsLagrangian.relationPreimage tubesForm_isAlt Z.cupForm_isAlt tubesForm_nondegenerate
      Z.cupForm_nondegenerate
      ((W.comp V).isLagrangian_exteriorRelation (isFramedLinkTubes_compTubes V h hint) _)
      hL).eq_of_le
    (IsLagrangian.relationPreimage tubesForm_isAlt Y.cupForm_isAlt tubesForm_nondegenerate
      Y.cupForm_nondegenerate (W.isLagrangian_exteriorRelation h hint)
      (V.isLagrangian_pullLagrangian hL))
    (W.relationPreimage_exteriorRelation_comp_le h.isEmbeddedTubeFamily hint V _ L)

end Bordism

end Canon

end
