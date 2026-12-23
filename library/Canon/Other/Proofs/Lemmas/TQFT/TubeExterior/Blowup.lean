import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Polar
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ShrinkOut
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Tori

/-!
# The exterior of tubes inside a bordism as a bordism

Blowing up the cores of tubes inside a bordism with empty source gives a bordism from the union of
the tori about the cores to the target: the complement of the cores, glued to the collar of the
tori by the polar coordinates of the tubes.

## Main definitions

* `Canon.TubeExterior.blowup`: the bordism;
* `Canon.TubeExterior.retract`: a retraction of it onto the complement of the cores.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.TubeExterior

open Canon.Manifold (halfLineCoord halfLineMk shrinkCoord)

variable {k : ℕ}

/-- The torus of a point of the union and its place on it. -/
def toriIndex (q : (tori k).carrier) : Fin k × FlatTorus.Space 2 :=
  surjInv (f := fun x : Fin k × FlatTorus.Space 2 => toriIncl x.1 x.2)
    (fun q => let ⟨i, p, h⟩ := exists_toriIncl_eq q; ⟨(i, p), h⟩) q

theorem toriIncl_toriIndex (q : (tori k).carrier) :
    toriIncl (toriIndex q).1 (toriIndex q).2 = q :=
  surjInv_eq (f := fun x : Fin k × FlatTorus.Space 2 => toriIncl x.1 x.2) _ q

@[simp] theorem toriIndex_toriIncl (i : Fin k) (p : FlatTorus.Space 2) :
    toriIndex (toriIncl i p) = (i, p) :=
  toriIncl_injective (toriIncl_toriIndex (toriIncl i p))

/-- A property of the collar of the tori is checked torus by torus. -/
theorem forall_collar {P : (tori k).Collar → Prop}
    (h : ∀ i p t, P (toriIncl i p, t)) (b : (tori k).Collar) : P b := by
  obtain ⟨i, p, hb⟩ := exists_toriIncl_eq b.1
  rw [show b = (toriIncl i p, b.2) from Prod.ext hb.symm rfl]
  exact h i p b.2

variable {X Y : ClosedOrientedManifold 2} (W : Bordism X Y) {ι : Type*} (e : Fin k ≃ ι)
  {τ : ι → Circle × ℂ → W.carrier} (h : IsFramedLinkTubes W.orientation τ)

/-- The complement of the cores, as an open set. -/
def exterior : TopologicalSpace.Opens W.carrier :=
  ⟨coresExterior τ, have := h.finite; h.isEmbeddedTubeFamily.isOpen_coresExterior⟩

/-- A distance to use in the tubes: the height in the collar, and one at height zero. -/
def height (t : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  if 0 < halfLineCoord t then t else halfLineMk 1

theorem halfLineCoord_height_pos (t : EuclideanHalfSpace 1) : 0 < halfLineCoord (height t) := by
  unfold height
  split_ifs with ht
  · exact ht
  · simp

theorem height_of_pos {t : EuclideanHalfSpace 1} (ht : 0 < halfLineCoord t) : height t = t :=
  if_pos ht

/-- The collar of the tori mapped into the complement of the cores by polar coordinates. -/
def polarMap (b : (tori k).Collar) : exterior W h :=
  ⟨τ (e (toriIndex b.1).1) (tubePolar ((toriIndex b.1).2, height b.2)),
    h.isEmbeddedTubeFamily.mem_coresExterior_iff.2
        (tubePolar_snd_ne_zero (halfLineCoord_height_pos _))⟩

theorem coe_polarMap_toriIncl (i : Fin k) (p : FlatTorus.Space 2) {t : EuclideanHalfSpace 1}
    (ht : 0 < halfLineCoord t) :
    (polarMap W e h (toriIncl i p, t)).1 = τ (e i) (tubePolar (p, t)) := by
  simp [polarMap, height_of_pos ht]

/-- The open part of the collar of the tori that is glued. -/
def positivePart (k : ℕ) : Set (tori k).Collar := {b | 0 < halfLineCoord b.2}

theorem isOpen_positivePart : IsOpen (positivePart k) :=
  isOpen_Ioi.preimage (Manifold.continuous_halfLineCoord.comp continuous_snd)

theorem injOn_polarMap : InjOn (polarMap W e h) (positivePart k) := by
  intro b hb b' hb' he
  induction b using forall_collar with | h i p t => ?_
  induction b' using forall_collar with | h j q s => ?_
  have he' : τ (e i) (tubePolar (p, t)) = τ (e j) (tubePolar (q, s)) := by
    rw [← coe_polarMap_toriIncl W e h i p hb, ← coe_polarMap_toriIncl W e h j q hb', he]
  obtain rfl : i = j := e.injective (by
    by_contra hij
    exact disjoint_left.1 (h.disjoint hij) ⟨_, rfl⟩ ⟨_, he'.symm⟩)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (injOn_tubePolar (x₁ := (p, t)) hb (x₂ := (q, s)) hb'
    ((h.tube _).isOpenEmbedding.injective he'))
  rfl

/-- Near the open part of the collar of a torus the map is the tube in polar coordinates. -/
theorem val_comp_polarMap_eventuallyEq (i : Fin k) (p : FlatTorus.Space 2)
    {t : EuclideanHalfSpace 1} (ht : 0 < halfLineCoord t) :
    (Subtype.val ∘ polarMap W e h) ∘ Prod.map (toriIncl i) id =ᶠ[𝓝 (p, t)]
      τ (e i) ∘ tubePolar := by
  filter_upwards [(isOpen_Ioi.preimage
    (Manifold.continuous_halfLineCoord.comp continuous_snd)).mem_nhds
      (show (p, t) ∈ (fun q : FlatTorus.Space 2 × EuclideanHalfSpace 1 => halfLineCoord q.2) ⁻¹'
        Ioi 0 from ht)] with q hq
  exact coe_polarMap_toriIncl W e h i q.1 hq

theorem isLocalDiffeomorphAt_val_comp_polarMap {b : (tori k).Collar} (hb : b ∈ positivePart k) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (Subtype.val ∘ polarMap W e h) b := by
  induction b using forall_collar with | h i p t => ?_
  refine ((isLocalDiffeomorph_toriIncl i p).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)).of_comp_right ?_
  exact ((isLocalDiffeomorphAt_tubePolar
    (q := (p, t)) hb).comp _ _
    ((h.tube (e i)).isLocalDiffeomorph _)).congr_of_eventuallyEq
      (val_comp_polarMap_eventuallyEq W e h i p hb)

theorem continuousAt_polarMap {b : (tori k).Collar} (hb : b ∈ positivePart k) :
    ContinuousAt (polarMap W e h) b :=
  IsInducing.subtypeVal.continuousAt_iff.2
    (isLocalDiffeomorphAt_val_comp_polarMap W e h hb).contMDiffAt.continuousAt

theorem isLocalDiffeomorphOn_polarMap :
    IsLocalDiffeomorphOn (collarModel 2) (collarModel 2) ∞ (polarMap W e h) (positivePart k) :=
  fun b => ((exterior W h).isLocalDiffeomorph_val _).of_comp (continuousAt_polarMap W e h b.2)
    (isLocalDiffeomorphAt_val_comp_polarMap W e h b.2)

theorem preservesOrientationAt_polarMap {b : (tori k).Collar} (hb : b ∈ positivePart k) :
    PreservesOrientationAt (tori k).collarOrientation (W.orientation.restrict (exterior W h))
      (polarMap W e h) b := by
  refine PreservesOrientationAt.of_comp_left
    (W.orientation.isOrientationPreserving_restrict (exterior W h) _) ?_
    (((exterior W h).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphOn_polarMap W e h ⟨b, hb⟩).mdifferentiableAt (by simp))
  induction b using forall_collar with | h i p t => ?_
  have hd := (isLocalDiffeomorph_toriIncl (k := k) i).mdifferentiable (by simp)
  refine PreservesOrientationAt.of_comp_right (f := Prod.map (toriIncl i) id) (x := (p, t))
    (g := Subtype.val ∘ polarMap W e h)
    (((isOrientationPreserving_toriIncl i).prodMap (isOrientationPreserving_id _) hd
      mdifferentiable_id) (p, t))
    (((h.tube (e i)).preservesOrientationAt_tubePolar (q := (p, t)) hb).congr
      (val_comp_polarMap_eventuallyEq W e h i p hb))
    ((isLocalDiffeomorphAt_val_comp_polarMap W e h hb).mdifferentiableAt (by simp))
    ((hd p).prodMap mdifferentiableAt_id)

variable [Nonempty ι]

include e in
theorem nonempty_collar : Nonempty (tori k).Collar :=
  ⟨(toriIncl (e.symm (Classical.arbitrary ι)) fun _ => 0, 0)⟩

/-- The gluing of the collar of the tori to the complement of the cores. -/
def gluingMap : PartialDiffeomorph (collarModel 2) (collarModel 2) (tori k).Collar
    (exterior W h) ∞ :=
  have := nonempty_collar e
  (isLocalDiffeomorphOn_polarMap W e h).toPartialDiffeomorphOfInjOn (injOn_polarMap W e h)
    isOpen_positivePart

theorem gluingMap_source : (gluingMap W e h).source = positivePart k := rfl

theorem gluingMap_apply (b : (tori k).Collar) : gluingMap W e h b = polarMap W e h b := rfl

theorem preservesOrientationAt_gluingMap : ∀ b ∈ (gluingMap W e h).source,
    PreservesOrientationAt (tori k).collarOrientation (W.orientation.restrict (exterior W h))
      (gluingMap W e h) b :=
  fun _ hb => preservesOrientationAt_polarMap W e h hb

/-- The closed unit tubes. -/
def unitTubes {W : Bordism X Y} (τ : ι → Circle × ℂ → W.carrier) : Set W.carrier :=
  ⋃ i, τ i '' {p | ‖p.2‖ ≤ 1}

/-- The open unit tubes. -/
def openUnitTubes {W : Bordism X Y} (τ : ι → Circle × ℂ → W.carrier) : Set W.carrier :=
  ⋃ i, τ i '' {p | ‖p.2‖ < 1}

omit [Nonempty ι] in
include h in
theorem isCompact_unitTubes : IsCompact (unitTubes τ) := by
  have := h.finite
  refine isCompact_iUnion fun i => IsCompact.image ?_ (h.tube i).isOpenEmbedding.continuous
  rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 1} = (univ : Set Circle) ×ˢ Metric.closedBall 0 1 by
    ext; simp]
  exact isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)

omit [Nonempty ι] in
include h in
theorem isOpen_openUnitTubes : IsOpen (openUnitTubes τ) :=
  isOpen_iUnion fun i => (h.tube i).isOpenEmbedding.isOpenMap _
    (isOpen_lt (continuous_snd.norm) continuous_const)

omit [Nonempty ι] in
include h in
/-- A height below which the outgoing collar avoids the closed unit tubes. -/
theorem exists_shrink (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier) :
    ∃ δ, 0 < δ ∧ ∀ y t, halfLineCoord t < δ → W.outCollar (y, t) ∉ unitTubes τ := by
  set C : Set Y.Collar := W.outCollar ⁻¹' unitTubes τ ∩ univ ×ˢ (halfLineMk '' Icc 0 1)
  have hC : IsCompact C := (isCompact_univ.prod
      (isCompact_Icc.image Manifold.continuous_halfLineMk)).inter_left
    ((isCompact_unitTubes W h).isClosed.preimage W.isOpenEmbedding_outCollar.continuous)
  have hmem : ∀ y t, halfLineCoord t < 1 → W.outCollar (y, t) ∈ unitTubes τ → (y, t) ∈ C :=
    fun y t ht hu => ⟨hu, mem_univ _, halfLineCoord t,
      ⟨Manifold.halfLineCoord_nonneg t, ht.le⟩, Manifold.halfLineMk_coord t⟩
  rcases C.eq_empty_or_nonempty with hC0 | hne
  · exact ⟨1, one_pos, fun y t ht hu => by simpa [hC0] using hmem y t ht hu⟩
  obtain ⟨⟨y₀, t₀⟩, hc, hmin⟩ := hC.exists_isMinOn hne
    (Manifold.continuous_halfLineCoord.comp continuous_snd).continuousOn
  have h0 : 0 < halfLineCoord t₀ := by
    refine (Manifold.halfLineCoord_nonneg t₀).lt_of_ne fun h0 => ?_
    obtain rfl : t₀ = 0 := Manifold.halfLineCoord_injective (by simp [← h0])
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hc.1
    refine disjoint_left.1 (collarModel 2).disjoint_interior_boundary (hint i ⟨p, hp⟩) ?_
    rw [W.boundary_eq]
    exact Or.inr ⟨(y₀, 0), rfl, rfl⟩
  refine ⟨min 1 (halfLineCoord t₀), lt_min one_pos h0, fun y t ht hu => ?_⟩
  obtain ⟨ht1, ht0⟩ := lt_min_iff.1 ht
  exact absurd (hmin (hmem y t ht1 hu)) (not_le.2 ht0)

variable (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier)

/-- The height of the shrunk outgoing collar. -/
def outHeight : ℝ := (exists_shrink W h hint).choose

omit [Nonempty ι] in
theorem outHeight_pos : 0 < outHeight W h hint := (exists_shrink W h hint).choose_spec.1

omit [Nonempty ι] in
theorem outCollar_shrink_notMem (p : Y.Collar) :
    (W.shrinkOut (outHeight_pos W h hint)).outCollar p ∉ unitTubes τ :=
  (exists_shrink W h hint).choose_spec.2 _ _
    (Manifold.halfLineCoord_shrinkCoord_lt (outHeight_pos W h hint) _)

omit [Nonempty ι] in
theorem coresExterior_of_notMem_unitTubes {w : W.carrier} (hw : w ∉ unitTubes τ) :
    w ∈ coresExterior τ := fun hc => by
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
  exact hw (mem_iUnion.2 ⟨i, (z, 0), by simp, hz⟩)

/-- The shrunk outgoing collar, in the complement of the cores. -/
def outMap (p : Y.Collar) : exterior W h :=
  ⟨(W.shrinkOut (outHeight_pos W h hint)).outCollar p,
    coresExterior_of_notMem_unitTubes W (outCollar_shrink_notMem W h hint p)⟩

omit [Nonempty ι] in
theorem isLocalDiffeomorph_outMap :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (outMap W h hint) := fun p =>
  ((exterior W h).isLocalDiffeomorph_val _).of_comp
    (((W.shrinkOut (outHeight_pos W h hint)).isOpenEmbedding_outCollar.continuous.subtype_mk
      _).continuousAt)
    ((W.shrinkOut (outHeight_pos W h hint)).isLocalDiffeomorph_outCollar p)

omit [Nonempty ι] in
theorem isOrientationReversing_outMap : IsOrientationReversing Y.collarOrientation
    (W.orientation.restrict (exterior W h)) (outMap W h hint) := fun p =>
  preservesOrientationAt_neg_left_iff.1 <| PreservesOrientationAt.of_comp_left
    (W.orientation.isOrientationPreserving_restrict (exterior W h) _)
    (preservesOrientationAt_neg_left_iff.2
      ((W.shrinkOut (outHeight_pos W h hint)).isOrientationReversing_outCollar p))
    (((exterior W h).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_outMap W h hint p).mdifferentiableAt (by simp))

/-- The blown up space is Hausdorff. -/
theorem t2Space_blowup : T2Space (OpenGluing (gluingMap W e h)) := by
  have : T2Space (EuclideanHalfSpace 1) := IsEmbedding.subtypeVal.t2Space
  refine OpenGluing.t2Space fun a ha b hb => ?_
  have ht : halfLineCoord b.2 < 1 := lt_of_le_of_lt (not_lt.1 hb) one_pos
  have hau : a.1 ∉ unitTubes τ := fun hu => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hu
    have hp0 : p.2 ≠ 0 := h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 (hp ▸ a.2)
    obtain ⟨x, hx⟩ := exists_tubePolar_eq hp0
    have hpos : 0 < halfLineCoord (halfLineMk ‖p.2‖) := by simp [hp0]
    refine ha ⟨(toriIncl (e.symm i) x, halfLineMk ‖p.2‖), hpos, Subtype.ext ?_⟩
    rw [coe_polarMap_toriIncl W e h _ x hpos, e.apply_symm_apply, hx, hp]
  refine ⟨Subtype.val ⁻¹' (unitTubes τ)ᶜ,
    ((isCompact_unitTubes W h).isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hau,
    (fun b : (tori k).Collar => halfLineCoord b.2) ⁻¹' Iio 1,
    (isOpen_Iio.preimage (Manifold.continuous_halfLineCoord.comp continuous_snd)).mem_nhds ht,
    fun x hx hxs hxU => ?_⟩
  induction x using forall_collar with | h i p t => ?_
  refine hxU (mem_iUnion.2 ⟨e i, tubePolar (p, t), ?_, ?_⟩)
  · show ‖_‖ ≤ _
    rw [norm_tubePolar_snd]
    exact (show halfLineCoord t < 1 from hx).le
  · rw [gluingMap_apply, coe_polarMap_toriIncl W e h i p hxs]

/-- The blown up space is compact. -/
theorem compactSpace_blowup : CompactSpace (OpenGluing (gluingMap W e h)) := by
  have hsub : (openUnitTubes τ)ᶜ ⊆ range (Subtype.val : exterior W h → W.carrier) := by
    intro w hw
    refine ⟨⟨w, fun hc => ?_⟩, rfl⟩
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
    exact hw (mem_iUnion.2 ⟨i, (z, 0), by simp, hz⟩)
  refine OpenGluing.compactSpace
    (K := (Subtype.val : exterior W h → W.carrier) ⁻¹' (openUnitTubes τ)ᶜ)
    (K' := univ ×ˢ (halfLineMk '' Icc 0 1)) ?_
    (isCompact_univ.prod (isCompact_Icc.image Manifold.continuous_halfLineMk)) fun x => ?_
  · exact IsInducing.subtypeVal.isCompact_preimage'
        (isOpen_openUnitTubes W h).isClosed_compl.isCompact
      hsub
  have hK : ∀ t : EuclideanHalfSpace 1, halfLineCoord t ≤ 1 → t ∈ halfLineMk '' Icc 0 1 :=
    fun t ht => ⟨_, ⟨Manifold.halfLineCoord_nonneg t, ht⟩, Manifold.halfLineMk_coord t⟩
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases hu : a.1 ∈ openUnitTubes τ
    · obtain ⟨i, p, hp1, hp⟩ := mem_iUnion.1 hu
      have hp0 : p.2 ≠ 0 := h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 (hp ▸ a.2)
      obtain ⟨x, hx⟩ := exists_tubePolar_eq hp0
      have hpos : 0 < halfLineCoord (halfLineMk ‖p.2‖) := by simp [hp0]
      refine Or.inr ⟨(toriIncl (e.symm i) x, halfLineMk ‖p.2‖),
        ⟨mem_univ _, hK _ (by simpa using le_of_lt hp1)⟩, ?_⟩
      rw [OpenGluing.right_of_mem hpos]
      refine congrArg _ (Subtype.ext ?_)
      rw [gluingMap_apply, coe_polarMap_toriIncl W e h _ x hpos, e.apply_symm_apply, hx, hp]
    · exact Or.inl ⟨a, hu, rfl⟩
  · exact Or.inr ⟨b, ⟨mem_univ _, hK _ ((not_lt.1 hb).trans zero_le_one)⟩, rfl⟩

variable [IsEmpty X.carrier]

/-- The exterior of the tubes as a bordism from the tori about the cores. -/
def blowup : Bordism (tori k) Y where
  carrier := OpenGluing (gluingMap W e h)
  t2Space := t2Space_blowup W e h
  compactSpace := compactSpace_blowup W e h
  orientation := OpenGluing.orientation (preservesOrientationAt_gluingMap W e h)
  inCollar := OpenGluing.right _ ∘ Prod.map id (shrinkCoord 1)
  outCollar := OpenGluing.left _ ∘ outMap W h hint
  isOpenEmbedding_inCollar := OpenGluing.isOpenEmbedding_right.comp
    (IsOpenEmbedding.id.prodMap (Manifold.isOpenEmbedding_shrinkCoord one_pos))
  isOpenEmbedding_outCollar := OpenGluing.isOpenEmbedding_left.comp
    (IsOpenEmbedding.of_comp _ (exterior W h).isOpenEmbedding'
      (W.shrinkOut (outHeight_pos W h hint)).isOpenEmbedding_outCollar)
  isLocalDiffeomorph_inCollar := OpenGluing.isLocalDiffeomorph_right.comp
    ((Diffeomorph.refl (𝓡 2) (tori k).carrier ∞).isLocalDiffeomorph.prodMap
      (Manifold.isLocalDiffeomorph_shrinkCoord one_pos))
  isLocalDiffeomorph_outCollar := OpenGluing.isLocalDiffeomorph_left.comp
    (isLocalDiffeomorph_outMap W h hint)
  isOrientationPreserving_inCollar := Manifold.CollarGluing.isOrientationPreserving_comp_shrink
    OpenGluing.isLocalDiffeomorph_right (OpenGluing.isOrientationPreserving_right _) one_pos
  isOrientationReversing_outCollar p := preservesOrientationAt_neg_left_iff.1 <|
    PreservesOrientationAt.comp
      (OpenGluing.isOrientationPreserving_left (preservesOrientationAt_gluingMap W e h) _)
      (preservesOrientationAt_neg_left_iff.2 (isOrientationReversing_outMap W h hint p))
      ((OpenGluing.isLocalDiffeomorph_left _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_outMap W h hint p).mdifferentiableAt (by simp))
  disjoint_collars := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨q, s⟩, rfl⟩ ⟨y, hy⟩
    obtain ⟨hb, he⟩ := OpenGluing.left_eq_right_iff.1 hy
    refine outCollar_shrink_notMem W h hint y ?_
    show (outMap W h hint y).1 ∈ _
    rw [← he, gluingMap_apply]
    obtain ⟨i, p, rfl⟩ := exists_toriIncl_eq q
    refine mem_iUnion.2 ⟨e i, tubePolar (p, shrinkCoord 1 s), ?_, ?_⟩
    · show ‖_‖ ≤ _
      rw [norm_tubePolar_snd]
      exact (Manifold.halfLineCoord_shrinkCoord_lt one_pos s).le
    · exact (coe_polarMap_toriIncl W e h i p hb).symm
  boundary_eq := by
    rw [Manifold.image_zero_comp_shrink _ one_pos]
    ext x
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
    · have h1 : OpenGluing.left (gluingMap W e h) a ∈
          (collarModel 2).boundary (OpenGluing (gluingMap W e h)) ↔
          a.1 ∈ (collarModel 2).boundary W.carrier :=
        ((OpenGluing.isLocalDiffeomorph_left a).isBoundaryPoint_iff (by simp)).symm.trans
          (((exterior W h).isLocalDiffeomorph_val a).isBoundaryPoint_iff (n := ∞) (by simp))
      rw [h1, show (collarModel 2).boundary W.carrier = _ from
        (W.shrinkOut (outHeight_pos W h hint)).boundary_eq]
      constructor
      · rintro (⟨⟨x', -⟩, -⟩ | ⟨p, hp, he⟩)
        · exact isEmptyElim x'
        · exact Or.inr ⟨p, hp, congrArg _ (Subtype.ext he)⟩
      · rintro (⟨p, hp, he⟩ | ⟨p, hp, he⟩)
        · obtain ⟨hs, -⟩ := OpenGluing.left_eq_right_iff.1 he.symm
          exact absurd hs (by simp [gluingMap_source, positivePart,
            show p.2 = 0 from hp])
        · exact Or.inr ⟨p, hp, congrArg Subtype.val (OpenGluing.left_injective he)⟩
    · have h0 : b.2 = 0 := Manifold.halfLineCoord_injective (by
        simpa using le_antisymm (not_lt.1 hb) (Manifold.halfLineCoord_nonneg b.2))
      refine iff_of_true ?_ (Or.inl ⟨b, h0, rfl⟩)
      refine ((OpenGluing.isLocalDiffeomorph_right b).isBoundaryPoint_iff (by simp)).1 ?_
      show b ∈ (collarModel 2).boundary (tori k).Collar
      rw [Manifold.boundary_prod_halfLine]
      simp [h0]

theorem blowup_inInclusion_toriIncl (i : Fin k) (p : FlatTorus.Space 2) :
    FiniteGauge.inInclusion (blowup W e h hint) (toriIncl i p) =
      OpenGluing.right (gluingMap W e h) (toriIncl i p, 0) :=
  congrArg (fun t => OpenGluing.right (gluingMap W e h) (toriIncl i p, t))
    (Manifold.shrinkCoord_zero one_pos)

theorem blowup_outInclusion (y : Y.carrier) :
    FiniteGauge.outInclusion (blowup W e h hint) y =
      OpenGluing.left (gluingMap W e h) (W.outExteriorInclusion hint y) :=
  congrArg (OpenGluing.left (gluingMap W e h)) (Subtype.ext
    (congrArg (fun t => W.outCollar (y, t))
      (Manifold.shrinkCoord_zero (outHeight_pos W h hint))))

end Canon.TubeExterior

end
