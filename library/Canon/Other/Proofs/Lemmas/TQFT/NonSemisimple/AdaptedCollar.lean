import Canon.Other.Proofs.Lemmas.Manifold.TangentLine
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.StraightEnds
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Cobordisms with adapted collars

Every decorated cobordism is diffeomorphic, by the identity, to one whose two collars meet the
graph in vertical lines over the marked points, framed by the pushed tangent vectors of the points
times their signs. Only the collars and, near them, the framing change; the framing moves
linearly, which keeps it off the core as near the boundary it points along the vector of the point.
The change at one end is made for any ribbon graph in a bordism that ends at framed points of the
outgoing boundary; the incoming end is the outgoing one of the reversed bordism.

## Main definitions

* `Canon.Bordism.HasAdaptedEnds`, and `Canon.DecoratedCobordism.HasAdaptedCollar`,
  `Canon.DecoratedCobordism.HasAdaptedInCollar` at the two ends of a decorated cobordism.

## Main results

* `Canon.Bordism.HasGraphEnds.exists_reframing`;
* `Canon.DecoratedCobordism.exists_adaptedCollars`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

open Canon.Manifold

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : ClosedOrientedManifold 2} {B : Bordism X Y}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier} {P : EndPoints κ Y}
  {c : Y.Collar → B.carrier}

namespace HasStraightEnds

variable (hc : B.HasStraightEnds G P c)
include hc

/-- The bordism with the straight collar. -/
@[reducible]
def recollar : Bordism X Y where
  carrier := B.carrier
  orientation := B.orientation
  inCollar := B.inCollar
  outCollar := c
  isOpenEmbedding_inCollar := B.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := hc.isOpenEmbedding
  isLocalDiffeomorph_inCollar := B.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := hc.isLocalDiffeomorph
  isOrientationPreserving_inCollar := B.isOrientationPreserving_inCollar
  isOrientationReversing_outCollar := hc.isOrientationReversing
  disjoint_collars := B.disjoint_collars.mono_right hc.range_subset
  boundary_eq := by
    rw [B.boundary_eq]
    congr 1
    ext m
    exact ⟨fun ⟨⟨y, z⟩, hz, e⟩ => ⟨(y, z), hz, by cases hz; exact (hc.face y).trans e⟩,
      fun ⟨⟨y, z⟩, hz, e⟩ => ⟨(y, z), hz, by cases hz; exact (hc.face y).symm.trans e⟩⟩

lemma inFace_notMem (x : X.carrier) : B.inFace x ∉ range c := fun h =>
  disjoint_left.1 B.disjoint_collars ⟨(x, 0), rfl⟩ (hc.range_subset h)

/-- A strand meets the boundary at a marked point only in an end framed along its vector. -/
lemma band_at_face (hG : B.HasGraphEnds G P) {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    {j : Fin P.num} (h : G.curve e t = c (P.point j, 0)) :
    ∃ a : ℝ, 0 < a ∧ ((G.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      a • differential (collarModel 2) (collarModel 2) c (P.point j, 0) (P.vector j, 0) := by
  obtain ⟨i, b, e', -, -, hp, -, ⟨a, ha, hv⟩, -⟩ := hG.marked j
  rw [hc.face, ← hp] at h
  obtain l | k := e
  · exact absurd h (G.loop_ne_edge l i t _
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩)
  have hb1 : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  obtain ⟨hki, htb⟩ := Prod.ext_iff.1 (G.injOn_edge (x₁ := (k, t))
    (x₂ := (i, ((b : ℕ) : ℝ))) ht hb1 h)
  obtain rfl : k = i := hki
  obtain rfl : t = ((b : ℕ) : ℝ) := htb
  refine ⟨a, ha, hv.trans (congrArg _ ?_)⟩
  have hface : HasMFDerivAt (𝓡 2) (collarModel 2) B.outFace (P.point j)
      ((mfderiv (collarModel 2) (collarModel 2) c ((P.point j), 0)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0)) := by
    rw [show B.outFace = c ∘ fun y => (y, 0) from funext fun y => (hc.face y).symm]
    exact (hc.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt.comp _
      ((hasMFDerivAt_id _).prodMk (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) _))
  rw [differential, hface.mfderiv]
  rfl

variable [Nonempty Y.carrier]

/-- The coordinates of a point in the straight collar. -/
lemma contMDiffOn_invFun : ContMDiffOn (collarModel 2) (collarModel 2) ∞ (invFun c) (range c) :=
  hc.recollar.contMDiffOn_invFun_outCollar

lemma invFun_apply (q : Y.Collar) : invFun c (c q) = q :=
  leftInverse_invFun hc.isOpenEmbedding.injective q

omit hc in
variable (c) in
/-- The part of a vector at a point of the collar along the boundary. -/
def horizontal (A : TangentBundle (collarModel 2) B.carrier) : EuclideanSpace ℝ (Fin 2) :=
  (differential (collarModel 2) (collarModel 2) (invFun c) A.proj A.2).1

lemma differential_invFun (q : Y.Collar)
    (u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (collarModel 2) (invFun c) (c q)
      (differential (collarModel 2) (collarModel 2) c q u) = u := by
  have h := mfderiv_comp q
    ((hc.contMDiffOn_invFun.contMDiffAt (hc.isOpenEmbedding.isOpen_range.mem_nhds
      (mem_range_self q))).mdifferentiableAt (by simp))
    (hc.isLocalDiffeomorph.mdifferentiable (by simp) q)
  rw [show invFun c ∘ c = id from funext hc.invFun_apply, mfderiv_id] at h
  exact (DFunLike.congr_fun h u).symm

lemma horizontal_differential (q : Y.Collar)
    (u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    horizontal c ⟨c q, differential (collarModel 2) (collarModel 2) c q u⟩ = u.1 :=
  congrArg Prod.fst (hc.differential_invFun q u)

/-- Near a time at which a strand is in the collar it runs over one marked point. -/
lemma eventually_line {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    {j : Fin P.num} {z : EuclideanHalfSpace 1}
    (h : G.curve e t = c ((P.point j), z)) :
    ∀ᶠ u in 𝓝[G.domain e] t, G.curve e u ∈ range c ∧
      (invFun c (G.curve e u)).1 = (P.point j) := by
  have hcont : ContinuousWithinAt (G.curve e) (G.domain e) t := by
    obtain l | k := e
    · exact ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
        (TangentSpace (collarModel 2) : B.carrier → Type)).continuous.comp
        (G.isFramedLinkBand.smooth l).continuous).continuousWithinAt
    · exact (Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
        (TangentSpace (collarModel 2) : B.carrier → Type)).continuous.continuousAt
        |>.comp_continuousWithinAt ((G.smooth_edge k t ht).continuousWithinAt)
  have hmem : ∀ᶠ u in 𝓝[G.domain e] t, G.curve e u ∈ range c :=
    hcont.eventually (hc.isOpenEmbedding.isOpen_range.mem_nhds (h ▸ mem_range_self _))
  have hfst : ContinuousWithinAt (fun u => (invFun c (G.curve e u)).1)
      (G.domain e) t :=
    continuous_fst.continuousAt.comp_continuousWithinAt
      ((hc.contMDiffOn_invFun.continuousOn.continuousAt (hc.isOpenEmbedding.isOpen_range.mem_nhds
        (h ▸ mem_range_self _))).comp_continuousWithinAt hcont)
  have hne : ∀ᶠ u in 𝓝[G.domain e] t, (invFun c (G.curve e u)).1 ∉
      (fun k => (P.point k)) '' {k | k ≠ j} := by
    refine hfst.eventually (((Set.toFinite _).image _).isClosed.isOpen_compl.mem_nhds ?_)
    show (invFun c (G.curve e t)).1 ∉ _
    rw [h, hc.invFun_apply]
    exact fun ⟨k, hk, e⟩ => hk (P.injective_point e)
  filter_upwards [hmem, hne, self_mem_nhdsWithin] with u hu hu' hud
  obtain ⟨k, z', w, hk, -⟩ := hc.strand e u hud hu
  refine ⟨hu, ?_⟩
  rw [hk, hc.invFun_apply] at hu' ⊢
  by_contra hne'
  exact hu' ⟨k, fun e => hne' (by rw [e]), rfl⟩

open scoped RealInnerProductSpace in
/-- Low in the collar the framing is within an angle of sixty degrees of the vector of the point. -/
lemma exists_height (hG : B.HasGraphEnds G P) : ∃ η > 0, ∀ e, ∀ t ∈ G.domain e, ∀ j z,
    G.curve e t = c ((P.point j), z) → halfLineCoord z < η →
      ‖horizontal c (G.band e t)‖ * ‖P.vector j‖ < 2 * ⟪horizontal c (G.band e t), P.vector j⟫ := by
  let v : Fin G.numEdges → ℝ → EuclideanSpace ℝ (Fin 2) := fun k u =>
    horizontal c (G.band (Sum.inr k) u)
  let D : Fin G.numEdges → Fin P.num → Set ℝ := fun k j =>
    {u ∈ Icc (0 : ℝ) 1 | G.curve (Sum.inr k) u ∈
      c '' ({(P.point j)} ×ˢ {z | halfLineCoord z ≤ 1})}
  have hD : ∀ k j, IsCompact (D k j) := fun k j => by
    refine isCompact_Icc.of_isClosed_subset ?_ fun u hu => hu.1
    have hlow : IsCompact (c '' ({(P.point j)} ×ˢ {z | halfLineCoord z ≤ 1})) := by
      refine (isCompact_singleton.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
        continuous_halfLineMk |>.of_isClosed_subset (isClosed_le continuous_halfLineCoord
          continuous_const) fun z hz => ⟨halfLineCoord z, ⟨halfLineCoord_nonneg z, hz⟩,
            halfLineMk_coord z⟩)).image hc.isOpenEmbedding.continuous
    exact ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
      (TangentSpace (collarModel 2) : B.carrier → Type)).continuous.comp_continuousOn
        (G.smooth_edge k).continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
        hlow.isClosed
  have hv : ∀ k j, ContinuousOn (fun u => 2 * ⟪v k u, P.vector j⟫ - ‖v k u‖ * ‖P.vector j‖)
      (D k j) := fun k j => by
    have hT : ContinuousOn (fun u => ((equivTangentBundleProd (𝓡 2) Y.carrier (𝓡∂ 1)
        (EuclideanHalfSpace 1)) (tangentMapWithin (collarModel 2) (collarModel 2) (invFun c)
          (range c) (G.band (Sum.inr k) u))).1) (D k j) :=
      (continuous_fst.comp (contMDiff_equivTangentBundleProd (n := ∞)).continuous).comp_continuousOn
        ((hc.contMDiffOn_invFun.continuousOn_tangentMapWithin (by simp)
          hc.isOpenEmbedding.isOpen_range.uniqueMDiffOn).comp
            ((G.smooth_edge k).continuousOn.mono fun u hu => hu.1)
              fun u hu => image_subset_range _ _ hu.2)
    let e := trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) : Y.carrier → Type) (P.point j)
    have hproj : ∀ u ∈ D k j,
        (invFun c (G.curve (Sum.inr k) u)).1 = (P.point j) := by
      rintro u ⟨-, q, ⟨hq, -⟩, e⟩
      rw [← e, hc.invFun_apply]
      exact hq
    have h := continuous_snd.comp_continuousOn (e.continuousOn.comp hT fun u hu =>
      e.mem_source.2 (by
        show (invFun c (G.curve (Sum.inr k) u)).1 ∈ _
        rw [hproj u hu]
        exact FiberBundle.mem_baseSet_trivializationAt' _))
    refine (((((continuous_id.inner (continuous_const (y := P.vector j))).const_mul 2).sub
      (continuous_norm.mul_const ‖P.vector j‖)).comp_continuousOn h).congr fun u hu => ?_)
    have hfib : ∀ (m : Y.carrier) (A : TangentBundle (𝓡 2) Y.carrier),
        A.proj = m → (trivializationAt (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : Y.carrier → Type) m A).2 = A.2 := by
      rintro m ⟨x, a⟩ rfl
      exact tangentCoordChange_self (I := 𝓡 2) (mem_extChartAt_source x)
    suffices hvu : v k u = _ from
      congrArg (fun a => 2 * ⟪a, P.vector j⟫ - ‖a‖ * ‖P.vector j‖) hvu
    refine ((hfib _ ((equivTangentBundleProd (𝓡 2) Y.carrier (𝓡∂ 1) (EuclideanHalfSpace 1))
      (tangentMapWithin (collarModel 2) (collarModel 2) (invFun c) (range c)
        (G.band (Sum.inr k) u))).1 (hproj u hu)).trans ?_).symm
    show (mfderivWithin (collarModel 2) (collarModel 2) (invFun c) (range c) _ _).1 =
      (differential (collarModel 2) (collarModel 2) (invFun c) _ _).1
    have hm : (G.band (Sum.inr k) u).proj ∈ range c := image_subset_range _ _ hu.2
    rw [mfderivWithin_of_isOpen hc.isOpenEmbedding.isOpen_range hm]
    rfl
  let Bad : Fin G.numEdges → Fin P.num → Set ℝ := fun k j =>
    D k j ∩ (fun u => 2 * ⟪v k u, P.vector j⟫ - ‖v k u‖ * ‖P.vector j‖) ⁻¹' Iic 0
  have hBad : ∀ k j, ∃ η > 0, ∀ u ∈ Bad k j,
      η ≤ halfLineCoord (invFun c (G.curve (Sum.inr k) u)).2 := fun k j => by
    have hcpt : IsCompact (Bad k j) := (hD k j).of_isClosed_subset
      ((hv k j).preimage_isClosed_of_isClosed (hD k j).isClosed isClosed_Iic) inter_subset_left
    rcases (Bad k j).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun u hu => (he ▸ hu : u ∈ (∅ : Set ℝ)).elim⟩
    have hh : ContinuousOn (fun u => halfLineCoord (invFun c (G.curve (Sum.inr k) u)).2)
        (Bad k j) :=
      (continuous_halfLineCoord.comp continuous_snd).comp_continuousOn
        (hc.contMDiffOn_invFun.continuousOn.comp
          ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
            (TangentSpace (collarModel 2) : B.carrier → Type)).continuous.comp_continuousOn
              ((G.smooth_edge k).continuousOn.mono fun u hu => hu.1.1))
          fun u hu => image_subset_range _ _ hu.1.2)
    obtain ⟨m, hm, hmin⟩ := hcpt.exists_isMinOn hne hh
    refine ⟨_, lt_of_le_of_ne (halfLineCoord_nonneg _) fun h0 => ?_, hmin⟩
    obtain ⟨⟨x, z⟩, ⟨hx, -⟩, he'⟩ := hm.1.2
    obtain rfl : x = (P.point j) := hx
    rw [← he', hc.invFun_apply] at h0
    obtain rfl := halfLineCoord_eq_zero.1 h0.symm
    obtain ⟨a, ha, hb⟩ := hc.band_at_face hG (e := Sum.inr k) hm.1.1 he'.symm
    refine absurd (show 2 * ⟪v k m, P.vector j⟫ - ‖v k m‖ * ‖P.vector j‖ ≤ 0 from hm.2)
      (not_le.2 ?_)
    have hvm : v k m = a • P.vector j := by
      rw [← map_smul] at hb
      show horizontal c (G.band (Sum.inr k) m) = _
      rw [show G.band (Sum.inr k) m = (⟨c ((P.point j), 0),
        differential (collarModel 2) (collarModel 2) c ((P.point j), 0)
          (a • (P.vector j, (0 : EuclideanSpace ℝ (Fin 1))))⟩ :
            TangentBundle (collarModel 2) B.carrier) from
        Bundle.TotalSpace.ext he'.symm (heq_of_eq hb), hc.horizontal_differential]
      rfl
    rw [hvm, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ha.le,
      real_inner_self_eq_norm_mul_norm]
    linarith [mul_pos ha (mul_self_pos.2 (norm_ne_zero_iff.2 (P.vector_ne_zero j)))]
  choose η hη hηB using hBad
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > 0, η₀ ≤ 1 ∧ ∀ q : Fin G.numEdges × Fin P.num,
      η₀ ≤ η q.1 q.2 :=
    ⟨(insert (1 : ℝ) (Finset.univ.image fun q : Fin G.numEdges × Fin P.num =>
        η q.1 q.2)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact one_pos
        · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
          exact hη q.1 q.2,
      Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun q => Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ q)))⟩
  refine ⟨η₀, hη₀, fun e t ht j z h hz => ?_⟩
  obtain l | k := e
  · exact absurd (h ▸ mem_range_self _) (hc.loop_notMem l t)
  by_contra hneg
  have := hηB k j t ⟨⟨ht, ((P.point j), z), ⟨mem_singleton _, hz.le.trans hle.1⟩, h.symm⟩,
    sub_nonpos.2 (not_lt.1 hneg)⟩
  rw [h, hc.invFun_apply] at this
  exact absurd this (not_le.2 (hz.trans_le (hle.2 (k, j))))

omit hc in
open scoped Classical in
/-- The framing vector at the collar point over a marked point: its vector times its sign. -/
def pointVector (P : EndPoints κ Y) (x : Y.carrier) : EuclideanSpace ℝ (Fin 2) :=
  if h : ∃ j, (P.point j) = x then P.vector h.choose else 0

omit hc [Nonempty Y.carrier] in
lemma pointVector_point (j : Fin P.num) :
    pointVector P (P.point j) = P.vector j := by
  classical
  have h : ∃ k, (P.point k) = (P.point j) := ⟨j, rfl⟩
  rw [pointVector, dif_pos h]
  exact congrArg P.vector (P.injective_point h.choose_spec)

omit hc in
open scoped Classical in
variable (c) in
/-- One low in the collar, zero high in it and off it. -/
def fade (η : ℝ) (m : B.carrier) : ℝ :=
  if m ∈ range c then 1 - Real.smoothTransition (2 * halfLineCoord (invFun c m).2 / η - 1) else 0

omit hc in
variable (c P) in
/-- A framing vector moved by the share `s` towards the straight one. -/
def reframe (η s : ℝ) (A : TangentBundle (collarModel 2) B.carrier) :
    TangentBundle (collarModel 2) B.carrier :=
  lineBetween A ⟨A.proj, differential (collarModel 2) (collarModel 2) c (invFun c A.proj)
    (pointVector P (invFun c A.proj).1, 0)⟩ (s * fade c η A.proj)

omit hc in
lemma reframe_of_fade {η : ℝ} (s : ℝ) {A : TangentBundle (collarModel 2) B.carrier}
    (h : fade c η A.proj = 0) : reframe P c η s A = A := by
  obtain ⟨x, a⟩ := A
  rw [reframe, h, mul_zero]
  exact lineBetween_zero _ _

omit hc in
@[simp]
lemma reframe_zero (η : ℝ) (A : TangentBundle (collarModel 2) B.carrier) :
    reframe P c η 0 A = A := by
  obtain ⟨x, a⟩ := A
  rw [reframe, zero_mul]
  exact lineBetween_zero _ _

lemma fade_eq_zero_or {η : ℝ} (hη : 0 < η) (m : B.carrier) :
    fade c η m = 0 ∨ m ∈ c '' (univ ×ˢ {z | halfLineCoord z < η}) := by
  classical
  by_cases h : m ∈ range c
  · obtain ⟨q, rfl⟩ := h
    rcases lt_or_ge (halfLineCoord q.2) η with hq | hq
    · exact Or.inr ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
    · refine Or.inl ?_
      rw [fade, if_pos (mem_range_self q), hc.invFun_apply, Real.smoothTransition.one_of_one_le,
        sub_self]
      have : 1 ≤ halfLineCoord q.2 / η := (one_le_div hη).2 hq
      rw [mul_div_assoc]
      linarith
  · exact Or.inl (if_neg h)

lemma fade_apply {η : ℝ} (q : Y.Collar) :
    fade c η (c q) = 1 - Real.smoothTransition (2 * halfLineCoord q.2 / η - 1) := by
  classical
  rw [fade, if_pos (mem_range_self q), hc.invFun_apply]

omit hc in
lemma fade_mem {η : ℝ} (m : B.carrier) : fade c η m ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [fade]
  split_ifs
  · exact ⟨by linarith [Real.smoothTransition.le_one (2 * halfLineCoord (invFun c m).2 / η - 1)],
      by linarith [Real.smoothTransition.nonneg (2 * halfLineCoord (invFun c m).2 / η - 1)]⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Over a marked point the move goes towards the straight vector. -/
lemma reframe_line {η s : ℝ} {A : TangentBundle (collarModel 2) B.carrier} {j : Fin P.num}
    {z : EuclideanHalfSpace 1} (hA : A.proj = c ((P.point j), z))
    (u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
    (hu : (A.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) c ((P.point j), z) u) :
    ((reframe P c η s A).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) c ((P.point j), z)
        ((1 - s * fade c η A.proj) • u + (s * fade c η A.proj) • (P.vector j, 0)) := by
  obtain ⟨x, a⟩ := A
  obtain rfl : x = c ((P.point j), z) := hA
  show (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from a) +
    (s * fade c η (c ((P.point j), z))) •
      (differential (collarModel 2) (collarModel 2) c (invFun c (c ((P.point j), z)))
        (pointVector P (invFun c (c ((P.point j), z))).1, 0) -
          (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from a)) = _
  rw [hc.invFun_apply, pointVector_point, show (show EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 1) from a) = _ from hu, map_add, map_smul, map_smul]
  module

omit [Nonempty Y.carrier] in
/-- A vector at a collar point read in the collar. -/
lemma exists_differential_eq (q : Y.Collar)
    (a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    ∃ u, a = differential (collarModel 2) (collarModel 2) c q u :=
  ((bijective_differential (hc.isLocalDiffeomorph q) (by simp)).2 a).imp fun _ h => h.symm

open scoped RealInnerProductSpace in
/-- The moved framing is nowhere along the core. -/
lemma independent_reframe {η : ℝ} (hη : 0 < η)
    (hpos : ∀ e, ∀ t ∈ G.domain e, ∀ j z,
      G.curve e t = c ((P.point j), z) → halfLineCoord z < η →
        0 < ⟪horizontal c (G.band e t), P.vector j⟫)
    (k : Fin G.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![G.velocity (Sum.inr k) t,
      ((reframe P c η s (G.edge k t)).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))] := by
  rcases hc.fade_eq_zero_or hη (G.edge k t).proj with h | ⟨q, ⟨-, hq⟩, hqe⟩
  · rw [reframe_of_fade s h]
    exact G.independent_edge k t ht
  obtain ⟨j, z, w, hline, -, hvel, hw⟩ := hc.strand (Sum.inr k) t ht ⟨q, hqe⟩
  have hz : halfLineCoord z < η := by
    rwa [show q = ((P.point j), z) from
      hc.isOpenEmbedding.injective (hqe.trans hline)] at hq
  obtain ⟨u, hu⟩ := hc.exists_differential_eq ((P.point j), z) (G.edge k t).2
  have hin : 0 < ⟪u.1, P.vector j⟫ := by
    have := hpos (Sum.inr k) t ht j z hline hz
    rwa [show G.band (Sum.inr k) t = (⟨c ((P.point j), z),
      differential (collarModel 2) (collarModel 2) c ((P.point j), z) u⟩ :
        TangentBundle (collarModel 2) B.carrier) from
      Bundle.TotalSpace.ext hline (heq_of_eq hu), hc.horizontal_differential] at this
  rw [hvel]
  erw [hc.reframe_line (A := G.edge k t) hline u hu]
  set l := s * fade c η (G.edge k t).proj
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 (fade_mem (c := c) _).1,
    mul_le_one₀ hs.2 (fade_mem (c := c) _).1 (fade_mem (c := c) _).2⟩
  have hne : (1 - l) • u.1 + l • P.vector j ≠ 0 := fun h0 => by
    have h1 : ⟪(1 - l) • u.1 + l • P.vector j, P.vector j⟫ = 0 := by
      rw [h0, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
    have hv := real_inner_self_pos.2 (P.vector_ne_zero j)
    rcases hl.2.lt_or_eq with h | h
    · have := mul_pos (sub_pos.2 h) hin
      have := mul_nonneg hl.1 hv.le
      linarith
    · rw [h] at h1
      simp only [sub_self, zero_mul, one_mul, zero_add] at h1
      linarith
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [← map_smul, ← map_smul, ← map_add] at hab
  have h2 := (injective_iff_map_eq_zero _).1
    (bijective_differential (hc.isLocalDiffeomorph _) (by simp)).1 _ hab
  have hb : b = 0 := by
    have h3 : b • ((1 - l) • u.1 + l • P.vector j) = 0 := by
      rw [smul_add]
      simpa using congrArg Prod.fst h2
    exact (smul_eq_zero.1 h3).resolve_right hne
  subst hb
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have := congrArg Prod.snd h2
  simp [hw0] at this
  exact ⟨this, rfl⟩

/-- At an end the move only scales. -/
lemma reframe_end (hG : B.HasGraphEnds G P) {η : ℝ} (k : Fin G.numEdges) (b : Fin 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ a : ℝ, 0 < a ∧ ((reframe P c η s (G.edge k ((b : ℕ) : ℝ))).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      a • ((G.edge k ((b : ℕ) : ℝ)).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
  classical
  by_cases hmem : (G.edge k ((b : ℕ) : ℝ)).proj ∈ range c
  swap
  · exact ⟨1, one_pos, by rw [reframe_of_fade s (if_neg hmem), one_smul]⟩
  have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  rcases h : G.endpoint (k, b) with ⟨cp, q⟩ | e
  · exact absurd ((G.attached k b cp q h).2.2.1 ▸ hmem)
      (hc.coupon_notMem cp _ ((G.label cp).portPoint_mem q))
  obtain ⟨j, hline⟩ : ∃ j, G.curve (Sum.inr k) ((b : ℕ) : ℝ) = c (P.point j, 0) := by
    rcases B.boundary_eq ▸ hG.free_mem_boundary k b e h with ⟨⟨x, z⟩, hz, e'⟩ | ⟨⟨y, z⟩, hz, e'⟩
    · cases hz
      exact absurd (show B.inFace x ∈ range c by rw [← e'] at hmem; exact hmem) (hc.inFace_notMem x)
    · cases hz
      obtain ⟨j, rfl⟩ := hG.mem_image y (Or.inl (mem_iUnion.2 ⟨Sum.inr k, _, ht, e'.symm⟩))
      exact ⟨j, e'.symm.trans (hc.face _).symm⟩
  obtain ⟨a, ha, hv⟩ := hc.band_at_face hG (e := Sum.inr k) ht hline
  rw [← map_smul] at hv
  refine ⟨((1 - s * fade c η (G.edge k ((b : ℕ) : ℝ)).proj) * a +
    s * fade c η (G.edge k ((b : ℕ) : ℝ)).proj) / a, div_pos ?_ ha, ?_⟩
  · have h0 : 0 ≤ s * fade c η (G.edge k ((b : ℕ) : ℝ)).proj :=
      mul_nonneg hs.1 (fade_mem (c := c) _).1
    rcases (mul_le_one₀ hs.2 (fade_mem (c := c) _).1 (fade_mem (c := c) _).2).lt_or_eq with h' | h'
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h') ha) h0
    · rw [h']; linarith
  · refine (hc.reframe_line (A := G.edge k ((b : ℕ) : ℝ)) hline _ hv).trans ?_
    rw [smul_smul, ← add_smul]
    set L := differential (collarModel 2) (collarModel 2) c ((P.point j), 0)
    set x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := (P.vector j, 0)
    set l := (1 - s * fade c η (G.edge k ((b : ℕ) : ℝ)).proj) * a +
      s * fade c η (G.edge k ((b : ℕ) : ℝ)).proj
    refine Eq.trans ?_ (congrArg (fun y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) =>
      (l / a) • y) hv.symm)
    show L (l • x) = (l / a) • L (a • x)
    rw [← map_smul, smul_smul, div_mul_cancel₀ _ ha.ne']

/-- The move is smooth. -/
lemma contMDiffOn_reframe {η : ℝ} (hη : 0 < η) (k : Fin G.numEdges) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞
      (fun x : ℝ × ℝ => reframe P c η x.1 (G.edge k x.2)) (univ ×ˢ Icc 0 1) := by
  rintro ⟨s, t⟩ ⟨-, ht⟩
  have hedge : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞
      (fun x : ℝ × ℝ => G.edge k x.2) (univ ×ˢ Icc 0 1) (s, t) :=
    (G.smooth_edge k t ht).comp (s, t)
      (contDiff_snd (n := ∞)).contMDiff.contMDiffAt.contMDiffWithinAt
      fun x hx => hx.2
  have hcurve : ContinuousWithinAt (fun x : ℝ × ℝ => (G.edge k x.2).proj)
      (univ ×ˢ Icc 0 1) (s, t) :=
    (Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
      (TangentSpace (collarModel 2) : B.carrier → Type)).continuous.continuousAt
      |>.comp_continuousWithinAt hedge.continuousWithinAt
  by_cases hC : (G.edge k t).proj ∈ c '' (univ ×ˢ {z | halfLineCoord z ≤ η})
  swap
  · have hclosed : IsClosed (c '' (univ ×ˢ {z | halfLineCoord z ≤ η})) :=
      ((isCompact_univ.prod ((isCompact_Icc (a := (0 : ℝ)) (b := η)).image continuous_halfLineMk
        |>.of_isClosed_subset (isClosed_le continuous_halfLineCoord continuous_const) fun z hz =>
          ⟨halfLineCoord z, ⟨halfLineCoord_nonneg z, hz⟩, halfLineMk_coord z⟩)).image
        hc.isOpenEmbedding.continuous).isClosed
    refine hedge.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcurve.eventually (hclosed.isOpen_compl.mem_nhds hC)] with x hx
      exact reframe_of_fade _ ((hc.fade_eq_zero_or hη _).resolve_right fun h =>
        hx (image_mono (Set.prod_mono_right fun z (hz : halfLineCoord z < η) => hz.le) h))
    · exact reframe_of_fade _ ((hc.fade_eq_zero_or hη _).resolve_right fun h =>
        hC (image_mono (Set.prod_mono_right fun z (hz : halfLineCoord z < η) => hz.le) h))
  obtain ⟨j, z, w, hline, -⟩ := hc.strand (Sum.inr k) t ht (image_subset_range _ _ hC)
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝[univ ×ˢ Icc 0 1] (s, t), (G.edge k x.2).proj ∈ range c ∧
      (invFun c (G.edge k x.2).proj).1 = (P.point j) :=
    (continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun x hx => hx.2).eventually
      (hc.eventually_line (e := Sum.inr k) ht hline)
  set U : Set (ℝ × ℝ) := {x | x ∈ univ ×ˢ Icc (0 : ℝ) 1 ∧ (G.edge k x.2).proj ∈ range c ∧
    (invFun c (G.edge k x.2).proj).1 = (P.point j)}
  have hU : U ∈ 𝓝[univ ×ˢ Icc 0 1] (s, t) := inter_mem self_mem_nhdsWithin hev
  have hmem : (s, t) ∈ U := ⟨⟨mem_univ s, ht⟩, hev.self_of_nhdsWithin ⟨mem_univ s, ht⟩⟩
  refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hU
  have hq : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞
      (fun x : ℝ × ℝ => invFun c (G.edge k x.2).proj) U (s, t) :=
    (hc.contMDiffOn_invFun _ hmem.2.1).comp (s, t)
      (((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
        (TangentSpace (collarModel 2) : B.carrier → Type)) _).comp_contMDiffWithinAt (s, t)
        (hedge.mono fun x hx => hx.1)) fun x hx => hx.2.1
  let V : ℝ × ℝ → TangentBundle (collarModel 2) B.carrier := fun x =>
    tangentMap (collarModel 2) (collarModel 2) c
      ((equivTangentBundleProd (𝓡 2) Y.carrier (𝓡∂ 1) (EuclideanHalfSpace 1)).symm
        ((⟨(P.point j), P.vector j⟩ : TangentBundle (𝓡 2) Y.carrier),
          Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) _
            (invFun c (G.edge k x.2).proj).2))
  have hB : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ V U (s, t) :=
    ((hc.isLocalDiffeomorph.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
      contMDiff_equivTangentBundleProd_symm).contMDiffAt.comp_contMDiffWithinAt (s, t)
        (contMDiffWithinAt_const.prodMk
          ((Bundle.contMDiff_zeroSection ℝ
            (TangentSpace (𝓡∂ 1) : EuclideanHalfSpace 1 → Type _)).contMDiffAt
              |>.comp_contMDiffWithinAt (s, t) (contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt
                (s, t) hq)))
  have hl : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun x : ℝ × ℝ =>
      x.1 * fade c η (G.edge k x.2).proj) U (s, t) := by
    have hh : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun x : ℝ × ℝ =>
        1 - Real.smoothTransition
          (2 * halfLineCoord (invFun c (G.edge k x.2).proj).2 / η - 1)) U (s, t) :=
      ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (((contDiff_const (c := (2 : ℝ))).mul contDiff_id).div_const η |>.sub
          (contDiff_const (c := (1 : ℝ)))))).contMDiff.contMDiffAt).comp_contMDiffWithinAt (s, t)
        ((contMDiff_halfLineCoord.comp contMDiff_snd).contMDiffAt.comp_contMDiffWithinAt (s, t) hq)
    refine ((contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt.comp_contMDiffWithinAt (s, t)
      ((contDiff_fst (n := ∞)).contMDiff.contMDiffAt.contMDiffWithinAt.prodMk_space hh)).congr
        (fun x hx => ?_) ?_
    · classical
      show x.1 * fade c η (G.edge k x.2).proj = _
      rw [fade, if_pos hx.2.1]
      rfl
    · classical
      show s * fade c η (G.edge k t).proj = _
      rw [fade, if_pos hmem.2.1]
      rfl
  have hBe : ∀ x ∈ U, (⟨(G.edge k x.2).proj,
      differential (collarModel 2) (collarModel 2) c (invFun c (G.edge k x.2).proj)
        (pointVector P (invFun c (G.edge k x.2).proj).1, 0)⟩ :
      TangentBundle (collarModel 2) B.carrier) = V x := fun x hx => by
    obtain ⟨q, hq⟩ := hx.2.1
    have h1 : q.1 = (P.point j) := by
      have := hx.2.2
      rwa [← hq, hc.invFun_apply] at this
    obtain ⟨q₁, q₂⟩ := q
    obtain rfl : q₁ = (P.point j) := h1
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show _ = c ((P.point j), (invFun c (G.edge k x.2).proj).2)
      rw [← hq, hc.invFun_apply]
    · show differential (collarModel 2) (collarModel 2) c (invFun c (G.edge k x.2).proj) _ =
        differential (collarModel 2) (collarModel 2) c
          ((P.point j), (invFun c (G.edge k x.2).proj).2) (P.vector j, 0)
      rw [← hq, hc.invFun_apply, pointVector_point]
  refine (contMDiffWithinAt_lineBetween (hedge.mono fun x hx => hx.1) hB hl hmem
    fun x hx => (congrArg Bundle.TotalSpace.proj (hBe x hx)).symm).congr (fun x hx => ?_) ?_
  · show lineBetween _ _ _ = _
    rw [hBe x hx]
  · show lineBetween _ _ _ = _
    rw [hBe _ hmem]

end HasStraightEnds

lemma hasMFDerivAt_prodShrink {η : ℝ} (hη : 0 < η) (y : Y.carrier)
    (z : EuclideanHalfSpace 1) :
    HasMFDerivAt (collarModel 2) (collarModel 2)
      (Prod.map id (shrinkCoord η) : Y.Collar → Y.Collar) (y, z)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prodMap
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) (shrinkCoord η) z)) := by
  exact (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓡∂ 1) (y, z)).prodMk
    (HasMFDerivAt.comp (f := @Prod.snd Y.carrier (EuclideanHalfSpace 1)) (y, z)
      ((isLocalDiffeomorph_shrinkCoord hη).mdifferentiable (by simp) z).hasMFDerivAt
      (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓡∂ 1) (y, z)))

/-- A shorter straight collar. -/
theorem HasStraightEnds.shrink (hc : B.HasStraightEnds G P c) {η : ℝ} (hη : 0 < η) :
    B.HasStraightEnds G P (c ∘ Prod.map id (shrinkCoord η)) := by
  have hl : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞
      (Prod.map id (shrinkCoord η) : Y.Collar → Y.Collar) :=
    (Diffeomorph.refl (𝓡 2) Y.carrier ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_shrinkCoord hη)
  have hH : ∀ z, HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord z
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := fun z =>
    ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp z (𝓡∂ 1).hasMFDerivAt
  have hpos : ∀ z, ∃ k > 0, ∀ w : EuclideanSpace ℝ (Fin 1),
      differential (𝓡∂ 1) (𝓡∂ 1) (shrinkCoord η) z w 0 = k * w 0 := by
    intro z
    let F : ℝ → ℝ := fun u => 2 * η * collarProfile (u / (2 * η))
    have hF : HasDerivAt F (2 * η * (deriv collarProfile (halfLineCoord z / (2 * η)) *
        (1 / (2 * η)))) (halfLineCoord z) :=
      ((differentiable_collarProfile (halfLineCoord z / (2 * η))).hasDerivAt.comp
        (halfLineCoord z) ((hasDerivAt_id _).div_const (2 * η))).const_mul (2 * η)
    refine ⟨2 * η * (deriv collarProfile (halfLineCoord z / (2 * η)) * (1 / (2 * η))),
      mul_pos (by linarith) (mul_pos (deriv_collarProfile_pos _) (by positivity)), fun w => ?_⟩
    have h1 := mfderiv_comp z (hH (shrinkCoord η z)).mdifferentiableAt
      ((isLocalDiffeomorph_shrinkCoord hη).mdifferentiable (by simp) z)
    have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (halfLineCoord ∘ shrinkCoord η) z =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) F (halfLineCoord z)).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ) halfLineCoord z) := by
      rw [show halfLineCoord ∘ shrinkCoord η = F ∘ halfLineCoord from
        funext fun u => halfLineCoord_shrinkCoord hη u]
      exact mfderiv_comp z hF.differentiableAt.mdifferentiableAt (hH z).mdifferentiableAt
    rw [h2, (hH z).mfderiv, (hH (shrinkCoord η z)).mfderiv,
      hF.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
    exact (DFunLike.congr_fun h1 w).symm.trans ((mul_comm _ _ : w 0 * _ = _ * w 0))
  refine ⟨hc.isOpenEmbedding.comp
      (hl.isOpenEmbedding (injective_id.prodMap (shrinkCoord_injective hη))),
    fun q => (hl q).comp _ _ (hc.isLocalDiffeomorph _), ?_, fun y => ?_,
    (range_comp_subset_range _ _).trans hc.range_subset, fun j z => hc.line_mem j _,
    fun k p hp h => hc.coupon_notMem k p hp (range_comp_subset_range _ _ h),
    fun l t h => hc.loop_notMem l t (range_comp_subset_range _ _ h), fun e t ht h => ?_⟩
  · refine IsOrientationPreserving.comp hc.isOrientationReversing ?_
      (hc.isLocalDiffeomorph.mdifferentiable (by simp)) (hl.mdifferentiable (by simp))
    intro q
    have : PreconnectedSpace (EuclideanHalfSpace 1) :=
      (Surjective.denseRange fun s => ⟨_, halfLineMk_coord s⟩).preconnectedSpace
        continuous_halfLineMk
    refine PreservesOrientationAt.of_isPreconnected (x := (q.1, 0))
      (isPreconnected_singleton.prod isPreconnected_univ : IsPreconnected ({q.1} ×ˢ univ))
      (fun u _ => (hl u).contMDiffAt.of_le (by simp))
      (fun u _ => bijective_differential (hl u) (by simp)) ⟨rfl, trivial⟩ ?_ ⟨rfl, trivial⟩
    refine (preservesOrientationAt_id _).congr ?_
    filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show (halfLineCoord ∘ Prod.snd) (q.1, (0 : EuclideanHalfSpace 1)) < η / 8 by
        simp [halfLineCoord_zero]; positivity))] with u hu
    exact Prod.ext rfl (shrinkCoord_of_le hη (le_of_lt hu))
  · show c (y, shrinkCoord η 0) = _
    rw [shrinkCoord_zero hη]
    exact hc.face y
  · obtain ⟨j, z, w, hline, hcol, hvel, hw⟩ :=
      hc.strand e t ht (range_comp_subset_range _ _ h)
    obtain ⟨⟨y, z'⟩, hz'⟩ := h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.isOpenEmbedding.injective (hz'.trans hline))
    obtain rfl : y = (P.point j) := h₁
    obtain rfl : shrinkCoord η z' = z := h₂
    obtain ⟨w', hw'⟩ :=
      (bijective_differential ((isLocalDiffeomorph_shrinkCoord hη) z') (by simp)).2 w
    obtain ⟨k, hk, hk'⟩ := hpos z'
    refine ⟨j, z', w', hline, hcol, hvel.trans ?_, ?_⟩
    · show _ = mfderiv (collarModel 2) (collarModel 2) (c ∘ Prod.map id (shrinkCoord η))
        ((P.point j), z') ((0 : EuclideanSpace ℝ (Fin 2)), w')
      rw [mfderiv_comp _ (hc.isLocalDiffeomorph.mdifferentiable (by simp) _)
        (hl.mdifferentiable (by simp) _), (hasMFDerivAt_prodShrink hη _ _).mfderiv]
      show differential (collarModel 2) (collarModel 2) c _ (0, w) =
        differential (collarModel 2) (collarModel 2) c _
          (0, mfderiv (𝓡∂ 1) (𝓡∂ 1) (shrinkCoord η) z' w')
      exact congrArg _ (congrArg (Prod.mk _) hw'.symm)
    · have h' : w 0 = k * w' 0 := by rw [← hk' w']; exact congrArg (fun u => u 0) hw'.symm
      rw [h', ← mul_assoc, mul_comm _ k, mul_assoc] at hw
      exact pos_of_mul_pos_right hw hk.le

/-- The outgoing collar of `B` meets the graph in vertical lines over the points of `P`, framed by
their pushed vectors. -/
structure HasAdaptedEnds (B : Bordism X Y)
    (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier)
    (P : EndPoints κ Y) : Prop extends B.HasStraightEnds G P B.outCollar where
  framing : ∀ e, ∀ t ∈ G.domain e, ∀ j z, G.curve e t = B.outCollar (P.point j, z) →
    ((G.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) B.outCollar (P.point j, z) (P.vector j, 0)

/-- A graph with given ends has a straight collar and, supported near it and away from the
coupons, a move of its framing that only scales at the ends and makes the collar adapted. -/
theorem HasGraphEnds.exists_reframing (hG : B.HasGraphEnds G P) :
    ∃ (c : Y.Collar → B.carrier) (K : Set B.carrier)
      (F : Fin G.numEdges → ℝ × ℝ → TangentBundle (collarModel 2) B.carrier),
      B.HasStraightEnds G P c ∧ IsClosed K ∧ K ⊆ range B.outCollar ∧
      (∀ cp, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon cp p ∉ K) ∧
      (∀ k u t, (F k (u, t)).proj = (G.edge k t).proj) ∧
      (∀ k u t, (G.edge k t).proj ∉ K → F k (u, t) = G.edge k t) ∧
      (∀ k t, F k (0, t) = G.edge k t) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ (F k) (univ ×ˢ Icc 0 1)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![G.velocity (Sum.inr k) t,
          ((F k (u, t)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))]) ∧
      (∀ k, ∀ b : Fin 2, ∀ u ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
        ((F k (u, ((b : ℕ) : ℝ))).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          a • ((G.edge k ((b : ℕ) : ℝ)).2 :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) ∧
      ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j z, (G.edge k t).proj = c (P.point j, z) →
        ((F k (1, t)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) c (P.point j, z) (P.vector j, 0) := by
  rcases isEmpty_or_nonempty Y.carrier with hY | hY
  · have hne : ∀ m, m ∉ range B.outCollar := fun m ⟨q, _⟩ => isEmptyElim q.1
    exact ⟨B.outCollar, ∅, fun k x => G.edge k x.2,
      ⟨B.isOpenEmbedding_outCollar, B.isLocalDiffeomorph_outCollar,
        B.isOrientationReversing_outCollar, fun _ => rfl, subset_rfl,
        fun j => isEmptyElim (P.point j), fun _ _ _ => hne _, fun _ _ => hne _,
        fun _ _ _ h => (hne _ h).elim⟩,
      isClosed_empty, empty_subset _, fun _ _ _ h => h, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ => rfl,
      fun k => (G.smooth_edge k).comp (contDiff_snd (n := ∞)).contMDiff.contMDiffOn
        fun x hx => hx.2,
      fun k _ _ t ht => G.independent_edge k t ht,
      fun k b _ _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩, fun k _ _ j => isEmptyElim (P.point j)⟩
  obtain ⟨c, hc⟩ := hG.exists_straightEnds
  obtain ⟨η, hη, hangle⟩ := hc.exists_height hG
  have hpos := fun e t ht j z h hz =>
    show (0 : ℝ) < inner ℝ (HasStraightEnds.horizontal c (G.band e t)) (P.vector j) by
      linarith [hangle e t ht j z h hz,
        mul_nonneg (norm_nonneg (HasStraightEnds.horizontal c (G.band e t)))
          (norm_nonneg (P.vector j))]
  have hc' := hc.shrink (half_pos hη)
  refine ⟨_, c '' (univ ×ˢ {z | halfLineCoord z ≤ η}),
    fun k x => HasStraightEnds.reframe P c η x.1 (G.edge k x.2), hc', ?_,
    (image_subset_range _ _).trans hc.range_subset,
    fun cp p hp h => hc.coupon_notMem cp p hp (image_subset_range _ _ h), fun _ _ _ => rfl, ?_,
    fun k t => HasStraightEnds.reframe_zero η _, fun k => hc.contMDiffOn_reframe hη k,
    fun k u hu t ht => hc.independent_reframe hη hpos k ht hu,
    fun k b u hu => hc.reframe_end hG k b hu, fun k t ht j z hA => ?_⟩
  · exact ((isCompact_univ.prod ((isCompact_Icc (a := (0 : ℝ)) (b := η)).image continuous_halfLineMk
      |>.of_isClosed_subset (isClosed_le continuous_halfLineCoord continuous_const) fun z hz =>
        ⟨halfLineCoord z, ⟨halfLineCoord_nonneg z, hz⟩, halfLineMk_coord z⟩)).image
      hc.isOpenEmbedding.continuous).isClosed
  · exact fun k u t h => HasStraightEnds.reframe_of_fade _ ((hc.fade_eq_zero_or hη _).resolve_right
      fun h' => h (image_mono (Set.prod_mono_right fun z (hz : halfLineCoord z < η) => hz.le) h'))
  · obtain ⟨u, hu⟩ := hc.exists_differential_eq (P.point j, shrinkCoord (η / 2) z) (G.edge k t).2
    refine (hc.reframe_line (A := G.edge k t) hA u hu).trans ?_
    have hf : HasStraightEnds.fade c η (G.edge k t).proj = 1 := by
      rw [hA]
      refine (hc.fade_apply (P.point j, shrinkCoord (η / 2) z)).trans ?_
      rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
      have h2 := halfLineCoord_shrinkCoord_lt (half_pos hη) z
      have : 2 * halfLineCoord (shrinkCoord (η / 2) z) / η ≤ 1 := by
        rw [div_le_one hη]; linarith
      linarith
    rw [hf, one_mul, sub_self, zero_smul, zero_add, one_smul]
    show _ = mfderiv (collarModel 2) (collarModel 2) (c ∘ Prod.map id (shrinkCoord (η / 2)))
      (P.point j, z) (P.vector j, (0 : EuclideanSpace ℝ (Fin 1)))
    rw [mfderiv_comp _ (hc.isLocalDiffeomorph.mdifferentiable (by simp) _)
      ((hasMFDerivAt_prodShrink (half_pos hη) _ _).mdifferentiableAt),
      (hasMFDerivAt_prodShrink (half_pos hη) _ _).mfderiv]
    show differential (collarModel 2) (collarModel 2) c _ (P.vector j, 0) =
      differential (collarModel 2) (collarModel 2) c _
        (P.vector j, mfderiv (𝓡∂ 1) (𝓡∂ 1) (shrinkCoord (η / 2)) z 0)
    rw [map_zero]
    rfl

end Bordism

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)

/-- The marked points of an outgoing surface as ends of arcs: arcs start at the positive ones. -/
@[reducible]
def endPoints : EndPoints (UnrolledWeightModule r) S.surface where
  num := S.numPoints
  point j := (S.point j).proj
  injective_point := S.injective_point
  vector := S.strandVector
  vector_ne_zero := S.strandVector_ne_zero
  starts := S.sign
  colour := S.colour

/-- The marked points of an incoming surface as ends of arcs: arcs start at the negative ones. -/
@[reducible]
def startPoints : EndPoints (UnrolledWeightModule r) S.surface :=
  { S.endPoints with starts := fun j => !S.sign j }

end DecoratedSurface

namespace DecoratedCobordism

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r} (W : DecoratedCobordism R S)

lemma free_mem_boundary {i : Fin W.graph.numEdges} {b : Fin 2} {e : Fin W.graph.numEnds}
    (h : W.graph.endpoint (i, b) = Sum.inr e) :
    (W.graph.edge i ((b : ℕ) : ℝ)).proj ∈ (collarModel 2).boundary W.Carrier := by
  have hm := W.isMarkedEnd i b e h
  revert hm
  rcases W.endEquiv e with p | p <;> intro hm <;> rw [hm.1.2.1]
  · exact W.bordism.inFace_mem_boundary _
  · exact W.bordism.outFace_mem_boundary _

/-- The graph ends at the outgoing surface in its marked points. -/
lemma hasGraphEnds : W.bordism.HasGraphEnds W.graph S.endPoints where
  free_mem_boundary _ _ _ := W.free_mem_boundary
  mem_image y hy := by
    rcases (Set.ext_iff.1 W.image_inter_boundary _).1
      ⟨hy, W.bordism.outFace_mem_boundary y⟩ with ⟨p, -, e⟩ | ⟨q, hq, e⟩
    · exact absurd e (W.bordism.inFace_ne_outFace p y)
    · exact W.bordism.injective_outFace e ▸ hq
  marked j := by
    obtain ⟨⟨i, b⟩, h⟩ := W.graph.endpoint.surjective (Sum.inr (W.endEquiv.symm (Sum.inr j)))
    have hm := W.isMarkedEnd i b _ h
    simp only [Equiv.apply_symm_apply, Sum.elim_inr] at hm
    exact ⟨i, b, _, h, hm.1.1, hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2, hm.2⟩

/-- The graph ends at the incoming surface in its marked points. -/
lemma hasGraphEnds_reverse : W.bordism.reverse.HasGraphEnds W.graph R.startPoints where
  free_mem_boundary _ _ _ := W.free_mem_boundary
  mem_image y hy := by
    rcases (Set.ext_iff.1 W.image_inter_boundary _).1
      ⟨hy, W.bordism.inFace_mem_boundary y⟩ with ⟨p, hp, e⟩ | ⟨q, -, e⟩
    · exact W.bordism.injective_inFace e ▸ hp
    · exact absurd e.symm (W.bordism.inFace_ne_outFace y q)
  marked j := by
    obtain ⟨⟨i, b⟩, h⟩ := W.graph.endpoint.surjective (Sum.inr (W.endEquiv.symm (Sum.inl j)))
    have hm := W.isMarkedEnd i b _ h
    simp only [Equiv.apply_symm_apply, Sum.elim_inl] at hm
    refine ⟨i, b, _, h, hm.1.1, hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2, ?_⟩
    show decide (b = 0) = !R.sign j
    rw [← hm.2]
    fin_cases b <;> decide

/-- The outgoing collar of `W` meets the graph in vertical lines over the marked points, framed by
their pushed vectors times the signs. -/
abbrev HasAdaptedCollar : Prop := W.bordism.HasAdaptedEnds W.graph S.endPoints

/-- The incoming collar of `W` meets the graph in vertical lines over the marked points, framed by
their pushed vectors times the signs. -/
abbrev HasAdaptedInCollar : Prop := W.bordism.reverse.HasAdaptedEnds W.graph R.startPoints

open scoped Classical in
/-- Every decorated cobordism is diffeomorphic to one with both collars adapted. -/
theorem exists_adaptedCollars :
    ∃ W' : DecoratedCobordism R S,
      W.IsDiffeomorphic W' ∧ W'.HasAdaptedCollar ∧ W'.HasAdaptedInCollar := by
  obtain ⟨cO, KO, FO, hO, hKO, hKOs, hKOc, hOp, hOoff, hO0, hOs, hOi, hOe, hOf⟩ :=
    W.hasGraphEnds.exists_reframing
  obtain ⟨cI, KI, FI, hI, hKI, hKIs, hKIc, hIp, hIoff, hI0, hIs, hIi, hIe, hIf⟩ :=
    W.hasGraphEnds_reverse.exists_reframing
  -- the two moves, each where it acts
  let F : Fin W.graph.numEdges → ℝ × ℝ → TangentBundle (collarModel 2) W.Carrier := fun k x =>
    ⟨(W.graph.edge k x.2).proj,
      if (W.graph.edge k x.2).proj ∈ range W.bordism.outCollar then
        ((FO k x).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      else ((FI k x).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))⟩
  have hdisj : ∀ {m}, m ∈ range W.bordism.outCollar → m ∉ KI := fun {m} h h' =>
    disjoint_left.1 W.bordism.disjoint_collars (hKIs h') h
  have hFO : ∀ k x, (W.graph.edge k x.2).proj ∈ range W.bordism.outCollar → F k x = FO k x :=
    fun k x h => Bundle.TotalSpace.ext (hOp k x.1 x.2).symm (heq_of_eq (if_pos h))
  have hFI : ∀ k x, (W.graph.edge k x.2).proj ∉ KO → F k x = FI k x := fun k x h => by
    by_cases h' : (W.graph.edge k x.2).proj ∈ range W.bordism.outCollar
    · exact (hFO k x h').trans ((hOoff k x.1 x.2 h).trans (hIoff k x.1 x.2 (hdisj h')).symm)
    · exact Bundle.TotalSpace.ext (hIp k x.1 x.2).symm (heq_of_eq (if_neg h'))
  have hF : ∀ k x, F k x = FO k x ∨ F k x = FI k x := fun k x =>
    if h : (W.graph.edge k x.2).proj ∈ KO then Or.inl (hFO k x (hKOs h)) else Or.inr (hFI k x h)
  have hF0 : ∀ k t, F k (0, t) = W.graph.edge k t := fun k t =>
    (hF k (0, t)).elim (fun h => h.trans (hO0 k t)) fun h => h.trans (hI0 k t)
  have hFs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ (F k) (univ ×ˢ Icc 0 1) := by
    intro k x hx
    have hcont : ContinuousWithinAt (fun y : ℝ × ℝ => (W.graph.edge k y.2).proj)
        (univ ×ˢ Icc 0 1) x :=
      ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
        (TangentSpace (collarModel 2) : W.Carrier → Type)).continuous.comp_continuousOn
        (W.graph.smooth_edge k).continuousOn).comp continuous_snd.continuousOn
          (fun y hy => hy.2) x hx
    by_cases h : (W.graph.edge k x.2).proj ∈ KO
    · refine (hOs k x hx).congr_of_eventuallyEq ?_ (hFO k x (hKOs h))
      filter_upwards [hcont.eventually
        (W.bordism.isOpenEmbedding_outCollar.isOpen_range.mem_nhds (hKOs h))] with y hy
      exact hFO k y hy
    · refine (hIs k x hx).congr_of_eventuallyEq ?_ (hFI k x h)
      filter_upwards [hcont.eventually (hKO.isOpen_compl.mem_nhds h)] with y hy
      exact hFI k y hy
  have hFi : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![W.graph.velocity (Sum.inr k) t,
        ((F k (u, t)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))] :=
    fun k u hu t ht => (hF k (u, t)).elim (fun h => by rw [h]; exact hOi k u hu t ht)
      fun h => by rw [h]; exact hIi k u hu t ht
  have hFe : ∀ k, ∀ b : Fin 2, ∀ u ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
      ((F k (u, ((b : ℕ) : ℝ))).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • ((W.graph.edge k ((b : ℕ) : ℝ)).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    fun k b u hu => (hF k (u, _)).elim (fun h => by rw [h]; exact hOe k b u hu)
      fun h => by rw [h]; exact hIe k b u hu
  let G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) W.Carrier :=
    { W.graph with
      edge := fun k t => F k (1, t)
      smooth_edge := fun k => (hFs k).comp
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => ⟨mem_univ _, ht⟩
      independent_edge := fun k t ht => hFi k 1 ⟨zero_le_one, le_rfl⟩ t ht
      injOn_edge := W.graph.injOn_edge
      loop_ne_edge := W.graph.loop_ne_edge
      edge_notMem_coupon := W.graph.edge_notMem_coupon
      end_notMem_coupon := W.graph.end_notMem_coupon
      attached := fun k b cp q h => by
        obtain ⟨h1, h2, h3, h4⟩ := W.graph.attached k b cp q h
        refine ⟨h1, h2, h3, ?_⟩
        have hp := (W.graph.label cp).portPoint_mem q
        rw [show F k (1, ((b : ℕ) : ℝ)) = W.graph.edge k ((b : ℕ) : ℝ) from
          (hFI k (1, _) fun hm => hKOc cp _ hp (h3 ▸ hm)).trans
            (hIoff k 1 _ fun hm => hKIc cp _ hp (h3 ▸ hm))]
        exact h4 }
  let B : Bordism R.surface S.surface :=
    { carrier := W.Carrier
      orientation := W.bordism.orientation
      inCollar := cI
      outCollar := cO
      isOpenEmbedding_inCollar := hI.isOpenEmbedding
      isOpenEmbedding_outCollar := hO.isOpenEmbedding
      isLocalDiffeomorph_inCollar := hI.isLocalDiffeomorph
      isLocalDiffeomorph_outCollar := hO.isLocalDiffeomorph
      isOrientationPreserving_inCollar := fun q =>
        (neg_neg W.bordism.orientation) ▸ hI.isOrientationReversing q
      isOrientationReversing_outCollar := hO.isOrientationReversing
      disjoint_collars := W.bordism.disjoint_collars.mono hI.range_subset hO.range_subset
      boundary_eq := by
        rw [W.bordism.boundary_eq]
        congr 1 <;> ext m
        · exact ⟨fun ⟨⟨y, z⟩, hz, e⟩ => ⟨(y, z), hz, by cases hz; exact (hI.face y).trans e⟩,
            fun ⟨⟨y, z⟩, hz, e⟩ => ⟨(y, z), hz, by cases hz; exact (hI.face y).symm.trans e⟩⟩
        · exact ⟨fun ⟨⟨y, z⟩, hz, e⟩ => ⟨(y, z), hz, by cases hz; exact (hO.face y).trans e⟩,
            fun ⟨⟨y, z⟩, hz, e⟩ => ⟨(y, z), hz, by cases hz; exact (hO.face y).symm.trans e⟩⟩ }
  have hin : B.inFace = W.bordism.inFace := funext hI.face
  have hout : B.outFace = W.bordism.outFace := funext hO.face
  have hcurve : G.curve = W.graph.curve := by
    funext e t
    rcases e with l | k <;> rfl
  have himg : G.image = W.graph.image := by
    show (⋃ e, G.curve e '' G.domain e) ∪ _ = _
    rw [hcurve]
    rfl
  let ι : C(↥G.imageᶜ, W.Complement) :=
    ⟨fun p => ⟨p.1, fun h => p.2 (himg.symm.subset h)⟩, continuous_subtype_val.subtype_mk _⟩
  let κ : C(W.Complement, ↥G.imageᶜ) :=
    ⟨fun p => ⟨p.1, fun h => p.2 (himg.subset h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hbase : MapsTo ι (Subtype.val ⁻¹' (B.inFace '' range R.basePoint ∪
      B.outFace '' range S.basePoint)) (Subtype.val ⁻¹' W.basePoints) :=
    fun p hp => by rw [hin, hout] at hp; exact hp
  let ω' : RelativeCohomologyOne ↥G.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (B.inFace '' range R.basePoint ∪ B.outFace '' range S.basePoint)) :=
    RelativeCohomologyOne.map ι hbase W.omega
  have hω : ∀ γ : C(Circle, ↥G.imageᶜ),
      RelativeCohomologyOne.toHomologyHom ω' (loopHomologyClass γ) =
        RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass (ι.comp γ)) := fun γ => by
    rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
  have hend : ∀ (k : Fin W.graph.numEdges) (b : Fin 2), ∃ a : ℝ, 0 < a ∧
      ((F k (1, ((b : ℕ) : ℝ))).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • ((W.graph.edge k ((b : ℕ) : ℝ)).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    fun k b => hFe k b 1 ⟨zero_le_one, le_rfl⟩
  let W' : DecoratedCobordism R S :=
    { bordism := B
      weight := W.weight
      graph := G
      endEquiv := W.endEquiv
      isMarkedEnd := fun k b e h => by
        have hm := W.isMarkedEnd k b e h
        obtain ⟨a, ha, ha'⟩ := hend k b
        revert hm
        rcases W.endEquiv e with p | j <;> intro hm
        · obtain ⟨⟨h1, h2, h3, a', ha0, hv⟩, hb⟩ := hm
          show IsMarkedEnd G B.inFace _ _ _ k b ∧ _
          rw [hin]
          refine ⟨⟨h1, h2, h3, a * a', mul_pos ha ha0, ?_⟩, hb⟩
          refine ha'.trans ?_
          rw [mul_smul]
          exact congrArg (a • ·) hv
        · obtain ⟨⟨h1, h2, h3, a', ha0, hv⟩, hb⟩ := hm
          show IsMarkedEnd G B.outFace _ _ _ k b ∧ _
          rw [hout]
          refine ⟨⟨h1, h2, h3, a * a', mul_pos ha ha0, ?_⟩, hb⟩
          refine ha'.trans ?_
          rw [mul_smul]
          exact congrArg (a • ·) hv
      image_inter_boundary := by rw [hin, hout, himg]; exact W.image_inter_boundary
      omega := ω'
      omega_inFace := fun f h hf => by
        rw [RelativeCohomologyOne.map_map]
        exact W.omega_inFace _ _ fun x => (hf x).trans (congrFun hin _)
      omega_outFace := fun f h hf => by
        rw [RelativeCohomologyOne.map_map]
        exact W.omega_outFace _ _ fun y => (hf y).trans (congrFun hout _)
      omega_meridian := fun e γ hγ => by
        rw [hω]
        have hγ' : IsMeridianLoop W.bordism.orientation W.graph.image (W.graph.curve e)
            (W.graph.domain e) (ι.comp γ) := by
          obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := hγ
          exact ⟨φ, h1, h2, h3, fun x => himg ▸ h4 x, congrFun hcurve e ▸ h5, h6⟩
        exact W.omega_meridian e (ι.comp γ) hγ'
      admissible := fun x hx => by
        have hx' : Disjoint (connectedComponent x) W.bordism.inBoundary := by
          show Disjoint _ (range W.bordism.inFace)
          rw [← hin]
          exact hx
        exact (W.admissible x hx').imp
          (fun ⟨e, he, h⟩ => ⟨e, he, congrFun (congrFun hcurve e) 0 ▸ h⟩)
          fun ⟨γ, hγ, hm⟩ => ⟨κ.comp γ, hγ, fun m => by
            rw [hω, show ι.comp (κ.comp γ) = γ from rfl]; exact hm m⟩ }
  refine ⟨W', ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
    fun x => (congrFun hin x).symm, fun y => (congrFun hout y).symm, ?_, κ, ?_, fun _ => rfl, ?_⟩,
    ⟨⟨hO.isOpenEmbedding, hO.isLocalDiffeomorph, hO.isOrientationReversing, fun _ => rfl,
      subset_rfl, fun j z => himg.symm ▸ hO.line_mem j z, hO.coupon_notMem, hO.loop_notMem,
      fun e t ht h => ?_⟩, ?_⟩,
    ⟨⟨hI.isOpenEmbedding, hI.isLocalDiffeomorph, hI.isOrientationReversing, fun _ => rfl,
      subset_rfl, fun j z => himg.symm ▸ hI.line_mem j z, hI.coupon_notMem, hI.loop_notMem,
      fun e t ht h => ?_⟩, ?_⟩⟩
  · have hd : ∀ (x : W.Carrier) v, (differential (collarModel 2) (collarModel 2) id x v :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = v := fun x v => by
      rw [differential, mfderiv_id]
      rfl
    refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun cp => ⟨id, contDiff_id, bijOn_id _, fun _ _ => rfl, fun _ _ => rfl⟩, fun l => ?_,
      fun k => ?_⟩
    · refine ⟨CircleReparam.id, fun p => W.graph.loop l p.2, ⟨fun _ _ => rfl,
        ((W.graph.isFramedLinkBand.smooth l).comp
          (contDiff_snd (n := ∞)).contMDiff).contMDiffOn, fun u _ t _ => ⟨rfl, ?_⟩,
        fun t _ => ⟨(hd _ _).symm, rfl⟩, fun u _ t h => h.elim⟩,
        fun u t => W.graph.isFramedLinkBand.periodic l t⟩
      show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        ![mfderivWithin 𝓘(ℝ) (collarModel 2) (fun v => (W.graph.loop l v).proj) univ t (1 : ℝ), _]
      rw [mfderivWithin_univ]
      exact W.graph.isFramedLinkBand.independent l t
    · have h0 : ∀ t, ((F k (0, t)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          (W.graph.edge k t).2 := fun t => by rw [hF0]
      refine ⟨IntervalReparam.id, F k, fun _ _ => rfl,
        (hFs k).mono (Set.prod_mono (subset_univ _) subset_rfl),
        fun u hu t ht => ⟨rfl, hFi k u hu t ht⟩,
        fun t _ => ⟨(h0 t).trans (hd _ _).symm, rfl⟩, fun u hu t ht => ?_⟩
      obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t := by
        rcases ht with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      obtain ⟨a, ha, ha'⟩ := hFe k b u hu
      exact ⟨a, ha, ha'.trans (congrArg (a • ·) (h0 _).symm)⟩
  · intro p hp
    show (p : W.Carrier) ∈ W'.basePoints
    rw [show W'.basePoints = W.basePoints by
      show B.inFace '' _ ∪ B.outFace '' _ = _; rw [hin, hout]]
    exact hp
  · show RelativeCohomologyOne.map _ _ (RelativeCohomologyOne.map ι hbase W.omega) = W.omega
    exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_congr (g := ContinuousMap.id _) (ContinuousMap.ext fun p => rfl)
        _ (mapsTo_id _) _).trans (RelativeCohomologyOne.map_id _))
  · rcases e with l | k <;> exact hO.strand _ t ht h
  · rintro (l | k) t ht j z h
    · exact absurd ⟨_, h.symm⟩ (hO.loop_notMem l t)
    · show ((F k (1, t)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = _
      rw [hFO k (1, t) (hO.range_subset ⟨_, h.symm⟩)]
      exact hOf k t ht j z h
  · rcases e with l | k <;> exact hI.strand _ t ht h
  · rintro (l | k) t ht j z h
    · exact absurd ⟨_, h.symm⟩ (hI.loop_notMem l t)
    · show ((F k (1, t)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = _
      rw [hFI k (1, t) fun hm => disjoint_left.1 W.bordism.disjoint_collars
        (hI.range_subset ⟨_, h.symm⟩) (hKOs hm)]
      exact hIf k t ht j z h

end DecoratedCobordism

end Canon

end
