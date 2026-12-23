import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Coordinates
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Tangles of the bigon given by curves in coordinates

A tangle over the bigon is the same as finitely many curves in `[0,1] × ℝ × ℝ` with vectors along
them that satisfy the conditions on a tangle there. The jets of such curves are their points with
velocity and vector.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open SmoothDisc

lemma mem_slab_of_ends {p : Spot} (hx : p.1 = 0 ∨ p.1 = 1) : p ∈ slab := by
  rcases hx with h | h <;> simp [slab, h]

/-- Over an edge the first component of the differential of the coordinates is a non-zero
multiple of the movement across the strip. -/
lemma pointDeriv_fst_eq_zero_iff {p : Spot} (hx : p.1 = 0 ∨ p.1 = 1) (v : Spot) :
    (pointDeriv p v).1 0 = 0 ↔ v.1 = 0 := by
  have hp := mem_slab_of_ends hx
  set z : SmoothDisc := (stripPoint p.1 p.2.1).1
  have hn : ¬ ‖SmoothDisc.val z‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), val_stripPoint hp, norm_stripPlane_sq]
    rcases hx with h | h <;> simp [h]
  obtain ⟨κ, hκ, he⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ q : Spot,
      chartFun (chartIndex z) (stripPlane q.1 q.2.1) 0 = κ * (q.1 - p.1) * stripScale q.2.1 := by
    have hs : ∀ b : ℝ, √(1 - (b * stripScale b) ^ 2) = stripScale b := fun b => by
      rw [show 1 - (b * stripScale b) ^ 2 = stripScale b ^ 2 by
        linear_combination (-1 : ℝ) * stripScale_sq b, Real.sqrt_sq (stripScale_pos b).le]
    have hpos := stripScale_pos p.2.1
    rcases hx with h | h
    · refine ⟨2, two_ne_zero, fun q => ?_⟩
      have h0 : SmoothDisc.val z 0 = -stripScale p.2.1 := by
        rw [val_stripPoint hp]; simp [stripPlane, h]
      have hi : chartIndex z = some 2 := by
        unfold chartIndex
        split_ifs with h₁ h₂ h₃ <;> first | rfl | exact absurd h₁ hn | linarith
      simp [hi, chartFun, boundaryFold, planeTurn_apply, turnCos, turnSin, stripPlane, hs, h]
      ring
    · refine ⟨-2, neg_ne_zero.2 two_ne_zero, fun q => ?_⟩
      have h0 : SmoothDisc.val z 0 = stripScale p.2.1 := by
        rw [val_stripPoint hp]; norm_num [stripPlane, h]
      have hi : chartIndex z = some 0 := by
        unfold chartIndex
        split_ifs with h₁ h₂ h₃ <;> first | rfl | exact absurd h₁ hn | linarith
      rw [hi, chartFun_zero_of_right]
      simp [stripPlane, hs, h]
      ring
  set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  have h₁ : HasFDerivWithinAt
      (fun q : Spot => L (extChartAt thickeningModel (spotPoint p) (spotPoint q)))
      (L.comp (pointDeriv p)) slab p := by
    have h := (hasMFDerivWithinAt_spotPoint hp).2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
      Function.comp_id, id_eq] at h
    exact L.hasFDerivAt.comp_hasFDerivWithinAt p h
  have h₂ : HasFDerivWithinAt (fun q : Spot => κ * (q.1 - p.1) * stripScale q.2.1)
      ((κ * stripScale p.2.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) slab p := by
    have ha : HasFDerivAt (fun q : Spot => κ * (q.1 - p.1))
        (κ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const p.1).const_mul κ
    have hb := (hasDerivAt_stripScale p.2.1).comp_hasFDerivAt p
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    refine (ha.mul hb).hasFDerivWithinAt.congr_fderiv ?_
    simp only [Function.comp_apply, sub_self, mul_zero, smul_smul, zero_mul, zero_smul, zero_add]
    rw [mul_comm (stripScale p.2.1)]
  have he' : (fun q : Spot => L (extChartAt thickeningModel (spotPoint p) (spotPoint q)))
      =ᶠ[𝓝[slab] p] fun q => κ * (q.1 - p.1) * stripScale q.2.1 := by
    have hv : Continuous ((fun w : bigon.punctured => SmoothDisc.val w.1) ∘
        (Prod.fst : bigon.punctured × ℝ → bigon.punctured)) :=
      ((continuous_val.comp continuous_subtype_val :
        Continuous fun w : bigon.punctured => SmoothDisc.val w.1)).comp continuous_fst
    have hc : ContinuousWithinAt (fun q : Spot => SmoothDisc.val (spotPoint q).1.1) slab p :=
      hv.continuousAt.comp_continuousWithinAt (contMDiffOn_spotPoint p hp).continuousWithinAt
    filter_upwards [hc.preimage_mem_nhdsWithin
      ((isOpen_chartDomain _).mem_nhds (mem_chartDomain_chartIndex z)), self_mem_nhdsWithin]
      with q hq hq'
    show extChartAt (𝓡∂ 2) (stripPoint p.1 p.2.1) (stripPoint q.1 q.2.1) 0 = _
    rw [show extChartAt (𝓡∂ 2) (stripPoint p.1 p.2.1) (stripPoint q.1 q.2.1) =
      chartFun (chartIndex z) (SmoothDisc.val (stripPoint q.1 q.2.1).1) from coe_extChartAt hq,
      val_stripPoint hq', he]
  have hu : UniqueDiffWithinAt ℝ slab p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 (uniqueMDiffOn_slab p hp)
  have e := hu.eq (h₁.congr_of_eventuallyEq he'.symm (he'.self_of_nhdsWithin hp).symm) h₂
  have ev : (pointDeriv p v).1 0 = κ * stripScale p.2.1 * v.1 := DFunLike.congr_fun e v
  rw [ev, mul_eq_zero, or_iff_right (mul_ne_zero hκ (stripScale_pos _).ne')]

lemma pointDeriv_vertical {p : Spot} (hp : p ∈ slab) (a : ℝ) :
    pointDeriv p (0, 0, a) = ((0 : EuclideanSpace ℝ (Fin 2)), a) := by
  have hl : HasFDerivWithinAt (fun b : ℝ => ((p.1, p.2.1, b) : Spot))
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) univ p.2.2 :=
    ((hasFDerivAt_const p.1 _).prodMk ((hasFDerivAt_const p.2.1 _).prodMk
      (hasFDerivAt_id p.2.2))).hasFDerivWithinAt
  have h := (hasMFDerivWithinAt_spotPoint hp).comp (u := slab) p.2.2 hl.hasMFDerivWithinAt
    fun b _ => hp
  have h' : HasMFDerivWithinAt 𝓘(ℝ) thickeningModel
      (fun b : ℝ => ((stripPoint p.1 p.2.1, b) : bigon.punctured × ℝ)) univ p.2.2
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivWithinAt_const _ _ _).prodMk (hasMFDerivWithinAt_id _ _)
  have e := (uniqueMDiffWithinAt_univ _).eq h h'
  have ev : pointDeriv p ((0 : ℝ), (0 : ℝ), a) = ((0 : EuclideanSpace ℝ (Fin 2)), a) :=
    DFunLike.congr_fun e a
  exact ev

/-! ### Bands -/

variable {n m : ℕ}

/-- The parameters of a component: all of the line for a loop, `[0,1]` for an arc. -/
def dom : Fin n ⊕ Fin m → Set ℝ := Sum.elim (fun _ => univ) fun _ => Icc 0 1

lemma uniqueDiffOn_dom (k : Fin n ⊕ Fin m) : UniqueDiffOn ℝ (dom k) := by
  cases k
  exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc_zero_one]

lemma endTime_mem_dom (i : Fin m) (b : Bool) : endTime b ∈ dom (n := n) (.inr i) := endTime_mem b

/-- The point with velocity and vector of a curve at a time of its domain. -/
def jetAt (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) (k : Fin n ⊕ Fin m) (t : ℝ) : Spot × Spot × Spot :=
  ((c k t).1, derivWithin (fun u => (c k u).1) (dom k) t, (c k t).2)

/-- All points with velocity and vector of a family of curves. -/
def jetSet (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) : Set (Spot × Spot × Spot) :=
  ⋃ k, jetAt c k '' dom k

/-- The conditions on a tangle of the bigon in coordinates. -/
structure IsCoordBand (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) : Prop where
  smooth : ∀ k, ContDiffOn ℝ ∞ (c k) (dom k)
  periodic : ∀ i, Function.Periodic (c (.inl i)) 1
  mem_slab : ∀ k, ∀ t ∈ dom k, (c k t).1 ∈ slab
  height : ∀ k, ∀ t ∈ dom k, (c k t).1.2.2 ∈ Ioo (0 : ℝ) 1
  loop_interior : ∀ i t, (c (.inl i) t).1.1 ∈ Ioo (0 : ℝ) 1
  arc_interior : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (c (.inr i) t).1.1 ∈ Ioo (0 : ℝ) 1
  ends : ∀ i b, (c (.inr i) (endTime b)).1.1 = 0 ∨ (c (.inr i) (endTime b)).1.1 = 1
  injective : ∀ k l, ∀ s ∈ dom k, ∀ t ∈ dom l, (c k s).1 = (c l t).1 →
    k = l ∧ (s = t ∨ (∃ i, k = .inl i) ∧ ∃ j : ℤ, t = s + j)
  independent : ∀ k, ∀ t ∈ dom k,
    LinearIndependent ℝ ![derivWithin (fun u => (c k u).1) (dom k) t, (c k t).2]
  transverse : ∀ i b,
    (derivWithin (fun u => (c (.inr i) u).1) (Icc 0 1) (endTime b)).1 ≠ 0
  vertical : ∀ i b, ∃ a > (0 : ℝ), (c (.inr i) (endTime b)).2 = (0, 0, a)
  ends_ne : ∀ p q : Fin m × Bool, p ≠ q →
    (c (.inr p.1) (endTime p.2)).1.1 = (c (.inr q.1) (endTime q.2)).1.1 →
    (c (.inr p.1) (endTime p.2)).1.2.2 ≠ (c (.inr q.1) (endTime q.2)).1.2.2

namespace IsCoordBand

variable {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}

lemma hasDerivWithinAt_pos (h : IsCoordBand c) (k : Fin n ⊕ Fin m) {t : ℝ} (ht : t ∈ dom k) :
    HasDerivWithinAt (fun u => (c k u).1) (derivWithin (fun u => (c k u).1) (dom k) t) (dom k) t :=
  (((h.smooth k).fst t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

lemma arcVelocity_eq (h : IsCoordBand c) (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun u => (frameOf (c (.inr i) u)).proj) t =
      pointDeriv (c (.inr i) t).1 (derivWithin (fun u => (c (.inr i) u).1) (Icc 0 1) t) :=
  arcVelocity_spotPoint ht (fun u hu => h.mem_slab (.inr i) u hu)
    (h.hasDerivWithinAt_pos (.inr i) ht)

lemma curveVelocity_eq (h : IsCoordBand c) (i : Fin n) (t : ℝ) :
    curveVelocity thickeningModel (fun u => (frameOf (c (.inl i) u)).proj) t =
      pointDeriv (c (.inl i) t).1 (derivWithin (fun u => (c (.inl i) u).1) univ t) := by
  have hd := h.hasDerivWithinAt_pos (.inl i) (mem_univ t)
  have h' := (hasMFDerivWithinAt_spotPoint (h.mem_slab (.inl i) t (mem_univ t))).comp (u := slab) t
    hd.hasFDerivWithinAt.hasMFDerivWithinAt fun u _ => h.mem_slab (.inl i) u (mem_univ u)
  show mfderiv 𝓘(ℝ) thickeningModel (spotPoint ∘ fun u => (c (.inl i) u).1) t (1 : ℝ) = _
  rw [(hasMFDerivWithinAt_univ.1 h').mfderiv]
  exact congrArg (pointDeriv (c (.inl i) t).1) (one_smul ℝ _)

lemma linearIndependent_frame (h : IsCoordBand c) (k : Fin n ⊕ Fin m) {t : ℝ} (ht : t ∈ dom k) :
    LinearIndependent ℝ ![pointDeriv (c k t).1 (derivWithin (fun u => (c k u).1) (dom k) t),
      pointDeriv (c k t).1 (c k t).2] := by
  refine LinearIndependent.pair_iff.2 fun a b e => LinearIndependent.pair_iff.1
    (h.independent k t ht) a b (pointDeriv_injective (h.mem_slab k t ht) ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact e

lemma isTangleBand (h : IsCoordBand c) :
    IsTangleBand (fun i t => frameOf (c (.inl i) t)) fun i t => frameOf (c (.inr i) t) where
  loops :=
    { smooth := fun i => contMDiffOn_univ.1
        (contMDiffOn_frameOf_comp (h.smooth (.inl i)) (h.mem_slab (.inl i)))
      periodic := fun i t => congrArg frameOf (h.periodic i t)
      injective := fun i j s t e => by
        obtain ⟨e₁, e₂⟩ := h.injective (.inl i) (.inl j) s (mem_univ s) t (mem_univ t)
          (spotPoint_injOn (h.mem_slab (.inl i) s (mem_univ s)) (h.mem_slab (.inl j) t (mem_univ t))
            e)
        refine ⟨Sum.inl_injective e₁, ?_⟩
        rcases e₂ with rfl | ⟨-, e₂⟩
        exacts [⟨0, by simp⟩, e₂]
      independent := fun i t => by
        rw [show curveVelocity thickeningModel (fun u => (frameOf (c (.inl i) u)).proj) t = _ from
          h.curveVelocity_eq i t]
        exact h.linearIndependent_frame (.inl i) (mem_univ t) }
  smooth i := contMDiffOn_frameOf_comp (h.smooth (.inr i)) (h.mem_slab (.inr i))
  injective i j s hs t ht e := by
    obtain ⟨e₁, e₂⟩ := h.injective (.inr i) (.inr j) s hs t ht
      (spotPoint_injOn (h.mem_slab (.inr i) s hs) (h.mem_slab (.inr j) t ht) e)
    refine ⟨Sum.inr_injective e₁, ?_⟩
    rcases e₂ with e₂ | ⟨⟨a, e₂⟩, -⟩
    exacts [e₂, absurd e₂ (by simp)]
  disjoint i j s t ht e :=
    absurd (h.injective (.inl i) (.inr j) s (mem_univ s) t ht
      (spotPoint_injOn (h.mem_slab (.inl i) s (mem_univ s)) (h.mem_slab (.inr j) t ht) e)).1 (by
        simp)
  loop_height i t := h.height (.inl i) t (mem_univ t)
  arc_height i t ht := h.height (.inr i) t ht
  loop_interior i t := isInteriorPoint_stripPoint (h.loop_interior i t) _
  arc_interior i t ht := isInteriorPoint_stripPoint (h.arc_interior i t ht) _
  end_boundary i b :=
    (isBoundaryPoint_stripPoint (h.mem_slab (.inr i) _ (endTime_mem b)) _).2 (h.ends i b)
  transverse i b := by
    rw [h.arcVelocity_eq i (endTime_mem b)]
    exact (pointDeriv_fst_eq_zero_iff (h.ends i b) _).not.2 (h.transverse i b)
  independent i t ht := by
    rw [h.arcVelocity_eq i ht]
    exact h.linearIndependent_frame (.inr i) ht
  vertical i b := by
    obtain ⟨a, ha, e⟩ := h.vertical i b
    refine ⟨a, ha, ?_⟩
    show pointDeriv (c (.inr i) (endTime b)).1 (c (.inr i) (endTime b)).2 = _
    rw [e, pointDeriv_vertical (mem_slab_of_ends (h.ends i b))]
  heights_ne := by
    intro p q hpq hs
    exact h.ends_ne p q hpq
      (eq_of_sameBoundaryEdge_stripPoint (h.ends p.1 p.2) (h.ends q.1 q.2) hs)

/-- The tangle of a band in coordinates. -/
@[simps]
def tangle (h : IsCoordBand c) : Tangle bigon.punctured where
  numLoops := n
  numArcs := m
  loop i t := frameOf (c (.inl i) t)
  arc i t := frameOf (c (.inr i) t)
  isTangleBand := h.isTangleBand

lemma frameCoord_image_support (h : IsCoordBand c) :
    frameCoord '' h.tangle.support = ⋃ k, c k '' dom k := by
  simp only [Tangle.support, tangle, image_union, image_iUnion, ← range_comp, image_image,
    iUnion_sum, dom, Sum.elim_inl, Sum.elim_inr, image_univ]
  refine congr (congrArg _ (iUnion_congr fun i => congrArg range (funext fun t => ?_)))
    (iUnion_congr fun i => image_congr fun t ht => ?_)
  exacts [frameCoord_frameOf (h.mem_slab (.inl i) t (mem_univ t)),
    frameCoord_frameOf (h.mem_slab (.inr i) t ht)]

end IsCoordBand

/-! ### The coordinates of a tangle -/

variable (T : Tangle bigon.punctured)

/-- The coordinates of the components of a tangle. -/
def tangleCoord : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → Spot × Spot :=
  Sum.elim (fun i t => frameCoord (T.loop i t)) fun i t => frameCoord (T.arc i t)

lemma frameCoord_fst (f : FramedPoint bigon.punctured) : (frameCoord f).1 = spotOf f.proj := rfl

lemma contMDiffOn_proj_arc (i : Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (T.arc i t).proj) (Icc 0 1) :=
  (Bundle.contMDiff_proj (TangentSpace thickeningModel : bigon.punctured × ℝ → Type _)
    (n := ∞)).comp_contMDiffOn (T.isTangleBand.smooth i)

lemma derivWithin_arc_pos (i : Fin T.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun u => (frameCoord (T.arc i u)).1) (Icc 0 1) t =
      spotDeriv (T.arc i t).proj (arcVelocity (fun u => (T.arc i u).proj) t) :=
  (hasDerivWithinAt_spotOf ht
    ((contMDiffOn_proj_arc T i t ht).mdifferentiableWithinAt (by simp))).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)

lemma derivWithin_loop_pos (i : Fin T.numLoops) (t : ℝ) :
    derivWithin (fun u => (frameCoord (T.loop i u)).1) univ t =
      spotDeriv (T.loop i t).proj (curveVelocity thickeningModel (fun u => (T.loop i u).proj) t) :=
        by
  have hs : ContMDiff 𝓘(ℝ) thickeningModel ∞ fun u => (T.loop i u).proj :=
    (Bundle.contMDiff_proj (TangentSpace thickeningModel : bigon.punctured × ℝ → Type _)
      (n := ∞)).comp (T.isTangleBand.loops.smooth i)
  have h := (hasMFDerivAt_spotOf (T.loop i t).proj).comp t
    ((hs t).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [derivWithin_univ]
  refine HasDerivAt.deriv ?_
  exact hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv
    (ContinuousLinearMap.ext_ring (by
      erw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]; rfl)))

lemma linearIndependent_spotDeriv {q : bigon.punctured × ℝ} {a b : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : LinearIndependent ℝ ![a, b]) :
    LinearIndependent ℝ ![spotDeriv q a, spotDeriv q b] := by
  refine LinearIndependent.pair_iff.2 fun r t e => LinearIndependent.pair_iff.1 h r t
    ((spotDeriv_bijective q).injective ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact e

lemma isInteriorPoint_iff {q : bigon.punctured × ℝ} :
    (𝓡∂ 2).IsInteriorPoint q.1 ↔ (spotOf q).1 ∈ Ioo (0 : ℝ) 1 := by
  have hp := spotOf_mem_slab q
  have hb := isBoundaryPoint_stripPoint hp (spotOf q).2.1
  rw [show stripPoint (spotOf q).1 (spotOf q).2.1 = q.1 from stripPoint_stripInv q.1] at hb
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hb]
  push Not
  exact ⟨fun h => ⟨lt_of_le_of_ne hp.1 (Ne.symm h.1), lt_of_le_of_ne hp.2 h.2⟩,
    fun h => ⟨h.1.ne', h.2.ne⟩⟩

lemma isBoundaryPoint_iff {q : bigon.punctured × ℝ} :
    (𝓡∂ 2).IsBoundaryPoint q.1 ↔ (spotOf q).1 = 0 ∨ (spotOf q).1 = 1 := by
  have hb := isBoundaryPoint_stripPoint (spotOf_mem_slab q) (spotOf q).2.1
  rwa [show stripPoint (spotOf q).1 (spotOf q).2.1 = q.1 from stripPoint_stripInv q.1] at hb

lemma sameBoundaryEdge_of_eq {p q : bigon.punctured × ℝ}
    (hp : (spotOf p).1 = 0 ∨ (spotOf p).1 = 1) (he : (spotOf p).1 = (spotOf q).1) :
    SameBoundaryEdge p.1 q.1 := by
  have hc : Continuous fun y : ℝ => stripPoint (spotOf p).1 y :=
    continuousOn_univ.1 (contMDiffOn_stripPoint (x := fun _ : ℝ => (spotOf p).1) (y := fun y => y)
      contDiff_const contDiff_id fun _ _ => spotOf_mem_slab p).continuousOn
  have hsub : range (fun y : ℝ => stripPoint (spotOf p).1 y) ⊆ (𝓡∂ 2).boundary bigon.punctured := by
    rintro _ ⟨y, rfl⟩
    exact (isBoundaryPoint_stripPoint (spotOf_mem_slab p) y).2 hp
  refine (isPreconnected_range hc).subset_connectedComponentIn
    (x := p.1) ⟨(spotOf p).2.1, stripPoint_stripInv p.1⟩ hsub ⟨(spotOf q).2.1, ?_⟩
  rw [he]
  exact stripPoint_stripInv q.1

/-- The coordinates of a tangle form a band. -/
lemma isCoordBand_tangleCoord : IsCoordBand (tangleCoord T) where
  smooth k := by
    rcases k with i | i
    exacts [contDiffOn_frameCoord_comp (T.isTangleBand.loops.smooth i).contMDiffOn,
      contDiffOn_frameCoord_comp (T.isTangleBand.smooth i)]
  periodic i t := congrArg frameCoord (T.isTangleBand.loops.periodic i t)
  mem_slab k t _ := by
    rcases k with i | i <;> exact frameCoord_mem_slab _
  height k t ht := by
    rcases k with i | i
    exacts [T.isTangleBand.loop_height i t, T.isTangleBand.arc_height i t ht]
  loop_interior i t := isInteriorPoint_iff.1 (T.isTangleBand.loop_interior i t)
  arc_interior i t ht := isInteriorPoint_iff.1 (T.isTangleBand.arc_interior i t ht)
  ends i b := isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary i b)
  injective k l s hs t ht e := by
    rcases k with i | i <;> rcases l with j | j <;>
      simp only [tangleCoord, Sum.elim_inl, Sum.elim_inr, frameCoord_fst] at e <;>
      replace e := spotOf_injective e
    · obtain ⟨rfl, h⟩ := T.isTangleBand.loops.injective i j s t e
      exact ⟨rfl, .inr ⟨⟨i, rfl⟩, h⟩⟩
    · exact absurd e (T.isTangleBand.disjoint i j s t ht)
    · exact absurd e.symm (T.isTangleBand.disjoint j i t s hs)
    · obtain ⟨rfl, h⟩ := T.isTangleBand.injective i j s hs t ht e
      exact ⟨rfl, .inl h⟩
  independent k t ht := by
    rcases k with i | i
    · simp only [dom, tangleCoord, Sum.elim_inl, derivWithin_loop_pos]
      exact linearIndependent_spotDeriv (T.isTangleBand.loops.independent i t)
    · simp only [dom, tangleCoord, Sum.elim_inr, derivWithin_arc_pos T i ht]
      exact linearIndependent_spotDeriv (T.isTangleBand.independent i t ht)
  transverse i b := by
    simp only [tangleCoord, Sum.elim_inr, derivWithin_arc_pos T i (endTime_mem b)]
    have h := T.isTangleBand.transverse i b
    rw [← pointDeriv_spotDeriv (T.arc i (endTime b)).proj
      (arcVelocity (fun u => (T.arc i u).proj) (endTime b))] at h
    exact (pointDeriv_fst_eq_zero_iff
      (isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary i b)) _).not.1 h
  vertical i b := by
    obtain ⟨a, ha, e⟩ := T.isTangleBand.vertical i b
    refine ⟨a, ha, (pointDeriv_injective (spotOf_mem_slab (T.arc i (endTime b)).proj)) ?_⟩
    show pointDeriv (spotOf (T.arc i (endTime b)).proj)
      (spotDeriv (T.arc i (endTime b)).proj (T.arc i (endTime b)).2) = _
    rw [pointDeriv_vertical (spotOf_mem_slab _)]
    exact (pointDeriv_spotDeriv _ _).trans e
  ends_ne p q hpq e :=
    T.isTangleBand.heights_ne p q hpq (sameBoundaryEdge_of_eq
      (isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary p.1 p.2)) e)

end Canon.Skein.Bigon

end
