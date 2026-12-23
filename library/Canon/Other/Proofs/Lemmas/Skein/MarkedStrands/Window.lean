import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Diagram
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Shapes
import Canon.Other.Proofs.Skein.Marked.Relations

/-!
# Orientations across a resolution window

An orientation of a diagram gives each of the four exits of a resolution window a sense, opposite
at the two exits of one path of the shape in the window. For a second diagram with the same points
outside the window and a shape there for which these senses are again opposite in pairs, there is
exactly one orientation with the same senses that agrees outside.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

namespace IsPlanarWindow

lemma injective_mfderiv (hφ : IsPlanarWindow S φ) (z : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) φ z) := by
  set A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡 2) (𝓡∂ 2) φ z).toLinearMap
  obtain ⟨f, -, -, hpos⟩ := (hφ.2.2 z).2.2
  have hli : LinearIndependent ℝ
      ![A (EuclideanSpace.single 0 1), A (EuclideanSpace.single 1 1)] := by
    by_contra h
    refine hpos.ne' (f.map_linearDependent _ fun h' => h ?_)
    exact (linearIndependent_equiv (finCongr finrank_euclideanSpace_fin)).1 h'
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have e : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [e, map_add, map_smul, map_smul] at hv
  obtain ⟨h0, h1⟩ := (LinearIndependent.pair_iff.1 hli) _ _ hv
  rw [e, h0, h1, zero_smul, zero_smul, add_zero]

lemma isOpenMap (hφ : IsPlanarWindow S φ) : IsOpenMap φ :=
  isOpenMap_of_bijective_mfderiv (hφ.1.of_le (by simp)) fun z => by
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡 2) (𝓡∂ 2) φ z).toLinearMap
    have hs : Function.Surjective A :=
      (LinearMap.injective_iff_surjective (f := A)).1 (hφ.injective_mfderiv z)
    exact ⟨hφ.injective_mfderiv z, hs⟩

lemma velocity_comp (hφ : IsPlanarWindow S φ) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    curveVelocityWithin S true (φ ∘ γ) t = mfderiv (𝓡 2) (𝓡∂ 2) φ (γ t) (deriv γ t) := by
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ t)) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (hγ.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  have h := (((hφ.1 (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
    hd).mfderivWithin (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  exact (DFunLike.congr_fun h (1 : ℝ)).trans
    (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) φ (γ t)) (one_smul ℝ (deriv γ t)))

lemma isRegularPath_comp (hφ : IsPlanarWindow S φ) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) (hne : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) :
    IsRegularPath S (φ ∘ γ) :=
  ⟨(hφ.1.comp hγ.contMDiff).contMDiffOn, fun t ht h => hne t ht <| hφ.injective_mfderiv _ <|
    (hφ.velocity_comp hγ ht).symm.trans (h.trans (map_zero _).symm)⟩

end IsPlanarWindow

/-- A scaled signed forward vector with the sign of the scale taken into account is forward. -/
lemma IsForward.signOf_smul {ι : Type*} {c : ι → ℝ → S.carrier} {ε : ι → Bool} {x : S.carrier}
    {v w : EuclideanSpace ℝ (Fin 2)} {k : ℝ} {a b : Bool}
    (h : IsForward S c ε x (signOf a • v)) (hw : w = k • v) (hk : 0 < k * signOf a * signOf b) :
    IsForward S c ε x (signOf b • w) := by
  convert h.smul hk using 1
  rw [hw, smul_smul, smul_smul,
    show k * signOf a * signOf b * signOf a = signOf b * k * (signOf a * signOf a) by ring,
    signOf_mul_self, mul_one]

/-- The path along the end of axis `e` in a window. -/
def rayPath (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (e : Fin 4) : ℝ → S.carrier :=
  φ ∘ fun t => (7 / 10 + t / 4) • axisDirection e

/-- The parameter of a piece of a shape over the unit interval. -/
def pieceParam (t : ℝ) : ℝ := 19 / 20 * (2 * t - 1)

/-- A path of a shape in a window. -/
def piecePath (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (P : PairShape) (m : Fin 2) :
    ℝ → S.carrier :=
  φ ∘ P.piece m ∘ pieceParam

/-- The part of the window outside which the shapes run along the axes. -/
def windowCore (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) : Set S.carrier :=
  φ '' {p | ∀ i, |p i| ≤ 7 / 10}

/-- The part of the window covered by the paths of a shape. -/
def smallWindow (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) : Set S.carrier :=
  φ '' {p | ∀ i, |p i| < 19 / 20}

variable {P P' : PairShape}

lemma contDiff_pieceParam : ContDiff ℝ ∞ pieceParam := by unfold pieceParam; fun_prop

lemma hasDerivAt_pieceParam (t : ℝ) : HasDerivAt pieceParam (19 / 10) t :=
  ((((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1).const_mul (19 / 20 : ℝ)).congr_deriv
    (by norm_num)

lemma pieceParam_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |pieceParam t| ≤ 19 / 20 := by
  rw [pieceParam, abs_le]; constructor <;> linarith [ht.1, ht.2]

lemma exists_pieceParam {s : ℝ} (hs : |s| ≤ 19 / 20) :
    ∃ t ∈ Icc (0 : ℝ) 1, pieceParam t = s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  exact ⟨(20 / 19 * s + 1) / 2, ⟨by linarith, by linarith⟩, by rw [pieceParam]; ring⟩

lemma deriv_piece_comp (m : Fin 2) (t : ℝ) :
    deriv (P.piece m ∘ pieceParam) t = (19 / 10 : ℝ) • deriv (P.piece m) (pieceParam t) :=
  (((P.contDiff m).differentiable (by simp) _).hasDerivAt.scomp t (hasDerivAt_pieceParam t)).deriv

lemma deriv_ray (e : Fin 4) (t : ℝ) :
    deriv (fun t : ℝ => (7 / 10 + t / 4) • axisDirection e) t = (1 / 4 : ℝ) • axisDirection e :=
  ((((hasDerivAt_id t).div_const (4 : ℝ)).const_add (7 / 10 : ℝ)).smul_const
    (axisDirection e)).deriv

lemma PairShape.deriv_piece_stop (P : PairShape) (m : Fin 2) {s : ℝ} (hs : 1 / 2 < s) :
    deriv (P.piece m) s = axisDirection (P.stop m) := by
  have h : P.piece m =ᶠ[𝓝 s] fun u => u • axisDirection (P.stop m) :=
    eventually_of_mem (Ioi_mem_nhds hs) fun u hu => P.piece_stop m u (le_of_lt hu)
  rw [h.deriv_eq, ((hasDerivAt_id' s).smul_const _).deriv, one_smul]

lemma PairShape.deriv_piece_start (P : PairShape) (m : Fin 2) {s : ℝ} (hs : s < -(1 / 2)) :
    deriv (P.piece m) s = -axisDirection (P.start m) := by
  have h : P.piece m =ᶠ[𝓝 s] fun u => -u • axisDirection (P.start m) :=
    eventually_of_mem (Iio_mem_nhds hs) fun u hu => P.piece_start m u (le_of_lt hu)
  rw [h.deriv_eq, (((hasDerivAt_id' s).fun_neg).smul_const _).deriv, neg_one_smul]

lemma PairShape.axis_mem (P : PairShape) (e : Fin 4) {l : ℝ} (h1 : 1 / 2 ≤ l) (h2 : l < 1) :
    l • axisDirection e ∈ P.shape ∩ modelSquare := by
  obtain ⟨m, rfl | rfl⟩ := P.surjective e
  · have := P.piece_mem m (-l) ⟨by linarith, by linarith⟩
    rwa [P.piece_start m (-l) (by linarith), neg_neg] at this
  · have := P.piece_mem m l ⟨by linarith, by linarith⟩
    rwa [P.piece_stop m l h1] at this

lemma mem_axis {e : Fin 4} {l : ℝ} (hl : 0 ≤ l) {r : ℝ} {i : Fin 2}
    (h : r < |(l • axisDirection e) i|) : r < l := by
  have : |(l • axisDirection e) i| ≤ l := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hl]
    exact mul_le_of_le_one_right hl (abs_axisDirection_apply_le e i)
  linarith

variable (hφ : IsPlanarWindow S φ)
include hφ

lemma isRegularPath_rayPath (e : Fin 4) : IsRegularPath S (rayPath φ e) :=
  hφ.isRegularPath_comp (by fun_prop) fun t _ h => by
    rw [deriv_ray] at h
    obtain ⟨i, hi⟩ := exists_abs_axisDirection_eq_one e
    have := congrArg (fun v => |v i|) h
    norm_num [abs_mul, hi] at this

lemma isRegularPath_piecePath (m : Fin 2) : IsRegularPath S (piecePath φ P m) :=
  hφ.isRegularPath_comp ((P.contDiff m).comp contDiff_pieceParam) fun t _ h => by
    rw [deriv_piece_comp] at h
    exact P.deriv_ne_zero m _ ((smul_eq_zero.1 h).resolve_left (by norm_num))

lemma velocity_piecePath (m : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    curveVelocityWithin S true (piecePath φ P m) t =
      mfderiv (𝓡 2) (𝓡∂ 2) φ (P.piece m (pieceParam t))
        ((19 / 10 : ℝ) • deriv (P.piece m) (pieceParam t)) :=
  (hφ.velocity_comp ((P.contDiff m).comp contDiff_pieceParam) ht).trans
    (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) φ _) (deriv_piece_comp m t))

lemma piece_separated (x : S.carrier) : IsSeparatedAt S (piecePath φ P) x := by
  intro m m' t ht t' ht' r hx hx' hv
  rw [velocity_piecePath hφ m ht, velocity_piecePath hφ m' ht'] at hv
  have he : P.piece m (pieceParam t) = P.piece m' (pieceParam t') := hφ.2.1 (hx.trans hx'.symm)
  rw [he] at hv
  have h : (19 / 10 : ℝ) • deriv (P.piece m) (pieceParam t) =
      r • ((19 / 10 : ℝ) • deriv (P.piece m') (pieceParam t')) :=
    hφ.injective_mfderiv _ (hv.trans (map_smul _ r _).symm)
  rw [smul_comm r] at h
  exact P.separated m m' _ _ r he (smul_right_injective _ (by norm_num : (19 / 10 : ℝ) ≠ 0) h)

/-- Near its stop a path of a shape runs forwards along the axis. -/
lemma piecePath_stop (m : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : 1 / 2 < pieceParam t) :
    piecePath φ P m t = rayPath φ (P.stop m) ((pieceParam t - 7 / 10) * 4) ∧
      (7 / 10 ≤ pieceParam t → curveVelocityWithin S true (piecePath φ P m) t = (38 / 5 : ℝ) •
        curveVelocityWithin S true (rayPath φ (P.stop m)) ((pieceParam t - 7 / 10) * 4)) := by
  have e : P.piece m (pieceParam t) =
      (7 / 10 + (pieceParam t - 7 / 10) * 4 / 4) • axisDirection (P.stop m) := by
    rw [P.piece_stop m _ h.le]; congr 1; ring
  refine ⟨congrArg φ e, fun h' => ?_⟩
  rw [velocity_piecePath hφ m ht, P.deriv_piece_stop m h, e]
  refine Eq.trans ?_ (congrArg ((38 / 5 : ℝ) • ·) (hφ.velocity_comp (by fun_prop)
    ⟨by linarith, by linarith [(abs_le.1 (pieceParam_mem ht)).2]⟩)).symm
  have hvec : (19 / 10 : ℝ) • axisDirection (P.stop m) =
      (38 / 5 : ℝ) • ((1 / 4 : ℝ) • axisDirection (P.stop m)) := by rw [smul_smul]; norm_num
  refine Eq.trans ?_ (congrArg (fun w => (38 / 5 : ℝ) • mfderiv (𝓡 2) (𝓡∂ 2) φ _ w)
    (deriv_ray _ _)).symm
  exact (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) φ _) hvec).trans (map_smul _ _ _)

/-- Near its start a path of a shape runs backwards along the axis. -/
lemma piecePath_start (m : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : pieceParam t < -(1 / 2)) :
    piecePath φ P m t = rayPath φ (P.start m) ((-pieceParam t - 7 / 10) * 4) ∧
      (7 / 10 ≤ -pieceParam t → curveVelocityWithin S true (piecePath φ P m) t = (-38 / 5 : ℝ) •
        curveVelocityWithin S true (rayPath φ (P.start m)) ((-pieceParam t - 7 / 10) * 4)) := by
  have e : P.piece m (pieceParam t) =
      (7 / 10 + (-pieceParam t - 7 / 10) * 4 / 4) • axisDirection (P.start m) := by
    rw [P.piece_start m _ h.le]; congr 1; ring
  refine ⟨congrArg φ e, fun h' => ?_⟩
  rw [velocity_piecePath hφ m ht, P.deriv_piece_start m h, e]
  refine Eq.trans ?_ (congrArg ((-38 / 5 : ℝ) • ·) (hφ.velocity_comp (by fun_prop)
    ⟨by linarith, by linarith [(abs_le.1 (pieceParam_mem ht)).1]⟩)).symm
  have hvec : (19 / 10 : ℝ) • -axisDirection (P.start m) =
      (-38 / 5 : ℝ) • ((1 / 4 : ℝ) • axisDirection (P.start m)) := by
    rw [smul_smul, smul_neg, ← neg_smul]; norm_num
  refine Eq.trans ?_ (congrArg (fun w => (-38 / 5 : ℝ) • mfderiv (𝓡 2) (𝓡∂ 2) φ _ w)
    (deriv_ray _ _)).symm
  exact (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) φ _) hvec).trans (map_smul _ _ _)

lemma isOpen_smallWindow : IsOpen (smallWindow φ) := by
  refine hφ.isOpenMap _ ?_
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

lemma isClosed_windowCore : IsClosed (windowCore φ) := by
  have h : IsCompact {p : EuclideanSpace ℝ (Fin 2) | ∀ i, |p i| ≤ 7 / 10} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((isBounded_iff_forall_norm_le).2 ⟨2, fun p hp => ?_⟩)
    · rw [ofPred_forall]; exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith [hp 0, hp 1, abs_nonneg (p 0), abs_nonneg (p 1)]
  exact (h.image hφ.1.continuous).isClosed

omit hφ in
lemma windowCore_subset_smallWindow : windowCore φ ⊆ smallWindow φ :=
  image_mono fun _ hp i => (hp i).trans_lt (by norm_num)

omit hφ in
lemma smallWindow_subset : smallWindow φ ⊆ φ '' modelSquare :=
  image_mono fun _ hp i => (hp i).trans (by norm_num)

omit hφ in
/-- The diagram has the shape `P` in the window. -/
def HasShape (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (P : PairShape) (X : CurveDiagram S) :
    Prop :=
  X.image ∩ φ '' modelSquare = φ '' (P.shape ∩ modelSquare)

variable {X Y : CurveDiagram S}

omit hφ in
lemma HasShape.mem_image (h : HasShape φ P X) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P.shape ∩ modelSquare) : φ p ∈ X.image :=
  (h.ge (mem_image_of_mem φ hp)).1

omit hφ in
lemma HasShape.rayPath_mem (h : HasShape φ P X) (e : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rayPath φ e t ∈ X.image :=
  h.mem_image (P.axis_mem e (by linarith [ht.1]) (by linarith [ht.2]))

omit hφ in
lemma HasShape.piecePath_mem (h : HasShape φ P X) (m : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    piecePath φ P m t ∈ X.image :=
  h.mem_image (P.piece_mem m _ (abs_lt.1 ((pieceParam_mem ht).trans_lt (by norm_num))))

omit hφ in
/-- A path through points of a diagram is covered by its curves. -/
lemma isCoveredNear_of_eventually_mem {γ : ℝ → S.carrier} {s : ℝ}
    (h : ∀ᶠ y in 𝓝[Icc 0 1 \ {s}] s, γ y ∈ X.image) : IsCoveredNear S γ X.curve s := by
  filter_upwards [h] with y hy
  rw [← X.image_toStrands] at hy
  obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hy
  exact ⟨i, t, ht, e.symm⟩

omit hφ in
lemma isCoveredNear_of_mem {γ : ℝ → S.carrier} (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X.image) (s : ℝ) :
    IsCoveredNear S γ X.curve s :=
  isCoveredNear_of_eventually_mem (eventually_of_mem self_mem_nhdsWithin fun y hy => h y hy.1)

omit hφ in
open Classical in
/-- The sense of an orientation at the exit on axis `e`: outwards if `true`. -/
def exitSign (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (X : CurveDiagram S)
    (ε : Fin X.numCurves → Bool) (e : Fin 4) : Bool :=
  decide (IsForward S X.curve ε (rayPath φ e 2⁻¹) (curveVelocityWithin S true (rayPath φ e) 2⁻¹))

lemma HasShape.isForward_ray (h : HasShape φ P X) (ε : Fin X.numCurves → Bool) (e : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsForward S X.curve ε (rayPath φ e t)
      (signOf (exitSign φ X ε e) • curveVelocityWithin S true (rayPath φ e) t) := by
  classical
  have hcov := fun y => isCoveredNear_of_mem (fun t ht => h.rayPath_mem e ht) y
  have hiff := isForward_iff_of_isPreconnected (ε := ε) X.isRegularPath
    (isRegularPath_rayPath hφ e) isPreconnected_Icc subset_rfl
    (fun y _ => X.toStrands.isSeparatedAt _ (hφ.2.2 _).2.1) (fun y _ => hcov y) ht
    (z := 2⁻¹) (by norm_num)
  rcases hb : exitSign φ X ε e with _ | _
  · rw [exitSign, decide_eq_false_iff_not, ← hiff] at hb
    rw [signOf_false, neg_one_smul]
    exact (isForward_or_neg X.isRegularPath (isRegularPath_rayPath hφ e) ht
        (hcov t)).resolve_left hb
  · rw [exitSign, decide_eq_true_iff, ← hiff] at hb
    simpa using hb

lemma HasShape.sign_eq (h : HasShape φ P X) {ε : Fin X.numCurves → Bool} {e : Fin 4} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {b : Bool} (hb : IsForward S X.curve ε (rayPath φ e t)
      (signOf b • curveVelocityWithin S true (rayPath φ e) t)) : exitSign φ X ε e = b := by
  by_contra hne
  have h1 := h.isForward_ray hφ ε e ht
  rw [Bool.eq_not.2 hne, show signOf (!b) = -signOf b by cases b <;> simp, neg_smul] at h1
  exact (X.toStrands.isSeparatedAt _ (hφ.2.2 _).2.1).not_isForward_neg hb h1

/-- The senses at the exits of one path are opposite, and the path has the sense of its stop. -/
lemma HasShape.piece_sign (h : HasShape φ P X) (ε : Fin X.numCurves → Bool) (m : Fin 2) :
    exitSign φ X ε (P.start m) = !exitSign φ X ε (P.stop m) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsForward S X.curve ε (piecePath φ P m t)
        (signOf (exitSign φ X ε (P.stop m)) • curveVelocityWithin S true (piecePath φ P m) t) := by
  set b := exitSign φ X ε (P.stop m) with hb
  obtain ⟨t₁, ht₁, h₁⟩ := exists_pieceParam (s := 7 / 8) (by norm_num)
  obtain ⟨t₀, ht₀, h₀⟩ := exists_pieceParam (s := -(7 / 8)) (by norm_num)
  have hu : (7 / 8 - 7 / 10) * 4 ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨hp₁, hv₁⟩ := piecePath_stop (P := P) hφ m ht₁ (by rw [h₁]; norm_num)
  obtain ⟨hp₀, hv₀⟩ := piecePath_start (P := P) hφ m ht₀ (by rw [h₀]; norm_num)
  have hv₁' := hv₁ (by rw [h₁]; norm_num)
  have hv₀' := hv₀ (by rw [h₀]; norm_num)
  rw [h₁] at hp₁ hv₁'
  rw [h₀, neg_neg] at hp₀ hv₀'
  have hcov := fun y => isCoveredNear_of_mem (fun t ht => h.piecePath_mem m ht) y
  have hstop : IsForward S X.curve ε (piecePath φ P m t₁)
      (signOf b • curveVelocityWithin S true (piecePath φ P m) t₁) :=
    hp₁.symm ▸ (h.isForward_ray hφ ε (P.stop m) hu).signOf_smul hv₁'
      (by rw [← hb, mul_assoc, signOf_mul_self]; norm_num)
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, IsForward S X.curve ε (piecePath φ P m t)
      (signOf b • curveVelocityWithin S true (piecePath φ P m) t) := by
    intro t ht
    have hiff := isForward_iff_of_isPreconnected (ε := ε) X.isRegularPath
      (isRegularPath_piecePath hφ (P := P) m) isPreconnected_Icc subset_rfl
      (fun y _ => X.toStrands.isSeparatedAt _ (hφ.2.2 _).2.1) (fun y _ => hcov y) ht ht₁
    rcases hb' : b with _ | _ <;> rw [hb'] at hstop
    · rw [signOf_false, neg_one_smul] at hstop ⊢
      exact (isForward_or_neg X.isRegularPath (isRegularPath_piecePath hφ m) ht
        (hcov t)).resolve_left fun h' =>
          (X.toStrands.isSeparatedAt _ (hφ.2.2 _).2.1).not_isForward_neg (hiff.1 h') hstop
    · simpa using hiff.2 (by simpa using hstop)
  refine ⟨h.sign_eq hφ hu ?_, hconst⟩
  refine hp₀ ▸ (hconst t₀ ht₀).signOf_smul (k := -5 / 38) ?_ ?_
  · rw [hv₀', smul_smul]; norm_num
  · rw [mul_assoc, show signOf b * signOf (!b) = -1 by cases b <;> simp]; norm_num

omit hφ in
/-- The senses at the exits of each path of the shape are opposite. -/
def Compatible (P : PairShape) (σ : Fin 4 → Bool) : Prop :=
  ∀ m, σ (P.start m) = !σ (P.stop m)

lemma HasShape.compatible (h : HasShape φ P X) (ε : Fin X.numCurves → Bool) :
    Compatible P (exitSign φ X ε) := fun m => (h.piece_sign hφ ε m).1

omit hφ in
/-- The forward vectors of the paths of a shape with the sense given at their stops. -/
def shapeForward (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (P : PairShape) (σ : Fin 4 → Bool) :
    S.carrier → EuclideanSpace ℝ (Fin 2) → Prop :=
  IsForward S (piecePath φ P) fun m => σ (P.stop m)

lemma HasShape.isForward_of_shapeForward (h : HasShape φ P X) {ε : Fin X.numCurves → Bool}
    {x : S.carrier} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : shapeForward φ P (exitSign φ X ε) x u) : IsForward S X.curve ε x u := by
  obtain ⟨m, t, ht, r, rfl, rfl, hr⟩ := hu
  have := ((h.piece_sign hφ ε m).2 t ht).smul hr
  rwa [smul_smul, mul_assoc, signOf_mul_self, mul_one] at this

/-- Off the core the paths of any compatible shape have the forward vectors of the diagram. -/
lemma HasShape.isForward_of_outer (h : HasShape φ P X) {ε : Fin X.numCurves → Bool}
    (hσ : Compatible P' (exitSign φ X ε)) {x : S.carrier} (hx : x ∉ windowCore φ)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : shapeForward φ P' (exitSign φ X ε) x u) :
    IsForward S X.curve ε x u := by
  obtain ⟨m, t, ht, r, rfl, rfl, hr⟩ := hu
  obtain ⟨i, hi⟩ : ∃ i, 7 / 10 < |P'.piece m (pieceParam t) i| := by
    by_contra hc
    exact hx ⟨_, fun i => not_lt.1 fun hi => hc ⟨i, hi⟩, rfl⟩
  obtain ⟨hlo, hhi⟩ := abs_le.1 (pieceParam_mem ht)
  set a := exitSign φ X ε (P'.stop m) with ha
  have key : IsForward S X.curve ε (piecePath φ P' m t)
      (signOf a • curveVelocityWithin S true (piecePath φ P' m) t) := by
    rcases lt_or_gt_of_ne (show pieceParam t ≠ 0 from fun e => by
      have := P'.outer m _ i hi; rw [e] at this; norm_num at this) with hneg | hpos
    · have hs : pieceParam t < -(1 / 2) := by
        have := P'.outer m _ i hi; rw [abs_of_neg hneg] at this; linarith
      rw [P'.piece_start m _ hs.le] at hi
      have hs' := mem_axis (by linarith) hi
      obtain ⟨hp, hv⟩ := piecePath_start (P := P') hφ m ht hs
      refine hp.symm ▸ (h.isForward_ray hφ ε (P'.start m)
        ⟨by linarith, by linarith⟩).signOf_smul (hv hs'.le) ?_
      rw [hσ m, ← ha, mul_assoc, show signOf (!a) * signOf a = -1 by cases a <;> simp]
      norm_num
    · have hs : 1 / 2 < pieceParam t := by
        have := P'.outer m _ i hi; rwa [abs_of_pos hpos] at this
      rw [P'.piece_stop m _ hs.le] at hi
      have hs' := mem_axis hpos.le hi
      obtain ⟨hp, hv⟩ := piecePath_stop (P := P') hφ m ht hs
      refine hp.symm ▸ (h.isForward_ray hφ ε (P'.stop m)
        ⟨by linarith, by linarith⟩).signOf_smul (hv hs'.le) ?_
      rw [← ha, mul_assoc, signOf_mul_self]
      norm_num
  have := key.smul hr
  rwa [smul_smul, mul_assoc, signOf_mul_self, mul_one] at this

lemma HasShape.isCoveredNear_piece (h : HasShape φ P Y) {γ : ℝ → S.carrier} {s : ℝ}
    (hγ : IsRegularPath S γ) (hs : s ∈ Icc (0 : ℝ) 1) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Y.image)
    (hsw : γ s ∈ smallWindow φ) : IsCoveredNear S γ (piecePath φ P) s := by
  have hn : ∀ᶠ y in 𝓝[Icc 0 1 \ {s}] s, γ y ∈ smallWindow φ :=
    ((hγ.continuousOn s hs).mono sdiff_subset).eventually
      ((isOpen_smallWindow hφ).mem_nhds hsw)
  filter_upwards [hn, self_mem_nhdsWithin] with y hy hyI
  obtain ⟨p, hp, hpy⟩ := h.le ⟨hmem y hyI.1, smallWindow_subset hy⟩
  obtain ⟨q, hq, hqy⟩ := hy
  obtain rfl : p = q := hφ.2.1 (hpy.trans hqy.symm)
  obtain ⟨m, u, hu, rfl⟩ := P.exists_piece p hp
  have hu' : |u| ≤ 19 / 20 := by
    by_contra hc
    have key : ∀ e, P.piece m u ≠ |u| • axisDirection e := fun e he => by
      obtain ⟨i, hi⟩ := exists_abs_axisDirection_eq_one e
      have := hq i
      rw [he, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_abs, hi, mul_one] at this
      exact hc this.le
    rcases le_or_gt 0 u with h0 | h0
    · exact key (P.stop m) (by rw [abs_of_nonneg h0] at hc ⊢; exact P.piece_stop m u (by linarith))
    · exact key (P.start m) (by rw [abs_of_neg h0] at hc ⊢; exact P.piece_start m u (by linarith))
  obtain ⟨t, ht, rfl⟩ := exists_pieceParam hu'
  exact ⟨m, t, ht, hpy.symm⟩

omit hφ in
lemma mem_image_of_outside (hX : HasShape φ P X) (hY : HasShape φ P' Y)
    (hXY : Y.image \ φ '' modelSquare = X.image \ φ '' modelSquare) {x : S.carrier}
    (hx : x ∈ Y.image) (hc : x ∉ windowCore φ) : x ∈ X.image := by
  by_cases hsq : x ∈ φ '' modelSquare
  · obtain ⟨p, hp, rfl⟩ := hY.le ⟨hx, hsq⟩
    obtain ⟨i, hi⟩ : ∃ i, 7 / 10 < |p i| := by
      by_contra h
      exact hc ⟨p, fun i => not_lt.1 fun hi => h ⟨i, hi⟩, rfl⟩
    obtain ⟨m, s, hs, rfl⟩ := P'.exists_piece p hp
    have ho := P'.outer m s i hi
    refine hX.mem_image ?_
    rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at ho
      rw [P'.piece_stop m s ho.le]
      exact P.axis_mem _ ho.le hs.2
    · rw [abs_of_neg h0] at ho
      rw [P'.piece_start m s (by linarith)]
      exact P.axis_mem _ ho.le (by linarith [hs.1])
  · exact (hXY.le ⟨hx, hsq⟩).1

omit hφ in
open Classical in
/-- The vectors that an orientation of `X` prescribes for a diagram with shape `P'` in the
window. -/
def windowForward (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (X : CurveDiagram S) (P' : PairShape)
    (ε : Fin X.numCurves → Bool) (x : S.carrier) (u : EuclideanSpace ℝ (Fin 2)) : Prop :=
  if x ∈ windowCore φ then shapeForward φ P' (exitSign φ X ε) x u else IsForward S X.curve ε x u

omit hφ in
lemma windowForward_of_notMem {ε : Fin X.numCurves → Bool} {x : S.carrier}
    (hx : x ∉ windowCore φ) (u : EuclideanSpace ℝ (Fin 2)) :
    windowForward φ X P' ε x u ↔ IsForward S X.curve ε x u := by
  rw [windowForward, if_neg hx]

variable (hX : HasShape φ P X) (hY : HasShape φ P' Y)
  (hXY : Y.image \ φ '' modelSquare = X.image \ φ '' modelSquare) {ε : Fin X.numCurves → Bool}
  (hσ : Compatible P' (exitSign φ X ε))

include hX hY hXY in
lemma isCoveredNear_outside {γ : ℝ → S.carrier} (hγ : IsRegularPath S γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Y.image)
    (hc : γ s ∉ windowCore φ) : IsCoveredNear S γ X.curve s := by
  refine isCoveredNear_of_eventually_mem ?_
  filter_upwards [((hγ.continuousOn s hs).mono sdiff_subset).eventually
    ((isClosed_windowCore hφ).isOpen_compl.mem_nhds hc), self_mem_nhdsWithin] with y hy hyI
  exact mem_image_of_outside hX hY hXY (hmem y hyI.1) hy

include hX hY hXY in
lemma windowForward_or_neg {γ : ℝ → S.carrier} (hγ : IsRegularPath S γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Y.image) :
    windowForward φ X P' ε (γ s) (curveVelocityWithin S true γ s) ∨
      windowForward φ X P' ε (γ s) (-curveVelocityWithin S true γ s) := by
  unfold windowForward
  split_ifs with hc
  · exact isForward_or_neg (isRegularPath_piecePath hφ) hγ hs
      (hY.isCoveredNear_piece hφ hγ hs hmem (windowCore_subset_smallWindow hc))
  · exact isForward_or_neg X.isRegularPath hγ hs
      (isCoveredNear_outside hφ hX hY hXY hγ hs hmem hc)

include hX hY hXY hσ in
lemma follows_windowForward :
    Y.toStrands.Follows (windowForward φ X P' ε)
      (Y.toStrands.pullback (windowForward φ X P' ε)) := by
  refine Strands.follows_pullback fun j t ht => ?_
  have hγ := Y.isRegularPath j
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, Y.curve j t ∈ Y.image := fun t ht =>
    Y.apply_mem_image j (Y.Icc_subset_paramDomain j ht)
  have hle : 𝓝[Y.toStrands.inner j] t ≤ 𝓝[Icc 0 1] t := nhdsWithin_mono _ fun _ h => h.1
  by_cases hsw : Y.curve j t ∈ smallWindow φ
  · have key : ∀ y ∈ Y.toStrands.inner j, Y.curve j y ∈ smallWindow φ →
        (windowForward φ X P' ε (Y.curve j y) (curveVelocityWithin S true (Y.curve j) y) ↔
          shapeForward φ P' (exitSign φ X ε) (Y.curve j y)
            (curveVelocityWithin S true (Y.curve j) y)) := by
      intro y hy hyw
      unfold windowForward
      split_ifs with hc
      · rfl
      refine ⟨fun hf => ?_, hX.isForward_of_outer hφ hσ hc⟩
      refine (isForward_or_neg (isRegularPath_piecePath hφ) hγ hy.1
        (hY.isCoveredNear_piece hφ hγ hy.1 hmem hyw)).resolve_right fun hn => ?_
      exact (X.toStrands.isSeparatedAt _ hy.2).not_isForward_neg hf
        (hX.isForward_of_outer hφ hσ hc hn)
    filter_upwards [hle (eventually_isForward_iff (ε := fun m => exitSign φ X ε (P'.stop m))
        (isRegularPath_piecePath hφ) hγ (piece_separated hφ _)
        (hY.isCoveredNear_piece hφ hγ ht.1 hmem hsw)),
      hle ((hγ.continuousOn t ht.1).eventually ((isOpen_smallWindow hφ).mem_nhds hsw)),
      self_mem_nhdsWithin] with y hy hyw hyI
    exact (key y hyI hyw).trans (hy.trans (key t ht hsw).symm)
  · have hc : Y.curve j t ∉ windowCore φ := fun h => hsw (windowCore_subset_smallWindow h)
    filter_upwards [hle (eventually_isForward_iff (ε := ε) X.isRegularPath hγ
        (X.toStrands.isSeparatedAt _ ht.2)
        (isCoveredNear_outside hφ hX hY hXY hγ ht.1 hmem hc)),
      hle ((hγ.continuousOn t ht.1).eventually
        ((isClosed_windowCore hφ).isOpen_compl.mem_nhds hc))] with y hy hyc
    exact (windowForward_of_notMem hyc _).trans (hy.trans (windowForward_of_notMem hc _).symm)

include hX hY hXY hσ in
lemma windowForward_of_isForward {x : S.carrier} (hx : x ∉ S.marked)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : IsForward S Y.curve (Y.toStrands.pullback (windowForward φ X P' ε)) x u) :
    windowForward φ X P' ε x u := by
  obtain ⟨j, t, ht, r, rfl, rfl, hr⟩ := hu
  have hiff := follows_windowForward hφ hX hY hXY hσ j t ⟨ht, hx⟩
  have hsmul : ∀ {v : EuclideanSpace ℝ (Fin 2)} {k : ℝ}, 0 < k →
      windowForward φ X P' ε (Y.curve j t) v → windowForward φ X P' ε (Y.curve j t) (k • v) := by
    intro v k hk hv
    unfold windowForward at hv ⊢
    split_ifs at hv ⊢ <;> exact hv.smul hk
  rcases hb : Y.toStrands.pullback (windowForward φ X P' ε) j with _ | _
  · simp only [hb, signOf_false] at hr
    have := hsmul (k := -r) (by linarith) ((windowForward_or_neg (ε := ε) hφ hX hY hXY
      (Y.isRegularPath j) ht
      fun t ht => Y.apply_mem_image j (Y.Icc_subset_paramDomain j ht)).resolve_left fun h => by
        simp [hb] at hiff; exact hiff h)
    simpa using this
  · simp only [hb, signOf_true, mul_one] at hr
    exact hsmul hr (hiff.2 hb)

include hX hY hXY hσ in
/-- The prescribed orientation has the senses at the exits. -/
lemma exitSign_pullback :
    exitSign φ Y (Y.toStrands.pullback (windowForward φ X P' ε)) = exitSign φ X ε := by
  funext e
  have hh : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hc : rayPath φ e 2⁻¹ ∉ windowCore φ := by
    rintro ⟨p, hp, he⟩
    obtain ⟨i, hi⟩ := exists_abs_axisDirection_eq_one e
    have := hp i
    rw [hφ.2.1 he, PiLp.smul_apply, smul_eq_mul, abs_mul, hi, mul_one,
      abs_of_pos (by norm_num)] at this
    norm_num at this
  have h1 := windowForward_of_isForward hφ hX hY hXY hσ (hφ.2.2 _).2.1
    (hY.isForward_ray hφ (Y.toStrands.pullback (windowForward φ X P' ε)) e hh)
  have h1' := (windowForward_of_notMem hc _).1 h1
  exact (hX.sign_eq hφ hh h1').symm

include hX hY hXY hσ in
/-- Prescribing back gives the orientation back. -/
lemma pullback_windowForward :
    X.toStrands.pullback
      (windowForward φ Y P (Y.toStrands.pullback (windowForward φ X P' ε))) = ε := by
  set ε' := Y.toStrands.pullback (windowForward φ X P' ε) with hε'
  have hsign := exitSign_pullback hφ hX hY hXY hσ
  have hσ' : Compatible P (exitSign φ Y ε') := hsign ▸ hX.compatible hφ ε
  refine (follows_windowForward hφ hY hX hXY.symm hσ').unique fun i t ht => ?_
  have key : ∀ u, windowForward φ Y P ε' (X.curve i t) u →
      IsForward S X.curve ε (X.curve i t) u := by
    intro u hu
    unfold windowForward at hu
    split_ifs at hu with hc
    · rw [hsign] at hu
      exact hX.isForward_of_shapeForward hφ hu
    · have := windowForward_of_isForward hφ hX hY hXY hσ ht.2 hu
      exact (windowForward_of_notMem hc _).1 this
  refine ⟨fun hv => (X.toStrands.follows_forward ε i t ht).1 (key _ hv), fun hi => ?_⟩
  refine (windowForward_or_neg (ε := ε') hφ hY hX hXY.symm (X.isRegularPath i) ht.1
    fun t ht => X.apply_mem_image i (X.Icc_subset_paramDomain i ht)).resolve_right fun hv => ?_
  exact (X.toStrands.isSeparatedAt _ ht.2).not_isForward_neg
    ((X.toStrands.follows_forward ε i t ht).2 hi) (key _ hv)

include hX hY hXY hσ in
lemma endForward_pullback : Strands.EndForward X.toStrands Y.toStrands ε
    (Y.toStrands.pullback (windowForward φ X P' ε)) := by
  intro j hj b
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, Y.curve j t ∈ Y.image := fun t ht =>
    Y.apply_mem_image j (Y.Icc_subset_paramDomain j ht)
  have hm : Y.curve j (endParam b) ∈ S.marked :=
    (Y.toStrands.mem_marked_iff j _ (endParam_mem_paramDomain b)).2 ⟨hj, b, rfl⟩
  have hc : Y.curve j (endParam b) ∉ windowCore φ := fun ⟨p, _, hp⟩ =>
    (hφ.2.2 p).2.1 (hp ▸ hm)
  have hne : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1 \ {endParam b}] endParam b, y ≠ endParam (!b) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (by cases b <;> simp [endParam]))
  filter_upwards [((Y.isRegularPath j).continuousOn _ (endParam_mem_paramDomain b)).mono
      sdiff_subset |>.eventually ((isClosed_windowCore hφ).isOpen_compl.mem_nhds hc),
    hne, self_mem_nhdsWithin] with y hy hy' hyI
  have hin : y ∈ Y.toStrands.inner j := ⟨hyI.1, fun hmy => by
    obtain ⟨-, a, rfl⟩ := (Y.toStrands.mem_marked_iff j y hyI.1).1 hmy
    rcases a.eq_or_eq_not b with rfl | rfl
    exacts [hyI.2 rfl, hy' rfl]⟩
  have hiff := follows_windowForward hφ hX hY hXY hσ j y hin
  have htot := windowForward_or_neg (ε := ε) hφ hX hY hXY (Y.isRegularPath j) hyI.1 hmem
  have hyc : Y.curve j y ∉ windowCore φ := hy
  replace hiff := (windowForward_of_notMem hyc _).symm.trans hiff
  replace htot := htot.imp (windowForward_of_notMem hyc _).1 (windowForward_of_notMem hyc _).1
  rcases hb : Y.toStrands.pullback (windowForward φ X P' ε) j with _ | _
  · simpa using htot.resolve_left fun h => Bool.false_ne_true (hb.symm.trans (hiff.1 h))
  · simpa using hiff.2 hb

end Canon.MarkedSurface
