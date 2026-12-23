import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# Local models in the thickened torus

An affine window of the plane of angles, thickened to the middle heights, gives a positive
embedding of space into the thickened torus. Whether three links in angle coordinates form a
Kauffman triple there is then a statement about three subsets of space.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module

namespace Canon.Skein.Torus

/-- A window in the plane of angles: a centre and two edge vectors that span a small parallelogram
positively. -/
structure Window where
  /-- The centre. -/
  centre : ℝ × ℝ
  /-- The first edge vector. -/
  fstEdge : ℝ × ℝ
  /-- The second edge vector. -/
  sndEdge : ℝ × ℝ
  det_pos : 0 < fstEdge.1 * sndEdge.2 - fstEdge.2 * sndEdge.1
  small_fst : |fstEdge.1| + |sndEdge.1| ≤ 1
  small_snd : |fstEdge.2| + |sndEdge.2| ≤ 1

namespace Window

variable (w : Window)

/-- The angles of the point with horizontal coordinates `x` and `y` in the window. -/
def angles (x y : ℝ) : ℝ × ℝ := w.centre + x • w.fstEdge + y • w.sndEdge

/-- The height of the point with vertical coordinate `z` in a window. -/
def height (z : ℝ) : ℝ := 1 / 2 + z / 8

lemma height_mem {z : ℝ} (hz : |z| < 3) : height z ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  constructor <;> unfold height <;> linarith

/-- The window in the thickened plane. -/
def planeMap (p : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × openUnitInterval :=
  (w.angles (squash (p 0)) (squash (p 1)), toHeight (height (squash (p 2))))

/-- The embedding of space given by a window. -/
def chart (p : EuclideanSpace ℝ (Fin 3)) : Torus × openUnitInterval := angleCover (w.planeMap p)

lemma contMDiff_planeMap : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ w.planeMap := by
  have hs : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => squash (p k) := fun k =>
    contDiff_squash.comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine ((contDiff_const.add ((hs 0).smul contDiff_const)).add
    ((hs 1).smul contDiff_const)).contMDiff.prodMk (contMDiff_iff_val.2 ?_)
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) => (toHeight (height (squash (p 2))) : ℝ)) =
    fun p => height (squash (p 2)) from
      funext fun p => coe_toHeight (height_mem (squash_abs_lt _))]
  exact (contDiff_const.add ((hs 2).div_const 8)).contMDiff

lemma contMDiff_chart : ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞ w.chart :=
  contMDiff_angleCover.comp w.contMDiff_planeMap

lemma differential_planeMap (p v : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p v =
      ((deriv squash (p 0) * v 0) • w.fstEdge + (deriv squash (p 1) * v 1) • w.sndEdge,
        deriv squash (p 2) * v 2 / 8) := by
  have hs : ∀ k : Fin 3, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => squash (p k))
      (deriv squash (p k) • EuclideanSpace.proj (𝕜 := ℝ) k) p := fun k =>
    (contDiff_squash.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have h1 := (((hs 0).smul_const w.fstEdge).const_add w.centre).fun_add
    ((hs 1).smul_const w.sndEdge)
  have h2 := ((hs 2).mul_const (1 / 8 : ℝ)).const_add (1 / 2 : ℝ)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      toHeight (height (squash (p 2))) := fun q => (w.contMDiff_planeMap q).snd
  have h3 : mfderiv (𝓡 3) 𝓘(ℝ) (fun p : EuclideanSpace ℝ (Fin 3) =>
      toHeight (height (squash (p 2)))) p v = deriv squash (p 2) * v 2 / 8 := by
    have hc := mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hH.mdifferentiableAt (by simp) (x := p)) (g := (Subtype.val : openUnitInterval → ℝ))
    rw [differential_height, show Subtype.val ∘ (fun p : EuclideanSpace ℝ (Fin 3) =>
      toHeight (height (squash (p 2)))) = fun p => 1 / 2 + squash (p 2) * (1 / 8) from
        funext fun p => (coe_toHeight (height_mem (squash_abs_lt _))).trans
          (by rw [height]; ring), mfderiv_eq_fderiv, h2.fderiv] at hc
    refine (DFunLike.congr_fun hc v).symm.trans ?_
    exact (by ring : (1 / 8 : ℝ) * (deriv squash (p 2) * v 2) = deriv squash (p 2) * v 2 / 8)
  show mfderiv (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
    (fun p : EuclideanSpace ℝ (Fin 3) => (w.centre + squash (p 0) • w.fstEdge +
      squash (p 1) • w.sndEdge, toHeight (height (squash (p 2))))) p v = _
  rw [mfderiv_prodMk h1.differentiableAt.mdifferentiableAt (hH.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, h1.fderiv]
  exact Prod.ext rfl h3

lemma isPositiveFrame_plane (u v : ℝ × ℝ) (h : 0 < u.1 * v.2 - u.2 * v.1)
    (e : finrank ℝ (ℝ × ℝ) = 2) :
    IsPositiveFrame planeOrientation fun i => ![u, v] (Fin.cast e i) := by
  rw [planeOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply,
    Matrix.det_fin_two]
  simpa [Basis.toMatrix_apply, mul_comm] using h

lemma isPositiveFrame_height (t : openUnitInterval) {c : ℝ} (hc : 0 < c) :
    IsPositiveFrame (heightOrientation.orient t) fun _ => c := by
  have h := ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real
    openUnitInterval t
  rw [show differential 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) t =
    ContinuousLinearMap.id ℝ ℝ from differential_height t] at h
  rw [show heightOrientation.orient t = realOrientation from (preservesOrientation_id _).unique h]
  unfold realOrientation
  rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
  simp [Basis.det_apply, Basis.toMatrix_apply, hc]

lemma isPositiveFrame_planeMap (p : EuclideanSpace ℝ (Fin 3))
    (h : finrank ℝ ((ℝ × ℝ) × ℝ) = 3) :
    IsPositiveFrame ((thickeningOrientation planeManifoldOrientation).orient (w.planeMap p))
      fun i => differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p
        (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
  have e : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp := (isPositiveFrame_prodOrientation_iff planeOrientation
    (heightOrientation.orient (w.planeMap p).2)
    (fun i => ![deriv squash (p 0) • w.fstEdge, deriv squash (p 1) • w.sndEdge] (Fin.cast e i))
    fun _ => deriv squash (p 2) / 8).2 (Or.inl ⟨isPositiveFrame_plane _ _ (by
      have := mul_pos (mul_pos (deriv_squash_pos (p 0)) (deriv_squash_pos (p 1))) w.det_pos
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith) e, isPositiveFrame_height _ (by have := deriv_squash_pos (p 2); positivity)⟩)
  refine Eq.mp (congrArg (IsPositiveFrame _) ?_) hp
  funext i
  obtain ⟨s, rfl⟩ := (prodFrameEquiv (ℝ × ℝ) ℝ).surjective i
  rw [w.differential_planeMap, prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
  rcases s with j | j
  · obtain ⟨k, rfl⟩ : ∃ k, Fin.cast e.symm k = j := ⟨Fin.cast e j, rfl⟩
    have hidx : ∀ k : Fin 2, (Fin.cast h (prodFrameEquiv (ℝ × ℝ) ℝ
        (Sum.inl (Fin.cast e.symm k)))).val = k.val := fun k => rfl
    revert k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [show Fin.cast h (prodFrameEquiv (ℝ × ℝ) ℝ (Sum.inl (Fin.cast e.symm 0))) = 0 from
        Fin.ext (hidx 0)]
      simp
    · rw [show Fin.cast h (prodFrameEquiv (ℝ × ℝ) ℝ (Sum.inl (Fin.cast e.symm 1))) = 1 from
        Fin.ext (hidx 1)]
      simp
  · rw [show Fin.cast h (prodFrameEquiv (ℝ × ℝ) ℝ (Sum.inr j)) = 2 from Fin.ext (by
      have hj : j.val = 0 := by have := j.isLt; simp at this; omega
      simp [prodFrameEquiv, hj])]
    simp

lemma chart_injective : Function.Injective w.chart := by
  intro p q hpq
  have h1 : angleMap 1 (w.planeMap p).1 = angleMap 1 (w.planeMap q).1 := congrArg Prod.fst hpq
  have h2 : (w.planeMap p).2 = (w.planeMap q).2 := congrArg
      (fun x : Torus × openUnitInterval => x.2) hpq
  obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 h1
  simp only [planeMap, angles, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hm hn
  set dx := squash (p 0) - squash (q 0)
  set dy := squash (p 1) - squash (q 1)
  have hdx : |dx| ≤ 6 := (abs_sub _ _).trans (by
    linarith [squash_abs_lt (p 0), squash_abs_lt (q 0)])
  have hdy : |dy| ≤ 6 := (abs_sub _ _).trans (by
    linarith [squash_abs_lt (p 1), squash_abs_lt (q 1)])
  have key : ∀ {a b : ℝ} {k : ℤ}, |a| + |b| ≤ 1 → dx * a + dy * b = k * (2 * π) →
      dx * a + dy * b = 0 := by
    intro a b k hab hk
    have hb : |dx * a + dy * b| < 2 * π := by
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_right hdx (abs_nonneg a),
        mul_le_mul_of_nonneg_right hdy (abs_nonneg b), Real.pi_gt_three]
    rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      mul_lt_iff_lt_one_left (by positivity)] at hb
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
    simp [hk, hk0]
  have e1 := key w.small_fst (k := m) (by simp only [dx, dy]; linarith)
  have e2 := key w.small_snd (k := n) (by simp only [dx, dy]; linarith)
  have hx : dx = 0 := (mul_eq_zero.1 (show dx * (w.fstEdge.1 * w.sndEdge.2 -
    w.fstEdge.2 * w.sndEdge.1) = 0 by linear_combination w.sndEdge.2 * e1 - w.sndEdge.1 * e2)
    ).resolve_right w.det_pos.ne'
  have hy : dy = 0 := (mul_eq_zero.1 (show dy * (w.fstEdge.1 * w.sndEdge.2 -
    w.fstEdge.2 * w.sndEdge.1) = 0 by linear_combination w.fstEdge.1 * e2 - w.fstEdge.2 * e1)
    ).resolve_right w.det_pos.ne'
  have h2' := congrArg (fun t : openUnitInterval => (t : ℝ)) h2
  simp only [planeMap, coe_toHeight (height_mem (squash_abs_lt (p 2))),
    coe_toHeight (height_mem (squash_abs_lt (q 2)))] at h2'
  simp only [height] at h2'
  ext k
  fin_cases k
  · exact squash_injective (sub_eq_zero.1 hx)
  · exact squash_injective (sub_eq_zero.1 hy)
  · exact squash_injective (show squash (p 2) = squash (q 2) by linarith)

lemma differential_chart (p : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) w.chart p =
      (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) angleCover
          (w.planeMap p)).comp
        (differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p) :=
  mfderiv_comp p (contMDiff_angleCover.mdifferentiableAt (by simp))
    (w.contMDiff_planeMap.mdifferentiableAt (by simp))

/-- The chart of a window is an orientation preserving embedding. -/
theorem isPositiveEmbedding_chart :
    IsPositiveEmbedding (thickeningOrientation orientation) w.chart := by
  have h3 : finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp
  have h3' : finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by simp
  have hframe : ∀ p, IsPositiveFrame ((thickeningOrientation orientation).orient (w.chart p))
      fun i => differential (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) w.chart p
        (EuclideanSpace.single (Fin.cast h3' i) (1 : ℝ)) := fun p => by
    obtain ⟨_, hA⟩ := isOrientationPreserving_angleCover (w.planeMap p)
    rw [w.differential_chart]
    exact (hA _).1 (w.isPositiveFrame_planeMap p h3)
  refine ⟨.of_continuous_injective_isOpenMap w.contMDiff_chart.continuous w.chart_injective
    (isOpenMap_of_bijective_mfderiv (w.contMDiff_chart.of_le (by simp)) fun p => ?_),
    w.contMDiff_chart, h3', hframe⟩
  have hb := (isOrientationPreserving_angleCover (w.planeMap p)).bijective
  show Function.Bijective (differential (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) w.chart p)
  rw [w.differential_chart]
  refine hb.comp ?_
  set D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    (differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p).toLinearMap
  have hinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p v = 0 := hv
    rw [w.differential_planeMap] at hv'
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hv'
    obtain ⟨⟨e1, e2⟩, e3⟩ := hv'
    ext k
    fin_cases k
    · have : deriv squash (p 0) * v 0 * (w.fstEdge.1 * w.sndEdge.2 -
          w.fstEdge.2 * w.sndEdge.1) = 0 := by
        linear_combination w.sndEdge.2 * e1 - w.sndEdge.1 * e2
      simpa [w.det_pos.ne', (deriv_squash_pos (p 0)).ne'] using this
    · have : deriv squash (p 1) * v 1 * (w.fstEdge.1 * w.sndEdge.2 -
          w.fstEdge.2 * w.sndEdge.1) = 0 := by
        linear_combination w.fstEdge.1 * e2 - w.fstEdge.2 * e1
      simpa [w.det_pos.ne', (deriv_squash_pos (p 1)).ne'] using this
    · simpa [(deriv_squash_pos (p 2)).ne'] using e3
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hinj⟩

lemma mem_box_squash {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) (k : Fin 3) :
    squash (p k) = p k :=
  squash_eq_self (hp k).le

lemma tangentMap_chart_vertical {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    tangentMap (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) w.chart ⟨p, vertical⟩ =
      framedPoint (1 / 8) (w.angles (p 0) (p 1)) (height (p 2)) := by
  have hd : differential (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) w.chart p vertical =
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 / 8 : ℝ)) := by
    rw [w.differential_chart, ContinuousLinearMap.comp_apply, w.differential_planeMap]
    have hc : differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) angleCover
        (w.planeMap p) =
        (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (w.planeMap p).1).prodMap
          (differential 𝓘(ℝ) 𝓘(ℝ) id (w.planeMap p).2) :=
      (((contMDiff_angleMap 1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
        (mdifferentiableAt_id (I := 𝓘(ℝ))).hasMFDerivAt (p := w.planeMap p)).mfderiv
    rw [hc]
    refine Prod.ext ?_ ?_
    · simp [vertical]
    · show differential 𝓘(ℝ) 𝓘(ℝ) id _ _ = _
      rw [show differential 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval) (w.planeMap p).2 =
        ContinuousLinearMap.id ℝ ℝ from mfderiv_id]
      simp [vertical, deriv_squash_eq_one (hp 2)]
  have hb : w.chart p = (angleMap 1 (w.angles (p 0) (p 1)), toHeight (height (p 2))) := by
    simp [chart, planeMap, angleCover, mem_box_squash hp]
  exact Bundle.TotalSpace.ext hb (heq_of_eq hd)

/-- The points of the plane of angles and heights over a link given in angle coordinates. -/
def _root_.Canon.Skein.Torus.coverSet {n : ℕ} (V : Fin n → ℝ → ℝ × ℝ) (Z : Fin n → ℝ → ℝ) :
    Set ((ℝ × ℝ) × ℝ) :=
  {x | ∃ i t, angleMap 1 x.1 = angleMap 1 (V i t) ∧ x.2 = Z i t}

/-- The part of the plane of angles and heights over the cube of a window. -/
def boxSet : Set ((ℝ × ℝ) × ℝ) :=
  {x | ∃ p ∈ modelBox, angleMap 1 x.1 = angleMap 1 (w.angles (p 0) (p 1)) ∧ x.2 = height (p 2)}

variable {w}

lemma framedPoint_mem_localPiece_iff {S : Set (EuclideanSpace ℝ (Fin 3))} {v : ℝ × ℝ} {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    framedPoint (1 / 8) v z ∈ localPiece w.chart S ↔ ∃ p ∈ S ∩ modelBox,
      angleMap 1 v = angleMap 1 (w.angles (p 0) (p 1)) ∧ z = height (p 2) := by
  have hh : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ modelBox → height (p 2) ∈ Ioo (0 : ℝ) 1 :=
    fun p hp => height_mem ((hp 2).trans (by norm_num))
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, ?_⟩
    have := congrArg (fun x => x.proj) ((w.tangentMap_chart_vertical hp.2).symm.trans he)
    exact ((proj_framedPoint_eq_iff (hh p hp.2) hz).1 this).imp Eq.symm Eq.symm
  · rintro ⟨p, hp, he, rfl⟩
    exact ⟨p, hp, (w.tangentMap_chart_vertical hp.2).trans (framedPoint_congr he.symm)⟩

/-- A link in angle coordinates agrees with a model in a window when its points over the cube
are those of the model; outside, it is determined by a set of angles and heights. -/
lemma agreesWith_angleLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    (h : IsAngleLink V Z) {S : Set (EuclideanSpace ℝ (Fin 3))} {P : Set ((ℝ × ℝ) × ℝ)}
    (hin : ∀ p ∈ modelBox, (w.angles (p 0) (p 1), height (p 2)) ∈ coverSet V Z ↔ p ∈ S)
    (hout : ∀ v, ∀ z ∈ Ioo (0 : ℝ) 1, (v, z) ∉ w.boxSet → ((v, z) ∈ coverSet V Z ↔ (v, z) ∈ P)) :
    AgreesWith w.chart
      ((fun x : (ℝ × ℝ) × ℝ => framedPoint (1 / 8) x.1 x.2) ''
        {x | x ∈ P ∧ x.2 ∈ Ioo (0 : ℝ) 1 ∧ x ∉ w.boxSet})
      S (angleLink (1 / 8) (by norm_num) h) := by
  refine ⟨Set.disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨_, ⟨⟨v, z⟩, ⟨-, hz, hnb⟩, rfl⟩, rfl⟩ ⟨p, hp, he⟩
    refine hnb ⟨p, hp, ?_⟩
    have h' : (framedPoint (1 / 8) (w.angles (p 0) (p 1)) (height (p 2))).proj =
        (framedPoint (1 / 8) v z).proj := by
      rw [← w.tangentMap_chart_vertical hp]
      exact he
    exact ((proj_framedPoint_eq_iff (height_mem ((hp 2).trans (by norm_num))) hz).1 h').imp
      Eq.symm Eq.symm
  ext x
  rw [support_angleLink, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, t, rfl⟩
    have hmem : (V i t, Z i t) ∈ coverSet V Z := ⟨i, t, rfl, rfl⟩
    by_cases hb : (V i t, Z i t) ∈ w.boxSet
    · refine .inr ((framedPoint_mem_localPiece_iff (h.height_mem i t)).2 ?_)
      obtain ⟨p, hp, he, hz⟩ := hb
      exact ⟨p, ⟨(hin p hp).1 ⟨i, t, he.symm, hz.symm⟩, hp⟩, he, hz⟩
    · exact .inl ⟨(V i t, Z i t),
        ⟨(hout _ _ (h.height_mem i t) hb).1 hmem, h.height_mem i t, hb⟩, rfl⟩
  · rintro (⟨⟨v, z⟩, ⟨hP, hz, hnb⟩, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨i, t, hv, hz'⟩ := (hout v z hz hnb).2 hP
      exact ⟨i, t, by rw [show z = Z i t from hz']; exact (framedPoint_congr hv).symm⟩
    · obtain ⟨i, t, hv, hz⟩ := (hin p hp.2).2 hp.1
      refine ⟨i, t, ((w.tangentMap_chart_vertical hp.2).trans ?_).symm⟩
      rw [show height (p 2) = Z i t from hz]
      exact framedPoint_congr hv

/-- Three links in angle coordinates that are a crossing and its smoothings in a window. -/
lemma isKauffmanTriple_angleLink {n a b : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    {VA : Fin a → ℝ → ℝ × ℝ} {ZA : Fin a → ℝ → ℝ} {VB : Fin b → ℝ → ℝ × ℝ} {ZB : Fin b → ℝ → ℝ}
    (h : IsAngleLink V Z) (hA : IsAngleLink VA ZA) (hB : IsAngleLink VB ZB)
    (P : Set ((ℝ × ℝ) × ℝ))
    (hin : ∀ p ∈ modelBox, ((w.angles (p 0) (p 1), height (p 2)) ∈ coverSet V Z ↔
        p ∈ crossingModel) ∧
      ((w.angles (p 0) (p 1), height (p 2)) ∈ coverSet VA ZA ↔ p ∈ smoothingModelA) ∧
      ((w.angles (p 0) (p 1), height (p 2)) ∈ coverSet VB ZB ↔ p ∈ smoothingModelB))
    (hout : ∀ v, ∀ z ∈ Ioo (0 : ℝ) 1, (v, z) ∉ w.boxSet →
      ((v, z) ∈ coverSet V Z ↔ (v, z) ∈ P) ∧ ((v, z) ∈ coverSet VA ZA ↔ (v, z) ∈ P) ∧
        ((v, z) ∈ coverSet VB ZB ↔ (v, z) ∈ P)) :
    IsKauffmanTriple (thickeningOrientation orientation) (angleLink (1 / 8) (by norm_num) h)
      (angleLink (1 / 8) (by norm_num) hA) (angleLink (1 / 8) (by norm_num) hB) :=
  ⟨w.chart, _, w.isPositiveEmbedding_chart,
    agreesWith_angleLink h (fun p hp => (hin p hp).1) fun v z hz hb => (hout v z hz hb).1,
    agreesWith_angleLink hA (fun p hp => (hin p hp).2.1) fun v z hz hb => (hout v z hz hb).2.1,
    agreesWith_angleLink hB (fun p hp => (hin p hp).2.2) fun v z hz hb => (hout v z hz hb).2.2⟩

/-- A link in angle coordinates that is a round circle inside the cube of a window. -/
lemma isTrivialCircleExtension_angleLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    (h : IsAngleLink V Z)
    (hin : ∀ p ∈ modelBox, (w.angles (p 0) (p 1), height (p 2)) ∈ coverSet V Z ↔ p ∈ unknotModel)
    (hall : ∀ i t, (V i t, Z i t) ∈ w.boxSet) :
    IsTrivialCircleExtension (thickeningOrientation orientation)
      (FramedLink.emptyLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval))
      (angleLink (1 / 8) (by norm_num) h) := by
  have he : (FramedLink.emptyLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (Torus × openUnitInterval)).support = ∅
      :=
    iUnion_eq_empty.2 fun i => i.elim0
  have hagree := agreesWith_angleLink (w := w) h (P := ∅) hin fun v z _ hb => by
    refine iff_of_false (fun ⟨i, t, hv, hz'⟩ => hb ?_) (notMem_empty _)
    obtain ⟨p, hp, hp', hpz⟩ := hall i t
    exact ⟨p, hp, hv.trans hp', hz'.trans hpz⟩
  refine ⟨w.chart, w.isPositiveEmbedding_chart, ?_⟩
  simpa [he] using hagree

end Window

end Canon.Skein.Torus
