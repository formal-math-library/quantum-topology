import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.HalfPlane
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Profiles
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Strip
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# Positive charts of the bigon in strip coordinates

A window in the strip, linear up to a ramp that squeezes the first coordinate, is a positive
chart: of the plane if the window lies inside the strip, of the half plane if it starts at the
left edge.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open SmoothDisc

lemma sq_val_one_lt (p : bigon.punctured) : SmoothDisc.val p.1 1 ^ 2 < 1 := by
  have h := sq_add_sq_le p.1
  rcases lt_or_eq_of_le
    (show SmoothDisc.val p.1 1 ^ 2 ≤ 1 by nlinarith [sq_nonneg (SmoothDisc.val p.1 0)]) with h' | h'
  · exact h'
  exfalso
  classical
  have h0 : SmoothDisc.val p.1 0 = 0 := by nlinarith
  have key : ∀ w : SmoothDisc, w.val 0 = 0 → (w.val 1 = 1 ∨ w.val 1 = -1) → w ∈
      ({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} : Finset SmoothDisc) := by
    intro w h0 h1
    rw [Finset.mem_insert, Finset.mem_singleton, ← val_injective.eq_iff, ← val_injective.eq_iff,
      val_clamp_planePoint (by norm_num), val_clamp_planePoint (by norm_num)]
    exact h1.imp (fun e => plane_ext (h0.trans (by simp)) (e.trans (by simp)))
      fun e => plane_ext (h0.trans (by simp)) (e.trans (by simp))
  exact p.2 (key p.1 h0 (sq_eq_one_iff.1 h'))

/-- The strip coordinates of a point of the bigon. -/
def stripInv (p : bigon.punctured) : ℝ × ℝ :=
  ((SmoothDisc.val p.1 0 / √(1 - SmoothDisc.val p.1 1 ^ 2) + 1) / 2,
    SmoothDisc.val p.1 1 / √(1 - SmoothDisc.val p.1 1 ^ 2))

lemma continuous_stripInv : Continuous stripInv := by
  have hv : ∀ i, Continuous fun p : bigon.punctured => SmoothDisc.val p.1 i := fun i =>
    ((PiLp.continuous_apply 2 _ i).comp continuous_val).comp continuous_subtype_val
  have hs : ∀ p : bigon.punctured, √(1 - SmoothDisc.val p.1 1 ^ 2) ≠ 0 := fun p =>
    (Real.sqrt_pos.2 (sub_pos.2 (sq_val_one_lt p))).ne'
  have hc := ((continuous_const (y := (1 : ℝ))).sub ((hv 1).pow 2)).sqrt
  exact ((((hv 0).div hc hs).add continuous_const).div_const 2).prodMk ((hv 1).div hc hs)

lemma stripInv_stripPoint {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    stripInv (stripPoint x y) = (x, y) := by
  have hs := stripScale_pos y
  have e : √(1 - (y * stripScale y) ^ 2) = stripScale y := by
    rw [show 1 - (y * stripScale y) ^ 2 = stripScale y ^ 2 by
      linear_combination (-1 : ℝ) * stripScale_sq y, Real.sqrt_sq hs.le]
  rw [stripInv, val_stripPoint hx]
  simp only [stripPlane, Canon.planePoint_zero, Canon.planePoint_one, e]
  rw [mul_div_cancel_right₀ _ hs.ne', mul_div_cancel_right₀ _ hs.ne']
  exact Prod.ext (by ring) rfl

lemma stripInv_mem (p : bigon.punctured) : (stripInv p).1 ∈ Icc (0 : ℝ) 1 := by
  have hw : 0 < √(1 - SmoothDisc.val p.1 1 ^ 2) := Real.sqrt_pos.2 (sub_pos.2 (sq_val_one_lt p))
  have h : |SmoothDisc.val p.1 0| ≤ √(1 - SmoothDisc.val p.1 1 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_add_sq_le p.1])
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 : -1 ≤ SmoothDisc.val p.1 0 / √(1 - SmoothDisc.val p.1 1 ^ 2) := by
    rw [le_div_iff₀ hw]; linarith
  have e2 : SmoothDisc.val p.1 0 / √(1 - SmoothDisc.val p.1 1 ^ 2) ≤ 1 := by
    rw [div_le_one hw]; exact h2
  simp only [stripInv, mem_Icc]
  constructor <;> linarith

lemma stripPoint_stripInv (p : bigon.punctured) :
    stripPoint (stripInv p).1 (stripInv p).2 = p := by
  refine Subtype.ext (val_injective ?_)
  rw [val_stripPoint (stripInv_mem p)]
  have hq := sub_pos.2 (sq_val_one_lt p)
  have hw := Real.sqrt_pos.2 hq
  have hs : stripScale (stripInv p).2 = √(1 - SmoothDisc.val p.1 1 ^ 2) := by
    rw [stripScale, show 1 + (stripInv p).2 ^ 2 = (√(1 - SmoothDisc.val p.1 1 ^ 2))⁻¹ ^ 2 by
      simp only [stripInv, div_pow, inv_pow, Real.sq_sqrt hq.le]
      field_simp
      ring, Real.sqrt_sq (by positivity), inv_inv]
  rw [stripPlane, hs]
  refine plane_ext ?_ ?_ <;> simp only [stripInv, Canon.planePoint_zero, Canon.planePoint_one]
  · field_simp; ring
  · rw [div_mul_cancel₀ _ hw.ne']

/-- An embedding into the strip whose range is relatively open gives an open embedding into the
bigon. -/
lemma isOpenEmbedding_stripPoint_comp {X : Type*} [TopologicalSpace X] {g : X → ℝ × ℝ}
    (hg : Topology.IsEmbedding g) (h01 : ∀ x, (g x).1 ∈ Icc (0 : ℝ) 1) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hr : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → (q ∈ range g ↔ q ∈ O)) :
    Topology.IsOpenEmbedding fun x => stripPoint (g x).1 (g x).2 := by
  have hc : Continuous fun q : ℝ × ℝ => stripPoint q.1 q.2 := by
    have h : Continuous fun q : ℝ × ℝ => stripPlane q.1 q.2 :=
      Canon.continuous_planePoint
        (((continuous_const.mul continuous_fst).sub continuous_const).mul
          (contDiff_stripScale.continuous.comp continuous_snd))
        (continuous_snd.mul (contDiff_stripScale.continuous.comp continuous_snd))
    exact (continuous_clamp.comp h).subtype_mk _
  have he : stripInv ∘ (fun x => stripPoint (g x).1 (g x).2) = g :=
    funext fun x => stripInv_stripPoint (h01 x) _
  refine ⟨Topology.IsEmbedding.of_comp (hc.comp hg.continuous) continuous_stripInv
    (he.symm ▸ hg), ?_⟩
  have : range (fun x => stripPoint (g x).1 (g x).2) = stripInv ⁻¹' O := Set.ext fun p => by
    rw [mem_preimage, ← hr _ (stripInv_mem p)]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, (congrFun he x).symm⟩
    · rintro ⟨x, hx⟩; exact ⟨x, by simp only [hx, stripPoint_stripInv]⟩
  rw [this]
  exact hO.preimage continuous_stripInv

/-! ### The windows -/

variable {c m a b d : ℝ}

/-- The coordinates of a window: the ramp of one linear form across the strip, another linear
form along it. -/
def windowCoord (c m a b d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (c + wideRamp (v 0 + a * v 1) / m, b * v 0 + d * v 1)

lemma contDiff_windowCoord : ContDiff ℝ ∞ (windowCoord c m a b d) := by
  have h : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v i := fun i =>
    contDiff_piLp_apply 2 (i := i)
  exact (contDiff_const.add ((contDiff_wideRamp.comp
    ((h 0).add (contDiff_const.mul (h 1)))).div_const m)).prodMk
    ((contDiff_const.mul (h 0)).add (contDiff_const.mul (h 1)))

lemma strictMono_windowRamp (hm : 0 < m) : StrictMono fun s => c + wideRamp s / m := fun _ _ h =>
  add_lt_add_right (div_lt_div_of_pos_right (strictMono_wideRamp h) hm) _

lemma isOpen_range_windowRamp (hm : 0 < m) : IsOpen (range fun s => c + wideRamp s / m) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨s, rfl⟩
  refine Filter.mem_of_superset (Ioo_mem_nhds (strictMono_windowRamp hm (sub_one_lt s))
    (strictMono_windowRamp hm (lt_add_one s))) ?_
  exact Ioo_subset_Icc_self.trans ((intermediate_value_Icc (by linarith)
    (continuous_const.add (contDiff_wideRamp.continuous.div_const m)).continuousOn).trans
      (image_subset_range _ _))

lemma isEmbedding_windowCoord (hm : 0 < m) (hdet : 0 < d - a * b) :
    Topology.IsEmbedding (windowCoord c m a b d) := by
  have hne : d - b * a ≠ 0 := by rw [mul_comm]; exact hdet.ne'
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    { toFun := fun v => (v 0 + a * v 1, b * v 0 + d * v 1)
      invFun := fun q => Canon.planePoint (q.1 - a * ((q.2 - b * q.1) / (d - a * b)))
        ((q.2 - b * q.1) / (d - a * b))
      left_inv := fun v => by refine plane_ext ?_ ?_ <;> simp <;> field_simp <;> ring
      right_inv := fun q => by refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> ring
      continuous_toFun := by
        have h : ∀ i, Continuous fun v : EuclideanSpace ℝ (Fin 2) => v i := fun i =>
          PiLp.continuous_apply 2 _ i
        exact ((h 0).add (continuous_const.mul (h 1))).prodMk
          ((continuous_const.mul (h 0)).add (continuous_const.mul (h 1)))
      continuous_invFun := Canon.continuous_planePoint (by fun_prop) (by fun_prop) }
  have hc : Continuous fun s => c + wideRamp s / m :=
    continuous_const.add (contDiff_wideRamp.continuous.div_const m)
  have hf : Topology.IsEmbedding fun s => c + wideRamp s / m :=
    (strictMono_windowRamp hm).isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected
  exact (hf.prodMap Topology.IsEmbedding.id).comp e.isEmbedding

lemma mem_range_windowCoord (hdet : 0 < d - a * b) {q : ℝ × ℝ} :
    q ∈ range (windowCoord c m a b d) ↔ q.1 ∈ range fun s => c + wideRamp s / m := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨s, hs⟩
    have hne : d - b * a ≠ 0 := by rw [mul_comm]; exact hdet.ne'
    refine ⟨Canon.planePoint (s - a * ((q.2 - b * s) / (d - a * b)))
      ((q.2 - b * s) / (d - a * b)), Prod.ext ?_ ?_⟩
    · simp only [windowCoord, Canon.planePoint_zero, Canon.planePoint_one, sub_add_cancel]
      exact hs
    · simp only [windowCoord, Canon.planePoint_zero, Canon.planePoint_one]
      field_simp
      ring

/-- The window as a map into the bigon. -/
def windowChart (c m a b d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : bigon.punctured :=
  stripPoint (windowCoord c m a b d v).1 (windowCoord c m a b d v).2

/-- The window in the plane of the disc. -/
def windowPlane (c m a b d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stripPlane (windowCoord c m a b d v).1 (windowCoord c m a b d v).2

lemma contDiff_windowPlane : ContDiff ℝ ∞ (windowPlane c m a b d) := by
  have h := (contDiff_windowCoord (c := c) (m := m) (a := a) (b := b) (d := d))
  have hw := contDiff_stripScale.comp h.snd
  exact contDiff_iff_contDiffAt.2 fun v => contDiffAt_planePoint
    (((contDiffAt_const.mul h.fst.contDiffAt).sub contDiffAt_const).mul hw.contDiffAt)
    (h.snd.contDiffAt.mul hw.contDiffAt)

/-- The window keeps the orientation. -/
lemma cross_fderiv_windowPlane_pos (hm : 0 < m) (hdet : 0 < d - a * b)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 < cross (fderiv ℝ (windowPlane c m a b d) v (EuclideanSpace.single 0 1))
      (fderiv ℝ (windowPlane c m a b d) v (EuclideanSpace.single 1 1)) := by
  have key : ∀ e : EuclideanSpace ℝ (Fin 2), fderiv ℝ (windowPlane c m a b d) v e =
      stripVelocity (windowCoord c m a b d v).1 (windowCoord c m a b d v).2
        (wideWeight (v 0 + a * v 1) * (e 0 + a * e 1) / m) (b * e 0 + d * e 1) := by
    intro e
    have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
    have hi : ∀ i, HasDerivAt (fun s : ℝ => (v + s • e) i) (e i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
    have h1 := (((hasDerivAt_wideRamp _).comp (0 : ℝ)
      ((hi 0).add ((hi 1).const_mul a))).div_const m).const_add c
    have h2 := ((hi 0).const_mul b).add ((hi 1).const_mul d)
    have hP := ((contDiff_windowPlane (c := c) (m := m) (a := a) (b := b) (d := d)).differentiable
      (by simp) v).hasFDerivAt
    have h := hP.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    exact h.unique ((hasDerivAt_stripPlane h1 h2).congr_deriv (by simp [windowCoord]))
  simp only [key, cross, stripVelocity, Canon.planePoint_zero, Canon.planePoint_one]
  have hs := stripScale_pos (windowCoord c m a b d v).2
  have hw := wideWeight_pos (v 0 + a * v 1)
  simp
  field_simp
  nlinarith [mul_pos (mul_pos hw hdet) (pow_pos hs 4)]

/-- A map into the bigon is positive at a point if its frame is positive in the disc. -/
lemma isPositiveFrame_bigon {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ψ : M → bigon.punctured} (hψ : ContMDiff J (𝓡∂ 2) ∞ ψ) (x : M)
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : ∀ u, differential J (𝓡∂ 2) (fun y => (ψ y).1) x u = chartJac (ψ x).1 (D u))
    (hpos : 0 < cross (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 1 1))) :
    IsPositiveFrame (bigon.puncturedOrientation.orient (ψ x)) fun i =>
      differential J (𝓡∂ 2) ψ x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)) := by
  obtain ⟨_, hiff⟩ := bigon.orientation.isOrientationPreserving_restrict bigon.punctured (ψ x)
  refine (hiff _).2 ?_
  have hcomp : differential J (𝓡∂ 2) (fun y => (ψ y).1) x =
      (differential (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : bigon.punctured → SmoothDisc) (ψ x)).comp
        (differential J (𝓡∂ 2) ψ x) :=
    mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt (by simp))
  have key : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 2), 0 < cross (w 0) (w 1) →
      IsPositiveFrame (euclideanOrientation 2)
        (fun i => w (Fin.cast finrank_euclideanSpace_fin i)) := fun w hw => by
    have := (isPositiveFrame_euclideanOrientation (w 0) (w 1)).2 hw
    rwa [show ![w 0, w 1] = w from funext fun i => by fin_cases i <;> rfl] at this
  have h := key (fun j => differential J (𝓡∂ 2) (fun y => (ψ y).1) x
    (EuclideanSpace.single j (1 : ℝ))) (by
      simp only [hD]
      exact hpos.trans_eq (cross_chartJac _ _ _).symm)
  rw [hcomp] at h
  exact h

/-- A window inside the strip is a positive plane chart. -/
lemma isPositivePlaneChart_windowChart (hm : 0 < m) (hdet : 0 < d - a * b)
    (h01 : ∀ s, c + wideRamp s / m ∈ Ioo (0 : ℝ) 1) :
    IsPositivePlaneChart bigon.puncturedOrientation (windowChart c m a b d) := by
  have hI : ∀ v, (windowCoord c m a b d v).1 ∈ Icc (0 : ℝ) 1 := fun v =>
    Ioo_subset_Icc_self (h01 _)
  have hv : (fun v => SmoothDisc.val (windowChart c m a b d v).1) = windowPlane c m a b d :=
    funext fun v => val_stripPoint (hI v) _
  have hsm : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (windowChart c m a b d) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 fun v =>
      contMDiffAt_of_plane (by
        show ContDiffAt ℝ ∞ (fun v => SmoothDisc.val (windowChart c m a b d v).1) v
        rw [hv]; exact contDiff_windowPlane.contDiffAt)
  refine ⟨isOpenEmbedding_stripPoint_comp (isEmbedding_windowCoord hm hdet) hI
    ((isOpen_range_windowRamp hm).preimage continuous_fst) fun q _ => mem_range_windowCoord hdet,
    hsm, fun v => isPositiveFrame_bigon hsm v (D := fderiv ℝ (windowPlane c m a b d) v)
      (fun u => ?_) (cross_fderiv_windowPlane_pos hm hdet v)⟩
  have hd : DifferentiableAt ℝ (SmoothDisc.val ∘ fun v => (windowChart c m a b d v).1) v := by
    show DifferentiableAt ℝ (fun v => SmoothDisc.val (windowChart c m a b d v).1) v
    rw [hv]; exact contDiff_windowPlane.differentiable (by simp) v
  refine (DFunLike.congr_fun (mfderiv_of_plane (f := fun v => (windowChart c m a b d v).1) hd)
    u).trans ?_
  exact congrArg (chartJac (windowChart c m a b d v).1)
    (congrArg (fun f => fderiv ℝ f v u) hv)

/-- The window at the left edge, on the half plane. -/
def edgeChart (m b : ℝ) (w : EuclideanHalfSpace 2) : bigon.punctured := windowChart 0 m 0 0 b w.1

lemma windowCoord_edge_mem (hm : 48 ≤ m) {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    (windowCoord 0 m 0 0 b v).1 ∈ Icc (0 : ℝ) 1 := by
  simp only [windowCoord, zero_mul, add_zero, zero_add]
  have h0 : 0 ≤ wideRamp (v 0) := wideRamp_zero ▸ strictMono_wideRamp.monotone hv
  exact ⟨div_nonneg h0 (by linarith),
    (div_le_one (by linarith)).2 (by linarith [abs_lt.1 (abs_wideRamp_lt (v 0))])⟩

/-- A window at the left edge is a positive half plane chart. -/
lemma isPositiveHalfPlaneChart_edgeChart (hm : 48 ≤ m) (hb : 0 < b) :
    IsPositiveHalfPlaneChart bigon.puncturedOrientation (edgeChart m b) := by
  have hm' : 0 < m := by linarith
  have hdet : 0 < b - 0 * 0 := by simpa
  have hv : ∀ w : EuclideanHalfSpace 2,
      SmoothDisc.val (edgeChart m b w).1 = windowPlane 0 m 0 0 b w.1 := fun w =>
    val_stripPoint (windowCoord_edge_mem hm w.2) _
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (edgeChart m b) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_halfPlane contDiff_windowPlane hv)
  refine ⟨?_, hsm, fun w => ?_⟩
  swap
  · refine isPositiveFrame_bigon hsm w (D := fderiv ℝ (windowPlane 0 m 0 0 b) w.1) (fun u => ?_)
      (cross_fderiv_windowPlane_pos hm' hdet w.1)
    exact differential_halfPlane (f := fun w => ((edgeChart m b w).1 : SmoothDisc))
      contDiff_windowPlane hv w u
  have he : Topology.IsEmbedding fun w : EuclideanHalfSpace 2 => windowCoord 0 m 0 0 b w.1 :=
    (isEmbedding_windowCoord hm' hdet).comp Topology.IsEmbedding.subtypeVal
  refine isOpenEmbedding_stripPoint_comp he
    (fun w => windowCoord_edge_mem hm w.2)
    ((isOpen_range_windowRamp (c := 0) hm').preimage continuous_fst) fun q hq => ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
  · intro h
    obtain ⟨v, rfl⟩ := (mem_range_windowCoord (c := 0) hdet).2 h
    refine ⟨⟨v, ?_⟩, rfl⟩
    by_contra hn
    push Not at hn
    have h1 := strictMono_wideRamp hn
    rw [wideRamp_zero] at h1
    have h2 := hq.1
    simp only [windowCoord, zero_mul, add_zero, zero_add] at h2
    exact absurd (div_neg_of_neg_of_pos h1 hm') (not_lt.2 h2)

end Canon.Skein.Bigon

end
