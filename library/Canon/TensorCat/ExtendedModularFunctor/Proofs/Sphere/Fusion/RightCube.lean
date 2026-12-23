/-
The maps of the cube over the right ball in a fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.LeftCube
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Lens

/-!
# The right ball of a fusion in the cube

The disc about the place `1 / 4` is squashed, and the stretched collar over it is raised back
below the height one.  The cylinder over the ellipse is bent onto the part of the ball above the
seam, and its core is magnified below the height `237 / 400`.

## Main definitions

* `BordismPresentation.ModularFunctor.raiseCube δ`.
* `BordismPresentation.ModularFunctor.FusionShape.bend`, `FusionShape.rightFactor`,
  `FusionShape.aboveSeam`.

## Main results

* `BordismPresentation.ModularFunctor.FusionShape.image_bend`: the cylinder is bent onto the part
  above the seam.
-/

open scoped ContDiff Topology
open Set Filter Function RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- One near the place `1 / 4` of the row, zero beyond `1 / 8` from it and far from the plane. -/
def raiseWeight (p : ℝ × ℝ × ℝ) : ℝ :=
  8 / 7 * (1 - squashFactor (1 / 4) p.2.1) * FusionShape.rowWindow p.1

theorem raiseWeight_mem (p : ℝ × ℝ × ℝ) : raiseWeight p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := squashFactor_mem (1 / 4) p.2.1
  obtain ⟨k0, k1⟩ := FusionShape.rowWindow_mem p.1
  exact ⟨mul_nonneg (by linarith) k0, mul_le_one₀ (by linarith) k0 k1⟩

theorem raiseWeight_of_near {p : ℝ × ℝ × ℝ} (hy : |p.2.1 - 1 / 4| ≤ 1 / 16)
    (hx : |p.1 - 1 / 2| ≤ 1 / 6) : raiseWeight p = 1 := by
  rw [raiseWeight, squashFactor_of_near hy, FusionShape.rowWindow_of_near hx]
  norm_num

theorem raiseWeight_of_far {p : ℝ × ℝ × ℝ}
    (h : 1 / 8 ≤ |p.2.1 - 1 / 4| ∨ 1 / 4 ≤ |p.1 - 1 / 2|) : raiseWeight p = 0 := by
  rcases h with h | h
  · rw [raiseWeight, squashFactor_of_far h, sub_self, mul_zero, zero_mul]
  · rw [raiseWeight, FusionShape.rowWindow_of_far h, mul_zero]

theorem contDiff_raiseWeight : ContDiff ℝ ∞ raiseWeight :=
  (contDiff_const.mul (contDiff_const.sub
    ((contDiff_squashFactor _).comp contDiff_snd.fst))).mul
    (FusionShape.contDiff_rowWindow.comp contDiff_fst)

/-- The height after raising. -/
def raisedHeight (δ τ z : ℝ) : ℝ :=
  (1 - τ) * z + τ * raiseHeight (topShift δ z)

/-- **The squashing and raising** of the right ball. -/
def raiseCube (δ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((squashMap (1 / 4) p).1, p.2.1,
    raisedHeight δ (raiseWeight (squashMap (1 / 4) p)) p.2.2)

theorem continuous_raiseCube (δ : ℝ) : Continuous (raiseCube δ) := by
  have hs := continuous_squashMap (1 / 4)
  have hw := contDiff_raiseWeight.continuous.comp hs
  have hz : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
  exact (continuous_fst.comp hs).prodMk ((continuous_fst.comp continuous_snd).prodMk
    (((continuous_const.sub hw).mul hz).add (hw.mul (contDiff_raiseHeight.continuous.comp
      (contDiff_shiftUp.continuous.comp hz)))))

variable {δ : ℝ}

theorem strictMono_raisedHeight (hδ : 0 < δ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    StrictMono (raisedHeight δ τ) := by
  intro a b hab
  have hs := strictMono_raiseHeight (strictMono_topShift hδ hab)
  simp only [raisedHeight]
  rcases hτ.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_lt_mul_of_pos_left hs h, mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hτ.2)]

theorem raisedHeight_of_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (τ : ℝ) {z : ℝ} (hz : z ≤ 3 / 4) :
    raisedHeight δ τ z = z := by
  rw [raisedHeight, topShift_of_le hδ (by linarith), raiseHeight_of_le hz]
  ring

theorem raisedHeight_one (hδ : 0 < δ) (τ : ℝ) : raisedHeight δ τ 1 = 1 := by
  rw [raisedHeight, topShift_one hδ, raiseHeight_two]
  ring

theorem injective_raiseCube (hδ : 0 < δ) : Injective (raiseCube δ) := by
  intro p q h
  simp only [raiseCube, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  have e : ∀ p : ℝ × ℝ × ℝ, raiseWeight (squashMap (1 / 4) p) =
      8 / 7 * (1 - squashFactor (1 / 4) p.2.1) *
        FusionShape.rowWindow (squashMap (1 / 4) p).1 := fun _ => rfl
  rw [e, e, hy, hx] at hz
  have hz' : p.2.2 = q.2.2 :=
    (strictMono_raisedHeight hδ (e q ▸ raiseWeight_mem _)).injective hz
  exact (bijective_squashMap (1 / 4)).injective (Prod.ext hx (Prod.ext hy hz'))

/-- The slice of heights is kept. -/
theorem image_raiseCube (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : raiseCube δ '' cubeSlice = cubeSlice := by
  have h0 : ∀ τ, raisedHeight δ τ 0 = 0 := fun τ => raisedHeight_of_le hδ hδ' τ (by norm_num)
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    have hm := strictMono_raisedHeight hδ (raiseWeight_mem (squashMap (1 / 4) p))
    exact ⟨(h0 _).symm.trans_lt (hm hp.1), (hm.monotone hp.2).trans_eq (raisedHeight_one hδ _)⟩
  · obtain ⟨p₀, hp₀⟩ := (bijective_squashMap (1 / 4)).surjective q
    set τ := raiseWeight q with hτ
    have hc : Continuous (raisedHeight δ τ) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul
        (contDiff_raiseHeight.continuous.comp contDiff_shiftUp.continuous))
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show q.2.2 ∈ Icc _ _ from
        ⟨(h0 τ).trans_le hq.1.le, hq.2.trans_eq (raisedHeight_one hδ τ).symm⟩)
    have ht0 : 0 < t := ht.1.lt_of_ne fun h => by
      rw [← h, h0] at e
      linarith [hq.1]
    have hyz : p₀.2 = q.2 :=
      (show (squashMap (1 / 4) p₀).2 = p₀.2 from rfl).symm.trans (congrArg Prod.snd hp₀)
    have hy : p₀.2.1 = q.2.1 := congrArg Prod.fst hyz
    refine ⟨(p₀.1, p₀.2.1, t), ⟨ht0, ht.2⟩, ?_⟩
    have hx : (squashMap (1 / 4) (p₀.1, p₀.2.1, t)).1 = q.1 :=
      (show (squashMap (1 / 4) (p₀.1, p₀.2.1, t)).1 = (squashMap (1 / 4) p₀).1 from rfl).trans
        (congrArg Prod.fst hp₀)
    have hw : raiseWeight (squashMap (1 / 4) (p₀.1, p₀.2.1, t)) = τ := by
      simp only [hτ, raiseWeight, hx,
        show (squashMap (1 / 4) (p₀.1, p₀.2.1, t)).2.1 = q.2.1 from hy]
    refine Prod.ext hx (Prod.ext hy ?_)
    show raisedHeight δ (raiseWeight (squashMap (1 / 4) (p₀.1, p₀.2.1, t))) t = q.2.2
    rw [hw, e]

theorem raiseCube_of_far {p : ℝ × ℝ × ℝ}
    (h : 1 / 8 ≤ |p.2.1 - 1 / 4| ∨ 2 ≤ |p.1 - 1 / 2|) : raiseCube δ p = p := by
  have hw : raiseWeight (squashMap (1 / 4) p) = 0 :=
    raiseWeight_of_far (h.imp_right fun h => by
      rw [squashMap_of_far (Or.inr h)]
      linarith)
  rw [raiseCube, hw, squashMap_of_far h]
  simp [raisedHeight]

theorem raiseCube_of_outside {p : ℝ × ℝ × ℝ} (h : 3 ≤ |p.1 - 1 / 2| + |p.2.1 - 1 / 2|) :
    raiseCube δ p = p := by
  refine raiseCube_of_far ?_
  rcases le_or_gt 2 |p.1 - 1 / 2| with hx | hx
  · exact Or.inr hx
  · refine Or.inl ?_
    have : |p.2.1 - 1 / 2| ≤ |p.2.1 - 1 / 4| + 1 / 4 := by
      refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans_eq
        (congrArg _ (show |(-(1 / 4) : ℝ)| = 1 / 4 by norm_num)))
      ring
    linarith

/-- Low down only the squashing is left. -/
theorem raiseCube_of_low (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 3 / 4) :
    raiseCube δ p = squashMap (1 / 4) p := by
  simp only [raiseCube, raisedHeight_of_le hδ hδ' _ h]
  rfl

/-- Near the line over the place `1 / 4` the map is linear across and the profile along. -/
theorem raiseCube_core {p : ℝ × ℝ × ℝ} (hy : |p.2.1 - 1 / 4| ≤ 1 / 16)
    (hx : |p.1 - 1 / 2| ≤ 1) :
    raiseCube δ p = (1 / 2 + (p.1 - 1 / 2) / 8, p.2.1, raiseHeight (topShift δ p.2.2)) := by
  have hs : squashMap (1 / 4) p = (1 / 2 + (p.1 - 1 / 2) / 8, p.2) := by
    rw [squashMap_of_abs_le hx, squashFactor_of_near hy]
    ring_nf
  have hw : raiseWeight (squashMap (1 / 4) p) = 1 := by
    refine raiseWeight_of_near (by rw [hs]; exact hy) ?_
    rw [hs]
    show |1 / 2 + (p.1 - 1 / 2) / 8 - 1 / 2| ≤ 1 / 6
    rw [add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
    linarith
  rw [raiseCube, hw, hs]
  simp [raisedHeight]

theorem raiseCube_side (p : ℝ × ℝ × ℝ) :
    ∃ k > (0 : ℝ), (raiseCube δ p).1 - 1 / 2 = k * (p.1 - 1 / 2) :=
  squashMap_side (1 / 4) p

namespace FusionShape

variable (σ : FusionShape)

/-- The part of the cube above the seam. -/
def aboveSeam : Set (ℝ × ℝ × ℝ) :=
  {p | ‖σ.ell p‖ ≤ 1 ∧ σ.seamGraph ‖σ.ell p‖ ≤ p.2.2 ∧ p.2.2 ≤ 1}

/-- The radial factor of the bend. -/
def bendScale (p : ℝ × ℝ × ℝ) : ℝ :=
  1 - (1 - σ.core) / 2 * σ.rim ‖σ.ell p‖ * ((p.2.2 - 37 / 64) * (64 / 27)) /
    max ‖σ.ell p‖ σ.core

/-- **The bend** of the cylinder: the bottom to the seam, the side to the top. -/
def bend (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  σ.ellPoint (σ.bendScale p • σ.ell p) (p.2.2 + σ.rim ‖σ.ell p‖ * (1 - p.2.2))

theorem continuous_bend : Continuous σ.bend := by
  have hn := σ.continuous_ell.norm
  have hr := σ.continuous_rim.comp hn
  have hz : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
  exact σ.contDiff_ellPoint.continuous.comp (((continuous_const.sub
    ((((continuous_const.mul hr).mul ((hz.sub continuous_const).mul continuous_const))).div
      (hn.max continuous_const) fun p => (lt_max_of_lt_right σ.core_pos).ne')).smul
        σ.continuous_ell).prodMk (hz.add (hr.mul (continuous_const.sub hz))))

theorem bend_of_core {p : ℝ × ℝ × ℝ} (h : ‖σ.ell p‖ ≤ σ.core) : σ.bend p = p := by
  rw [bend, bendScale, σ.rim_of_le h]
  simp

theorem bendScale_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ σ.seamCylinder) : 0 < σ.bendScale p := by
  obtain ⟨hc, hc'⟩ := σ.core_mem
  obtain ⟨h0, h1⟩ := σ.rim_mem ‖σ.ell p‖
  obtain ⟨-, hz, hz'⟩ := hp
  have hm : 0 < max ‖σ.ell p‖ σ.core := lt_max_of_lt_right σ.core_pos
  have hb : (1 - σ.core) / 2 * σ.rim ‖σ.ell p‖ * ((p.2.2 - 37 / 64) * (64 / 27)) ≤
      (1 - σ.core) / 2 :=
    (mul_le_of_le_one_right (mul_nonneg (by linarith) h0) (by linarith)).trans
      (mul_le_of_le_one_right (by linarith) h1)
  rw [bendScale, sub_pos, div_lt_one hm]
  linarith [le_max_right ‖σ.ell p‖ σ.core]

/-- The bend in the coordinates weight and height. -/
theorem bend_coords {p : ℝ × ℝ × ℝ} (hp : p ∈ σ.seamCylinder) (hr : σ.core ≤ ‖σ.ell p‖) :
    ‖σ.ell (σ.bend p)‖ = σ.core + (1 - σ.core) * σ.rim ‖σ.ell p‖ *
        (1 - (p.2.2 - 37 / 64) * (64 / 27) / 2) ∧
      ‖σ.ell p‖ = σ.core + (1 - σ.core) * σ.rim ‖σ.ell p‖ ∧
        (σ.bend p).2.2 = 37 / 64 + 27 / 64 * (σ.rim ‖σ.ell p‖ +
          (1 - σ.rim ‖σ.ell p‖) * ((p.2.2 - 37 / 64) * (64 / 27))) := by
  have hr' : σ.rim ‖σ.ell p‖ = (‖σ.ell p‖ - σ.core) / (1 - σ.core) := by
    have hd := sub_pos.2 σ.core_mem.2
    rw [rim, max_eq_right (div_nonneg (sub_nonneg.2 hr) hd.le), min_eq_right]
    rw [div_le_one hd]
    linarith [hp.1]
  have hd : (1 - σ.core) ≠ 0 := (sub_pos.2 σ.core_mem.2).ne'
  have h2 : ‖σ.ell p‖ = σ.core + (1 - σ.core) * σ.rim ‖σ.ell p‖ := by
    rw [hr', mul_div_cancel₀ _ hd]
    ring
  refine ⟨?_, h2, ?_⟩
  · rw [bend, σ.ell_ellPoint, norm_smul, Real.norm_of_nonneg (σ.bendScale_pos hp).le, bendScale,
      max_eq_left hr, sub_mul, div_mul_cancel₀ _ (σ.core_pos.trans_le hr).ne', one_mul]
    linear_combination h2
  · show p.2.2 + _ = _
    ring

theorem norm_ell_bend_le_core_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ σ.seamCylinder) :
    ‖σ.ell (σ.bend p)‖ ≤ σ.core ↔ ‖σ.ell p‖ ≤ σ.core := by
  refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => by rwa [σ.bend_of_core h]⟩
  obtain ⟨e1, e2, -⟩ := σ.bend_coords hp hlt.le
  have hd := sub_pos.2 σ.core_mem.2
  have ha : 0 < σ.rim ‖σ.ell p‖ := by
    by_contra h0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (not_lt.1 h0)]
  have hb : (0 : ℝ) < 1 - (p.2.2 - 37 / 64) * (64 / 27) / 2 := by linarith [hp.2.2]
  linarith [mul_pos (mul_pos hd ha) hb]

theorem injOn_bend : InjOn σ.bend σ.seamCylinder := by
  intro p hp q hq h
  have hd := sub_pos.2 σ.core_mem.2
  have hiff := (σ.norm_ell_bend_le_core_iff hp).symm.trans
    (h.symm ▸ σ.norm_ell_bend_le_core_iff hq)
  by_cases hc : ‖σ.ell p‖ ≤ σ.core
  · rw [σ.bend_of_core hc, σ.bend_of_core (hiff.1 hc)] at h
    exact h
  have hc' : σ.core ≤ ‖σ.ell q‖ := le_of_not_ge fun h' => hc (hiff.2 h')
  obtain ⟨e1, e2, e3⟩ := σ.bend_coords hp (le_of_not_ge hc)
  obtain ⟨f1, f2, f3⟩ := σ.bend_coords hq hc'
  rw [h] at e1 e3
  set a := σ.rim ‖σ.ell p‖
  set a' := σ.rim ‖σ.ell q‖
  set b := (p.2.2 - 37 / 64) * (64 / 27) with hb
  set b' := (q.2.2 - 37 / 64) * (64 / 27) with hb'
  have hB : a * (1 - b / 2) = a' * (1 - b' / 2) :=
    mul_left_cancel₀ hd.ne' (by linarith [e1.symm.trans f1])
  have hZ : a + (1 - a) * b = a' + (1 - a') * b' := by linarith [e3.symm.trans f3]
  obtain ⟨ha0, ha1⟩ := σ.rim_mem ‖σ.ell p‖
  obtain ⟨ha0', ha1'⟩ := σ.rim_mem ‖σ.ell q‖
  have hb0 : 0 ≤ b := mul_nonneg (sub_nonneg.2 hp.2.1) (by norm_num)
  have hb1 : b ≤ 1 := by rw [hb]; linarith [hp.2.2]
  have hb0' : 0 ≤ b' := mul_nonneg (sub_nonneg.2 hq.2.1) (by norm_num)
  have hb1' : b' ≤ 1 := by rw [hb']; linarith [hq.2.2]
  have hab : a = a' ∧ b = b' := by
    have hapos : 0 < a := by
      refine (show (0 : ℝ) ≤ a from ha0).lt_of_ne fun h0 => hc (e2.trans_le ?_)
      rw [← h0, mul_zero, add_zero]
    have hapos' : 0 < a' := by
      refine (show (0 : ℝ) ≤ a' from ha0').lt_of_ne fun h0 => ?_
      rw [← h0, zero_mul] at hB
      linarith [mul_pos hapos (show (0 : ℝ) < 1 - b / 2 by linarith)]
    have key : (a - a') * (2 * (a * (1 - b / 2)) - a * a') = 0 := by
      linear_combination (a * a') * hZ + 2 * a * (1 - a') * hB
    rcases mul_eq_zero.1 key with h0 | h0
    · rw [← sub_eq_zero.1 h0] at hB
      exact ⟨sub_eq_zero.1 h0, by linarith [mul_left_cancel₀ hapos.ne' hB]⟩
    · have e4 : 2 - b = a' := mul_left_cancel₀ hapos.ne' (by linear_combination h0)
      have e5 : 2 - b' = a := mul_left_cancel₀ hapos'.ne' (by linear_combination h0 - 2 * hB)
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hA, hBB⟩ := hab
  have hz : p.2.2 = q.2.2 := by
    rw [hb, hb'] at hBB
    linarith
  have hn : ‖σ.ell p‖ = ‖σ.ell q‖ := e2.trans (hA ▸ f2.symm)
  have hs : σ.bendScale p = σ.bendScale q := by simp only [bendScale, hn, hz]
  have he := congrArg σ.ell h
  rw [bend, bend, σ.ell_ellPoint, σ.ell_ellPoint, hs] at he
  have he' := smul_right_injective ℂ (σ.bendScale_pos hq).ne' he
  rw [← σ.ellPoint_ell p, ← σ.ellPoint_ell q, he', hz]

/-- **The bend** takes the cylinder onto the part above the seam. -/
theorem image_bend : σ.bend '' σ.seamCylinder = σ.aboveSeam := by
  have hd := sub_pos.2 σ.core_mem.2
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hc : ‖σ.ell p‖ ≤ σ.core
    · rw [σ.bend_of_core hc]
      exact ⟨hp.1, by rw [seamGraph, σ.rim_of_le hc]; linarith [hp.2.1], hp.2.2⟩
    obtain ⟨e1, e2, e3⟩ := σ.bend_coords hp (le_of_not_ge hc)
    obtain ⟨ha0, ha1⟩ := σ.rim_mem ‖σ.ell p‖
    set a := σ.rim ‖σ.ell p‖
    set b := (p.2.2 - 37 / 64) * (64 / 27) with hb
    have hb0 : 0 ≤ b := mul_nonneg (sub_nonneg.2 hp.2.1) (by norm_num)
    have hb1 : b ≤ 1 := by rw [hb]; linarith [hp.2.2]
    have hA : σ.rim ‖σ.ell (σ.bend p)‖ = a * (1 - b / 2) := by
      rw [e1, rim, add_sub_cancel_left, mul_assoc, mul_div_cancel_left₀ _ hd.ne',
        max_eq_right (mul_nonneg ha0 (by linarith)), min_eq_right]
      exact mul_le_one₀ ha1 (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      nlinarith [mul_le_one₀ ha1 (show (0 : ℝ) ≤ 1 - b / 2 by linarith) (by linarith)]
    · rw [seamGraph, hA, e3]
      nlinarith [mul_nonneg (sub_nonneg.2 ha1) hb0, mul_nonneg ha0 hb0]
    · rw [e3]
      nlinarith [mul_le_of_le_one_right (sub_nonneg.2 ha1) hb1]
  · obtain ⟨hn, hlo, hhi⟩ := hq
    by_cases hc : ‖σ.ell q‖ ≤ σ.core
    · refine ⟨q, ⟨hn, ?_, hhi⟩, σ.bend_of_core hc⟩
      rw [seamGraph, σ.rim_of_le hc] at hlo
      linarith
    have hr : σ.core < ‖σ.ell q‖ := not_le.1 hc
    set P := (‖σ.ell q‖ - σ.core) / (1 - σ.core) with hP
    have hP0 : 0 < P := div_pos (sub_pos.2 hr) hd
    have hP1 : P ≤ 1 := (div_le_one hd).2 (by linarith)
    have hrim : σ.rim ‖σ.ell q‖ = P := by rw [rim, max_eq_right hP0.le, min_eq_right hP1]
    set Q := (q.2.2 - 37 / 64) * (64 / 27) with hQ
    rw [seamGraph, hrim] at hlo
    have hPQ : P ≤ Q := by rw [hQ]; linarith
    have hQ1 : Q ≤ 1 := by rw [hQ]; linarith
    -- the weight
    obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ := intermediate_value_Icc (show P ≤ min (2 * P) 1 from
        le_min (by linarith) hP1)
      (show ContinuousOn (fun a => 2 - a + 2 * P - 2 * P / a) (Icc P (min (2 * P) 1)) from
        ((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub
          (continuousOn_const.div continuousOn_id fun x hx => (hP0.trans_le hx.1).ne'))
      (show Q ∈ Icc _ _ by
        refine ⟨?_, hQ1.trans ?_⟩
        · show 2 - P + 2 * P - 2 * P / P ≤ Q
          rw [mul_div_assoc, div_self hP0.ne']
          linarith
        · rcases le_total (2 * P) 1 with h | h
          · rw [min_eq_left h, div_self (by linarith)]
            linarith
          · rw [min_eq_right h, div_one]
            linarith)
    have hapos : 0 < a := hP0.trans_le ha0
    have ha2 : a ≤ 2 * P := ha1.trans (min_le_left _ _)
    have ha1' : a ≤ 1 := ha1.trans (min_le_right _ _)
    set b := 2 * (1 - P / a) with hb
    have hb0 : 0 ≤ b := mul_nonneg two_pos.le (sub_nonneg.2 ((div_le_one hapos).2 ha0))
    have hb1 : b ≤ 1 := by
      have : 1 / 2 ≤ P / a := by
        rw [le_div_iff₀ hapos]
        linarith
      linarith
    set R := σ.core + (1 - σ.core) * a with hR
    have hR0 : 0 < ‖σ.ell q‖ := σ.core_pos.trans hr
    set p := σ.ellPoint ((R / ‖σ.ell q‖) • σ.ell q) (37 / 64 + 27 / 64 * b) with hpdef
    have hRr : σ.core ≤ R := le_add_of_nonneg_right (mul_nonneg hd.le hapos.le)
    have hR1 : R ≤ 1 := by rw [hR]; linarith [mul_le_of_le_one_right hd.le ha1']
    have hnp : ‖σ.ell p‖ = R := by
      rw [hpdef, σ.ell_ellPoint, norm_smul,
        Real.norm_of_nonneg (div_nonneg (σ.core_pos.trans_le hRr).le hR0.le),
        div_mul_cancel₀ _ hR0.ne']
    have hp : p ∈ σ.seamCylinder :=
      ⟨hnp.trans_le hR1, show _ ≤ 37 / 64 + 27 / 64 * b by linarith,
        show 37 / 64 + 27 / 64 * b ≤ 1 by linarith⟩
    obtain ⟨e1, e2, e3⟩ := σ.bend_coords hp (hnp ▸ hRr)
    have hA : σ.rim ‖σ.ell p‖ = a := mul_left_cancel₀ hd.ne' (by linarith [hnp, hR])
    have hbz : (p.2.2 - 37 / 64) * (64 / 27) = b := by
      show (37 / 64 + 27 / 64 * b - 37 / 64) * (64 / 27) = b
      ring
    rw [hA, hbz] at e1 e3
    have hPa : a * (1 - b / 2) = P := by
      rw [hb]
      field_simp
      ring
    have hn1 : ‖σ.ell (σ.bend p)‖ = ‖σ.ell q‖ := by
      rw [e1, mul_assoc, hPa, hP, mul_div_cancel₀ _ hd.ne']
      ring
    have hz : (σ.bend p).2.2 = q.2.2 := by
      have : a + (1 - a) * b = Q := by
        rw [← ha, hb]
        field_simp
        ring
      rw [e3, this, hQ]
      ring
    refine ⟨p, hp, ?_⟩
    rw [← σ.ellPoint_ell q, ← σ.ellPoint_ell (σ.bend p), hz]
    congr 1
    rw [bend, σ.ell_ellPoint, hpdef, σ.ell_ellPoint, smul_smul, ← hpdef]
    have hn2 := hn1
    rw [bend, σ.ell_ellPoint, norm_smul, Real.norm_of_nonneg (σ.bendScale_pos hp).le, hnp] at hn2
    rw [show σ.bendScale p * (R / ‖σ.ell q‖) = 1 by
      rw [← mul_div_assoc, hn2, div_self hR0.ne'], one_smul]

theorem bend_bottom (w : ℂ) :
    σ.bend (σ.ellPoint w (37 / 64)) = σ.ellPoint w (σ.seamGraph ‖w‖) := by
  have hz : (σ.ellPoint w (37 / 64)).2.2 = 37 / 64 := rfl
  rw [bend, bendScale, σ.ell_ellPoint, hz, seamGraph]
  norm_num
  ring_nf

/-- The bend keeps the sides of the plane of the row. -/
theorem bend_side {p : ℝ × ℝ × ℝ} (hp : p ∈ σ.seamCylinder) :
    ∃ k > (0 : ℝ), (σ.bend p).1 - 1 / 2 = k * (p.1 - 1 / 2) :=
  ⟨_, σ.bendScale_pos hp, by
    simp [bend, ellPoint, ell]
    ring⟩

/-- The factor of magnification over the right ball. -/
def rightFactor (z : ℝ) : ℝ :=
  1 + (8 / σ.wE - 1) * (1 - smoothStep (117 / 200) (237 / 400) z)

theorem rightFactor_mem (z : ℝ) : σ.rightFactor z ∈ Icc (1 : ℝ) (8 / σ.wE) := by
  have h0 := smoothStep_nonneg (117 / 200) (237 / 400) z
  have h1 := smoothStep_le_one (117 / 200) (237 / 400) z
  have := σ.one_le_eight_div
  constructor <;> simp only [rightFactor] <;> nlinarith

theorem rightFactor_of_le {z : ℝ} (h : z ≤ 117 / 200) : σ.rightFactor z = 8 / σ.wE := by
  rw [rightFactor, smoothStep_of_le (by norm_num) h]
  ring

theorem rightFactor_of_ge {z : ℝ} (h : 237 / 400 ≤ z) : σ.rightFactor z = 1 := by
  rw [rightFactor, smoothStep_of_ge (by norm_num) h]
  ring

theorem contDiff_rightFactor : ContDiff ℝ ∞ σ.rightFactor :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep _ _)))

/-- Magnifying keeps the part above the seam. -/
theorem image_magnify_aboveSeam :
    σ.magnify σ.rightFactor '' σ.aboveSeam = σ.aboveSeam := by
  have h1 : ∀ p, ‖σ.ell (σ.magnify σ.rightFactor p)‖ ≤ 1 ↔ ‖σ.ell p‖ ≤ 1 := fun p => by
    by_cases hc : ‖σ.ell p‖ ≤ σ.core
    · exact iff_of_true (((σ.norm_ell_magnify_le_iff σ.rightFactor_mem p).2 hc).trans
        σ.core_mem.2.le) (hc.trans σ.core_mem.2.le)
    · rw [σ.magnify_of_ge (le_of_not_ge hc)]
  have h2 : ∀ p, σ.magnify σ.rightFactor p ∈ σ.aboveSeam ↔ p ∈ σ.aboveSeam := fun p => by
    simp only [aboveSeam, mem_ofPred_eq, h1, seamGraph, σ.rim_ell_magnify σ.rightFactor_mem,
      magnify_height]
  refine Subset.antisymm (image_subset_iff.2 fun p hp => (h2 p).2 hp) fun q hq => ?_
  obtain ⟨p, rfl⟩ := (σ.bijective_magnify σ.rightFactor_mem).surjective q
  exact ⟨p, (h2 p).1 hq, rfl⟩

end FusionShape

end BordismPresentation.ModularFunctor

end
