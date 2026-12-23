import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.PillowChart
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Surround

/-!
# Cuts of the marked half plane

In the coordinates in which the three punctures are level, the plane less a ray from one of them
is a disc with two punctures. The ray from the middle puncture is vertical and those from the
outer ones are horizontal. One more disc, seen after an inversion, has the edge of the half plane
and the left puncture as its punctures.

## Main definitions

* `Canon.Skein.FourPuncturedSphere.Sees`: a function vanishes at most at one puncture.
* `Canon.Skein.FourPuncturedSphere.middleChart`, `Canon.Skein.FourPuncturedSphere.sideChart`,
  `Canon.Skein.FourPuncturedSphere.outerChart`: the cuts.

## Main results

* `Canon.Skein.FourPuncturedSphere.isCutChart_middleChart`
* `Canon.Skein.FourPuncturedSphere.isCutChart_sideChart`
* `Canon.Skein.FourPuncturedSphere.isCutChart_outerChart`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.FourPuncturedSphere

open Canon.PlatModel

/-- A function on the half plane is continuous and vanishes at no point but the puncture. -/
def Sees (i : Fin 3) (f : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, -(3 / 2) < p.1 - p.2 → ContinuousAt f p ∧ (f p = 0 → p = puncture i)

/-- The offset from a puncture, with the real part upwards. -/
def offset (i : Fin 3) (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (p.2 - (puncture i).2, p.1 - (puncture i).1)

/-- The offset from a puncture in the level coordinates. -/
def levelOffset (i : Fin 3) (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm ((levelCoord p).1 - ((i : ℝ) - 1), (levelCoord p).2)

lemma offset_re (i : Fin 3) (p : ℝ × ℝ) : (offset i p).re = p.2 - (puncture i).2 := by
  simp [offset, Complex.equivRealProdCLM_symm_apply]

lemma offset_im (i : Fin 3) (p : ℝ × ℝ) : (offset i p).im = p.1 - (puncture i).1 := by
  simp [offset, Complex.equivRealProdCLM_symm_apply]

lemma levelOffset_re (i : Fin 3) (p : ℝ × ℝ) :
    (levelOffset i p).re = (levelCoord p).1 - ((i : ℝ) - 1) := by
  simp [levelOffset, Complex.equivRealProdCLM_symm_apply]

lemma levelOffset_im (i : Fin 3) (p : ℝ × ℝ) : (levelOffset i p).im = (levelCoord p).2 := by
  simp [levelOffset, Complex.equivRealProdCLM_symm_apply]

lemma continuousAt_levelCoord {p : ℝ × ℝ} (hp : -(3 / 2) < p.1 - p.2) :
    ContinuousAt levelCoord p := by
  unfold levelCoord halfPlaneCoord
  have : 2 / 7 * (p.1 - p.2 + 3 / 2) ≠ 0 := by linarith
  fun_prop (disch := exact this)

lemma levelCoord_eq_puncture {p : ℝ × ℝ} (hp : -(3 / 2) < p.1 - p.2) {i : Fin 3}
    (h : levelCoord p = levelCoord (puncture i)) : p = puncture i := by
  have hi : -(3 / 2) < (puncture i).1 - (puncture i).2 := by
    fin_cases i <;> norm_num [puncture]
  rw [← levelPoint_coord hp, h, levelPoint_coord hi]

lemma sees_offset (i : Fin 3) : Sees i (offset i) := fun p _ =>
  ⟨by unfold offset; fun_prop, fun h => Prod.ext
    (sub_eq_zero.1 ((offset_im i p).symm.trans (by rw [h, Complex.zero_im])))
    (sub_eq_zero.1 ((offset_re i p).symm.trans (by rw [h, Complex.zero_re])))⟩

lemma sees_levelOffset (i : Fin 3) : Sees i (levelOffset i) := fun p hp => by
  refine ⟨?_, fun h => levelCoord_eq_puncture hp ?_⟩
  · have := continuousAt_levelCoord hp
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((this.fst.sub continuousAt_const).prodMk this.snd)
  · rw [levelCoord_puncture]
    exact Prod.ext (sub_eq_zero.1 ((levelOffset_re i p).symm.trans (by rw [h, Complex.zero_re])))
      ((levelOffset_im i p).symm.trans (by rw [h, Complex.zero_im]))

/-- Composed with the inverse of a half twist, a function sees the twisted puncture. -/
lemma Sees.comp_twist {i : Fin 3} {f : ℝ × ℝ → ℂ} (h : Sees i f) (v : Fin 2) {k : ℤ}
    (hk : k = 1 ∨ k = -1) : Sees (swapped v i) fun p => f (planeTwist (centre v) (-k) p) := by
  intro p hp
  have hm : -(3 / 2) < (planeTwist (centre v) (-k) p).1 - (planeTwist (centre v) (-k) p).2 := by
    by_cases hj : ∃ j, p = puncture j
    · obtain ⟨j, rfl⟩ := hj
      obtain ⟨l, hl⟩ := exists_puncture_eq v (-k) j
      rw [hl]
      fin_cases l <;> norm_num [puncture]
    · exact (mem_markedPlane.1 (planeTwist_mem v (-k)
        (mem_markedPlane.2 ⟨hp, fun j e => hj ⟨j, e⟩⟩))).1
  obtain ⟨hc, h0⟩ := h _ hm
  refine ⟨hc.comp (f := fun p => planeTwist (centre v) (-k) p)
    (planeTwist (centre v) (-k)).continuous.continuousAt, fun e => ?_⟩
  rw [← planeTwist_puncture v hk i, ← h0 e, planeTwist_planeTwist, add_neg_cancel]
  exact (twistFun_zero _ _).symm

/-- The square of the upper half plane, its height given by a logarithm. -/
def halfSquare (q : ℝ × ℝ) : ℝ × ℝ := (q.1 ^ 2 - exp q.2 ^ 2, 2 * q.1 * exp q.2)

lemma halfSquare_injective : Injective halfSquare := fun q q' h => by
  simp only [halfSquare, Prod.mk.injEq] at h
  have e : (q.1 ^ 2 + exp q.2 ^ 2) ^ 2 = (q'.1 ^ 2 + exp q'.2 ^ 2) ^ 2 := by
    linear_combination (q.1 ^ 2 - exp q.2 ^ 2 + (q'.1 ^ 2 - exp q'.2 ^ 2)) * h.1 +
      (2 * q.1 * exp q.2 + 2 * q'.1 * exp q'.2) * h.2
  rw [sq_eq_sq₀ (by positivity) (by positivity)] at e
  have e2 : exp q.2 = exp q'.2 :=
    (sq_eq_sq₀ (exp_pos _).le (exp_pos _).le).1 (by linarith [h.1])
  refine Prod.ext ?_ (exp_injective e2)
  rw [e2] at h
  exact mul_right_cancel₀ (exp_pos q'.2).ne' (by linarith [h.2])

lemma range_halfSquare : range halfSquare = {z | z.2 = 0 ∧ 0 ≤ z.1}ᶜ := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨q, rfl⟩ ⟨h, h'⟩
    simp only [halfSquare] at h h'
    have : q.1 = 0 := by simpa [(exp_pos q.2).ne'] using h
    rw [this] at h'
    nlinarith [exp_pos q.2]
  set m := √(z.1 ^ 2 + z.2 ^ 2) with hm
  have hmz : z.1 < m := by
    by_contra! h
    have h0 : 0 ≤ z.1 := (Real.sqrt_nonneg _).trans h
    have : m ^ 2 ≤ z.1 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [hm, Real.sq_sqrt (by positivity)] at this
    exact hz ⟨pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)), h0⟩
  have hpos : 0 < √((m - z.1) / 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨(z.2 / (2 * √((m - z.1) / 2)), log √((m - z.1) / 2)), ?_⟩
  simp only [halfSquare, exp_log hpos]
  refine Prod.ext ?_ (by field_simp)
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  have hm2 : m ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
  have : m - z.1 ≠ 0 := by linarith
  field_simp
  linear_combination -hm2

lemma exists_hasFDerivAt_halfSquare (q : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt halfSquare L q ∧ Injective L := by
  set d₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  set d₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ : HasFDerivAt (fun u : ℝ × ℝ => u.1) d₁ q := hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun u : ℝ × ℝ => exp u.2) (exp q.2 • d₂) q := hasFDerivAt_snd.exp
  have h : HasFDerivAt halfSquare _ q :=
    (((h₁.fun_mul h₁).fun_sub (h₂.fun_mul h₂)).prodMk
      ((h₁.const_mul 2).fun_mul h₂)).congr_of_eventuallyEq
        (.of_forall fun u => by simp [halfSquare, sq])
  refine ⟨_, h, ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  simp [d₁, d₂, Prod.ext_iff] at hw
  obtain ⟨e₁, e₂⟩ := hw
  have he := exp_pos q.2
  have e₂' : w.1 = -(q.1 * w.2) := mul_left_cancel₀ he.ne' (by linarith)
  rw [e₂'] at e₁
  have : (q.1 ^ 2 + exp q.2 ^ 2) * w.2 = 0 := by linarith
  have hw₂ : w.2 = 0 := (mul_eq_zero.1 this).resolve_left (by positivity)
  exact Prod.ext (by simp [e₂', hw₂]) hw₂

lemma contDiff_halfSquare : ContDiff ℝ ∞ halfSquare := by
  unfold halfSquare; fun_prop

/-- An embedding of the plane onto the complement of a slit, with the images of `(-1, 0)` and
`(1, 0)`. -/
structure IsSlitMap (μ : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)) (l r : ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ μ
  injective : Injective μ
  immersion : ∀ u, Injective (fderiv ℝ μ u)
  range_eq : range μ = Sᶜ
  left : μ (-1, 0) = l
  right : μ (1, 0) = r

/-- The plane onto the complement of a vertical ray from the origin. -/
def middleMap (σ ε : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (σ * ((halfSquare u).2 / 2), ε * ((halfSquare u).1 / 2))

/-- The plane onto the complement of a horizontal ray from `(s, 0)`. -/
def sideMap (s : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (s * (1 + (halfSquare (u.2, log 2 / 4 * (u.1 + 1))).1),
    (halfSquare (u.2, log 2 / 4 * (u.1 + 1))).2)

theorem isSlitMap_middleMap {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) :
    IsSlitMap (middleMap σ ε) {w | w.1 = 0 ∧ 0 ≤ ε * w.2} (-σ, 0) (σ, 0) := by
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hε' : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ'
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε'
  refine ⟨?_, fun u v h => halfSquare_injective ?_, fun u => ?_, ?_, ?_, ?_⟩
  · have := contDiff_halfSquare
    unfold middleMap
    fun_prop
  · simp [middleMap, hσ0, hε0] at h
    exact Prod.ext h.2 h.1
  · obtain ⟨L, hL, hinj⟩ := exists_hasFDerivAt_halfSquare u
    let M : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((σ / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((ε / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h : HasFDerivAt (middleMap σ ε) (M.comp L) u :=
      (M.hasFDerivAt.comp u hL).congr_of_eventuallyEq
        (.of_forall fun w => by simp [middleMap, M]; constructor <;> ring)
    rw [h.fderiv]
    refine Injective.comp (g := M) ((injective_iff_map_eq_zero _).2 fun w hw => ?_) hinj
    simp [M, hσ0, hε0] at hw
    exact Prod.ext hw.2 hw.1
  · rw [show middleMap σ ε = (fun z : ℝ × ℝ => (σ * (z.2 / 2), ε * (z.1 / 2))) ∘ halfSquare from
      rfl, range_comp, range_halfSquare]
    refine Subset.antisymm ?_ fun w hw => ⟨(2 * ε * w.2, 2 * σ * w.1), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ ⟨a, b⟩
      refine hz ⟨by simpa [hσ0] using a, ?_⟩
      have : ε * (ε * (z.1 / 2)) = z.1 / 2 := by rw [← mul_assoc, hε', one_mul]
      linarith
    · exact fun ⟨a, b⟩ => hw ⟨by simpa [hσ0] using a, by linarith⟩
    · refine Prod.ext ?_ ?_
      · linear_combination w.1 * hσ'
      · linear_combination w.2 * hε'
  all_goals simp [middleMap, halfSquare]

theorem isSlitMap_sideMap {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsSlitMap (sideMap s) {w | w.2 = 0 ∧ 1 ≤ s * w.1} 0 (-s, 0) := by
  have hs' : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hs'
  have hk : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have he : exp (log 2 / 4 * 2) ^ 2 = 2 := by
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (log 2 / 4 * 2) = log 2 by push_cast; ring,
      exp_log two_pos]
  set N : ℝ × ℝ → ℝ × ℝ := fun u => (u.2, log 2 / 4 * (u.1 + 1)) with hN
  refine ⟨?_, fun u v h => ?_, fun u => ?_, ?_, ?_, ?_⟩
  · have := contDiff_halfSquare
    unfold sideMap
    fun_prop
  · simp only [sideMap, Prod.mk.injEq] at h
    obtain ⟨a, b⟩ := Prod.mk.injEq .. ▸
      (halfSquare_injective (Prod.ext (by simpa [hs0] using h.1) h.2) : N u = N v)
    exact Prod.ext (by simpa [hk] using b) a
  · obtain ⟨L, hL, hinj⟩ := exists_hasFDerivAt_halfSquare (N u)
    let M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    let K : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((log 2 / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hNd : HasFDerivAt N K u := (K.hasFDerivAt.add_const (0, log 2 / 4)).congr_of_eventuallyEq
      (.of_forall fun w => by simp [N, K]; ring)
    have h : HasFDerivAt (sideMap s) (M.comp (L.comp K)) u :=
      ((M.hasFDerivAt.comp u (hL.comp u hNd)).add_const (s, 0)).congr_of_eventuallyEq
        (.of_forall fun w => by simp [sideMap, M, N]; ring)
    rw [h.fderiv]
    refine Injective.comp (g := M) ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
      (hinj.comp ((injective_iff_map_eq_zero _).2 fun w hw => ?_))
    · simp [M, hs0] at hw
      exact Prod.ext hw.1 hw.2
    · simp [K, hk] at hw
      exact Prod.ext hw.2 hw.1
  · have hsurj : Surjective N := fun q =>
      ⟨(q.2 / (log 2 / 4) - 1, q.1), Prod.ext rfl (by simp [N]; field_simp)⟩
    rw [show sideMap s = (fun z : ℝ × ℝ => (s * (1 + z.1), z.2)) ∘ halfSquare ∘ N from rfl,
      range_comp, hsurj.range_comp, range_halfSquare]
    refine Subset.antisymm ?_ fun w hw => ⟨(s * w.1 - 1, w.2), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ ⟨a, b⟩
      exact hz ⟨a, by rw [← mul_assoc, hs', one_mul] at b; linarith⟩
    · exact fun ⟨a, b⟩ => hw ⟨a, by linarith⟩
    · refine Prod.ext ?_ rfl
      linear_combination w.1 * hs'
  · simp [sideMap, halfSquare]
  · simp [sideMap, halfSquare, show (1 : ℝ) + 1 = 2 by norm_num, he]
    ring

namespace IsSlitMap

variable {μ : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} {l r : ℝ × ℝ} (h : IsSlitMap μ S l r)
include h

lemma contDiffAt {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 16) :
    ContDiffAt ℝ ∞ (fun q => μ (discStretch q)) p :=
  h.smooth.contDiffAt.comp p (contDiffOn_discStretch.contDiffAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hp))

lemma injOn : InjOn (fun q => μ (discStretch q)) {p | p.1 ^ 2 + p.2 ^ 2 < 16} := fun p hp q hq e =>
  by rw [← discShrink_discStretch hp, h.injective e, discShrink_discStretch hq]

lemma injective_fderiv {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 16) :
    Injective (fderiv ℝ (fun q => μ (discStretch q)) p) := by
  have hd : DifferentiableAt ℝ discStretch p := (contDiffOn_discStretch.contDiffAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hp)).differentiableAt (by simp)
  rw [fderiv_fun_comp p (h.smooth.differentiable (by simp) _) hd]
  refine (h.immersion _).comp ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
  rw [ContinuousLinearMap.coe_coe, fderiv_discStretch_apply hp] at hw
  have hw₀ : 0 < 16 - (p.1 ^ 2 + p.2 ^ 2) := sub_pos.2 hp
  rw [smul_eq_zero, or_iff_right (by positivity), add_eq_zero_iff_eq_neg] at hw
  set c := (p.1 * w.1 + p.2 * w.2) / (16 - (p.1 ^ 2 + p.2 ^ 2)) with hc
  have hc' : c * (16 - (p.1 ^ 2 + p.2 ^ 2)) = p.1 * w.1 + p.2 * w.2 := by
    rw [hc, div_mul_cancel₀ _ hw₀.ne']
  simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hw
  rw [hw.1, hw.2] at hc'
  have : c = 0 := by linarith
  exact Prod.ext (by simp [hw.1, this]) (by simp [hw.2, this])

lemma two_left : μ (discStretch (-2, 0)) = l := by
  rw [← h.left, show discStretch (-2, 0) = ((-1 : ℝ), 0) by
    norm_num [discStretch]; field_simp; rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring]

lemma two_right : μ (discStretch (2, 0)) = r := by
  rw [← h.right, show discStretch (2, 0) = ((1 : ℝ), 0) by
    norm_num [discStretch]; field_simp; rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring]

/-- A point of the disc goes neither to the slit nor to an end. -/
lemma apply_ne {p : ℝ × ℝ} (hp : p ∈ twicePuncturedDisc) :
    μ (discStretch p) ∉ S ∧ μ (discStretch p) ≠ l ∧ μ (discStretch p) ≠ r := by
  obtain ⟨hlt, h₁, h₂⟩ := mem_twicePuncturedDisc.1 hp
  refine ⟨h.range_eq.subset (mem_range_self _), fun e => h₂ ?_, fun e => h₁ ?_⟩
  · exact h.injOn hlt (by norm_num) (e.trans h.two_left.symm)
  · exact h.injOn hlt (by norm_num) (e.trans h.two_right.symm)

/-- A point off the slit other than the ends is in the image of the disc. -/
lemma exists_eq {w : ℝ × ℝ} (hw : w ∉ S) (hl : w ≠ l) (hr : w ≠ r) :
    ∃ p ∈ twicePuncturedDisc, μ (discStretch p) = w := by
  obtain ⟨u, rfl⟩ := h.range_eq.symm.subset hw
  obtain ⟨e, hlt⟩ := discStretch_discShrink u
  refine ⟨discShrink u, mem_twicePuncturedDisc.2 ⟨hlt, fun e' => hr ?_, fun e' => hl ?_⟩, by rw [e]⟩
  · rw [← e, e', h.two_right]
  · rw [← e, e', h.two_left]

omit h in
lemma sq_lt_of_norm_le {e : ℝ} (he : e = 2 ∨ e = -2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (e + z.re) ^ 2 + z.im ^ 2 < 16 ∧ e + z.re ≠ -e := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  rcases he with rfl | rfl <;> exact ⟨by nlinarith, by intro; linarith⟩

/-- Near the right puncture the chart avoids the left end. -/
lemma ne_left {z : ℂ} (hz : ‖z‖ ≤ 1) : μ (discStretch (2 + z.re, z.im)) ≠ l := fun e => by
  obtain ⟨hlt, hne⟩ := sq_lt_of_norm_le (.inl rfl) hz
  exact hne (congrArg Prod.fst (h.injOn hlt (by norm_num) (e.trans h.two_left.symm) :))

/-- Near the left puncture the chart avoids the right end. -/
lemma ne_right {z : ℂ} (hz : ‖z‖ ≤ 1) : μ (discStretch (-2 + z.re, z.im)) ≠ r := fun e => by
  obtain ⟨hlt, hne⟩ := sq_lt_of_norm_le (.inr rfl) hz
  exact hne ((congrArg Prod.fst (h.injOn hlt (by norm_num) (e.trans h.two_right.symm) :)).trans
    (by norm_num))

end IsSlitMap

lemma injective_fderiv_levelPoint (w : ℝ × ℝ) : Injective (fderiv ℝ levelPoint w) :=
  (LinearMap.equivOfDetNeZero _ (det_fderiv_levelPoint_pos w).ne').injective

lemma sub_lt_levelPoint (w : ℝ × ℝ) : -(3 / 2) < (levelPoint w).1 - (levelPoint w).2 := by
  simp only [levelPoint, halfPlanePoint]
  linarith [exp_pos (log (3 / 7) * w.1 ^ 2 - w.2)]

/-- A slit map between two level punctures whose slit holds the third gives a cut. -/
theorem IsSlitMap.isCutChart {μ : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} {i j : Fin 3}
    (h : IsSlitMap μ S (levelCoord (puncture i)) (levelCoord (puncture j)))
    (hS : ∀ k, k ≠ i → k ≠ j → levelCoord (puncture k) ∈ S) {f g : ℝ × ℝ → ℂ} (hf : Sees i f)
    (hg : Sees j g) : IsCutChart (fun p => levelPoint (μ (discStretch p))) f g := by
  have back : ∀ w k, levelPoint w = puncture k → w = levelCoord (puncture k) := fun w k e => by
    rw [← e, levelCoord_point]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq e => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact contDiff_levelPoint.contDiffAt.comp p (h.contDiffAt (mem_twicePuncturedDisc.1 hp).1)
  · obtain ⟨hs, hl, hr⟩ := h.apply_ne hp
    refine mem_markedPlane.2 ⟨sub_lt_levelPoint _, fun k e => ?_⟩
    rcases eq_or_ne k i with rfl | hi
    · exact hl (back _ _ e)
    rcases eq_or_ne k j with rfl | hj
    · exact hr (back _ _ e)
    exact hs (back _ _ e ▸ hS k hi hj)
  · exact h.injOn (mem_twicePuncturedDisc.1 hp).1 (mem_twicePuncturedDisc.1 hq).1
      ((levelCoord_point _).symm.trans ((congrArg levelCoord e).trans (levelCoord_point _)))
  · have hlt := (mem_twicePuncturedDisc.1 hp).1
    rw [fderiv_fun_comp p (contDiff_levelPoint.differentiable (by simp) _)
      ((h.contDiffAt hlt).differentiableAt (by simp))]
    exact (injective_fderiv_levelPoint _).comp (h.injective_fderiv hlt)
  · exact ⟨(hf p (mem_markedPlane.1 hp).1).1, fun e =>
      (mem_markedPlane.1 hp).2 i ((hf p (mem_markedPlane.1 hp).1).2 e)⟩
  · exact ⟨(hg p (mem_markedPlane.1 hp).1).1, fun e =>
      (mem_markedPlane.1 hp).2 j ((hg p (mem_markedPlane.1 hp).1).2 e)⟩
  · obtain ⟨hc, h0⟩ := hf _ (sub_lt_levelPoint (μ (discStretch (2 + z.re, z.im))))
    exact ⟨hc.comp (f := fun p => levelPoint (μ (discStretch p)))
      (contDiff_levelPoint.continuous.continuousAt.comp
        (h.contDiffAt (IsSlitMap.sq_lt_of_norm_le (.inl rfl) hz).1).continuousAt),
      fun e => h.ne_left hz (back _ _ (h0 e))⟩
  · obtain ⟨hc, h0⟩ := hg _ (sub_lt_levelPoint (μ (discStretch (-2 + z.re, z.im))))
    exact ⟨hc.comp (f := fun p => levelPoint (μ (discStretch p)))
      (contDiff_levelPoint.continuous.continuousAt.comp
        (h.contDiffAt (IsSlitMap.sq_lt_of_norm_le (.inr rfl) hz).1).continuousAt),
      fun e => h.ne_right hz (back _ _ (h0 e))⟩

/-- A point of the marked plane whose level coordinates are off the slit is in the cut. -/
lemma IsSlitMap.exists_mem {μ : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} {i j : Fin 3}
    (h : IsSlitMap μ S (levelCoord (puncture i)) (levelCoord (puncture j))) (p : markedPlane)
    (hp : levelCoord p ∉ S) : ∃ q ∈ twicePuncturedDisc, levelPoint (μ (discStretch q)) = p := by
  obtain ⟨hh, hne⟩ := mem_markedPlane.1 p.2
  obtain ⟨q, hq, e⟩ := h.exists_eq hp (fun e => hne i (levelCoord_eq_puncture hh e))
    fun e => hne j (levelCoord_eq_puncture hh e)
  exact ⟨q, hq, by rw [e, levelPoint_coord hh]⟩

/-- The half plane cut along a vertical ray from the middle puncture. -/
def middleChart (σ ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := levelPoint (middleMap σ ε (discStretch p))

/-- The half plane cut along a horizontal ray from an outer puncture. -/
def sideChart (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := levelPoint (sideMap s (discStretch p))

section middle

variable {σ ε : ℝ} {i j : Fin 3} (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1)
  (hi : levelCoord (puncture i) = (-σ, 0)) (hj : levelCoord (puncture j) = (σ, 0))
include hσ hε hi hj

theorem isCutChart_middleChart {f g : ℝ × ℝ → ℂ} (hf : Sees i f) (hg : Sees j g) :
    IsCutChart (middleChart σ ε) f g := by
  refine IsSlitMap.isCutChart (S := {w | w.1 = 0 ∧ 0 ≤ ε * w.2})
    (by rw [hi, hj]; exact isSlitMap_middleMap hσ hε) (fun k ki kj => ?_) hf hg
  rw [levelCoord_puncture] at hi hj ⊢
  rcases hσ with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num at hi <;>
    norm_num at hj <;> fin_cases k <;> simp at ki <;> simp at kj ⊢

lemma exists_middleChart_eq (p : markedPlane)
    (hp : ¬((levelCoord p).1 = 0 ∧ 0 ≤ ε * (levelCoord p).2)) :
    ∃ q ∈ twicePuncturedDisc, middleChart σ ε q = p :=
  IsSlitMap.exists_mem (i := i) (j := j) (S := {w | w.1 = 0 ∧ 0 ≤ ε * w.2})
    (by rw [hi, hj]; exact isSlitMap_middleMap hσ hε) p hp

end middle

section side

variable {s : ℝ} {j : Fin 3} (hs : s = 1 ∨ s = -1) (hj : levelCoord (puncture j) = (-s, 0))
include hs hj

theorem isCutChart_sideChart {f g : ℝ × ℝ → ℂ} (hf : Sees 1 f) (hg : Sees j g) :
    IsCutChart (sideChart s) f g := by
  refine IsSlitMap.isCutChart (i := 1) (S := {w | w.2 = 0 ∧ 1 ≤ s * w.1}) ?_ (fun k ki kj => ?_)
    hf hg
  · rw [hj, levelCoord_puncture]
    simpa [Prod.mk_zero_zero] using isSlitMap_sideMap hs
  · rw [levelCoord_puncture] at hj ⊢
    rcases hs with rfl | rfl <;> fin_cases j <;> norm_num at hj <;>
      fin_cases k <;> norm_num at ki <;> norm_num at kj <;> norm_num

lemma exists_sideChart_eq (p : markedPlane)
    (hp : ¬((levelCoord p).2 = 0 ∧ 1 ≤ s * (levelCoord p).1)) :
    ∃ q ∈ twicePuncturedDisc, sideChart s q = p := by
  refine IsSlitMap.exists_mem (i := 1) (j := j) (S := {w | w.2 = 0 ∧ 1 ≤ s * w.1}) ?_ p hp
  rw [hj, levelCoord_puncture]
  simpa [Prod.mk_zero_zero] using isSlitMap_sideMap hs

end side

/-- Inversion in the unit circle; `0` goes to `0`. -/
def invert (w : ℝ × ℝ) : ℝ × ℝ := (w.1 / (w.1 ^ 2 + w.2 ^ 2), w.2 / (w.1 ^ 2 + w.2 ^ 2))

lemma sq_add_sq_ne_zero {w : ℝ × ℝ} (hw : w ≠ 0) : w.1 ^ 2 + w.2 ^ 2 ≠ 0 := fun e => hw <|
  Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg w.1, sq_nonneg w.2]))
    (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg w.1, sq_nonneg w.2]))

lemma invert_invert (w : ℝ × ℝ) : invert (invert w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [invert]
  have := sq_add_sq_ne_zero hw
  ext <;> simp only [invert, div_pow, ← add_div] <;> field_simp

lemma invert_ne_zero {w : ℝ × ℝ} (hw : w ≠ 0) : invert w ≠ 0 := fun e => hw <| by
  rw [← invert_invert w, e]; simp [invert]

lemma contDiffAt_invert {w : ℝ × ℝ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ invert w :=
  (contDiffAt_fst.div (by fun_prop) (sq_add_sq_ne_zero hw)).prodMk
    (contDiffAt_snd.div (by fun_prop) (sq_add_sq_ne_zero hw))

lemma injective_fderiv_invert {w : ℝ × ℝ} (hw : w ≠ 0) : Injective (fderiv ℝ invert w) := by
  have h := fderiv_comp w ((contDiffAt_invert (invert_ne_zero hw)).differentiableAt (by simp))
    ((contDiffAt_invert hw).differentiableAt (by simp))
  rw [show invert ∘ invert = id from funext invert_invert, fderiv_id] at h
  intro u v e
  simpa [e] using (DFunLike.congr_fun h u).trans
      ((congrArg _ e).trans (DFunLike.congr_fun h v).symm)

/-- The cut whose left puncture is the edge of the half plane and whose right one is the left
puncture. -/
def outerChart (p : ℝ × ℝ) : ℝ × ℝ := levelPoint (invert (sideMap 1 (discStretch p)))

/-- The coordinate seen from the edge of the half plane, moved by `e`. -/
def edgeOffset (e : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (invert (levelCoord p) + (e, 0))

lemma edgeOffset_re (e : ℝ) (p : ℝ × ℝ) :
    (edgeOffset e p).re = (invert (levelCoord p)).1 + e := by
  simp [edgeOffset, Complex.equivRealProdCLM_symm_apply]

lemma edgeOffset_im (e : ℝ) (p : ℝ × ℝ) : (edgeOffset e p).im = (invert (levelCoord p)).2 := by
  simp [edgeOffset, Complex.equivRealProdCLM_symm_apply]

lemma levelCoord_ne_zero {p : ℝ × ℝ} (hp : p ∈ markedPlane) : levelCoord p ≠ 0 := fun e =>
  (mem_markedPlane.1 hp).2 1 (levelCoord_eq_puncture (mem_markedPlane.1 hp).1
    (by rw [e, levelCoord_puncture]; simp [Prod.mk_zero_zero]))

theorem isCutChart_outerChart : IsCutChart outerChart (edgeOffset 0) (edgeOffset 1) := by
  have h := isSlitMap_sideMap (s := 1) (.inl rfl)
  have ne0 : ∀ p ∈ twicePuncturedDisc, sideMap 1 (discStretch p) ≠ 0 := fun p hp =>
      (h.apply_ne hp).2.1
  have val : ∀ e q, edgeOffset e (outerChart q) =
      Complex.equivRealProdCLM.symm (sideMap 1 (discStretch q) + (e, 0)) := fun e q => by
    simp [edgeOffset, outerChart, levelCoord_point, invert_invert]
  have cont : ∀ (e : ℝ), ∀ p ∈ markedPlane, ContinuousAt (edgeOffset e) p := fun e p hp => by
    have := (contDiffAt_invert (levelCoord_ne_zero hp)).continuousAt.comp
      (continuousAt_levelCoord (mem_markedPlane.1 hp).1)
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (this.add continuousAt_const)
  have contι : ∀ (e : ℝ) {q : ℝ × ℝ}, q.1 ^ 2 + q.2 ^ 2 < 16 →
      ContinuousAt (edgeOffset e ∘ outerChart) q := fun e q hq => by
    have := (h.contDiffAt hq).continuousAt
    rw [show edgeOffset e ∘ outerChart = _ from funext (val e)]
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (this.add continuousAt_const)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq e => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact contDiff_levelPoint.contDiffAt.comp p (ContDiffAt.comp (g := invert) p
      (contDiffAt_invert (ne0 p hp)) (h.contDiffAt (mem_twicePuncturedDisc.1 hp).1))
  · obtain ⟨hs, hl, hr⟩ := h.apply_ne hp
    refine mem_markedPlane.2 ⟨sub_lt_levelPoint _, fun k e => ?_⟩
    have e' : sideMap 1 (discStretch p) = invert (levelCoord (puncture k)) := by
      rw [← e, outerChart, levelCoord_point, invert_invert]
    rw [levelCoord_puncture] at e'
    fin_cases k <;> norm_num [invert] at e'
    · exact hr e'
    · exact hl e'
    · exact hs (by rw [e']; simp)
  · exact h.injOn (mem_twicePuncturedDisc.1 hp).1 (mem_twicePuncturedDisc.1 hq).1
      ((invert_invert _).symm.trans ((congrArg invert ((levelCoord_point _).symm.trans
        ((congrArg levelCoord e).trans (levelCoord_point _)))).trans (invert_invert _)))
  · have hlt := (mem_twicePuncturedDisc.1 hp).1
    have hd₁ := (h.contDiffAt hlt).differentiableAt (n := ∞) (by simp)
    have hd₂ := (contDiffAt_invert (ne0 p hp)).differentiableAt (n := ∞) (by simp)
    rw [show outerChart = fun q => levelPoint ((invert ∘ fun q => sideMap 1 (discStretch q)) q)
      from rfl, fderiv_fun_comp p (contDiff_levelPoint.differentiable (by simp) _) (hd₂.comp p hd₁),
      fderiv_comp p hd₂ hd₁]
    exact (injective_fderiv_levelPoint _).comp
      ((injective_fderiv_invert (ne0 p hp)).comp (h.injective_fderiv hlt))
  · refine ⟨cont 0 p hp, fun e => invert_ne_zero (levelCoord_ne_zero hp) (Prod.ext ?_ ?_)⟩
    · simpa [edgeOffset_re] using congrArg Complex.re e
    · simpa [edgeOffset_im] using congrArg Complex.im e
  · refine ⟨cont 1 p hp, fun e => (mem_markedPlane.1 hp).2 0
      (levelCoord_eq_puncture (mem_markedPlane.1 hp).1 ?_)⟩
    have e₁ : (invert (levelCoord p)).1 + 1 = 0 := by
      simpa [edgeOffset_re] using congrArg Complex.re e
    have e₂ : (invert (levelCoord p)).2 = 0 := by
      simpa [edgeOffset_im] using congrArg Complex.im e
    rw [← invert_invert (levelCoord p),
      show invert (levelCoord p) = (-1, 0) from Prod.ext (by linarith) e₂, levelCoord_puncture]
    norm_num [invert]
  · refine ⟨contι 0 (IsSlitMap.sq_lt_of_norm_le (.inl rfl) hz).1, fun e => h.ne_left hz ?_⟩
    rw [val, Prod.mk_zero_zero, add_zero] at e
    exact Complex.equivRealProdCLM.symm.map_eq_zero_iff.1 e
  · refine ⟨contι 1 (IsSlitMap.sq_lt_of_norm_le (.inr rfl) hz).1, fun e => h.ne_right hz ?_⟩
    rw [val, ContinuousLinearEquiv.map_eq_zero_iff, add_eq_zero_iff_eq_neg] at e
    rw [e]
    simp

lemma exists_outerChart_eq (p : markedPlane)
    (hp : ¬((levelCoord p).2 = 0 ∧ 0 < (levelCoord p).1 ∧ (levelCoord p).1 ≤ 1)) :
    ∃ q ∈ twicePuncturedDisc, outerChart q = p := by
  obtain ⟨hh, hne⟩ := mem_markedPlane.1 p.2
  have h0 := levelCoord_ne_zero p.2
  have hn := sq_add_sq_ne_zero h0
  obtain ⟨q, hq, e⟩ : ∃ q ∈ twicePuncturedDisc, sideMap 1 (discStretch q) = invert (levelCoord p) :=
      by
    refine (isSlitMap_sideMap (s := 1) (.inl rfl)).exists_eq ?_ (invert_ne_zero h0)
      fun e => hne 0 (levelCoord_eq_puncture hh ?_)
    · rintro ⟨a, b⟩
      simp only [invert, div_eq_zero_iff, or_iff_left hn, one_mul] at a b
      rw [a, zero_pow two_ne_zero, add_zero] at b hn
      have hw : (levelCoord p).1 ≠ 0 := fun e => hn (by rw [e]; ring)
      rw [le_div_iff₀ (by positivity), one_mul] at b
      exact hp ⟨a, by nlinarith [sq_pos_of_ne_zero hw], by nlinarith [sq_pos_of_ne_zero hw]⟩
    · rw [← invert_invert (levelCoord p), e, levelCoord_puncture]
      norm_num [invert]
  exact ⟨q, hq, by rw [outerChart, e, invert_invert, levelPoint_coord hh]⟩

end Canon.Skein.FourPuncturedSphere

end
