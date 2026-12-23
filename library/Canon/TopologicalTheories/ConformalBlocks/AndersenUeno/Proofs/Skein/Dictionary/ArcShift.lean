/-
A supported map of space which moves the long column of a handle onto the short one.
-/
import Canon.RibbonGraph.Boundary
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Moving the coupon of a handle

The coupon of the handle of a glueing is wide and stands over the foot; that of a handle of
parametrised surfaces is narrow and stands in the middle of the arc.  In the coordinates of the
column a supported orientation preserving map of space, which narrows the wide coupon and then
raises it, carries the one to the other and keeps the axis with its framing.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_arcShift`.
-/

open RibbonGraphB Function Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- The point of the axis of the column at the height `h`. -/
def axisPoint (h : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, h)

/-- The wide coupon in the coordinates of the column. -/
def wideSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + 16 * (q.1 - 1 / 2), -(5 / 6) + 2 * q.2 / 3)

/-- A box about the column which holds the support of the shift. -/
def shiftBox : Set (ℝ × ℝ × ℝ) :=
  Icc (-1) 2 ×ˢ Icc (-(27 / 2)) (29 / 2) ×ˢ Icc (-(4 / 3)) (4 / 5)

/-- A continuous increasing function which is the identity off a bounded interval is onto. -/
theorem surjective_of_eq_self {f : ℝ → ℝ} (hc : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hid : ∀ t, t ∉ Icc a b → f t = t) : Surjective f := fun y => by
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
    (show min y a - 1 ≤ max y b + 1 by linarith [min_le_right y a, le_max_right y b])
    hc.continuousOn (show y ∈ Icc (f (min y a - 1)) (f (max y b + 1)) by
      rw [hid _ fun h => by linarith [h.1, min_le_right y a],
        hid _ fun h => by linarith [h.2, le_max_right y b]]
      exact ⟨by linarith [min_le_left y a], by linarith [le_max_left y b]⟩)
  exact ⟨t, ht⟩

/-- Adding a bounded increasing smooth function to the identity gives an increasing bijection
with a smooth inverse. -/
theorem exists_addMonotone {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (hmono : Monotone m) {A : ℝ}
    (hA : ∀ t, m t ∈ Icc 0 A) :
    ∃ e : ℝ ≃o ℝ, (∀ t, e t = t + m t) ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ t, ∃ d > (0 : ℝ), HasDerivAt (fun s => s + m s) d t := by
  have hd : ∀ t, HasDerivAt (fun s => s + m s) (1 + deriv m t) t := fun t =>
    (hasDerivAt_id' t).add ((hm.differentiable (by simp)) t).hasDerivAt
  have hpos : ∀ t, 0 < 1 + deriv m t := fun t => by
    linarith [hmono.deriv_nonneg (x := t)]
  have hs : Surjective fun s => s + m s := fun y => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show y - A ≤ y by linarith [(hA y).1, (hA y).2])
      (continuous_id.add hm.continuous).continuousOn
      (show y ∈ Icc ((y - A) + m (y - A)) (y + m y) from
        ⟨by linarith [(hA (y - A)).2], by linarith [(hA y).1]⟩)
    exact ⟨t, ht⟩
  have hst : StrictMono fun s => s + m s := strictMono_id.add_monotone hmono
  refine ⟨StrictMono.orderIsoOfSurjective _ hst hs, fun t => rfl, ?_, fun t => ⟨_, hpos t, hd t⟩⟩
  exact (StrictMono.orderIsoOfSurjective _ hst hs).toHomeomorph.contDiff_symm_deriv
    (fun t => (hpos t).ne') hd (contDiff_id.add hm)

/-- **The change of heights**: it takes the heights of the wide coupon to those of the narrow one
and is the identity off an interval in the column. -/
theorem exists_heightShift :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ g (-(5 / 6)) = 1 / 3 ∧
      g (-(1 / 6)) = 2 / 3 ∧ ∀ t, t ∉ Icc (-(4 / 3) : ℝ) (4 / 5) → g t = t := by
  have hs : ∀ l w : ℝ, ContDiff ℝ ∞ fun t => Real.smoothTransition ((t - l) / w) := fun l w =>
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const w)
  have hmono : ∀ l w : ℝ, 0 < w → Monotone fun t => Real.smoothTransition ((t - l) / w) :=
    fun l w hw => Real.smoothTransition.monotone.comp fun x y h =>
      div_le_div_of_nonneg_right (by linarith) hw.le
  have h01 := fun x => And.intro (Real.smoothTransition.nonneg x) (Real.smoothTransition.le_one x)
  obtain ⟨e₁, he₁, -, hd₁⟩ := exists_addMonotone
    (m := fun t => 7 / 6 * Real.smoothTransition ((t - -(4 / 3)) / (1 / 2)))
    (contDiff_const.mul (hs _ _)) ((hmono _ _ (by norm_num)).const_mul (by norm_num))
    (A := 7 / 6) fun t => ⟨by linarith [(h01 ((t - -(4 / 3)) / (1 / 2))).1],
      by linarith [(h01 ((t - -(4 / 3)) / (1 / 2))).2]⟩
  obtain ⟨e₂, he₂, he₂s, hd₂⟩ := exists_addMonotone
    (m := fun t => 1 / 3 * Real.smoothTransition ((t - 1 / 3) / (1 / 3)) +
      5 / 6 * Real.smoothTransition ((t - 2 / 3) / (2 / 15)))
    ((contDiff_const.mul (hs _ _)).add (contDiff_const.mul (hs _ _)))
    (((hmono _ _ (by norm_num)).const_mul (by norm_num)).add
      ((hmono _ _ (by norm_num)).const_mul (by norm_num)))
    (A := 7 / 6) fun t => ⟨by linarith [(h01 ((t - 1 / 3) / (1 / 3))).1,
        (h01 ((t - 2 / 3) / (2 / 15))).1],
      by linarith [(h01 ((t - 1 / 3) / (1 / 3))).2, (h01 ((t - 2 / 3) / (2 / 15))).2]⟩
  have hz := @Real.smoothTransition.zero_of_nonpos
  have ho := @Real.smoothTransition.one_of_one_le
  have hg : ContDiff ℝ ∞ fun t => e₂.symm (e₁ t) := he₂s.comp (by
    rw [funext he₁]
    exact contDiff_id.add (contDiff_const.mul (hs _ _)))
  refine ⟨fun t => e₂.symm (e₁ t), hg, fun t => ?_, ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := hd₁ t
    obtain ⟨b, hb, hb'⟩ := hd₂ (e₂.symm (e₁ t))
    have hc := (hg.differentiable (by simp) t).hasDerivAt
    have key := (hb'.comp t hc).unique (ha'.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      show e₂.symm (e₁ s) + _ = s + _
      rw [← he₁ s, ← he₂ (e₂.symm (e₁ s)), e₂.apply_symm_apply]))
    by_contra hneg
    nlinarith [not_lt.1 hneg]
  · show e₂.symm _ = _
    rw [e₂.symm_apply_eq, he₁, he₂, ho (by norm_num), hz (by norm_num), hz (by norm_num)]
    norm_num
  · show e₂.symm _ = _
    rw [e₂.symm_apply_eq, he₁, he₂, ho (by norm_num), ho (by norm_num), hz (by norm_num)]
    norm_num
  · show e₂.symm _ = _
    rw [e₂.symm_apply_eq, he₁, he₂]
    rcases not_and_or.1 ht with h | h
    · rw [hz (by rw [div_nonpos_iff]; right; constructor <;> linarith [not_le.1 h]),
        hz (by rw [div_nonpos_iff]; right; constructor <;> linarith [not_le.1 h]),
        hz (by rw [div_nonpos_iff]; right; constructor <;> linarith [not_le.1 h])]
      norm_num
    · rw [ho (by rw [le_div_iff₀ (by norm_num)]; linarith [not_le.1 h]),
        ho (by rw [le_div_iff₀ (by norm_num)]; linarith [not_le.1 h]),
        ho (by rw [le_div_iff₀ (by norm_num)]; linarith [not_le.1 h])]
      norm_num

/-- The cut-off across the column. -/
def cutAcross (x y : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2))

/-- The cut-off of the narrowing in the first coordinate and the height. -/
def cutNarrow (x h : ℝ) : ℝ :=
  Real.smoothTransition (2 - (x - 1 / 2) ^ 2) *
    (Real.smoothTransition ((h + 5 / 4) * 3) * Real.smoothTransition ((1 / 4 - h) * 3))

/-- The cut-off of the narrowing in the second coordinate. -/
def cutWide (t : ℝ) : ℝ :=
  Real.smoothTransition ((196 - t ^ 2) / 132)

/-- The narrowing of the second coordinate. -/
def narrow (p : ℝ × ℝ × ℝ) : ℝ :=
  1 / 2 + (p.2.1 - 1 / 2) * (1 - 31 / 32 * cutNarrow p.1 p.2.2 * cutWide (p.2.1 - 1 / 2))

/-- The narrowing is smooth. -/
theorem contDiff_narrow : ContDiff ℝ ∞ narrow := by
  unfold narrow cutNarrow cutWide
  fun_prop

/-- The narrowing increases in the second coordinate. -/
theorem hasDerivAt_narrow (x y h : ℝ) :
    ∃ d > (0 : ℝ), HasDerivAt (fun t => narrow (x, t, h)) d y := by
  set k := 31 / 32 * cutNarrow x h
  have hk : k ∈ Icc (0 : ℝ) (31 / 32) := by
    have h1 := fun s => And.intro (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
    have : cutNarrow x h ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (h1 _).1 (mul_nonneg (h1 _).1 (h1 _).1),
      mul_le_one₀ (h1 _).2 (mul_nonneg (h1 _).1 (h1 _).1)
        (mul_le_one₀ (h1 _).2 (h1 _).1 (h1 _).2)⟩
    constructor <;> simp only [k] <;> linarith [this.1, this.2]
  set t := y - 1 / 2
  set e := deriv Real.smoothTransition ((196 - t ^ 2) / 132)
  have he : 0 ≤ e := Real.smoothTransition.monotone.deriv_nonneg
  have hw : cutWide t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hcut : HasDerivAt (fun s => cutWide (s - 1 / 2)) (e * (-(2 * t) / 132)) y := by
    have hin : HasDerivAt (fun s : ℝ => (196 - (s - 1 / 2) ^ 2) / 132) (-(2 * t) / 132) y := by
      exact (((((hasDerivAt_id' y).sub_const (1 / 2)).pow 2).const_sub 196).div_const
        132).congr_deriv
        (by simp [t])
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      _).hasDerivAt.comp y hin
  have hd := (((hasDerivAt_id' y).sub_const (1 / 2)).mul
    ((hcut.const_mul k).const_sub 1)).const_add (1 / 2)
  refine ⟨_, ?_, hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
  · show 0 < 1 * (1 - k * cutWide t) + t * -(k * (e * (-(2 * t) / 132)))
    have h1 : k * cutWide t ≤ 31 / 32 := (mul_le_of_le_one_right hk.1 hw.2).trans hk.2
    nlinarith [mul_nonneg (mul_nonneg hk.1 he) (sq_nonneg t)]
  · simp only [narrow, k, Pi.mul_apply]

/-- Off the box the narrowing moves nothing. -/
theorem narrow_eq_self {p : ℝ × ℝ × ℝ} (hp : p ∉ shiftBox) : narrow p = p.2.1 := by
  have hz := @Real.smoothTransition.zero_of_nonpos
  suffices cutNarrow p.1 p.2.2 * cutWide (p.2.1 - 1 / 2) = 0 by
    rw [narrow, mul_assoc, this]
    ring
  simp only [shiftBox, mem_prod, mem_Icc, not_and_or, not_le] at hp
  simp only [cutNarrow, cutWide]
  rcases hp with (h | h) | (h | h) | (h | h)
  iterate 2 rw [hz (x := 2 - (p.1 - 1 / 2) ^ 2) (by nlinarith)]; ring
  iterate 2 rw [hz (x := (196 - (p.2.1 - 1 / 2) ^ 2) / 132) (by nlinarith)]; ring
  · rw [hz (x := (p.2.2 + 5 / 4) * 3) (by linarith)]; ring
  · rw [hz (x := (1 / 4 - p.2.2) * 3) (by linarith)]; ring

/-- **The shift of the column.** -/
theorem exists_arcShift :
    ∃ (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (g : ℝ → ℝ), ContDiff ℝ ∞ S ∧ Bijective S ∧
      (∀ x, 0 < det3 (fderiv ℝ S x (1, 0, 0)) (fderiv ℝ S x (0, 1, 0))
        (fderiv ℝ S x (0, 0, 1))) ∧
      (∀ p ∉ shiftBox, S p = p) ∧ StrictMono g ∧ Continuous g ∧ Surjective g ∧
      g (-(3 / 2)) = -(3 / 2) ∧ g (5 / 2) = 5 / 2 ∧ g (-(5 / 6)) = 1 / 3 ∧
      g (-(1 / 6)) = 2 / 3 ∧
      (∀ h, S (axisPoint h) = axisPoint (g h) ∧ ∃ d > (0 : ℝ), ∀ β γ : ℝ,
        fderiv ℝ S (axisPoint h) (β, 0, γ) = (β, 0, d * γ)) ∧
      ∀ q ∈ unitSquare,
        S (wideSquare q) = (1 / 2, 1 / 4 + q.1 / 2, g (-(5 / 6) + 2 * q.2 / 3)) := by
  obtain ⟨g, hg, hg', hg₁, hg₂, hgid⟩ := exists_heightShift
  let F : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2 + cutAcross p.1 p.2.1 * (g p.2.2 - p.2.2)
  let S₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, narrow p, p.2.2)
  let S₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, F p)
  have hF : ContDiff ℝ ∞ F := by
    simp only [F, cutAcross]
    fun_prop
  have hFd : ∀ x y h : ℝ, ∃ d > (0 : ℝ), HasDerivAt (fun t => F (x, y, t)) d h := fun x y h => by
    refine ⟨_, ?_, (hasDerivAt_id' h).add
      (((hg.differentiable (by simp) h).hasDerivAt.sub (hasDerivAt_id' h)).const_mul
        (cutAcross x y))⟩
    have h1 : cutAcross x y ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rcases eq_or_lt_of_le h1.2 with e | e
    · rw [e]; linarith [hg' h]
    · nlinarith [mul_nonneg h1.1 (hg' h).le]
  have hS₁ : ContDiff ℝ ∞ S₁ := contDiff_fst.prodMk (contDiff_narrow.prodMk
    (contDiff_snd.comp contDiff_snd))
  have hS₂ : ContDiff ℝ ∞ S₂ := contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk hF)
  -- the derivatives
  have d₁ : ∀ p, ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ S₁ p v = (v.1, fderiv ℝ narrow p v, v.2.2) := fun p v => by
    have h : HasFDerivAt S₁ _ p := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      ((contDiff_narrow.differentiable (by simp) p).hasFDerivAt.prodMk
        (hasFDerivAt_snd.comp p hasFDerivAt_snd))
    rw [h.fderiv]
    rfl
  have d₂ : ∀ p, ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ S₂ p v = (v.1, v.2.1, fderiv ℝ F p v) := fun p v => by
    have h : HasFDerivAt S₂ _ p := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
        (hF.differentiable (by simp) p).hasFDerivAt)
    rw [h.fderiv]
    rfl
  have hN : ∀ p : ℝ × ℝ × ℝ, 0 < fderiv ℝ narrow p (0, 1, 0) := fun ⟨x, y, h⟩ => by
    obtain ⟨d, hd, hd'⟩ := hasDerivAt_narrow x y h
    have := (contDiff_narrow.differentiable (by simp) (x, y, h)).hasFDerivAt.comp_hasDerivAt y
      (HasDerivAt.prodMk (hasDerivAt_const y x)
        (HasDerivAt.prodMk (hasDerivAt_id' y) (hasDerivAt_const y h)))
    rwa [this.unique hd']
  have hFp : ∀ p : ℝ × ℝ × ℝ, 0 < fderiv ℝ F p (0, 0, 1) := fun ⟨x, y, h⟩ => by
    obtain ⟨d, hd, hd'⟩ := hFd x y h
    have := (hF.differentiable (by simp) (x, y, h)).hasFDerivAt.comp_hasDerivAt h
      (HasDerivAt.prodMk (hasDerivAt_const h x)
        (HasDerivAt.prodMk (hasDerivAt_const h y) (hasDerivAt_id' h)))
    rwa [this.unique hd']
  -- bijectivity
  have hFid : ∀ p ∉ shiftBox, F p = p.2.2 := fun p hp => by
    simp only [shiftBox, mem_prod, mem_Icc, not_and_or, not_le] at hp
    rcases hp with (h | h) | (h | h) | hp
    rotate_right
    · show p.2.2 + _ * (g p.2.2 - p.2.2) = _
      rw [hgid _ fun hh => hp.elim (fun h => not_le.2 h hh.1) fun h => not_le.2 h hh.2]
      ring
    all_goals
      show p.2.2 + cutAcross p.1 p.2.1 * _ = _
      rw [cutAcross, Real.smoothTransition.zero_of_nonpos (by nlinarith)]
      ring
  have hb₁ : Bijective S₁ := by
    refine ⟨fun p p' e => ?_, fun p => ?_⟩
    · obtain ⟨e1, e2, e3⟩ : p.1 = p'.1 ∧ narrow p = narrow p' ∧ p.2.2 = p'.2.2 := by
        simpa [S₁] using e
      have hm : StrictMono fun t => narrow (p.1, t, p.2.2) := strictMono_of_deriv_pos fun t => by
        obtain ⟨d, hd, hd'⟩ := hasDerivAt_narrow p.1 t p.2.2
        rwa [hd'.deriv]
      exact Prod.ext e1 (Prod.ext (hm.injective (e2.trans (by
        show narrow p' = narrow (p.1, p'.2.1, p.2.2)
        rw [e1, e3]))) e3)
    · obtain ⟨t, ht⟩ := surjective_of_eq_self (f := fun t => narrow (p.1, t, p.2.2))
        (contDiff_narrow.continuous.comp (by fun_prop)) (a := -(27 / 2)) (b := 29 / 2)
        (by norm_num) (fun t ht => narrow_eq_self fun h => ht h.2.1) p.2.1
      exact ⟨(p.1, t, p.2.2), Prod.ext rfl (Prod.ext ht rfl)⟩
  have hb₂ : Bijective S₂ := by
    refine ⟨fun p p' e => ?_, fun p => ?_⟩
    · obtain ⟨e1, e2, e3⟩ : p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ F p = F p' := by
        simpa [S₂] using e
      have hm : StrictMono fun t => F (p.1, p.2.1, t) := strictMono_of_deriv_pos fun t => by
        obtain ⟨d, hd, hd'⟩ := hFd p.1 p.2.1 t
        rwa [hd'.deriv]
      exact Prod.ext e1 (Prod.ext e2 (hm.injective (e3.trans (by
        show F p' = F (p.1, p.2.1, p'.2.2)
        rw [e1, e2]))))
    · obtain ⟨t, ht⟩ := surjective_of_eq_self (f := fun t => F (p.1, p.2.1, t))
        (hF.continuous.comp (by fun_prop)) (a := -(4 / 3)) (b := 4 / 5)
        (by norm_num) (fun t ht => hFid _ fun h => ht h.2.2) p.2.2
      exact ⟨(p.1, p.2.1, t), Prod.ext rfl (Prod.ext rfl ht)⟩
  have hcomp : ∀ p v, fderiv ℝ (S₂ ∘ S₁) p v = fderiv ℝ S₂ (S₁ p) (fderiv ℝ S₁ p v) :=
    fun p v => by
      rw [fderiv_comp p (hS₂.differentiable (by simp) _) (hS₁.differentiable (by simp) p)]
      rfl
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  refine ⟨S₂ ∘ S₁, g, hS₂.comp hS₁, hb₂.comp hb₁, fun p => ?_, fun p hp => ?_, hgm,
    hg.continuous, surjective_of_eq_self hg.continuous (by norm_num) hgid,
    hgid _ (by norm_num), hgid _ (by norm_num), hg₁, hg₂, fun h => ?_, fun q hq => ?_⟩
  · have key : ∀ v, fderiv ℝ (S₂ ∘ S₁) p v = (v.1, fderiv ℝ narrow p v,
        fderiv ℝ F (S₁ p) (v.1, fderiv ℝ narrow p v, v.2.2)) := fun v => by
      rw [hcomp, d₁, d₂]
    have e3 : fderiv ℝ F (S₁ p) ((0 : ℝ), fderiv ℝ narrow p (0, 0, 1), (1 : ℝ)) =
        fderiv ℝ narrow p (0, 0, 1) * fderiv ℝ F (S₁ p) (0, 1, 0) +
          fderiv ℝ F (S₁ p) (0, 0, 1) := by
      rw [show ((0 : ℝ), fderiv ℝ narrow p (0, 0, 1), (1 : ℝ)) =
        fderiv ℝ narrow p (0, 0, 1) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + (0, 0, 1) by simp,
        map_add, map_smul, smul_eq_mul]
    have e2 : fderiv ℝ F (S₁ p) ((0 : ℝ), fderiv ℝ narrow p (0, 1, 0), (0 : ℝ)) =
        fderiv ℝ narrow p (0, 1, 0) * fderiv ℝ F (S₁ p) (0, 1, 0) := by
      rw [show ((0 : ℝ), fderiv ℝ narrow p (0, 1, 0), (0 : ℝ)) =
        fderiv ℝ narrow p (0, 1, 0) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]
    simp only [key, e3, e2, det3]
    linear_combination (mul_pos (hN p) (hFp (S₁ p)))
  · have hp' : S₁ p = p := Prod.ext rfl (Prod.ext (narrow_eq_self hp) rfl)
    show S₂ (S₁ p) = p
    rw [hp']
    exact Prod.ext rfl (Prod.ext rfl (hFid p hp))
  · have hn : ∀ x t : ℝ, narrow (x, 1 / 2, t) = 1 / 2 := fun x t => by simp [narrow]
    have hA : ∀ᶠ z in 𝓝 (axisPoint h), cutAcross z.1 z.2.1 = 1 := by
      have ho : IsOpen {z : ℝ × ℝ × ℝ | (z.1 - 1 / 2) ^ 2 + (z.2.1 - 1 / 2) ^ 2 < 1 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds (show axisPoint h ∈ _ by norm_num [axisPoint])] with z hz
      exact Real.smoothTransition.one_of_one_le (by linarith [mem_ofPred.1 hz])
    have hS₁ax : S₁ (axisPoint h) = axisPoint h := Prod.ext rfl (Prod.ext (hn _ _) rfl)
    have hFax : F =ᶠ[𝓝 (axisPoint h)] fun z => g z.2.2 := by
      filter_upwards [hA] with z hz
      simp only [F, hz]
      ring
    refine ⟨?_, deriv g h, hg' h, fun β γ => ?_⟩
    · show S₂ (S₁ (axisPoint h)) = _
      rw [hS₁ax]
      exact Prod.ext rfl (Prod.ext rfl hFax.self_of_nhds)
    · have hzero : fderiv ℝ narrow (axisPoint h) (β, 0, γ) = 0 := by
        have := (contDiff_narrow.differentiable (by simp) (axisPoint h)).hasFDerivAt
          |>.comp_hasDerivAt_of_eq (0 : ℝ)
            (HasDerivAt.prodMk ((hasDerivAt_id' (0 : ℝ)).mul_const β |>.const_add (1 / 2))
              (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ))
                (((hasDerivAt_id' (0 : ℝ)).mul_const γ).const_add h)))
            (by simp [axisPoint])
        refine (this.unique ?_).trans rfl |> fun e => by simpa using e
        exact (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => hn _ _)
      rw [hcomp, d₁, hzero, d₂, hS₁ax, hFax.fderiv_eq]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      have hh : HasFDerivAt (fun z : ℝ × ℝ × ℝ => g z.2.2)
          (deriv g h • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          (axisPoint h) :=
        (hg.differentiable (by simp) h).hasDerivAt.comp_hasFDerivAt (axisPoint h)
          (hasFDerivAt_snd.comp _ hasFDerivAt_snd)
      rw [hh.fderiv]
      rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    have ho := @Real.smoothTransition.one_of_one_le
    have hn : narrow (wideSquare q) = 1 / 4 + q.1 / 2 := by
      simp only [narrow, wideSquare, cutNarrow, cutWide]
      rw [ho (by norm_num), ho (by linarith), ho (by linarith),
        ho (by rw [le_div_iff₀ (by norm_num)]; nlinarith)]
      ring
    show S₂ (S₁ (wideSquare q)) = _
    simp only [S₁, hn, S₂, F]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [wideSquare, cutAcross]
    rw [ho (by nlinarith)]
    ring

end FarTopology.ConformalBlocks.Skein

end
