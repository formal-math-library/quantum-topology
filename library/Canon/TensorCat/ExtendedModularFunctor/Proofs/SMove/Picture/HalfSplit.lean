/-
The ribbons of a coupon at an end of the slab between their two cuts.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.RisingGraph
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabData
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.StarSlab

/-!
# Three ribbons between two cuts

After a line shear straightening them at two neighbouring cuts, the three ribbons from a coupon
at an end of the slab are, between these cuts, upright graphs over the height with framings to
the front: two in the left half and one in the right quarter, as the slab of the cup or of the
cap asks.

## Main results

* `BordismPresentation.ModularFunctor.IsHalfData.exists_split`.
-/

open CategoryTheory RibbonGraphB Set Filter
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A function smooth near an interval and constant near its ends inside it agrees on it with
one at rest beyond them. -/
theorem exists_restAtEnds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {l₀ l₁ : ℝ} (hl : l₀ < l₁) (hf : ∀ t ∈ Ioo l₀ l₁, ContDiffAt ℝ ∞ f t) {c₀ c₁ : E}
    (h₀ : ∀ᶠ t in 𝓝[≥] l₀, f t = c₀) (h₁ : ∀ᶠ t in 𝓝[≤] l₁, f t = c₁) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧ EqOn F f (Icc l₀ l₁) ∧
      (∀ᶠ t in 𝓝 l₀, F t = c₀) ∧ ∀ᶠ t in 𝓝 l₁, F t = c₁ := by
  set F : ℝ → E := fun t => if t ≤ l₀ then c₀ else if l₁ ≤ t then c₁ else f t
  have e₀ : f l₀ = c₀ := h₀.self_of_nhdsWithin self_mem_Ici
  have e₁ : f l₁ = c₁ := h₁.self_of_nhdsWithin self_mem_Iic
  have hin : ∀ t ∈ Icc l₀ l₁, F t = f t := fun t ht => by
    simp only [F]
    split_ifs with a b
    · rw [le_antisymm a ht.1, e₀]
    · rw [le_antisymm ht.2 b, e₁]
    · rfl
  have hlow : ∀ᶠ t in 𝓝 l₀, F t = c₀ := by
    filter_upwards [eventually_nhdsWithin_iff.1 h₀, eventually_lt_nhds hl] with t ht ht'
    simp only [F]
    split_ifs with a b
    · rfl
    · exact absurd b ht'.not_ge
    · exact ht (not_le.1 a).le
  have hhigh : ∀ᶠ t in 𝓝 l₁, F t = c₁ := by
    filter_upwards [eventually_nhdsWithin_iff.1 h₁, eventually_gt_nhds hl] with t ht ht'
    simp only [F]
    split_ifs with a b
    · exact absurd a ht'.not_ge
    · rfl
    · exact ht (not_le.1 b).le
  refine ⟨F, contDiff_iff_contDiffAt.2 fun t => ?_, hin, hlow, hhigh⟩
  rcases lt_trichotomy t l₀ with h | rfl | h
  · refine (contDiffAt_const (c := c₀)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with u hu using by simp [F, hu.le]
  · exact (contDiffAt_const (c := c₀)).congr_of_eventuallyEq hlow
  rcases lt_trichotomy t l₁ with h' | rfl | h'
  · refine (hf t ⟨h, h'⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with u hu using hin u (Ioo_subset_Icc_self hu)
  · exact (contDiffAt_const (c := c₁)).congr_of_eventuallyEq hhigh
  · refine (contDiffAt_const (c := c₁)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h'] with u hu using by
      simp [F, hu.le, (hl.trans hu).not_ge]

/-- A property of the values of a strictly increasing function at the parameters near an end of
an interval holds at all values near that end. -/
theorem eventually_height_of_param {T : ℝ → ℝ} {c b : ℝ} (hcb : c < b)
    (hT : ContinuousOn T (Icc c b)) (hm : StrictMonoOn T (Icc c b)) {P : ℝ → Prop} :
    ((∀ᶠ s in 𝓝[Icc c b] c, P (T s)) → ∀ᶠ t in 𝓝[≥] T c, P t) ∧
      ((∀ᶠ s in 𝓝[Icc c b] b, P (T s)) → ∀ᶠ t in 𝓝[≤] T b, P t) := by
  constructor
  · intro h
    obtain ⟨e, he, hsub⟩ : ∃ e ∈ Ioc c b, ∀ s ∈ Icc c e, P (T s) := by
      rw [nhdsWithin_Icc_eq_nhdsGE hcb] at h
      obtain ⟨e, he, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h
      exact ⟨min e b, ⟨lt_min he hcb, min_le_right _ _⟩,
        fun s hs => hsub ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
    have hlt : T c < T e := hm (left_mem_Icc.2 hcb.le) ⟨he.1.le, he.2⟩ he.1
    filter_upwards [Icc_mem_nhdsGE hlt] with t ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc he.1.le
      (hT.mono (Icc_subset_Icc le_rfl he.2)) ht
    exact hsub s hs
  · intro h
    obtain ⟨e, he, hsub⟩ : ∃ e ∈ Ico c b, ∀ s ∈ Icc e b, P (T s) := by
      rw [nhdsWithin_Icc_eq_nhdsLE hcb] at h
      obtain ⟨e, he, hsub⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 h
      exact ⟨max e c, ⟨le_max_right _ _, max_lt he hcb⟩,
        fun s hs => hsub ⟨(le_max_left _ _).trans hs.1, hs.2⟩⟩
    have hlt : T e < T b := hm ⟨he.1, he.2.le⟩ (right_mem_Icc.2 hcb.le) he.2
    filter_upwards [Icc_mem_nhdsLE hlt] with t ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc he.2.le
      (hT.mono (Icc_subset_Icc he.1 le_rfl)) ht
    exact hsub s hs

variable {Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞} {δ : ℝ}

/-- **A ribbon of the plane between two cuts at which a line shear straightens it** is, after
the shear, a graph over the height at rest near both cuts and framed to the front. -/
theorem IsLineShear.exists_restGraph (hΦ : IsLineShear Φ δ) {C : Type u} [Category.{v} C]
    {γ ν : ℝ → ℝ × ℝ × ℝ} {lo hi l₀ l₁ : ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hlt : lo < hi) (hsub : Icc lo hi ⊆ U)
    (hγ : ContDiffOn ℝ ∞ γ U) (hν : ContDiffOn ℝ ∞ ν U)
    (hcentred : ∀ s ∈ Icc lo hi, (γ s).1 = 1 / 2)
    (hrise : ∀ s ∈ Icc lo hi, 0 < (deriv γ s).2.2) (hframed : ∀ s ∈ Icc lo hi, 0 < (ν s).1)
    (h₀ : (γ lo).2.2 = l₀) (h₁ : (γ hi).2.2 = l₁)
    (hs₀ : IsStraightenedAt Φ γ lo) (hs₁ : IsStraightenedAt Φ γ hi)
    (hf₀ : ∀ᶠ s in 𝓝[Icc lo hi] lo, HasFrontFraming γ ν s)
    (hf₁ : ∀ᶠ s in 𝓝[Icc lo hi] hi, HasFrontFraming γ ν s) :
    ∃ y w : ℝ → ℝ, ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ w ∧
      (∀ᶠ t in 𝓝 l₀, y t = (γ lo).2.1 ∧ w t = 0) ∧
      (∀ᶠ t in 𝓝 l₁, y t = (γ hi).2.1 ∧ w t = 0) ∧
      (∀ t ∈ Icc l₀ l₁, ∃ s ∈ Icc lo hi, (γ s).2.2 = t ∧ y t = (Φ (γ s)).2.1) ∧
      ∀ (σ : ℝ) (X : C),
        curveFigureOn (Icc lo hi) (⇑Φ ∘ γ) (fun s => fderiv ℝ Φ (γ s) (ν s)) σ X =
          curveFigureOn (Icc l₀ l₁) (fun t => ((1 / 2 : ℝ), y t, t)) (fun t => (1, w t, 0))
            σ X := by
  have hd : Differentiable ℝ Φ := Φ.contMDiff.contDiff.differentiable (by simp)
  set g := ⇑Φ ∘ γ
  set v := fun s => fderiv ℝ Φ (γ s) (ν s) with hv
  have hγd : ∀ s ∈ U, DifferentiableAt ℝ γ s := fun s hs =>
    (hγ.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  have hg : ContDiffOn ℝ ∞ g U := Φ.contMDiff.contDiff.comp_contDiffOn hγ
  have hvc : ContDiffOn ℝ ∞ v U :=
    ((Φ.contMDiff.contDiff.fderiv_right (m := ∞) (by simp)).comp_contDiffOn hγ).clm_apply hν
  have hgd : ∀ s ∈ Icc lo hi, deriv g s = fderiv ℝ Φ (γ s) (deriv γ s) := fun s hs =>
    fderiv_comp_deriv s (hd _) (hγd s (hsub hs))
  have hgT : ∀ s, (g s).2.2 = (γ s).2.2 := fun s => (hΦ.coords _).2
  have hgX : ∀ s ∈ Icc lo hi, (deriv γ s).1 = 0 := fun s hs => by
    have h := hasFDerivAt_fst.comp_hasDerivAt s (hγd s (hsub hs)).hasDerivAt
    exact h.deriv.symm.trans ((RibbonGraphB.deriv_eq_of_eqOn_Icc hlt h.differentiableAt
      (differentiableAt_const (1 / 2 : ℝ)) hcentred hs).trans (deriv_const _ _))
  have hgrise : ∀ s ∈ Icc lo hi, 0 < (deriv g s).2.2 := fun s hs => by
    rw [hgd s hs, (hΦ.fderiv_coords _ _).2]
    exact hrise s hs
  have hx₀ : ∀ s ∈ Icc lo hi, (deriv g s).1 = 0 := fun s hs => by
    rw [hgd s hs, (hΦ.fderiv_coords _ _).1, hgX s hs]
  obtain ⟨η, hη, p, w, hp, hw, hat, hwz, hfig⟩ := exists_heightGraph (C := C) hlt hU hsub hg hvc
    hgrise
    fun s hs => by
      rw [hx₀ s hs, mul_zero, sub_zero, (hΦ.fderiv_coords _ _).1]
      exact hframed s hs
  simp only [hgT, h₀, h₁] at hp hw hfig
  have hT : ContinuousOn (fun s => (γ s).2.2) (Icc lo hi) :=
    ((hγ.continuousOn.mono hsub).snd).snd
  have hmono : StrictMonoOn (fun s => (γ s).2.2) (Icc lo hi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc lo hi) hT fun s hs => ?_
    have hs' := interior_subset hs
    have h := hasFDerivAt_snd.comp_hasDerivAt s
      (hasFDerivAt_snd.comp_hasDerivAt s (hγd s (hsub hs')).hasDerivAt)
    exact (hrise s hs').trans_eq h.deriv.symm
  have hpat : ∀ s ∈ Icc lo hi, p (γ s).2.2 = (1 / 2, (Φ (γ s)).2.1) := fun s hs => by
    have h := (hat s hs).self_of_nhds
    rw [hgT] at h
    rw [h, show (g s).1 = 1 / 2 from (hΦ.coords _).1.trans (hcentred s hs)]
    rfl
  have hup : ∀ c ∈ Icc lo hi, IsStraightenedAt Φ γ c →
      (∀ᶠ s in 𝓝[Icc lo hi] c, HasFrontFraming γ ν s) →
      ∀ᶠ s in 𝓝[Icc lo hi] c, (p (γ s).2.2).2 = (γ c).2.1 ∧ w (γ s).2.2 = 0 := by
    intro c hc hst hfr
    filter_upwards [hst.eventually_upright
      (eventually_of_mem (hU.mem_nhds (hsub hc)) hγd) hfr, self_mem_nhdsWithin]
      with s hs hsI
    refine ⟨by rw [hpat s hsI]; exact hs.1, ?_⟩
    have hne := (hgrise s hsI).ne'
    rw [← hgT]
    refine hwz s hsI ⟨(v s).1, ?_, (v s).2.2 / (deriv g s).2.2, ?_⟩
    · rw [hv, (hΦ.fderiv_coords _ _).1]
      exact hframed s hsI
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [hx₀ s hsI]
      · simpa [g, hs.2.1] using hs.2.2
      · simp [div_mul_cancel₀ _ hne]
  obtain ⟨hev₀, hev₁⟩ := eventually_height_of_param hlt hT hmono
    (P := fun t => (p t).2 = (γ lo).2.1 ∧ w t = 0)
  have e₀ := hev₀ (hup lo (left_mem_Icc.2 hlt.le) hs₀ hf₀)
  have e₁ := (eventually_height_of_param hlt hT hmono
    (P := fun t => (p t).2 = (γ hi).2.1 ∧ w t = 0)).2
    (hup hi (right_mem_Icc.2 hlt.le) hs₁ hf₁)
  rw [h₀] at e₀
  rw [h₁] at e₁
  have hl : l₀ < l₁ := h₀ ▸ h₁ ▸ hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  have hin : ∀ t ∈ Icc l₀ l₁, Ioo (l₀ - η) (l₁ + η) ∈ 𝓝 t := fun t ht =>
    Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨y, hy, hye, hy₀, hy₁⟩ := exists_restAtEnds (f := fun t => (p t).2) hl
    (fun t ht => ((hp.contDiffAt (hin t (Ioo_subset_Icc_self ht))).snd))
    (e₀.mono fun t h => h.1) (e₁.mono fun t h => h.1)
  obtain ⟨W, hW, hWe, hW₀, hW₁⟩ := exists_restAtEnds hl
    (fun t ht => hw.contDiffAt (hin t (Ioo_subset_Icc_self ht)))
    (e₀.mono fun t h => h.2) (e₁.mono fun t h => h.2)
  have himage : ∀ t ∈ Icc l₀ l₁, ∃ s ∈ Icc lo hi, (γ s).2.2 = t := fun t ht => by
    rw [← h₀, ← h₁] at ht
    exact intermediate_value_Icc hlt.le hT ht
  refine ⟨y, W, hy, hW, hy₀.and hW₀, hy₁.and hW₁, fun t ht => ?_, fun σ X => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := himage t ht
    exact ⟨s, hs, rfl, (hye ht).trans (congrArg Prod.snd (hpat s hs))⟩
  rw [hfig σ X]
  have hp1 : ∀ t ∈ Icc l₀ l₁, ((p t).1, (p t).2, t) = ((1 / 2 : ℝ), y t, t) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := himage t ht
    rw [(hye ht).trans (congrArg Prod.snd (hpat s hs)), hpat s hs]
  have hd' : ∀ t ∈ Icc l₀ l₁, deriv (fun t => ((p t).1, (p t).2, t)) t =
      deriv (fun t => ((1 / 2 : ℝ), y t, t)) t := fun t ht => by
    have hpd := (hp.contDiffAt (hin t ht)).differentiableAt (by simp)
    exact RibbonGraphB.deriv_eq_of_eqOn_Icc hl (hpd.fst.prodMk (hpd.snd.prodMk differentiableAt_id))
      ((differentiableAt_const _).prodMk
        ((hy.differentiable (by simp) t).prodMk differentiableAt_id)) hp1 ht
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor <;>
  · rintro ⟨t, ht, x, hx, y', hy', e, rfl⟩
    exact ⟨t, ht, x, hx, y', hy', e, by simp [hd' t ht, hp1 t ht, hWe ht]⟩

/-- The piece of a ribbon of the coupon between its two cuts, `c` being the parameter of the
crossing with the cut next to the coupon. -/
def betweenCuts (top : Bool) (a b c : Fin 3 → ℝ) (k : Fin 3) : Set ℝ :=
  if top then Icc (c k) (b k) else Icc (a k) (c k)

/-- **The three ribbons of a coupon between their two cuts**, sheared, are the three graphs of
the slab of the cup (`top`), resp. of the cap. -/
theorem IsHalfData.exists_split {C : Type u} [Category.{v} C] {top : Bool} {a b : Fin 3 → ℝ}
    {γ ν : Fin 3 → ℝ → ℝ × ℝ × ℝ}
    {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {x : Fin 3 → ℝ} (h : IsHalfData top a b γ ν κ x) {c : Fin 3 → ℝ}
    (hc : ∀ k, c k ∈ Icc (a k) (b k))
    (hcut : ∀ k, (γ k (c k)).2.2 = arcParam (lowCut top) (highCut top) (!top))
    (hΦ : IsLineShear Φ δ) (hs : ∀ k, IsStraightenedAt Φ (γ k) (c k))
    (hs' : ∀ k, IsStraightenedAt Φ (γ k) (arcParam (a k) (b k) top)) :
    ∃ (η : ℝ) (y : Fin 3 → ℝ → ℝ) (μ : Fin 3 → ℝ → ℝ × ℝ), (0 < η ∧ η < 1 / 16) ∧
      (∀ i, ContDiffOn ℝ ∞ (y i) (Ioo (lowCut top - η) (highCut top + η))) ∧
      (∀ i, ContDiffOn ℝ ∞ (μ i) (Ioo (lowCut top - η) (highCut top + η))) ∧
      (∀ t ∈ Icc (lowCut top) (highCut top), 0 < y 0 t ∧ y 0 t < y 1 t ∧ y 1 t < 1 / 2 ∧
        3 / 4 < y 2 t ∧ y 2 t < 1) ∧
      (∀ i, ∀ t ∈ Icc (lowCut top) (highCut top), 0 < (μ i t).1) ∧
      (∀ i, ∀ t ∈ Ioo (lowCut top - η) (lowCut top + η),
        y i t = y i (lowCut top) ∧ μ i t = μ i (lowCut top)) ∧
      (∀ i, ∀ t ∈ Ioo (highCut top - η) (highCut top + η),
        y i t = y i (highCut top) ∧ μ i t = μ i (highCut top)) ∧
      (∀ i, μ i (lowCut top) = (1, 0) ∧ μ i (highCut top) = (1, 0)) ∧
      (∀ k, y k (arcParam (lowCut top) (highCut top) (!top)) = (γ k (c k)).2.1 ∧
        y k (arcParam (lowCut top) (highCut top) top) =
          (γ k (arcParam (a k) (b k) top)).2.1) ∧
      ∀ (k : Fin 3) (σ : ℝ) (X : C),
        curveFigureOn (betweenCuts top a b c k) (⇑Φ ∘ γ k)
            (fun s => fderiv ℝ Φ (γ k s) (ν k s)) σ X =
          curveFigureOn (Icc (lowCut top) (highCut top)) (fun t => ((1 / 2 : ℝ), y k t, t))
            (fun t => ((μ k t).1, (μ k t).2, 0)) σ X := by
  have hll : lowCut top < highCut top := by cases top <;> norm_num [lowCut, highCut]
  set lo : Fin 3 → ℝ := fun k => if top then c k else a k
  set hi : Fin 3 → ℝ := fun k => if top then b k else c k
  have hends : ∀ k, Icc (lo k) (hi k) ⊆ Icc (a k) (b k) ∧ (γ k (lo k)).2.2 = lowCut top ∧
      (γ k (hi k)).2.2 = highCut top ∧ IsStraightenedAt Φ (γ k) (lo k) ∧
      IsStraightenedAt Φ (γ k) (hi k) := fun k => by
    have hcut := hcut k
    have hface := h.face k
    have hs' := hs' k
    cases top <;> simp only [lo, hi, arcParam, Bool.not_false, Bool.not_true, if_true, if_false,
      Bool.false_eq_true] at hcut hface hs' ⊢
    · exact ⟨Icc_subset_Icc le_rfl (hc k).2, hface, hcut, hs', hs k⟩
    · exact ⟨Icc_subset_Icc (hc k).1 le_rfl, hcut, hface, hs k, hs'⟩
  have hlh : ∀ k, lo k < hi k := fun k => by
    obtain ⟨-, e₀, e₁, -, -⟩ := hends k
    have hle : lo k ≤ hi k := by
      cases top <;> simp only [lo, hi, if_true, if_false, Bool.false_eq_true]
      exacts [(hc k).1, (hc k).2]
    refine hle.lt_of_ne fun e => hll.ne ?_
    rw [← e₀, ← e₁, e]
  have hend : ∀ k, lo k ∈ Icc (a k) (b k) ∧ hi k ∈ Icc (a k) (b k) := fun k =>
    ⟨(hends k).1 (left_mem_Icc.2 (hlh k).le), (hends k).1 (right_mem_Icc.2 (hlh k).le)⟩
  have hgraph : ∀ k, ∃ y w : ℝ → ℝ, ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ w ∧
      (∀ᶠ t in 𝓝 (lowCut top), y t = (γ k (lo k)).2.1 ∧ w t = 0) ∧
      (∀ᶠ t in 𝓝 (highCut top), y t = (γ k (hi k)).2.1 ∧ w t = 0) ∧
      (∀ t ∈ Icc (lowCut top) (highCut top),
        ∃ s ∈ Icc (lo k) (hi k), (γ k s).2.2 = t ∧ y t = (Φ (γ k s)).2.1) ∧
      ∀ (σ : ℝ) (X : C),
        curveFigureOn (Icc (lo k) (hi k)) (⇑Φ ∘ γ k) (fun s => fderiv ℝ Φ (γ k s) (ν k s)) σ X =
          curveFigureOn (Icc (lowCut top) (highCut top)) (fun t => ((1 / 2 : ℝ), y t, t))
            (fun t => (1, w t, 0)) σ X := fun k => by
    obtain ⟨hsub, e₀, e₁, s₀, s₁⟩ := hends k
    obtain ⟨U, hU, hUsub, hγ, hν⟩ := h.smooth_ribbon k
    exact hΦ.exists_restGraph hU (hlh k) (hsub.trans hUsub) hγ hν
      (fun s hs => h.centred k s (hsub hs)) (fun s hs => h.rises k s (hsub hs))
      (fun s hs => h.framed k s (hsub hs)) e₀ e₁ s₀ s₁
      ((h.front k _ (hend k).1 (Or.inl e₀)).filter_mono (nhdsWithin_mono _ hsub))
      ((h.front k _ (hend k).2 (Or.inr e₁)).filter_mono (nhdsWithin_mono _ hsub))
  choose y w hy hw h₀ h₁ hon hfig using hgraph
  obtain ⟨η, hη, hη', hr₀, hr₁⟩ : ∃ η > (0 : ℝ), η < 1 / 16 ∧
      (∀ k, ∀ t ∈ Ioo (lowCut top - η) (lowCut top + η), y k t = (γ k (lo k)).2.1 ∧ w k t = 0) ∧
      ∀ k, ∀ t ∈ Ioo (highCut top - η) (highCut top + η),
        y k t = (γ k (hi k)).2.1 ∧ w k t = 0 := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h₀)
    obtain ⟨ε', hε', hb'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h₁)
    refine ⟨min (min ε ε') (1 / 32), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun k t ht => hb ?_ k, fun k t ht => hb' ?_ k⟩ <;>
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (min ε ε') (1 / 32 : ℝ),
        min_le_left ε ε', min_le_right ε ε']
  have hmid : ∀ l, l ∈ Ioo (l - η) (l + η) := fun l => ⟨by linarith, by linarith⟩
  refine ⟨η, y, fun k t => (1, w k t), ⟨hη, hη'⟩, fun k => (hy k).contDiffOn,
    fun k => (contDiff_const.prodMk (hw k)).contDiffOn, fun t ht => ?_,
    fun _ _ _ => one_pos, fun k t ht => ?_, fun k t ht => ?_, fun k => ⟨?_, ?_⟩, fun k => ?_,
    fun k σ X => ?_⟩
  · obtain ⟨s₀, hs₀, e₀, v₀⟩ := hon 0 t ht
    obtain ⟨s₁, hs₁, e₁, v₁⟩ := hon 1 t ht
    obtain ⟨s₂, hs₂, e₂, v₂⟩ := hon 2 t ht
    have m₀ := (hends 0).1 hs₀
    have m₁ := (hends 1).1 hs₁
    have m₂ := (hends 2).1 hs₂
    have p₁ := h.place 1 s₁ m₁
    have p₂ := h.place 2 s₂ m₂
    have d0 : (0 : ℝ) ∈ dividingLines := by simp [dividingLines]
    have d1 : (1 : ℝ) ∈ dividingLines := by simp [dividingLines]
    have dh : (1 / 2 : ℝ) ∈ dividingLines := by simp [dividingLines]
    have dq : (3 / 4 : ℝ) ∈ dividingLines := by simp [dividingLines]
    rw [v₀, v₁, v₂]
    refine ⟨(hΦ.mem_Ioo d0 d1 (h.place 0 s₀ m₀)).1, ?_,
      (hΦ.mem_Ioo d0 dh ⟨p₁.1, h.left s₁ m₁ (e₁ ▸ ht)⟩).2,
      (hΦ.mem_Ioo dq d1 ⟨h.right s₂ m₂ (e₂ ▸ ht), p₂.2⟩).1,
      (hΦ.mem_Ioo d0 d1 p₂).2⟩
    exact (hΦ.lt_iff ((h.centred 0 s₀ m₀).trans (h.centred 1 s₁ m₁).symm) (e₀.trans e₁.symm)).2
      (h.order 0 1 (by decide) s₀ m₀ s₁ m₁ (e₀.trans e₁.symm))
  · exact ⟨(hr₀ k t ht).1.trans (hr₀ k _ (hmid _)).1.symm,
      Prod.ext rfl ((hr₀ k t ht).2.trans (hr₀ k _ (hmid _)).2.symm)⟩
  · exact ⟨(hr₁ k t ht).1.trans (hr₁ k _ (hmid _)).1.symm,
      Prod.ext rfl ((hr₁ k t ht).2.trans (hr₁ k _ (hmid _)).2.symm)⟩
  · simp only [(hr₀ k _ (hmid _)).2]
  · simp only [(hr₁ k _ (hmid _)).2]
  · have a₀ := (hr₀ k _ (hmid _)).1
    have a₁ := (hr₁ k _ (hmid _)).1
    cases top <;> simp only [lo, hi, arcParam, Bool.not_false, Bool.not_true, if_true, if_false,
      Bool.false_eq_true] at a₀ a₁ ⊢ <;> exact ⟨by assumption, by assumption⟩
  · have e : betweenCuts top a b c k = Icc (lo k) (hi k) := by cases top <;> rfl
    rw [e]
    exact hfig k σ X

end BordismPresentation.ModularFunctor

end
