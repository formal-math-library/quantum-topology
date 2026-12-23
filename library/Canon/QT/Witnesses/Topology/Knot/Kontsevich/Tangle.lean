import Canon.Topology.Knot.Kontsevich.Tangle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations

noncomputable section

open Set Real Function
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace QT.Witnesses.Topology.Knot.Kontsevich.Tangle

theorem vec_zero (a b c : ℝ) : (!₂[a, b, c] : ℝ³) 0 = a := rfl
theorem vec_one (a b c : ℝ) : (!₂[a, b, c] : ℝ³) 1 = b := rfl
theorem vec_two (a b c : ℝ) : (!₂[a, b, c] : ℝ³) 2 = c := rfl

theorem hasDerivAt_vec {a b c : ℝ → ℝ} {da db dc x : ℝ} (ha : HasDerivAt a da x)
    (hb : HasDerivAt b db x) (hc : HasDerivAt c dc x) :
    HasDerivAt (fun t => (!₂[a t, b t, c t] : ℝ³)) !₂[da, db, dc] x := by
  have hd : HasDerivAt (fun t => ![a t, b t, c t]) ![da, db, dc] x :=
    hasDerivAt_pi.2 fun i => by fin_cases i; exacts [ha, hb, hc]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt x hd

theorem contDiff_vec {a b c : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ fun t => (!₂[a t, b t, c t] : ℝ³) :=
  contDiff_euclidean.2 fun i => by fin_cases i; exacts [ha, hb, hc]

/-- A smooth bump, positive exactly on `(1/4, 3/4)`, with values in `[0, 1]`. -/
def bump (s : ℝ) : ℝ := smoothTransition (4 * s - 1) * smoothTransition (3 - 4 * s)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul
    (smoothTransition.contDiff.comp (by fun_prop))

theorem bump_nonneg (s : ℝ) : 0 ≤ bump s :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem bump_le_one (s : ℝ) : bump s ≤ 1 :=
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)

theorem bump_eq_zero {s : ℝ} (hs : s ∉ Ioo (1 / 4) (3 / 4)) : bump s = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
  rcases hs with hs | hs
  · rw [bump, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [bump, smoothTransition.zero_of_nonpos (x := 3 - 4 * s) (by linarith), mul_zero]

theorem bump_half : bump (1 / 2) = 1 := by
  rw [bump, smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.one_of_one_le (by norm_num), mul_one]

/-- An admissible push-off profile: smooth, in `[0, 1]`, zero off `(1/4, 3/4)`. -/
structure Profile (b : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ b
  nonneg : ∀ s, 0 ≤ b s
  le_one : ∀ s, b s ≤ 1
  eq_zero : ∀ s, s ∉ Ioo (1 / 4) (3 / 4) → b s = 0

theorem profile_zero : Profile fun _ => 0 :=
  ⟨contDiff_const, fun _ => le_rfl, fun _ => zero_le_one, fun _ _ => rfl⟩

theorem profile_bump : Profile bump :=
  ⟨contDiff_bump, bump_nonneg, bump_le_one, fun _ => bump_eq_zero⟩

/-- The skeleton of a cap: one arc, no top point, two bottom points; the arc starts at the left
bottom point and ends at the right one. -/
def capSkel : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 0
  bottom := 2
  ends :=
    { toFun := fun p => .inr (if p.2 then 1 else 0)
      invFun := Sum.elim (fun k => k.elim0) fun k => (0, decide (k = 1))
      left_inv := fun p => by rcases p with ⟨j, b⟩; fin_cases j; cases b <;> rfl
      right_inv := fun x => by
        rcases x with k | k
        · exact k.elim0
        · fin_cases k <;> rfl }

/-- The cap `s ↦ (1 + s, b(s)/2, 4s(1 - s))`, its tail pushed off the plane `y = 0` by `b`. -/
def capArc (b : ℝ → ℝ) (s : ℝ) : ℝ³ := !₂[1 + s, b s / 2, 4 * s * (1 - s)]

theorem capArc_two (b : ℝ → ℝ) : (fun s => capArc b s 2) = fun s => 4 * s * (1 - s) := rfl

theorem hasDerivAt_height (s : ℝ) : HasDerivAt (fun s : ℝ => 4 * s * (1 - s)) (4 - 8 * s) s := by
  exact (((hasDerivAt_id' s).const_mul 4).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv
    (by ring)

theorem deriv_height : deriv (fun s : ℝ => 4 * s * (1 - s)) = fun s => 4 - 8 * s :=
  funext fun s => (hasDerivAt_height s).deriv

theorem deriv_deriv_height (s : ℝ) : deriv (deriv fun s : ℝ => 4 * s * (1 - s)) s = -8 := by
  rw [deriv_height]
  exact (((hasDerivAt_id' s).const_mul 8).const_sub 4).deriv.trans (by ring)

/-- Two parameters at the same height are equal or symmetric about `1/2`. -/
theorem height_eq {s s₀ : ℝ} (h : 4 * s * (1 - s) = 4 * s₀ * (1 - s₀)) :
    s = s₀ ∨ s = 1 - s₀ := by
  have : (s - s₀) * (s - (1 - s₀)) = 0 := by linear_combination (-1 / 4 : ℝ) * h
  rcases mul_eq_zero.1 this with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- The cap with push-off profile `b`, in the box of width `3` and height `2`. -/
def cap {b : ℝ → ℝ} (hb : Profile b) : _root_.Tangle capSkel where
  width := 3
  height := 2
  width_pos := by norm_num
  height_pos := by norm_num
  circ i := i.elim0
  arc _ := capArc b
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_vec (by fun_prop) (hb.contDiff.div_const _) (by fun_prop)
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ hd := by
    have d := hasDerivAt_vec ((hasDerivAt_id s).const_add 1)
      ((((hb.contDiff.differentiable (by simp)) s).hasDerivAt).div_const 2) (hasDerivAt_height s)
    have e := congrArg (· 0) (d.deriv.symm.trans hd)
    simp only at e
    norm_num at e
  injective := by
    rintro (⟨i, _⟩ | ⟨j, a, ha⟩) (⟨i', _⟩ | ⟨j', a', ha'⟩) e
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    have e0 := congrArg (· 0) e
    simp only [Sum.elim_inr, capArc, vec_zero, add_right_inj] at e0
    fin_cases j; fin_cases j'
    simp only [e0]
  topX k := k.elim0
  bottomX k := 1 + (k : ℕ)
  topX_strictMono k := k.elim0
  bottomX_strictMono _ _ h := by simpa using h
  topX_mem k := k.elim0
  bottomX_mem k := by
    fin_cases k <;> norm_num
  arc_end _ c := by
    cases c
    · show capArc b 0 = (!₂[1 + (((0 : Fin 2) : ℕ) : ℝ), 0, 0] : ℝ³)
      rw [capArc, hb.eq_zero 0 (by norm_num)]; ext i; fin_cases i <;> simp
    · show capArc b 1 = (!₂[1 + (((1 : Fin 2) : ℕ) : ℝ), 0, 0] : ℝ³)
      rw [capArc, hb.eq_zero 1 (by norm_num)]; ext i; fin_cases i <;> simp
  circ_mem i := i.elim0
  arc_mem _ s hs := by
    refine ⟨⟨by simp [capArc, vec_zero]; linarith [hs.1],
        by simp [capArc, vec_zero]; linarith [hs.2]⟩,
      ⟨by simp only [capArc, vec_one]; linarith [hb.nonneg s],
        by simp only [capArc, vec_one]; linarith [hb.le_one s]⟩,
      ⟨by simp only [capArc, vec_two]; nlinarith [hs.1, hs.2],
        by simp only [capArc, vec_two]; nlinarith [hs.1, hs.2]⟩⟩

/-- The planar cap `s ↦ (1 + s, 0, 4s(1 - s))`. -/
def planarCap : _root_.Tangle capSkel := cap profile_zero

/-- The cap with its tail `s ∈ (1/4, 3/4)` pushed out of the plane `y = 0`. -/
def pushedCap : _root_.Tangle capSkel := cap profile_bump

/-- The centre `(3/2, 0)` of the disks `D_t`. -/
def centre : ℝ → ℂ := fun _ => ⟨3 / 2, 0⟩

theorem mem_tube {b : ℝ → ℝ} (hb : Profile b) {s t₁ t₂ : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (h₁ : t₁ ≤ 4 * s * (1 - s)) (h₂ : 4 * s * (1 - s) ≤ t₂) :
    capArc b s ∈ Tangle.tube centre 2 t₁ t₂ := by
  refine ⟨⟨h₁, h₂⟩, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [capArc, vec_zero, vec_one, centre, Complex.sub_re, Complex.sub_im]
  have e1 : |1 + s - 3 / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e2 : |b s / 2 - 0| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hb.nonneg s], by linarith [hb.le_one s]⟩
  linarith

variable {b : ℝ → ℝ} (hb : Profile b)

theorem mem_image_cap {x : ℝ³} : x ∈ (cap hb).image ↔ ∃ s ∈ Icc (0 : ℝ) 1, capArc b s = x := by
  constructor
  · rintro ⟨(⟨i, _⟩ | ⟨j, s, hs⟩), rfl⟩
    · exact i.elim0
    · exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨.inr ((0 : Fin 1), ⟨s, hs⟩), rfl⟩

theorem isMorse_cap : (cap hb).IsMorse := by
  rintro (i | j) s _ _
  · exact i.elim0
  · show deriv (deriv fun s : ℝ => 4 * s * (1 - s)) s ≠ 0
    rw [deriv_deriv_height]; norm_num

theorem criticalSet_cap : (cap hb).criticalSet = {capArc b (1 / 2)} := by
  ext x
  constructor
  · rintro ⟨(i | j), s, -, hd, rfl⟩
    · exact i.elim0
    · change deriv (fun s : ℝ => 4 * s * (1 - s)) s = 0 at hd
      rw [deriv_height] at hd
      obtain rfl : s = 1 / 2 := by linarith
      rfl
  · rintro rfl
    refine ⟨.inr (0 : Fin 1), 1 / 2, by norm_num [TangleSkeleton.paramDomain], ?_, rfl⟩
    show deriv (fun s : ℝ => 4 * s * (1 - s)) (1 / 2) = 0
    rw [deriv_height]; norm_num

/-- The region `D`: heights `[3/4, 2]`, diameter `2`, centre `(3/2, 0)`. -/
abbrev region : Set ℝ³ := Tangle.tube centre 2 (3 / 4) 2

theorem mem_region (hb : Profile b) {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    capArc b s ∈ region :=
  mem_tube hb hs (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])

theorem critical_cap : (cap hb).criticalSet ∩ region = {capArc b (1 / 2)} := by
  rw [criticalSet_cap, inter_eq_left, singleton_subset_iff]
  exact mem_region hb ⟨by norm_num, by norm_num⟩

theorem image_diff_subset {b' : ℝ → ℝ} (hb' : Profile b') :
    (cap hb).image \ region ⊆ (cap hb').image \ region := by
  rintro x ⟨hx, hxD⟩
  obtain ⟨s, hs, rfl⟩ := (mem_image_cap hb).1 hx
  by_cases hs' : s ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · exact absurd (mem_region hb (Ioo_subset_Icc_self hs')) hxD
  have e : capArc b s = capArc b' s := by
    rw [capArc, capArc, hb.eq_zero s hs', hb'.eq_zero s hs']
  rw [e] at hxD ⊢
  exact ⟨(mem_image_cap hb').2 ⟨s, hs, rfl⟩, hxD⟩

/-- Off `[1/4, 3/4]` the two caps agree near `s`, so they have the same unit tangent at `s`. -/
theorem unitTangent_capArc (hb : Profile b) {b' : ℝ → ℝ} (hb' : Profile b') {s : ℝ}
    (hs : s ∉ Icc (1 / 4 : ℝ) (3 / 4)) :
    Tangle.unitTangent (capArc b) s = Tangle.unitTangent (capArc b') s := by
  have h : capArc b =ᶠ[nhds s] capArc b' := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with u hu
    have hu' : u ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h => hu (Ioo_subset_Icc_self h)
    rw [capArc, capArc, hb.eq_zero u hu', hb'.eq_zero u hu']
  rw [Tangle.unitTangent, Tangle.unitTangent, h.eq_of_nhds, h.deriv_eq]

theorem orientedImage_diff_subset {b' : ℝ → ℝ} (hb' : Profile b') (c : capSkel.Component) :
    {q ∈ Tangle.unitTangent ((cap hb).curve c) '' capSkel.paramDomain c | q.1 ∉ region} ⊆
      {q ∈ Tangle.unitTangent ((cap hb').curve c) '' capSkel.paramDomain c | q.1 ∉ region} := by
  rcases c with i | j
  · exact i.elim0
  rintro q ⟨⟨s, hs, rfl⟩, hq⟩
  have e : Tangle.unitTangent ((cap hb).curve (.inr j)) s =
      Tangle.unitTangent ((cap hb').curve (.inr j)) s :=
    unitTangent_capArc hb hb' fun h => hq (mem_region hb h)
  rw [e] at hq ⊢
  exact ⟨⟨s, hs, rfl⟩, hq⟩

theorem encard_pair_le (a c : ℝ) : ({a, c} : Set ℝ).encard ≤ 2 :=
  (encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num)

theorem meets_cap (t : ℝ) : ((cap hb).image ∩ Tangle.tube centre 2 t t).encard ≤ 2 := by
  have hsub : (cap hb).image ∩ Tangle.tube centre 2 t t ⊆
      capArc b '' {s | 4 * s * (1 - s) = t} := by
    rintro x ⟨hx, ht, -⟩
    obtain ⟨s, -, rfl⟩ := (mem_image_cap hb).1 hx
    exact ⟨s, le_antisymm ht.2 ht.1, rfl⟩
  by_cases h : ∃ s₀ : ℝ, 4 * s₀ * (1 - s₀) = t
  · obtain ⟨s₀, rfl⟩ := h
    have hS : {s | 4 * s * (1 - s) = 4 * s₀ * (1 - s₀)} ⊆ {s₀, 1 - s₀} := fun s hs =>
      height_eq hs
    exact (encard_le_encard (hsub.trans (image_mono hS))).trans
      ((encard_image_le _ _).trans (encard_pair_le _ _))
  · simp only [not_exists] at h
    have : {s | 4 * s * (1 - s) = t} = ∅ := eq_empty_of_forall_notMem fun s hs => h s hs
    rw [this, image_empty, subset_empty_iff] at hsub
    rw [hsub, encard_empty]; exact zero_le

/-- The special movement of the maximum of the planar cap `s ↦ (1 + s, 0, 4s(1 - s))` to the cap
whose tail `s ∈ (1/4, 3/4)` is pushed out of the plane `y = 0`: they differ only inside the tube
`D` over heights `[3/4, 2]` (disks of diameter `2` about `(3/2, 0)`), each has exactly one
critical point in `D` (its maximum at height `1`) and meets each disk `D_t` at most twice.
See more: cdm-vassiliev-book, §8.6.3, unnumbered, prose (pdf p. 243). -/
def capMove : planarCap.SpecialMovement pushedCap where
  centre := centre
  continuous_centre := continuous_const
  ε := 2
  ε_pos := two_pos
  bot := 3 / 4
  top := 2
  bot_lt_top := by norm_num
  isMorse := ⟨isMorse_cap _, isMorse_cap _⟩
  box := ⟨rfl, rfl⟩
  eq_off c := (orientedImage_diff_subset _ _ c).antisymm (orientedImage_diff_subset _ _ c)
  critical := ⟨⟨_, critical_cap _⟩, ⟨_, critical_cap _⟩⟩
  meets t _ := ⟨meets_cap _ t, meets_cap _ t⟩

/-- The movement is not the identity: the two caps have different images (the top of the pushed
cap is at `y = 1/2`, the planar cap lies in `y = 0`). -/
theorem planarCap_image_ne : planarCap.image ≠ pushedCap.image := by
  intro h
  have hx : capArc bump (1 / 2) ∈ planarCap.image :=
    h ▸ (mem_image_cap profile_bump).2 ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨s, -, hs⟩ := (mem_image_cap profile_zero).1 hx
  have e := congrArg (· 1) hs
  simp only [capArc, vec_one, bump_half] at e
  norm_num at e

end QT.Witnesses.Topology.Knot.Kontsevich.Tangle
