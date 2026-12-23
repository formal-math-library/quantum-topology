import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.EdgeLift
import Mathlib.Topology.UrysohnsLemma

/-!
# A side cut out by a two-sided closed set

In a simply connected space let a connected closed set in a side meet the edge, be two-sided near
itself, and on the edge bound a part that lies on one of its sides. Then the closed set bounds a
part of the side, on that side of it: the class dual to the set has a lift on the edge, so on the
side. Such a part is the only one.

## Main results

* `Canon.exists_sidedPart`
* `Canon.mem_iff_of_agree`
* `IsPreconnected.mem_iff_of_eventually`
-/

noncomputable section

open Set Filter Function Topology

/-- A set that is locally constant on a preconnected set holds all of it or none. -/
theorem IsPreconnected.mem_iff_of_eventually {X : Type*} [TopologicalSpace X] {C A : Set X}
    (hC : IsPreconnected C) (h : ∀ x ∈ C, ∀ᶠ y in 𝓝[C] x, y ∈ A ↔ x ∈ A) {x y : X} (hx : x ∈ C)
    (hy : y ∈ C) : x ∈ A ↔ y ∈ A := by
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  have hloc : IsLocallyConstant fun v : C => (v : X) ∈ A := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have hv := h v v.2
    rw [← map_nhds_subtype_val, eventually_map] at hv
    exact hv.mono fun w hw => propext hw
  exact iff_of_eq (hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩)

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Sets that are locally constant in a preconnected space off a set and agree near it are equal
off it. -/
theorem mem_iff_of_agree {Z T W W' : Set X} (hZ : IsPreconnected Z) (hTc : IsClosed T)
    (hT : (Z ∩ T).Nonempty)
    (hW : ∀ x ∈ Z \ T, ∀ᶠ y in 𝓝[Z] x, (y ∈ W ↔ x ∈ W))
    (hW' : ∀ x ∈ Z \ T, ∀ᶠ y in 𝓝[Z] x, (y ∈ W' ↔ x ∈ W'))
    (hagree : ∀ x ∈ Z ∩ T, ∀ᶠ y in 𝓝[Z] x, y ∉ T → (y ∈ W ↔ y ∈ W')) {x : X} (hx : x ∈ Z \ T) :
    x ∈ W ↔ x ∈ W' := by
  set p : X → Prop := fun y => y ∈ T ∨ (y ∈ W ↔ y ∈ W')
  have key : ∀ y ∈ Z, ∀ᶠ z in 𝓝[Z] y, p z ↔ p y := fun y hy => by
    by_cases hyT : y ∈ T
    · filter_upwards [hagree y ⟨hy, hyT⟩] with z hz
      exact iff_of_true ((em (z ∈ T)).imp id hz) (.inl hyT)
    · filter_upwards [hW y ⟨hy, hyT⟩, hW' y ⟨hy, hyT⟩,
        nhdsWithin_le_nhds (hTc.isOpen_compl.mem_nhds hyT)] with z h h' (hzT : z ∉ T)
      simp only [p, hzT, hyT, false_or, h, h']
  obtain ⟨e, he, heT⟩ := hT
  have heq : x ∈ {y | p y} ↔ e ∈ {y | p y} := hZ.mem_iff_of_eventually key hx.1 he
  exact (heq.2 (.inl heT)).resolve_left hx.2

/-- A two-sided closed set in a side that bounds, on one of its sides, a part of the connected
edge bounds a part of the side there. -/
theorem exists_sidedPart [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {h : X → ℝ} (hh : Continuous h) (hE : IsPreconnected {x | h x = 0}) {T A E : Set X}
    (hT : IsClosed T) (hTs : T ⊆ {x | 0 ≤ h x}) (hTc : IsPreconnected T)
    (hTe : (T ∩ {x | h x = 0}).Nonempty)
    (hA : ∀ᶠ x in 𝓝ˢ T, 0 ≤ h x → x ∉ T → ∀ᶠ y in 𝓝 x, 0 ≤ h y → (y ∈ A ↔ x ∈ A))
    (hEloc : ∀ x, h x = 0 → x ∉ T → ∀ᶠ y in 𝓝 x, h y = 0 → (y ∈ E ↔ x ∈ E))
    (hAE : ∀ x ∈ T, h x = 0 → ∀ᶠ y in 𝓝 x, h y = 0 → y ∉ T → (y ∈ E ↔ y ∈ A)) :
    ∃ W : Set X, IsClosed W ∧ W ⊆ {x | 0 ≤ h x} ∧ T ⊆ W ∧
      (∀ x, h x = 0 → x ∉ T → (x ∈ W ↔ x ∈ E)) ∧
      (∀ x ∈ T, ∀ᶠ y in 𝓝 x, 0 ≤ h y → y ∉ T → (y ∈ W ↔ y ∈ A)) ∧
      ∀ x, 0 ≤ h x → x ∉ T → ∀ᶠ y in 𝓝 x, 0 ≤ h y → (y ∈ W ↔ x ∈ W) := by
  classical
  obtain ⟨V, hV, hTV, hVA⟩ := eventually_nhdsSet_iff_exists.1 hA
  obtain ⟨C, hC, hTC, hCV⟩ := normal_exists_closure_subset hT hV hTV
  obtain ⟨d, hd0, hd1, hd01⟩ := exists_continuous_zero_one_of_isClosed hT hC.isClosed_compl
    (disjoint_left.2 fun x hx hx' => hx' (hTC hx))
  set side := {x | 0 ≤ h x}
  set edge := {x | h x = 0}
  have hside : IsClosed side := isClosed_le continuous_const hh
  -- the branch near the set: a half on it, towards one on `A` and towards zero off `A`
  let j : X → ℝ := fun x => if x ∈ A then (d x - 1) / 2 else (1 - d x) / 2
  let ρ : X → ℝ := fun x => if x ∈ closure C then j x else 0
  have hρd : ∀ x, d x = 1 → ρ x = 0 := fun x hx => by simp [ρ, j, hx]
  have hout : ∀ x, x ∉ closure C → ∀ᶠ y in 𝓝 x, ρ y = 0 := fun x hx =>
    (isClosed_closure.isOpen_compl.eventually_mem hx).mono fun y hy => if_neg hy
  -- off the set the branch is continuous on the side
  have hρ : ∀ x ∈ side, x ∉ T → ContinuousWithinAt ρ side x := fun x hx hxT => by
    by_cases hxC : x ∈ closure C
    · have hloc := hVA x (hCV hxC) hx hxT
      have hj : ∀ᶠ y in 𝓝[side] x, j y =
          (if x ∈ A then (d y - 1) / 2 else (1 - d y) / 2) := by
        filter_upwards [nhdsWithin_le_nhds hloc, self_mem_nhdsWithin] with y hy hys
        simp only [j, hy hys]
      have hjc : ContinuousWithinAt j side x := by
        refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hj (by simp [j])
        split_ifs <;> exact (by fun_prop : Continuous _).continuousWithinAt
      by_cases hxi : x ∈ C
      · exact hjc.congr_of_eventuallyEq (nhdsWithin_le_nhds
          ((hC.eventually_mem hxi).mono fun y hy => if_pos (subset_closure hy)))
          (if_pos hxC)
      · have h0 : ρ x = 0 := hρd x (hd1 hxi)
        have hj0 : j x = 0 := by simpa [ρ, hxC] using h0
        rw [ContinuousWithinAt, h0]
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [Metric.tendsto_nhds.1 hjc ε hε] with y hy
        by_cases hyC : y ∈ closure C
        · rw [show ρ y = j y from if_pos hyC]
          rwa [hj0] at hy
        · rw [show ρ y = 0 from if_neg hyC]
          simpa using hε
    · exact continuousWithinAt_const.congr_of_eventuallyEq (nhdsWithin_le_nhds (hout x hxC))
        (if_neg hxC)
  -- at the set its translates agree up to whole numbers
  let f : X → ℝ := fun x => if x ∈ T then 1 / 2 else ρ x + if x ∈ A then 1 else 0
  have hf : ∀ x ∈ T, ContinuousWithinAt f side x := fun x hx => by
    rw [ContinuousWithinAt, show f x = 1 / 2 from if_pos hx]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hdT : d x = 0 := hd0 hx
    filter_upwards [nhdsWithin_le_nhds (hC.eventually_mem (hTC hx)),
      nhdsWithin_le_nhds (Metric.tendsto_nhds.1 (d.continuous.tendsto x) ε hε)] with y hy hyd
    rw [hdT, Real.dist_eq, sub_zero] at hyd
    rw [Real.dist_eq]
    by_cases hyT : y ∈ T
    · rw [show f y = 1 / 2 from if_pos hyT]
      simpa using hε
    · have hy' : f y = ρ y + if y ∈ A then 1 else 0 := if_neg hyT
      rw [hy', show ρ y = j y from if_pos (subset_closure hy)]
      have := abs_lt.1 hyd
      by_cases hyA : y ∈ A <;> simp only [j, hyA, if_true, if_false] <;>
        exact abs_lt.2 ⟨by linarith, by linarith⟩
  let g : X → Circle := fun x => Circle.exp (2 * Real.pi * if x ∈ T then 1 / 2 else ρ x)
  have hexp : ∀ r : ℝ, ∀ n : ℝ, n = 0 ∨ n = 1 →
      Circle.exp (2 * Real.pi * (r + n)) = Circle.exp (2 * Real.pi * r) := by
    rintro r n (rfl | rfl)
    · simp
    · rw [mul_add, mul_one, Circle.exp_add_two_pi]
  have hgf : ∀ x, g x = Circle.exp (2 * Real.pi * f x) := fun x => by
    by_cases hx : x ∈ T
    · simp [g, f, hx]
    · simp only [g, f, if_neg hx]
      exact (hexp _ _ (by by_cases hxA : x ∈ A <;> simp [hxA])).symm
  have hg : ContinuousOn g side := fun x hx => by
    by_cases hxT : x ∈ T
    · exact ((by fun_prop : Continuous fun r : ℝ => Circle.exp (2 * Real.pi * r)).continuousAt
        |>.comp_continuousWithinAt (hf x hxT)).congr_of_eventuallyEq
          (Eventually.of_forall hgf) (hgf x)
    · exact ((by fun_prop : Continuous fun r : ℝ => Circle.exp (2 * Real.pi * r)).continuousAt
        |>.comp_continuousWithinAt (hρ x hx hxT)).congr_of_eventuallyEq
          (((hT.isOpen_compl.eventually_mem hxT).filter_mono nhdsWithin_le_nhds).mono fun y hy => by
            simp [g, show y ∉ T from hy]) (by simp [g, hxT])
  -- the lift on the edge
  let θE : X → ℝ := fun x => if x ∈ T then 1 / 2 else ρ x + if x ∈ E then 1 else 0
  have hes : edge ⊆ side := fun x hx => Eq.ge hx
  have hθE : ContinuousOn θE edge := fun x hx => by
    by_cases hxT : x ∈ T
    · refine ((hf x hxT).mono hes).congr_of_eventuallyEq ?_ (by simp [f, θE, hxT])
      filter_upwards [nhdsWithin_le_nhds (hAE x hxT hx), self_mem_nhdsWithin] with y hy hye
      by_cases hyT : y ∈ T
      · simp [θE, f, hyT]
      · simp [θE, f, hyT, hy hye hyT]
    · refine (((hρ x (hes hx) hxT).mono hes).add
        (continuousWithinAt_const (b := if x ∈ E then (1 : ℝ) else 0))).congr_of_eventuallyEq ?_
        (by simp [θE, hxT])
      filter_upwards [nhdsWithin_le_nhds (hEloc x hx hxT), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hT.isOpen_compl.eventually_mem hxT)] with y hy hye hyT
      simp [θE, show y ∉ T from hyT, hy hye]
  have hθEg : ∀ x, g x = Circle.exp (2 * Real.pi * θE x) := fun x => by
    by_cases hx : x ∈ T
    · simp [g, θE, hx]
    · simp only [g, θE, if_neg hx]
      exact (hexp _ _ (by by_cases hxE : x ∈ E <;> simp [hxE])).symm
  obtain ⟨θ, hθ, hθg⟩ := Sutured.HasLiftOn.side_of_edge hh hg
    ⟨fun x => 2 * Real.pi * θE x, continuousOn_const.mul hθE, fun x _ => (hθEg x).symm⟩
  -- made to agree with it on the edge
  obtain ⟨e, heT, he⟩ := hTe
  let L : X → ℝ := fun x => θ x / (2 * Real.pi) - (θ e / (2 * Real.pi) - θE e)
  have hL : ContinuousOn L side := (hθ.div_const _).sub continuousOn_const
  have hint : ∀ {S : Set X} {F : X → ℝ}, S ⊆ side → IsPreconnected S → e ∈ S →
      ContinuousOn F S → (∀ x, g x = Circle.exp (2 * Real.pi * F x)) → F e = θE e →
      ∀ x ∈ S, L x = F x := by
    intro S F hS hSc heS hF hFg hFe x hx
    have hmem : ∀ y ∈ S, θ y / (2 * Real.pi) - F y ∈ range ((↑) : ℤ → ℝ) := fun y hy => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hθg y (hS hy)).trans (hFg y))
      exact ⟨m, by rw [hm]; field_simp; ring⟩
    have hpre : IsPreconnected ((fun y => θ y / (2 * Real.pi) - F y) '' S) :=
      hSc.image _ (((hθ.mono hS).div_const _).sub hF)
    have heq : θ x / (2 * Real.pi) - F x = θ e / (2 * Real.pi) - F e :=
      hpre.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ))
        Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range continuousOn_id
        (fun r hr => by obtain ⟨y, hy, rfl⟩ := hr; exact hmem y hy)
        (mem_image_of_mem _ hx) (mem_image_of_mem _ heS)
    simp only [L]
    linarith
  have hLE : ∀ x ∈ edge, L x = θE x := hint hes hE he hθE hθEg rfl
  have hLT : ∀ x ∈ T, L x = 1 / 2 := fun x hx => by
    refine hint (F := fun y => if y ∈ T then 1 / 2 else θE y) hTs hTc heT
      (continuousOn_const.congr fun y hy => if_pos hy) (fun y => ?_) (by simp [heT, θE]) x hx
      |>.trans (if_pos hx)
    by_cases hy : y ∈ T <;> simp [hy, hθEg y, θE]
  -- off the set the lift less the branch is a whole number
  let c : X → ℝ := fun x => L x - ρ x
  have hc : ∀ x ∈ side, x ∉ T → ∃ m : ℤ, c x = m := fun x hx hxT => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hθg x hx).trans
      (show g x = Circle.exp (2 * Real.pi * ρ x) by simp [g, hxT]))
    obtain ⟨n, hn⟩ : ∃ n : ℤ, θ e / (2 * Real.pi) - θE e = n := by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hθg e (hes he)).trans (hθEg e))
      exact ⟨n, by rw [hn]; field_simp; ring⟩
    exact ⟨m - n, by simp only [c, L, hn, hm]; push_cast; field_simp; ring⟩
  have hcc : ∀ x ∈ side, x ∉ T → ∀ᶠ y in 𝓝 x, 0 ≤ h y → y ∉ T ∧ (c y = 1 ↔ c x = 1) := by
    intro x hx hxT
    have hcx : ∀ᶠ y in 𝓝[side] x, |c y - c x| < 1 := by
      have := Metric.tendsto_nhds.1 ((hL x hx).sub (hρ x hx hxT)) 1 one_pos
      simp only [Real.dist_eq] at this
      exact this
    rw [eventually_nhdsWithin_iff] at hcx
    filter_upwards [hcx, hT.isOpen_compl.eventually_mem hxT] with y hy hyT hys
    obtain ⟨a, ha⟩ := hc x hx hxT
    obtain ⟨b, hb⟩ := hc y hys hyT
    have hab : a = b := by
      have h1 : |b - a| < 1 := by
        have := hy hys
        rw [ha, hb] at this
        exact_mod_cast this
      rw [Int.abs_lt_one_iff] at h1
      omega
    exact ⟨hyT, by rw [ha, hb, hab]⟩
  refine ⟨T ∪ {x | 0 ≤ h x ∧ x ∉ T ∧ c x = 1}, ?_, union_subset hTs fun x hx => hx.1,
    subset_union_left, fun x hx hxT => ?_, fun x hx => ?_, fun x hx hxT => ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro x hxW
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hxW
    by_cases hxs : 0 ≤ h x
    · filter_upwards [hcc x hxs hxW.1, hT.isOpen_compl.eventually_mem hxW.1] with y hy hyT
      rintro (hy' | ⟨hys, -, hy1⟩)
      exacts [hyT hy', hxW.2 ⟨hxs, hxW.1, (hy hys).2.1 hy1⟩]
    · filter_upwards [(isOpen_lt hh continuous_const).eventually_mem (not_le.1 hxs),
        hT.isOpen_compl.eventually_mem hxW.1] with y hy hyT
      rintro (hy' | ⟨hys, -⟩)
      exacts [hyT hy', (show h y < 0 from hy).not_ge hys]
  · have : c x = if x ∈ E then 1 else 0 := by simp [c, hLE x hx, θE, hxT]
    simp only [mem_union, hxT, false_or, mem_ofPred_eq, this, not_false_eq_true, true_and,
      show 0 ≤ h x from Eq.ge hx]
    split_ifs with hxE <;> simp [hxE]
  · have hcl : ∀ᶠ y in 𝓝[side] x, |(L y - f y) - (L x - f x)| < 1 / 2 := by
      have := Metric.tendsto_nhds.1 ((hL x (hTs hx)).sub (hf x hx)) (1 / 2) one_half_pos
      simp only [Real.dist_eq] at this
      exact this
    rw [eventually_nhdsWithin_iff] at hcl
    filter_upwards [hcl] with y hy hys hyT
    obtain ⟨m, hm⟩ := hc y hys hyT
    have hy' := hy hys
    rw [hLT x hx, show f x = 1 / 2 from if_pos hx, sub_self, sub_zero,
      show L y - f y = c y - if y ∈ A then 1 else 0 by simp [c, f, hyT]; ring, hm, abs_lt] at hy'
    simp only [mem_union, hyT, false_or, mem_ofPred_eq, hm, not_false_eq_true, true_and, hys]
    by_cases hyA : y ∈ A
    · simp only [hyA, if_true] at hy'
      have h0 : (0 : ℝ) < m := by linarith [hy'.1]
      have h2 : (m : ℝ) < 2 := by linarith [hy'.2]
      have : m = 1 := by
        have : 0 < m := by exact_mod_cast h0
        have : m < 2 := by exact_mod_cast h2
        omega
      simp [this, hyA]
    · simp only [hyA, if_false] at hy'
      refine iff_of_false (fun h1 => ?_) hyA
      rw [h1] at hy'
      linarith [hy'.2]
  · filter_upwards [hcc x hx hxT] with y hy hys
    obtain ⟨hyT, hyc⟩ := hy hys
    simp [hxT, hyT, hys, hx, hyc]

end Canon

end
