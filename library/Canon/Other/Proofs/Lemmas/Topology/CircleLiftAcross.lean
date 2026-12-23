import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.Clopen

/-!
# Lifts of circle-valued maps across thin closed sets

Let `Z` be closed, small neighbourhoods of whose points fall, off `Z`, into two preconnected sides
each of which comes arbitrarily near all points of `Z` there. A lift of a map to the circle off `Z`
then extends over `Z` as soon as on each component of `Z` it extends near one point: the points
where it extends are open and closed in `Z`, as the lift differs on each side from a local lift by
a constant.

## Main results

* `Canon.exists_circleLift_across`
* `Canon.exists_circleLift_extend`
-/

open Set Filter Topology Function

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Near every point a map to the circle has a continuous lift. -/
theorem exists_local_circleLift {g : X → Circle} (hg : Continuous g) (x : X) :
    ∃ (U : Set X) (θ : X → ℝ), IsOpen U ∧ x ∈ U ∧ ContinuousOn θ U ∧
      ∀ y ∈ U, Circle.exp (θ y) = g y := by
  let w : X → ℂ := fun y => ((g x)⁻¹ * g y : Circle)
  have hw : Continuous w := by fun_prop
  refine ⟨w ⁻¹' Complex.slitPlane, fun y => Complex.arg (g x : ℂ) + Complex.arg (w y),
    Complex.isOpen_slitPlane.preimage hw, by simp [w], fun y hy => ?_, fun y _ => ?_⟩
  · exact ((continuousAt_const.add ((Complex.continuousAt_arg hy).comp hw.continuousAt))
      ).continuousWithinAt
  · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_inv_cancel_left]

/-- Two lifts differ by a constant on a preconnected set. -/
theorem exists_sub_eq_const_of_circleLift {g : X → Circle} {S : Set X} (hS : IsPreconnected S)
    {θ θ' : X → ℝ} (hθ : ContinuousOn θ S) (hθ' : ContinuousOn θ' S)
    (h : ∀ y ∈ S, Circle.exp (θ y) = g y) (h' : ∀ y ∈ S, Circle.exp (θ' y) = g y) :
    ∃ a : ℝ, ∀ y ∈ S, θ y - θ' y = a := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, by simp⟩
  refine ⟨θ x - θ' x, fun y hy => ?_⟩
  have hdisc : ∀ z ∈ S, θ z - θ' z ∈ range fun m : ℤ => (m : ℝ) * (2 * Real.pi) := fun z hz => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((h z hz).trans (h' z hz).symm)
    exact ⟨m, by linarith⟩
  have hsub : (fun z => θ z - θ' z) '' S ⊆ range fun m : ℤ => (m : ℝ) * (2 * Real.pi) :=
    image_subset_iff.2 fun z hz => hdisc z hz
  have hconn := hS.image (fun z => θ z - θ' z) (hθ.sub hθ')
  obtain ⟨m, hm⟩ := hdisc x hx
  obtain ⟨n, hn⟩ := hdisc y hy
  have hstep : ∀ k l : ℤ, k < l → (k : ℝ) * (2 * Real.pi) ∈ (fun z => θ z - θ' z) '' S →
      (l : ℝ) * (2 * Real.pi) ∉ (fun z => θ z - θ' z) '' S := fun k l hkl hk hl => by
    have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    obtain ⟨j, hj⟩ := hsub (hconn.Icc_subset hk hl
      (show ((k : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Icc _ _ from
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩))
    have hj' : (j : ℝ) = k + 1 / 2 := mul_right_cancel₀ (by positivity) hj
    have : (2 : ℤ) * j = 2 * k + 1 := by
      exact_mod_cast (show (2 : ℝ) * j = 2 * k + 1 by linarith)
    omega
  rcases lt_trichotomy m n with h | h | h
  · exact absurd ⟨y, hy, hn.symm⟩ (hstep m n h ⟨x, hx, hm.symm⟩)
  · exact (hn.symm.trans (by rw [← h])).trans hm
  · exact absurd ⟨x, hx, hm.symm⟩ (hstep n m h ⟨y, hy, hn.symm⟩)

/-- A lift off a closed set with two sides extends over it when it does near one point of each
component. -/
theorem exists_circleLift_across {g : X → Circle} (hg : Continuous g) {Z : Set X}
    (hZ : IsClosed Z) {θ : X → ℝ} (hθ : ContinuousOn θ Zᶜ)
    (hθg : ∀ y ∉ Z, Circle.exp (θ y) = g y)
    (hsides : ∀ z ∈ Z, ∀ U ∈ 𝓝 z, ∃ W A B : Set X, W ⊆ U ∧ IsOpen W ∧ z ∈ W ∧
      IsPreconnected A ∧ IsPreconnected B ∧ W \ Z = A ∪ B ∧
      ∀ z' ∈ W ∩ Z, z' ∈ closure A ∧ z' ∈ closure B)
    (hstart : ∀ z ∈ Z, ∃ z₀ ∈ connectedComponentIn Z z, ∃ (W : Set X) (μ : X → ℝ), W ∈ 𝓝 z₀ ∧
      ContinuousOn μ W ∧ (∀ y ∈ W, Circle.exp (μ y) = g y) ∧ EqOn μ θ (W \ Z)) :
    ∃ θ' : X → ℝ, Continuous θ' ∧ (∀ y, Circle.exp (θ' y) = g y) ∧ EqOn θ' θ Zᶜ := by
  classical
  set J : Set X := {z | ∃ (W : Set X) (μ : X → ℝ), W ∈ 𝓝 z ∧ ContinuousOn μ W ∧
    (∀ y ∈ W, Circle.exp (μ y) = g y) ∧ EqOn μ θ (W \ Z)}
  -- near each point the two sides shift a local lift by constants
  have hloc : ∀ z ∈ Z, ∃ (W : Set X) (a b : ℝ) (l : X → ℝ), IsOpen W ∧ z ∈ W ∧
      ContinuousOn l W ∧ (∀ y ∈ W, Circle.exp (l y) = g y) ∧
      (∀ y ∈ W \ Z, θ y = l y + a ∨ θ y = l y + b) ∧
      (a = b → ∀ z' ∈ W, z' ∈ J) ∧ ∀ z' ∈ W ∩ Z, z' ∈ J → a = b := by
    intro z hz
    obtain ⟨U, l, hU, hzU, hl, hlg⟩ := exists_local_circleLift hg z
    obtain ⟨W, A, B, hWU, hW, hzW, hA, hB, hAB, hcl⟩ := hsides z hz U (hU.mem_nhds hzU)
    have hsubA : A ⊆ W \ Z := hAB ▸ subset_union_left
    have hsubB : B ⊆ W \ Z := hAB ▸ subset_union_right
    obtain ⟨a, ha⟩ := exists_sub_eq_const_of_circleLift hA (hθ.mono fun y hy => (hsubA hy).2)
      (hl.mono fun y hy => hWU (hsubA hy).1) (fun y hy => hθg y (hsubA hy).2)
      fun y hy => hlg y (hWU (hsubA hy).1)
    obtain ⟨b, hb⟩ := exists_sub_eq_const_of_circleLift hB (hθ.mono fun y hy => (hsubB hy).2)
      (hl.mono fun y hy => hWU (hsubB hy).1) (fun y hy => hθg y (hsubB hy).2)
      fun y hy => hlg y (hWU (hsubB hy).1)
    have hside : ∀ y ∈ W \ Z, θ y = l y + a ∨ θ y = l y + b := fun y hy => by
      rw [hAB] at hy
      rcases hy with hy | hy
      exacts [.inl (by linarith [ha y hy]), .inr (by linarith [hb y hy])]
    have hper : ∀ c : ℝ, (∃ y ∈ W \ Z, θ y = l y + c) → ∀ y ∈ W, Circle.exp (l y + c) = g y := by
      rintro c ⟨y₀, hy₀, hc⟩ y hy
      have h1 := hθg y₀ hy₀.2
      rw [hc, Circle.exp_add, hlg y₀ (hWU hy₀.1), mul_eq_left] at h1
      rw [Circle.exp_add, h1, mul_one, hlg y (hWU hy)]
    refine ⟨W, a, b, l, hW, hzW, hl.mono hWU, fun y hy => hlg y (hWU hy), hside, fun hab z' hz' =>
      ⟨W, fun y => l y + a, hW.mem_nhds hz', (hl.mono hWU).add continuousOn_const, ?_,
        fun y hy => ?_⟩, ?_⟩
    · obtain ⟨y₀, hy₀⟩ : A.Nonempty := closure_nonempty_iff.1 ⟨z, (hcl z ⟨hzW, hz⟩).1⟩
      exact hper a ⟨y₀, hsubA hy₀, by linarith [ha y₀ hy₀]⟩
    · rcases hside y hy with h | h
      exacts [h.symm, (h.trans (by rw [hab])).symm]
    · rintro z' hz' ⟨V, μ, hV, hμ, -, hμθ⟩
      have key : ∀ {S : Set X} {c : ℝ}, S ⊆ W \ Z → (∀ y ∈ S, θ y - l y = c) → z' ∈ closure S →
          μ z' - l z' = c := by
        intro S c hS hc hzS
        have hne : z' ∈ closure (V ∩ S) := mem_closure_iff_nhds.2 fun T hT => by
          obtain ⟨y, ⟨hyT, hyV⟩, hyS⟩ := mem_closure_iff_nhds.1 hzS (T ∩ V) (inter_mem hT hV)
          exact ⟨y, hyT, hyV, hyS⟩
        have hcont : ContinuousWithinAt (fun y => μ y - l y) (V ∩ S) z' :=
          ((hμ z' (mem_of_mem_nhds hV)).mono inter_subset_left).sub
            ((hl.continuousAt (hU.mem_nhds (hWU hz'.1))).continuousWithinAt)
        have := hcont.mem_closure_image hne
        rw [mem_closure_iff_nhds] at this
        by_contra hne'
        obtain ⟨_, hmem, y, hy, rfl⟩ := this _ (isOpen_ne.mem_nhds hne')
        exact hmem (show μ y - l y = c by
          rw [hμθ ⟨hy.1, (hS hy.2).2⟩]
          exact hc y hy.2)
      rw [← key hsubA ha (hcl z' hz').1, ← key hsubB hb (hcl z' hz').2]
  have hJall : ∀ z ∈ Z, z ∈ J := by
    intro z hz
    obtain ⟨z₀, hz₀, hz₀J⟩ := hstart z hz
    choose! W a b l hW hzW _ _ _ hJ hab using hloc
    set C := connectedComponentIn Z z
    have hC : C ⊆ Z := connectedComponentIn_subset _ _
    by_contra hzJ
    set u := ⋃ w ∈ C ∩ J, W w
    set v := ⋃ w ∈ C \ J, W w
    have hmeet := isPreconnected_connectedComponentIn (F := Z) (x := z) u v
      (isOpen_biUnion fun w hw => hW w (hC hw.1)) (isOpen_biUnion fun w hw => hW w (hC hw.1))
      (fun w hw => by
        by_cases hwJ : w ∈ J
        · exact .inl (mem_biUnion ⟨hw, hwJ⟩ (hzW w (hC hw)))
        · exact .inr (mem_biUnion ⟨hw, hwJ⟩ (hzW w (hC hw))))
      ⟨z₀, hz₀, mem_biUnion ⟨hz₀, hz₀J⟩ (hzW z₀ (hC hz₀))⟩
      ⟨z, mem_connectedComponentIn hz,
        mem_biUnion ⟨mem_connectedComponentIn hz, hzJ⟩ (hzW z (hC (mem_connectedComponentIn hz)))⟩
    obtain ⟨w, hw, hwu, hwv⟩ := hmeet
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 hwu
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.1 hwv
    have hwJ : w ∈ J := hJ p (hC hp.1) (hab p (hC hp.1) p ⟨hzW p (hC hp.1), hC hp.1⟩ hp.2) w hwp
    exact hq.2 (hJ q (hC hq.1) (hab q (hC hq.1) w ⟨hwq, hC hw⟩ hwJ) q (hzW q (hC hq.1)))
  have hlim : ∀ z ∈ Z, ∃ c, Tendsto θ (𝓝[Zᶜ] z) (𝓝 c) ∧ Circle.exp c = g z := by
    intro z hz
    obtain ⟨W, μ, hW, hμ, hμg, hμθ⟩ := hJall z hz
    refine ⟨μ z, ?_, hμg z (mem_of_mem_nhds hW)⟩
    refine (((hμ.continuousAt hW).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hW] with y hy hyW
    exact hμθ ⟨hyW, hy⟩
  have hne : ∀ z ∈ Z, (𝓝[Zᶜ] z).NeBot := fun z hz => by
    obtain ⟨W, A, B, -, hW, hzW, -, -, hAB, hcl⟩ := hsides z hz univ univ_mem
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_mono ?_ (hcl z ⟨hzW, hz⟩).1)
    exact fun y hy => ((hAB ▸ subset_union_left : A ⊆ W \ Z) hy).2
  choose! c hc hcg using hlim
  let θ' : X → ℝ := fun y => if y ∈ Z then c y else θ y
  refine ⟨θ', continuous_iff_continuousAt.2 fun y => ?_, fun y => ?_, fun y hy => if_neg hy⟩
  · by_cases hy : y ∈ Z
    · obtain ⟨W, μ, hW, hμ, -, hμθ⟩ := hJall y hy
      refine (hμ.continuousAt hW).congr ?_
      filter_upwards [eventually_mem_nhds_iff.2 hW] with x hx
      by_cases hxZ : x ∈ Z
      · simp only [θ', if_pos hxZ]
        have := hne x hxZ
        refine tendsto_nhds_unique ?_ (hc x hxZ)
        refine (((hμ.continuousAt hx).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hx] with x' hx' hx'W
        exact hμθ ⟨hx'W, hx'⟩
      · simp only [θ', if_neg hxZ]
        exact hμθ ⟨mem_of_mem_nhds hx, hxZ⟩
    · refine (hθ.continuousAt (hZ.isOpen_compl.mem_nhds hy)).congr ?_
      filter_upwards [hZ.isOpen_compl.mem_nhds hy] with x hx
      exact (if_neg hx).symm
  · by_cases hy : y ∈ Z
    · simp only [θ', if_pos hy]; exact hcg y hy
    · simp only [θ', if_neg hy]; exact hθg y hy

/-- A lift off a closed set that lies on one side extends over it. -/
theorem exists_circleLift_extend {g : X → Circle} (hg : Continuous g) {Z : Set X}
    (hZ : IsClosed Z) {θ : X → ℝ} (hθ : ContinuousOn θ Zᶜ)
    (hθg : ∀ y ∉ Z, Circle.exp (θ y) = g y)
    (hside : ∀ z ∈ Z, ∀ U ∈ 𝓝 z, ∃ W : Set X, W ⊆ U ∧ IsOpen W ∧ z ∈ W ∧
      IsPreconnected (W \ Z) ∧ ∀ z' ∈ W ∩ Z, z' ∈ closure (W \ Z)) :
    ∃ θ' : X → ℝ, Continuous θ' ∧ (∀ y, Circle.exp (θ' y) = g y) ∧ EqOn θ' θ Zᶜ := by
  refine exists_circleLift_across hg hZ hθ hθg (fun z hz U hU => ?_) fun z hz => ?_
  · obtain ⟨W, hWU, hW, hzW, hc, hcl⟩ := hside z hz U hU
    exact ⟨W, W \ Z, W \ Z, hWU, hW, hzW, hc, hc, (union_self _).symm,
      fun z' hz' => ⟨hcl z' hz', hcl z' hz'⟩⟩
  · obtain ⟨U, l, hU, hzU, hl, hlg⟩ := exists_local_circleLift hg z
    obtain ⟨W, hWU, hW, hzW, hc, hcl⟩ := hside z hz U (hU.mem_nhds hzU)
    obtain ⟨a, ha⟩ := exists_sub_eq_const_of_circleLift hc (hθ.mono fun y hy => hy.2)
      (hl.mono fun y hy => hWU hy.1) (fun y hy => hθg y hy.2) fun y hy => hlg y (hWU hy.1)
    obtain ⟨y₀, hy₀⟩ : (W \ Z).Nonempty := closure_nonempty_iff.1 ⟨z, hcl z ⟨hzW, hz⟩⟩
    have hexp : Circle.exp a = 1 := by
      rw [← ha y₀ hy₀, Circle.exp_sub, hθg y₀ hy₀.2, hlg y₀ (hWU hy₀.1), div_self']
    refine ⟨z, mem_connectedComponentIn hz, W, fun y => l y + a, hW.mem_nhds hzW,
      (hl.mono hWU).add continuousOn_const, fun y hy => ?_, fun y hy => ?_⟩
    · rw [Circle.exp_add, hexp, mul_one, hlg y (hWU hy)]
    · linarith [ha y hy]

end Canon
