import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The complement of an open disc as a retract of that of its centre

A space without the centre of an embedded normed space deforms onto the complement of the open
unit ball, the points of the latter staying fixed: in the chart a vector moves out along its ray
to the sphere.

## Main results

* `Canon.exists_puncturedDiscRetraction`
* `Canon.bijective_map_compl_image_ball`
* `Canon.isConnected_compl_image_ball`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] {φ : E → X}

/-- The inclusion of the complement of the open unit ball in that of the centre. -/
def complBallToPunctured (φ : E → X) : C(((φ '' ball 0 1)ᶜ : Set X), ({φ 0}ᶜ : Set X)) :=
  ⟨Set.inclusion (compl_subset_compl.2 (singleton_subset_iff.2 ⟨0, mem_ball_self one_pos, rfl⟩)),
    continuous_inclusion _⟩

/-- The complement of the centre deforms onto that of the open unit ball. -/
theorem exists_puncturedDiscRetraction (hφ : IsOpenEmbedding φ) :
    ∃ H : C(I × ({φ 0}ᶜ : Set X), ({φ 0}ᶜ : Set X)), (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x) : X) ∉ φ '' ball 0 1) ∧
      ∀ s (x : ({φ 0}ᶜ : Set X)), (x : X) ∉ φ '' ball 0 1 → H (s, x) = x := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let J := hφ.toOpenPartialHomeomorph φ
  have hJ : ∀ v, J.symm (φ v) = v := fun v => hφ.toOpenPartialHomeomorph_left_inv _
  let k : ℝ → E → E := fun s v => ((1 - s) + s * max 1 ‖v‖⁻¹) • v
  have hk1 : ∀ (s : I) (v : E), 1 ≤ (1 - (s : ℝ)) + s * max 1 ‖v‖⁻¹ := fun s v => by
    nlinarith [le_max_left (1 : ℝ) ‖v‖⁻¹, s.2.1]
  let f : I × ({φ 0}ᶜ : Set X) → X := fun p =>
    if (p.2 : X) ∈ range φ then φ (k p.1 (J.symm p.2)) else p.2
  have hf : ∀ (s : I) (v : E) (hv : φ v ∈ ({φ 0}ᶜ : Set X)),
      f (s, ⟨φ v, hv⟩) = φ (k s v) := fun s v hv => by
    simp only [f, mem_range_self, if_true, hJ]
  have hfix : ∀ s (x : ({φ 0}ᶜ : Set X)), (x : X) ∉ φ '' ball 0 1 → f (s, x) = x := fun s x hx => by
    by_cases h : (x : X) ∈ range φ
    · obtain ⟨v, hv⟩ := h
      have hn : 1 ≤ ‖v‖ := not_lt.1 fun hn => hx ⟨v, mem_ball_zero_iff.2 hn, hv⟩
      simp only [f, ← hv, mem_range_self, if_true, hJ, k, max_eq_left (inv_le_one_of_one_le₀ hn)]
      simp
    · simp only [f, if_neg h]
  have hne : ∀ p, f p ∈ ({φ 0}ᶜ : Set X) := fun ⟨s, x, hx⟩ h => by
    by_cases h' : x ∈ range φ
    · obtain ⟨v, rfl⟩ := h'
      rw [mem_singleton_iff, hf, hφ.injective.eq_iff] at h
      have hv : v ≠ 0 := fun e => hx (by simp [e])
      rcases smul_eq_zero.1 h with h | h
      · linarith [hk1 s v]
      · exact hv h
    · exact hx (by simpa only [f, if_neg h'] using h)
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun p => by
    by_cases h : (p.2 : X) ∈ range φ
    · obtain ⟨v, hv⟩ := h
      have hv0 : v ≠ 0 := fun e => p.2.2 (by simp [← hv, e])
      have hO : range φ ∈ 𝓝 (p.2 : X) := hφ.isOpen_range.mem_nhds ⟨v, hv⟩
      refine ContinuousAt.congr (f := fun p : I × ({φ 0}ᶜ : Set X) => φ (k p.1 (J.symm p.2))) ?_
        (eventually_of_mem ((continuous_subtype_val.comp continuous_snd).continuousAt hO)
          fun q hq => (if_pos (show (q.2 : X) ∈ range φ from hq)).symm)
      have hk : ContinuousAt (fun q : ℝ × E => k q.1 q.2) ((p.1 : ℝ), v) := by
        have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
        simp only [k]
        fun_prop (disch := assumption)
      have hJc : ContinuousAt (fun q : I × ({φ 0}ᶜ : Set X) => J.symm (q.2 : X)) p := by
        refine ContinuousAt.comp (f := fun q : I × ({φ 0}ᶜ : Set X) => (q.2 : X)) ?_
          (continuous_subtype_val.comp continuous_snd).continuousAt
        exact J.continuousAt_symm (by simpa [J] using ⟨v, hv⟩)
      refine hφ.continuous.continuousAt.comp (hk.comp_of_eq
        (f := fun q : I × ({φ 0}ᶜ : Set X) => ((q.1 : ℝ), J.symm (q.2 : X)))
        ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk hJc) ?_)
      exact Prod.ext rfl (by rw [← hv, hJ])
    · have hO : (φ '' closedBall 0 1)ᶜ ∈ 𝓝 (p.2 : X) :=
        ((isCompact_closedBall (0 : E) 1).image hφ.continuous).isClosed.isOpen_compl.mem_nhds
          fun ⟨v, _, hv⟩ => h ⟨v, hv⟩
      exact ContinuousAt.congr (continuous_subtype_val.comp continuous_snd).continuousAt
        (eventually_of_mem ((continuous_subtype_val.comp continuous_snd).continuousAt hO)
          fun q hq => (hfix q.1 q.2 fun hb => hq (image_mono ball_subset_closedBall hb)).symm)
  refine ⟨⟨fun p => ⟨f p, hne p⟩, hcont.subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => ?_,
    fun s x hx => Subtype.ext (hfix s x hx)⟩
  · show f (0, x) = x
    by_cases h : (x : X) ∈ range φ
    · obtain ⟨v, hv⟩ := h
      simp only [f, ← hv, mem_range_self, if_true, hJ, k]
      simp
    · simp only [f, if_neg h]
  · show f (1, x) ∉ _
    by_cases h : (x : X) ∈ range φ
    · obtain ⟨x, hx⟩ := x
      obtain ⟨v, rfl⟩ := h
      rw [hf]
      rintro ⟨u, hu, hu'⟩
      rw [hφ.injective hu', mem_ball_zero_iff] at hu
      have hv : 0 < ‖v‖ := norm_pos_iff.2 fun e => hx (by simp [e])
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hk1 1 v])] at hu
      have h1 : ‖v‖⁻¹ * ‖v‖ = 1 := inv_mul_cancel₀ hv.ne'
      simp only [Icc.coe_one, sub_self, zero_add, one_mul] at hu
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ‖v‖⁻¹) hv.le]
    · rw [show f (1, x) = x by simp only [f, if_neg h]]
      exact fun hb => h (image_subset_range _ _ hb)

/-- The complement of the open unit ball has the fundamental group of that of the centre. -/
theorem bijective_map_compl_image_ball (hφ : IsOpenEmbedding φ) (x : ((φ '' ball 0 1)ᶜ : Set X)) :
    Bijective (FundamentalGroup.map (complBallToPunctured φ) x) := by
  obtain ⟨H, h0, h1, hfix⟩ := exists_puncturedDiscRetraction hφ
  let r : C(({φ 0}ᶜ : Set X), ((φ '' ball 0 1)ᶜ : Set X)) :=
    ⟨fun y => ⟨(H (1, y) : X), h1 y⟩, by fun_prop⟩
  have hr : ∀ y, r (complBallToPunctured φ y) = y := fun y =>
    Subtype.ext (congrArg Subtype.val (hfix 1 (complBallToPunctured φ y) y.2) :)
  have hfix' : ∀ s, H (s, complBallToPunctured φ x) = complBallToPunctured φ x := fun s =>
    hfix s _ x.2
  constructor
  · refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
    induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    have h := congrArg (fun q : Path.Homotopic.Quotient _ _ => q.map r) hγ
    have e : p = ((p.map (complBallToPunctured φ).continuous).map r.continuous).cast (hr x).symm
        (hr x).symm := Path.ext (funext fun t => (hr (p t)).symm)
    have e' : Path.refl x = ((Path.refl (complBallToPunctured φ x)).map r.continuous).cast
        (hr x).symm (hr x).symm := Path.ext (funext fun _ => (hr x).symm)
    show mk p = mk (Path.refl x)
    rw [e, e', Path.Homotopic.Quotient.eq]
    exact Nonempty.map (fun F => F.pathCast _ _) (Path.Homotopic.Quotient.eq.1 h)
  · intro γ
    induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    let q : Path x x := ((p.map r.continuous).cast (hr x).symm (hr x).symm)
    refine ⟨mk q, Path.Homotopic.Quotient.eq.2 (Nonempty.intro (Path.Homotopy.symm
      { toFun := fun z => H (z.1, p z.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun t => h0 _
        map_one_left := fun t => Subtype.ext rfl
        prop' := fun s t ht => ?_ }))⟩
    rcases ht with rfl | rfl <;> simpa using hfix' s

/-- The complement of the open unit ball is connected with that of the centre. -/
theorem isConnected_compl_image_ball (hφ : IsOpenEmbedding φ)
    (h : IsConnected ({φ 0}ᶜ : Set X)) : IsConnected ((φ '' ball 0 1)ᶜ : Set X) := by
  obtain ⟨H, -, h1, hfix⟩ := exists_puncturedDiscRetraction hφ
  have := isConnected_iff_connectedSpace.1 h
  convert isConnected_range (f := fun x : ({φ 0}ᶜ : Set X) => (H (1, x) : X)) (by fun_prop)
  ext y
  refine ⟨fun hy => ?_, fun ⟨x, hx⟩ => hx ▸ h1 x⟩
  let z : ({φ 0}ᶜ : Set X) :=
    ⟨y, fun e => hy ⟨0, mem_ball_self one_pos, (mem_singleton_iff.1 e).symm⟩⟩
  exact ⟨z, congrArg Subtype.val (hfix 1 z hy)⟩

end Canon

end
