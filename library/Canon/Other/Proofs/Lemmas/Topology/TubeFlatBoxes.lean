import Canon.Other.Proofs.Lemmas.Topology.FlatBox
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Flat boxes along the core of an open solid torus

The core of an openly embedded `S¹ × ℂ` is a circle with flat boxes.

## Main results

* `Canon.exists_coreHomeomorph`
* `Canon.hasFlatBoxes_range_core`
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {τ : Circle × ℂ → X} (hτ : IsOpenEmbedding τ)
include hτ

/-- The core of an open solid torus is a circle. -/
theorem exists_coreHomeomorph : Nonempty ((range fun z : Circle => τ (z, 0)) ≃ₜ Circle) :=
  ⟨(hτ.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℂ))).toHomeomorph.symm⟩

/-- The core of an open solid torus has flat boxes. -/
theorem hasFlatBoxes_range_core : HasFlatBoxes (range fun z : Circle => τ (z, 0)) := by
  rintro _ ⟨z₀, rfl⟩ U hU
  obtain ⟨e, he, hexp⟩ := isLocalHomeomorph_circleExp z₀.val.arg
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds he)
  let g : (Fin 3 → ℝ) → X := fun v =>
    τ (Circle.exp (z₀.val.arg + v 0), Complex.equivRealProdCLM.symm (v 1, v 2))
  have hg : Continuous g := hτ.continuous.comp
    ((Circle.exp.continuous.comp (by fun_prop)).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)))
  have hg0 : g 0 = τ (z₀, 0) := by simp [g, Circle.exp_arg, Prod.mk_zero_zero]
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds (hg0 ▸ hU :
    U ∈ 𝓝 (g 0)))
  set r := min ε δ with hr
  have hr0 : 0 < r := lt_min hε hδ
  let J : Fin 3 → Set ℝ := fun _ => Ioo (-r) r
  have hJe : ∀ v ∈ univ.pi J, z₀.val.arg + v 0 ∈ e.source := fun v hv => hball <| by
    have h := hv 0 trivial
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
    exact ⟨by linarith [h.1, min_le_left ε δ], by linarith [h.2, min_le_left ε δ]⟩
  have hopen : IsOpen (univ.pi J) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hinj : InjOn g (univ.pi J) := fun v hv w hw h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hτ.injective h)
    have h0 : v 0 = w 0 := add_left_cancel (e.injOn (hJe v hv) (hJe w hw) (hexp ▸ h₁))
    have h12 := Prod.mk.inj (Complex.equivRealProdCLM.symm.injective h₂)
    funext i
    fin_cases i
    · exact h0
    · exact h12.1
    · exact h12.2
  have hmap : IsOpenMap g := by
    let L : (Fin 3 → ℝ) ≃ₜ ℝ × ℝ × ℝ :=
      { toFun := fun v => (z₀.val.arg + v 0, v 1, v 2)
        invFun := fun p => ![p.1 - z₀.val.arg, p.2.1, p.2.2]
        left_inv := fun v => by funext i; fin_cases i <;> simp
        right_inv := fun p => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h : IsOpenMap (Prod.map Circle.exp Complex.equivRealProdCLM.symm ∘ L) :=
      (isLocalHomeomorph_circleExp.isOpenMap.prodMap
        Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap).comp L.isOpenMap
    exact hτ.isOpenMap.comp h
  have he' : IsEmbedding ((univ.pi J).domRestrict g) := by
    refine (IsOpenEmbedding.of_continuous_injective_isOpenMap (hg.comp continuous_subtype_val)
      (injOn_iff_injective.1 hinj) (hmap.comp hopen.isOpenMap_subtype_val)).isEmbedding
  let f : ↥(g '' univ.pi J) ≃ₜ ↥(univ.pi J) :=
    ((Homeomorph.setCongr (range_domRestrict g (univ.pi J)).symm).trans he'.toHomeomorph.symm)
  have hf : ∀ y : ↥(g '' univ.pi J), g (f y) = y := fun y =>
    congrArg Subtype.val (he'.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr (range_domRestrict g (univ.pi J)).symm y))
  refine ⟨g '' univ.pi J, ?_, ⟨0, fun _ _ => ⟨by simpa using hr0, hr0⟩, hg0⟩,
    hmap _ hopen, 3, J, 1, 2, f, by decide, fun _ => convex_Ioo _ _,
    Ioo_mem_nhds (by linarith) hr0, Ioo_mem_nhds (by linarith) hr0, fun y => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine hδU (mem_ball_zero_iff.2 ((pi_norm_lt_iff hδ).2 fun i => ?_))
    exact (abs_lt.2 (hv i trivial)).trans_le (min_le_right ε δ)
  · constructor
    · rintro ⟨z, hz⟩
      rw [← hf y] at hz
      have h := congrArg Complex.equivRealProdCLM (Prod.mk.inj (hτ.injective hz)).2
      rw [map_zero, ContinuousLinearEquiv.apply_symm_apply] at h
      exact ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Circle.exp (z₀.val.arg + (f y : Fin 3 → ℝ) 0), ?_⟩
      refine Eq.trans ?_ (hf y)
      show τ _ = g _
      simp only [g, h1, h2, Prod.mk_zero_zero, map_zero]

end Canon

end
