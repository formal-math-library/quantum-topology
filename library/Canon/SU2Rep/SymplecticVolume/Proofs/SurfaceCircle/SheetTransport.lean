/-
The sheet integral under isomorphisms of groups.
-/
import Canon.Lemmas.SU2Rep.CircleVolume

/-!
# The sheet integral under isomorphisms of groups

An isomorphism of groups induces a homeomorphism of representation spaces which carries one
Liouville measure to the other, so the integral over the sheets of a restriction is the same for
two homomorphisms that isomorphisms identify.

## Main results

* `ConjectureProofs.SymplecticVolume.exists_repSpaceHomeomorph`: the induced homeomorphism.
* `ConjectureProofs.SymplecticVolume.map_liouvilleMeasure`: transport of the measure.
* `ConjectureProofs.SymplecticVolume.sheetIntegral_congr`: transport of the sheet integral.
-/

open Matrix MeasureTheory
open scoped ContDiff

noncomputable section

namespace ConjectureProofs.SymplecticVolume

open SU2Rep

variable {Γ Γ₂ : Type*} [Group Γ] [Group Γ₂]

/-- Representations with conjugate precompositions with an isomorphism are conjugate. -/
theorem mk_comp_mulEquiv_inj (e : Γ ≃* Γ₂) {ρ σ : Γ₂ →* specialUnitaryGroup (Fin 2) ℂ} :
    RepSpace.mk (ρ.comp e.toMonoidHom) = RepSpace.mk (σ.comp e.toMonoidHom) ↔
      RepSpace.mk ρ = RepSpace.mk σ := by
  constructor <;> intro h <;> obtain ⟨k, hk⟩ := Quotient.exact h
  · refine Quotient.sound ⟨k, MonoidHom.ext fun x => ?_⟩
    simpa [conj] using DFunLike.congr_fun hk (e.symm x)
  · exact Quotient.sound ⟨k, by rw [← hk]; rfl⟩

attribute [local instance] homTopology in
/-- An isomorphism of groups induces a homeomorphism of the representation spaces. -/
theorem exists_repSpaceHomeomorph (e : Γ ≃* Γ₂) :
    ∃ Φ : RepSpace Γ₂ ≃ₜ RepSpace Γ,
      ∀ ρ, Φ (RepSpace.mk ρ) = RepSpace.mk (ρ.comp e.toMonoidHom) := by
  let f : RepSpace Γ₂ → RepSpace Γ :=
    Quotient.map (fun ρ : Γ₂ →* specialUnitaryGroup (Fin 2) ℂ => ρ.comp e.toMonoidHom)
      fun ρ σ ⟨k, hk⟩ => ⟨k, by rw [← hk]; rfl⟩
  let f' : RepSpace Γ → RepSpace Γ₂ :=
    Quotient.map (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ρ.comp e.symm.toMonoidHom)
      fun ρ σ ⟨k, hk⟩ => ⟨k, by rw [← hk]; rfl⟩
  have hf : Continuous f := by
    refine continuous_coinduced_dom.2 (continuous_repSpaceMk.comp
      (continuous_iInf_rng.2 fun γ => continuous_induced_rng.2 ?_))
    exact continuous_hom_apply (e γ)
  have hf' : Continuous f' := by
    refine continuous_coinduced_dom.2 (continuous_repSpaceMk.comp
      (continuous_iInf_rng.2 fun γ => continuous_induced_rng.2 ?_))
    exact continuous_hom_apply (e.symm γ)
  refine ⟨{ toFun := f, invFun := f', left_inv := fun x => ?_, right_inv := fun x => ?_,
            continuous_toFun := hf, continuous_invFun := hf' }, fun ρ => rfl⟩
  · induction x using Quotient.inductionOn with | _ ρ => ?_
    exact congrArg (Quotient.mk _) (MonoidHom.ext fun γ => congrArg ρ (e.apply_symm_apply γ))
  · induction x using Quotient.inductionOn with | _ ρ => ?_
    exact congrArg (Quotient.mk _) (MonoidHom.ext fun γ => congrArg ρ (e.symm_apply_apply γ))

/-- Precomposition with an isomorphism keeps irreducibility. -/
theorem isIrreducible_comp_mulEquiv (e : Γ ≃* Γ₂) (ρ : Γ₂ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible (ρ.comp e.toMonoidHom) ↔ IsIrreducible ρ := by
  refine ⟨fun h => isIrreducible_of_comp e.toMonoidHom ρ h, fun h => ?_⟩
  refine isIrreducible_of_comp e.symm.toMonoidHom _ ?_
  convert h using 1
  exact MonoidHom.ext fun x => congrArg ρ (e.apply_symm_apply x)

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
  [MeasurableSpace (RepSpace Γ₂)] [BorelSpace (RepSpace Γ₂)] {g : ℕ}

/-- The induced homeomorphism carries the Liouville measure to the Liouville measure. -/
theorem map_liouvilleMeasure (e : Γ ≃* Γ₂) (Φ : RepSpace Γ₂ ≃ₜ RepSpace Γ)
    (hΦ : ∀ ρ, Φ (RepSpace.mk ρ) = RepSpace.mk (ρ.comp e.toMonoidHom)) :
    (liouvilleMeasure g Γ₂).map Φ = liouvilleMeasure g Γ := by
  by_cases h : ∃ a b : Fin g → Γ₂, IsStandardGenerators a b
  swap
  · push Not at h
    rw [liouvilleMeasure_eq_zero h, Measure.map_zero, liouvilleMeasure_eq_zero]
    intro a b hab
    exact h _ _ (hab.map_mulEquiv e)
  obtain ⟨a, b, hab⟩ := h
  set μ := liouvilleMeasure g Γ₂
  have hμ := hab.isLiouvilleMeasure_liouvilleMeasure
  have happ : ∀ D, μ.map Φ D = μ (Φ.symm '' D) := fun D => by
    rw [show (Φ : RepSpace Γ₂ → RepSpace Γ) = Φ.toMeasurableEquiv from rfl,
      MeasurableEquiv.map_apply, Homeomorph.image_eq_preimage_symm]
    rfl
  have hsymm : ∀ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
      Φ.symm (RepSpace.mk σ) = RepSpace.mk (σ.comp e.symm.toMonoidHom) := fun σ => by
    rw [Homeomorph.symm_apply_eq, hΦ]
    exact congrArg RepSpace.mk (MonoidHom.ext fun x => (congrArg σ (e.symm_apply_apply x)).symm)
  refine IsLiouvilleMeasure.eq_liouvilleMeasure ⟨⟨_, _, hab.map_mulEquiv e.symm⟩, ?_,
    fun a' b' hab' V ρ τ hV hρ hρirr hinj hτ W hWV hW => ?_⟩
  · rw [happ]
    refine measure_mono_null ?_ hμ.2.1
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, RepSpace.mk σ = z := Quotient.exists_rep z
    rw [hsymm]
    intro hmem
    rw [RepSpace.mk_mem_irreducibleLocus_iff, isIrreducible_comp_mulEquiv] at hmem
    exact hz ⟨σ, rfl, hmem⟩
  · have hab'' := hab'.map_mulEquiv e
    let τ' : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) →
        cocycles ((ρ x).comp e.symm.toMonoidHom) := fun x i =>
      ⟨fun γ => (τ x i).1 (e.symm γ), fun γ => (τ x i).2.1 _, fun γ δ => by
        simp only [map_mul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        exact (τ x i).2.2 _ _⟩
    have hinj' : Set.InjOn (fun x => RepSpace.mk ((ρ x).comp e.symm.toMonoidHom)) V :=
      fun x hx y hy h => hinj hx hy ((mk_comp_mulEquiv_inj e.symm).1 h)
    have hset : Φ.symm '' {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
        {c | ∃ x ∈ W, c = RepSpace.mk ((ρ x).comp e.symm.toMonoidHom)} := by
      ext c
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, hsymm _⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, hsymm _⟩
    rw [happ, hset, hμ.2.2 _ _ hab'' V (fun x => (ρ x).comp e.symm.toMonoidHom) τ' hV
      (fun γ p q => hρ (e.symm γ) p q)
      (fun x hx => (isIrreducible_comp_mulEquiv _ _).2 (hρirr x hx)) hinj'
      (fun x hx i => funext fun γ => congrFun (hτ x hx i) (e.symm γ)) W hWV hW]
    refine lintegral_congr fun x => ?_
    simp only [liouvilleDensity, symplecticDensity]
    congr 6
    ext i j
    simp only [goldmanPairing]
    have h := goldmanForm_map e.toMonoidHom a' b' ((ρ x).comp e.symm.toMonoidHom)
      (fun γ => (τ x i).1 (e.symm γ)) (fun γ => (τ x j).1 (e.symm γ))
    simp only [MulEquiv.coe_toMonoidHom] at h
    refine h.trans ?_
    simp only [MulEquiv.symm_apply_apply]
    congr 1
    exact MonoidHom.ext fun γ => congrArg (ρ x) (e.symm_apply_apply γ)

/-- **The sheet integral is unchanged** by isomorphisms `eA`, `eB` that identify the two
restrictions, for functions that they identify. -/
theorem sheetIntegral_congr {Δ Δ₂ : Type*} [Group Δ] [Group Δ₂] {f : Γ →* Δ} {f₂ : Γ₂ →* Δ₂}
    (eA : Γ ≃* Γ₂) (eB : Δ ≃* Δ₂)
    (h : eB.toMonoidHom.comp f = f₂.comp eA.toMonoidHom)
    {F : RepSpace Δ → ℝ} {F₂ : RepSpace Δ₂ → ℝ}
    (hF : ∀ ρ : Δ₂ →* specialUnitaryGroup (Fin 2) ℂ,
      F (RepSpace.mk (ρ.comp eB.toMonoidHom)) = F₂ (RepSpace.mk ρ)) :
    RepSpace.sheetIntegral g f F = RepSpace.sheetIntegral g f₂ F₂ := by
  obtain ⟨Φ, hΦ⟩ := exists_repSpaceHomeomorph eA
  obtain ⟨Ψ, hΨ⟩ := exists_repSpaceHomeomorph eB
  unfold RepSpace.sheetIntegral RepSpace.sheetIntegral.ofMeasure
  rw [← map_liouvilleMeasure eA Φ hΦ,
    show (Φ : RepSpace Γ₂ → RepSpace Γ) = Φ.toMeasurableEquiv from rfl, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hiff : ∀ y, RepSpace.IsRestriction f (Ψ y) (Φ x) ↔ RepSpace.IsRestriction f₂ y x := by
    intro y
    obtain ⟨σ, rfl⟩ : ∃ σ, RepSpace.mk σ = x := Quotient.exists_rep x
    obtain ⟨ρ, rfl⟩ : ∃ ρ, RepSpace.mk ρ = y := Quotient.exists_rep y
    rw [hΦ, hΨ]
    constructor
    · rintro ⟨ρ', h1, h2⟩
      refine ⟨ρ, rfl, (mk_comp_mulEquiv_inj eA).1 ?_⟩
      rw [← h2, MonoidHom.comp_assoc, ← h, ← MonoidHom.comp_assoc]
      obtain ⟨k, hk⟩ := Quotient.exact h1.symm
      exact Quotient.sound ⟨k, by rw [← hk]; rfl⟩
    · rintro ⟨ρ', h1, h2⟩
      refine ⟨ρ'.comp eB.toMonoidHom, (mk_comp_mulEquiv_inj eB).2 h1, ?_⟩
      rw [MonoidHom.comp_assoc, h, ← MonoidHom.comp_assoc]
      exact (mk_comp_mulEquiv_inj eA).2 h2
  simp only [Homeomorph.toMeasurableEquiv_coe]
  rw [← finsum_comp_equiv Ψ.toEquiv]
  refine finsum_congr fun y => ?_
  obtain ⟨ρ, rfl⟩ : ∃ ρ, RepSpace.mk ρ = y := Quotient.exists_rep y
  refine finsum_congr_Prop (propext (hiff _)) fun _ => ?_
  show F (Ψ (RepSpace.mk ρ)) = _
  rw [hΨ, hF]

end ConjectureProofs.SymplecticVolume

end
