import Canon.RepresentationTheory.Coxeter.Realization


namespace CoxeterMatrix.Realization

open Module

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [Field k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {W : Type*} [Group W]

theorem existsUnique_of_representation_iff (cs : CoxeterSystem M W) (ρ : Representation k W h)
    (α : B → Dual k h) (hα : ∀ s, α s ≠ 0)
    (hfix : ∀ s, (LinearMap.ker (α s) : Set h) = {v | ρ (cs.simple s) v = v}) :
    (∃! P : M.Realization k h, P.root = α ∧ P.representation cs = ρ) ↔
      ∃ c : B → h, (∀ s, ρ (cs.simple s) = preReflection (c s) (α s)) ∧
        ∀ s t, s ≠ t → M s t ≠ 0 →
          twoColorQuantum (-α t (c s)) (-α s (c t)) (M s t) = (0, 0) := by
  have hv : ∀ s, ∃ v, α s v = 1 := fun s ↦ by
    obtain ⟨v, hv⟩ : ∃ v, α s v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hα s (LinearMap.ext hcon)
    exact ⟨(α s v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  have huniq : ∀ s (c c' : h), preReflection c (α s) = preReflection c' (α s) → c = c' := by
    intro s c c' hcc
    obtain ⟨v, hv1⟩ := hv s
    have hcv := LinearMap.congr_fun hcc v
    simpa [preReflection_apply, hv1] using hcv
  have hex : ∀ s, ∃ c, ρ (cs.simple s) = preReflection c (α s) ∧ α s c = 2 := by
    intro s
    obtain ⟨v₀, hv₀⟩ := hv s
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = ρ (cs.simple s) := ⟨_, rfl⟩
    rw [← hσ]
    have hσσ : ∀ v, σ (σ v) = v := fun v ↦ by
      rw [hσ, ← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one,
        Module.End.one_apply]
    have hfix' : ∀ v, α s v = 0 → σ v = v := fun v hv0 ↦ by
      have hmem : v ∈ (LinearMap.ker (α s) : Set h) := hv0
      rw [hfix s, ← hσ] at hmem
      exact hmem
    have e1 : ∀ v, σ v = v - α s v • (v₀ - σ v₀) := fun v ↦ by
      have h0 := hfix' (v - α s v • v₀) (by simp [hv₀])
      rw [map_sub, map_smul] at h0
      rw [smul_sub]
      linear_combination (norm := module) h0
    refine ⟨v₀ - σ v₀, LinearMap.ext fun v ↦ by rw [preReflection_apply, e1 v], ?_⟩
    have hc : v₀ - σ v₀ ≠ 0 := fun hc ↦ by
      have hmem : v₀ ∈ {v | σ v = v} := (sub_eq_zero.mp hc).symm
      rw [hσ, ← hfix s] at hmem
      have h0 : α s v₀ = 0 := hmem
      rw [hv₀] at h0
      exact one_ne_zero h0
    have h2 := hσσ v₀
    rw [e1 (σ v₀)] at h2
    have h3 : (1 + α s (σ v₀)) • (v₀ - σ v₀) = 0 := by
      linear_combination (norm := module) -h2
    rw [map_sub, hv₀]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · linear_combination -h4
    · exact (hc h4).elim
  constructor
  · rintro ⟨P, ⟨hr, hrep⟩, -⟩
    refine ⟨P.coroot, fun s ↦ ?_, fun s t hst hm ↦ ?_⟩
    · rw [← hrep, representation_simple, hr]
    · have hq := P.twoColorQuantum_eq_zero s t hst hm
      rwa [hr] at hq
  · rintro ⟨c, hc, h33⟩
    have hrc : ∀ s, α s (c s) = 2 := fun s ↦ by
      obtain ⟨c', hc', h2⟩ := hex s
      rwa [huniq s (c s) c' ((hc s).symm.trans hc')]
    let P : M.Realization k h :=
      { coroot := c
        root := α
        root_coroot := hrc
        isLiftable := fun i i' ↦ by
          simp only [← hc]
          rw [← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]
        twoColorQuantum_eq_zero := h33 }
    have hPrep : P.representation cs = ρ := cs.ext_simple fun s ↦ by
      rw [representation_simple]
      exact (hc s).symm
    refine ⟨P, ⟨rfl, hPrep⟩, ?_⟩
    rintro Q ⟨hQr, hQrep⟩
    have hQc : Q.coroot = c := funext fun s ↦ huniq s _ _ (by
      rw [← hQr, ← representation_simple Q cs s, hQrep, hc, hQr])
    obtain ⟨qc, qr, _, _, _⟩ := Q
    simp only at hQr hQc
    subst hQr hQc
    rfl

theorem exists_representation_not_realization :
    ∃ (ρ : Representation ℚ (CoxeterMatrix.A 2).Group ℚ) (α : Fin 2 → Dual ℚ ℚ),
      (∀ s, α s ≠ 0) ∧
      (∀ s, (LinearMap.ker (α s) : Set ℚ) =
        {v | ρ ((CoxeterMatrix.A 2).toCoxeterSystem.simple s) v = v}) ∧
      ¬ ∃ P : (CoxeterMatrix.A 2).Realization ℚ ℚ,
        P.root = α ∧ P.representation (CoxeterMatrix.A 2).toCoxeterSystem = ρ := by
  have hlift : (CoxeterMatrix.A 2).IsLiftable fun _ : Fin 2 ↦ (-1 : Module.End ℚ ℚ) :=
    fun i i' ↦ by simp
  refine ⟨(CoxeterMatrix.A 2).toCoxeterSystem.lift ⟨_, hlift⟩, fun _ ↦ 2 • LinearMap.id,
    fun s hs ↦ ?_, fun s ↦ ?_, ?_⟩
  · have h1 := LinearMap.congr_fun hs 1
    norm_num at h1
  · ext v
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq,
      CoxeterSystem.lift_apply_simple, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.neg_apply, Module.End.one_apply]
    rw [two_nsmul]
    constructor <;> intro hv <;> linarith
  · rintro ⟨P, hr, -⟩
    have e : P.root 1 = P.root 0 := by rw [hr]
    have h10 : P.root 1 (P.coroot 0) = 2 := by rw [e, P.root_coroot]
    have h01 : P.root 0 (P.coroot 1) = 2 := by rw [← e, P.root_coroot]
    have hq := P.twoColorQuantum_eq_zero 0 1 (by decide) (by decide)
    rw [h10, h01, show (CoxeterMatrix.A 2) 0 1 = 3 by decide] at hq
    norm_num [twoColorQuantum] at hq

end CoxeterMatrix.Realization
