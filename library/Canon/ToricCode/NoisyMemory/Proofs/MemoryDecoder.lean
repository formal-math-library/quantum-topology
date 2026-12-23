import Canon.Lemmas.ToricCode.Detection
import Canon.ToricCode.NoisyMemory.Proofs.LogicalError

/-!
# Minimum-weight decoding of the noisy memory

The star checks see the phase flips and the plaquette checks, on the dual lattice, the bit flips.
Each of the two records is decoded by a history chain of least weight.
-/

open Finset EdgeTrail TorusChain

namespace ToricCode

variable {L : ℕ} [NeZero L]

/-- The correction read off a record on one lattice. -/
noncomputable def sectorDecoder (L : ℕ) [NeZero L] (r : Fin L → Site L → ZMod 2)
    (rf : Site L → ZMod 2) : Edge L → ZMod 2 :=
  proj (chain (minChain (histSrc src) (histTgt tgt) (detect r rf)))

/-- The decoder by chains of least weight in the two sectors. -/
noncomputable def minWeightDecoder (L : ℕ) [NeZero L] (r : SyndromeRecord L L) :
    EdgeChain L × EdgeChain L :=
  ((nestEquiv L).symm
      (sectorDecoder L (fun k v => r.1 k (.inr (-v))) (fun v => r.2 (.inr (-v))) ∘ TorusChain.dual),
    (nestEquiv L).symm (sectorDecoder L (fun k v => r.1 k (.inl v)) fun v => r.2 (.inl v)))

/-- The history chains of the two sectors, phase flips first, determine the history. -/
def sectorEquiv (L : ℕ) :
    NoiseHistory L L ≃ (History L L → ZMod 2) × (History L L → ZMod 2) where
  toFun ω := (historyChain (fun k => nestEquiv L (ω.1 k).2) (fun k v => ω.2 k (.inl v)),
    historyChain (fun k => nestEquiv L (ω.1 k).1 ∘ TorusChain.dual) fun k v => ω.2 k (.inr (-v)))
  invFun a := (fun k => ((nestEquiv L).symm fun e => a.2 (.inl (TorusChain.dual e, k)),
      (nestEquiv L).symm fun e => a.1 (.inl (e, k))),
    fun k => Sum.elim (fun v => a.1 (.inr (v, k))) fun v => a.2 (.inr (-v, k)))
  left_inv ω := by
    refine Prod.ext (funext fun k => Prod.ext ?_ ?_) (funext fun k => funext fun x => ?_)
    · simp [historyChain, dual_dual, ← Function.comp_def, nestEquiv]
    · simp [historyChain, nestEquiv]
    · cases x <;> simp [historyChain]
  right_inv a := by
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> cases y <;>
      simp [historyChain, dual_dual, nestEquiv]

/-- The syndrome at a star is the boundary of the phase flips. -/
theorem syndrome_inl (P : EdgeChain L × EdgeChain L) (v : Site L) :
    syndrome L P (.inl v) = EdgeTrail.boundary src tgt (nestEquiv L P.2) v :=
  squareTorus_boundary_apply P.2 v

/-- The syndrome at a plaquette is the boundary of the dual chain of the bit flips. -/
theorem syndrome_inr (P : EdgeChain L × EdgeChain L) (v : Site L) :
    syndrome L P (.inr (-v)) =
      EdgeTrail.boundary src tgt (nestEquiv L P.1 ∘ TorusChain.dual) v :=
  (squareTorus_dual_boundary_eq P.1 (-v)).trans (by rw [neg_neg])

omit [NeZero L] in
/-- The dual of a sum of chains. -/
theorem nestEquiv_sum_comp_dual {α : Type*} (A : Finset α)
    (z : α → ZMod L × ZMod L × Fin 2 → ZMod 2) :
    nestEquiv L (∑ a ∈ A, z a) ∘ TorusChain.dual =
      ∑ a ∈ A, nestEquiv L (z a) ∘ TorusChain.dual := by
  funext e
  simp [nestEquiv_apply, Finset.sum_apply]

/-- What is decoded in the sector of the phase flips. -/
theorem minWeightDecoder_syndromeHistory_snd (ω : NoiseHistory L L) :
    nestEquiv L (minWeightDecoder L (syndromeHistory L ω)).2 =
      proj (chain (minChain (histSrc src) (histTgt tgt)
        (EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectorEquiv L ω).1))) := by
  rw [minWeightDecoder, Equiv.apply_symm_apply, sectorDecoder]
  simp [syndromeHistory, syndrome_inl, Prod.snd_sum, nestEquiv_sum, sectorEquiv,
    ← detect_eq_boundary]

/-- What is decoded in the sector of the bit flips. -/
theorem minWeightDecoder_syndromeHistory_fst (ω : NoiseHistory L L) :
    nestEquiv L (minWeightDecoder L (syndromeHistory L ω)).1 ∘ TorusChain.dual =
      proj (chain (minChain (histSrc src) (histTgt tgt)
        (EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectorEquiv L ω).2))) := by
  rw [minWeightDecoder, Equiv.apply_symm_apply, sectorDecoder, Function.comp_assoc,
    show TorusChain.dual ∘ TorusChain.dual = (id : Edge L → Edge L) from funext dual_dual,
    Function.comp_id]
  simp [syndromeHistory, syndrome_inr, Prod.fst_sum, nestEquiv_sum_comp_dual, sectorEquiv,
    ← detect_eq_boundary]

/-- A history chain of least weight has the projected boundary of the true one. -/
theorem boundary_proj_minChain (a : History L L → ZMod 2) (v : Site L) :
    EdgeTrail.boundary src tgt (proj (chain (minChain (histSrc src) (histTgt tgt)
      (EdgeTrail.boundary (histSrc src) (histTgt tgt) a)))) v =
      EdgeTrail.boundary src tgt (proj a) v := by
  have h := (minChain_spec (s := histSrc src) (t := histTgt tgt) (support a)).1
  rw [chain_support] at h
  rw [boundary_proj, boundary_proj, h]

/-- The syndrome is additive. -/
theorem syndrome_add_eq (P Q : EdgeChain L × EdgeChain L) :
    syndrome L (P + Q) = syndrome L P + syndrome L Q := by
  funext c
  rcases c with v | v <;> simp [syndrome]

/-- The decoder of least weight returns to the code space. -/
theorem isMemoryDecoder_minWeightDecoder : IsMemoryDecoder L (minWeightDecoder L) := by
  intro ω
  funext x
  rcases x with v | f
  · rw [syndrome_inl, syndrome_inl, minWeightDecoder_syndromeHistory_snd, boundary_proj_minChain]
    simp [sectorEquiv, proj_historyChain, Prod.snd_sum, nestEquiv_sum]
  · rw [← neg_neg f, syndrome_inr, syndrome_inr, minWeightDecoder_syndromeHistory_fst,
      boundary_proj_minChain]
    simp [sectorEquiv, proj_historyChain, Prod.fst_sum, nestEquiv_sum_comp_dual]

/-- A failure of the decoder is a failure in one of the sectors. -/
theorem mem_failures_of_isLogicalError (ω : NoiseHistory L L)
    (h : IsLogicalError L ((∑ s, ω.1 s) + minWeightDecoder L (syndromeHistory L ω))) :
    support (sectorEquiv L ω).1 ∈ failures L L ∨ support (sectorEquiv L ω).2 ∈ failures L L := by
  classical
  by_contra hn
  push Not at hn
  simp only [failures, mem_filter, mem_univ, true_and, not_not, chain_support] at hn
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hn
  refine ((isLogicalError_iff _).mp h).2 ⟨(mem_dual_boundaries_iff _).mpr ⟨y, ?_⟩,
    (mem_boundaries_iff _).mpr ⟨x, ?_⟩⟩
  · rw [hy, ← minWeightDecoder_syndromeHistory_fst]
    funext e
    simp [sectorEquiv, proj_historyChain, nestEquiv_apply, Prod.fst_sum, Finset.sum_apply]
  · rw [hx, ← minWeightDecoder_syndromeHistory_snd]
    funext e
    simp [sectorEquiv, proj_historyChain, nestEquiv_apply, Prod.snd_sum, Finset.sum_apply]

/-- The probability of a configuration is the weight of its support. -/
theorem bernoulliWeight_eq_chainWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (z : ι → ZMod 2) : bernoulliWeight p z = chainWeight p (support z) := by
  rw [bernoulliWeight, chainWeight, prod_ite, prod_const, prod_const, mul_comm]
  congr 3 <;> ext e <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z e) with h | h <;> simp [support, h]

omit [NeZero L] in
/-- Reindexing the places of a configuration. -/
theorem bernoulliWeight_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ) (σ : κ ≃ ι)
    (z : ι → ZMod 2) : bernoulliWeight p (z ∘ σ) = bernoulliWeight p z :=
  σ.prod_comp fun i => if z i = 0 then 1 - p else p

/-- The probability of a history is the product over the two sectors. -/
theorem noiseWeight_eq (p : ℝ) (ω : NoiseHistory L L) :
    noiseWeight L p p ω =
      bernoulliWeight p (sectorEquiv L ω).1 * bernoulliWeight p (sectorEquiv L ω).2 := by
  have h₁ : ∀ (m : Fin L → Site L → ZMod 2) (c : Fin L → Edge L → ZMod 2),
      bernoulliWeight p (historyChain c m) =
        (∏ k, bernoulliWeight p (c k)) * ∏ k, bernoulliWeight p (m k) := fun m c => by
    rw [bernoulliWeight, Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Fintype.prod_prod_type_right _) (Fintype.prod_prod_type_right _)
  have h₂ : ∀ z : EdgeChain L, bernoulliWeight p (nestEquiv L z) = bernoulliWeight p z := fun z =>
    bernoulliWeight_comp p (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)) z
  have h₃ : ∀ z : Edge L → ZMod 2,
      bernoulliWeight p (z ∘ TorusChain.dual) = bernoulliWeight p z := fun z =>
    bernoulliWeight_comp p (Function.Involutive.toPerm TorusChain.dual dual_dual) z
  have h₄ : ∀ f : Check L → ZMod 2, bernoulliWeight p f =
      bernoulliWeight p (fun v => f (.inl v)) * bernoulliWeight p fun v => f (.inr (-v)) :=
    fun f => by
    rw [show (fun v => f (.inr (-v))) = (fun v => f (.inr v)) ∘ ⇑(Equiv.neg (Site L)) from rfl,
      bernoulliWeight_comp, bernoulliWeight, Fintype.prod_sum_type]
    rfl
  rw [noiseWeight, sectorEquiv]
  simp only [Equiv.coe_fn_mk, h₁, h₂, h₃, h₄, prod_mul_distrib]
  ring

/-- The decoder of least weight fails with small probability. -/
theorem memoryFailureProbability_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hr : 12 * Real.sqrt p < 1) :
    memoryFailureProbability L p p (minWeightDecoder L) ≤
      2 * ((L : ℝ) ^ 2 * (L + 1) * ((12 * Real.sqrt p) ^ L / (1 - 12 * Real.sqrt p))) := by
  classical
  let _ : Fintype ((History L L → ZMod 2) × (History L L → ZMod 2)) :=
    @instFintypeProd _ _ Pi.instFintype Pi.instFintype
  let _ : Fintype (NoiseHistory L L) := @instFintypeProd _ _ Pi.instFintype Pi.instFintype
  set F : (History L L → ZMod 2) → ℝ := fun a => bernoulliWeight p a with hF
  have hnn : ∀ a, 0 ≤ F a := fun a => by
    simp only [hF, bernoulliWeight_eq_chainWeight]
    exact chainWeight_nonneg h0 h1 _
  let σ : Finset (History L L) ≃ (History L L → ZMod 2) :=
    ⟨chain, support, support_chain, chain_support⟩
  have hsum : ∑ a, F a = 1 := by
    rw [← σ.sum_comp]
    simp [hF, σ, bernoulliWeight_eq_chainWeight, support_chain, sum_chainWeight]
  have hfail : ∑ a, (if support a ∈ failures L L then F a else 0) =
      ∑ E ∈ failures L L, chainWeight p E := by
    rw [← σ.sum_comp]
    simp [hF, σ, bernoulliWeight_eq_chainWeight, support_chain, sum_ite_mem]
  calc memoryFailureProbability L p p (minWeightDecoder L)
      ≤ ∑ a : (History L L → ZMod 2) × (History L L → ZMod 2),
          ((if support a.1 ∈ failures L L then F a.1 * F a.2 else 0) +
            if support a.2 ∈ failures L L then F a.1 * F a.2 else 0) := ?_
    _ = 2 * ∑ E ∈ failures L L, chainWeight p E := by
        rw [← hfail, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right, two_mul]
        congr 1 <;> refine sum_congr rfl fun a _ => ?_ <;> split_ifs <;>
          simp [← mul_sum, ← sum_mul, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_chainWeight_failures_le h0 h1 hr) two_pos.le
  rw [← (sectorEquiv L).sum_comp, memoryFailureProbability, Fintype.sum_prod_type]
  refine sum_le_sum fun e _ => ?_
  rw [sum_filter]
  refine sum_le_sum fun f _ => ?_
  rw [noiseWeight_eq]
  have hnn' := mul_nonneg (hnn (sectorEquiv L (e, f)).1) (hnn (sectorEquiv L (e, f)).2)
  split_ifs with h h₁ h₂ h₂ h₁ h₂ h₂ <;> try linarith
  have hlog := h.resolve_left fun h' => h' (by
    rw [syndrome_add_eq, isMemoryDecoder_minWeightDecoder (e, f), ZModModule.add_self])
  exact absurd (mem_failures_of_isLogicalError (e, f) hlog) (by tauto)

end ToricCode
