import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Resolutions of the identity by intertwiners

Let an index type act on two Hilbert spaces `K` and `H`. A family `L i : K →L[ℂ] H` of intertwiners
with `∑ L i (L i)⋆ = 1` is the same thing as an intertwining isometry of `H` into copies of `K`.
We prove that such families exist when intertwiners have total range, and that the sum of the
`‖L i Ω‖²` does not depend on the family when `Ω` is a trace vector.
-/

noncomputable section

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Canon.Intertwiner

universe u v
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A trace vector is also a trace vector for the commutant, as an inequality. -/
theorem norm_apply_adjoint_le (M : Set (K →L[ℂ] K)) (Ω : K)
    (hcyc : Dense ((fun a => a Ω) '' M))
    (htr : ∀ a ∈ M, ‖adjoint a Ω‖ = ‖a Ω‖)
    (T : K →L[ℂ] K) (hT : ∀ a ∈ M, T * a = a * T) : ‖adjoint T Ω‖ ≤ ‖T Ω‖ := by
  have key : ∀ η : K, ‖⟪adjoint T Ω, η⟫_ℂ‖ ≤ ‖T Ω‖ * ‖η‖ := by
    intro η
    refine hcyc.induction (P := fun η => ‖⟪adjoint T Ω, η⟫_ℂ‖ ≤ ‖T Ω‖ * ‖η‖) ?_ ?_ η
    · rintro _ ⟨a, ha, rfl⟩
      have h1 : T (a Ω) = a (T Ω) := congrArg (fun f : K →L[ℂ] K => f Ω) (hT a ha)
      rw [adjoint_inner_left, h1, ← adjoint_inner_left a, ← htr a ha]
      exact (norm_inner_le_norm _ _).trans (le_of_eq (mul_comm _ _))
    · exact isClosed_le (by fun_prop) (by fun_prop)
  rcases eq_or_ne (adjoint T Ω) 0 with h | h
  · simp [h]
  have := key (adjoint T Ω)
  rw [inner_self_eq_norm_sq_to_K] at this
  simp [sq] at this
  exact le_of_mul_le_mul_right this (norm_pos_iff.2 h)

theorem hasSum_sq_norm {ι : Type*} (L : ι → K →L[ℂ] H) (η y : H)
    (h : HasSum (fun i => L i (adjoint (L i) η)) y) :
    HasSum (fun i => ‖adjoint (L i) η‖ ^ 2) (⟪η, y⟫_ℂ).re := by
  have h2 := Complex.reCLM.hasSum ((innerSL ℂ η).hasSum h)
  convert h2 using 1
  · funext i
    simp only [Complex.reCLM_apply, innerSL_apply_apply]
    rw [← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  · rfl

theorem sum_sq_norm_le {ι : Type*} {L : ι → K →L[ℂ] H} {η : H} (y : H)
    (h : HasSum (fun i => L i (adjoint (L i) η)) y) (t : Finset ι) :
    ∑ i ∈ t, ‖adjoint (L i) η‖ ^ 2 ≤ (⟪y, η⟫_ℂ).re := by
  rw [← inner_conj_symm, Complex.conj_re]
  exact sum_le_hasSum t (fun i _ => sq_nonneg _) (hasSum_sq_norm L η y h)

theorem hasSum_sq_norm_self {ι : Type*} (L : ι → K →L[ℂ] H) (η : H)
    (h : HasSum (fun i => L i (adjoint (L i) η)) η) :
    HasSum (fun i => ‖adjoint (L i) η‖ ^ 2) (‖η‖ ^ 2) := by
  convert hasSum_sq_norm L η η h using 1
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem tsum_ofReal_sq_norm {ι : Type*} (L : ι → K →L[ℂ] H) (η : H)
    (h : HasSum (fun i => L i (adjoint (L i) η)) η) :
    ∑' i, ENNReal.ofReal (‖adjoint (L i) η‖ ^ 2) = ENNReal.ofReal (‖η‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_sq_norm_self L η h).summable,
    (hasSum_sq_norm_self L η h).tsum_eq]

/-- A family with `∑ L L* ≤ 1` has a sum as an operator. -/
theorem exists_hasSum_mul_adjoint {ι : Type*} (L : ι → K →L[ℂ] H)
    (hle : ∀ (t : Finset ι) η, ∑ i ∈ t, ‖adjoint (L i) η‖ ^ 2 ≤ ‖η‖ ^ 2) :
    ∃ T : H →L[ℂ] H, 0 ≤ 1 - T ∧ ∀ η, HasSum (fun i => L i (adjoint (L i) η)) (T η) := by
  classical
  have hsm : ∀ η, Memℓp (fun i => adjoint (L i) η) 2 := fun η =>
    memℓp_gen' (C := ‖η‖ ^ 2) fun t => by simpa using hle t η
  let U₀ : H →ₗ[ℂ] lp (fun _ : ι => K) 2 :=
    { toFun := fun η => ⟨fun i => adjoint (L i) η, hsm η⟩
      map_add' := fun x y => by ext i; simp; rfl
      map_smul' := fun c x => by ext i; simp }
  have hUle : ∀ η, ‖U₀ η‖ ≤ 1 * ‖η‖ := by
    intro η
    rw [one_mul, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    have h := lp.hasSum_norm (p := 2) (by norm_num) (U₀ η)
    exact le_of_tendsto' (by simpa [HasSum, U₀] using h) fun t => hle t η
  set U := U₀.mkContinuous 1 hUle with hU
  have hsingle : ∀ i k, adjoint U (lp.single 2 i k) = L i k := by
    intro i k
    refine ext_inner_left ℂ fun η => ?_
    rw [adjoint_inner_right, lp.inner_single_right, ← adjoint_inner_left]
    rfl
  refine ⟨adjoint U ∘L U, ?_, fun η => ?_⟩
  · rw [nonneg_iff_isPositive, isPositive_iff_complex]
    intro η
    have h1 : ⟪(1 - adjoint U ∘L U) η, η⟫_ℂ = ((‖η‖ ^ 2 - ‖U η‖ ^ 2 : ℝ) : ℂ) := by
      simp [adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    constructor
    · rw [h1]; simp only [RCLike.re_to_complex, Complex.ofReal_re]
    · rw [h1]; simp only [RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hUle η).trans_eq (one_mul _)) 2
  · have h := (adjoint U).hasSum (lp.hasSum_single (p := 2) (by simp) (U η))
    simp only [hsingle] at h
    simpa [hU, U₀] using h

/-- Intertwiners with total ranges for a star-closed set of operators give a resolution of
the identity. -/
theorem exists_hasSum_intertwiner {A : Type*} (α : A → K →L[ℂ] K) (β : A → H →L[ℂ] H)
    (hadj : ∀ a, ∃ b, β b = adjoint (β a) ∧ α b = adjoint (α a))
    (htot : ∀ η : H, (∀ L : K →L[ℂ] H, (∀ a, L ∘L α a = β a ∘L L) → adjoint L η = 0) → η = 0) :
    ∃ s : Set (ℕ × (K →L[ℂ] H)), (∀ p ∈ s, ∀ a, p.2 ∘L α a = β a ∘L p.2) ∧
      ∀ η, HasSum (fun p : s => p.1.2 (adjoint p.1.2 η)) η := by
  classical
  let P : Set (Set (ℕ × (K →L[ℂ] H))) := {s | (∀ p ∈ s, ∀ a, p.2 ∘L α a = β a ∘L p.2) ∧
      ∀ t : Finset s, ∀ η, ∑ p ∈ t, ‖adjoint p.1.2 η‖ ^ 2 ≤ ‖η‖ ^ 2}
  obtain ⟨s, ⟨hint, hle⟩, hmax⟩ := zorn_subset P (fun c hc hchain => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, ⟨by simp, fun t η => ?_⟩, by simp⟩
      obtain rfl : t = ∅ := Finset.eq_empty_of_isEmpty t
      simp
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun a ha => Set.subset_sUnion_of_mem ha⟩
    · rintro p ⟨a, ha, hp⟩
      exact (hc ha).1 p hp
    · intro t η
      have ht : ↑(t.map (Function.Embedding.subtype _)) ⊆ ⋃ a ∈ c, a := by
        rw [← Set.sUnion_eq_biUnion]; intro x hx; simp at hx; exact hx.1
      obtain ⟨a, ha, hta⟩ :=
        DirectedOn.exists_mem_subset_of_finset_subset_biUnion hne hchain.directedOn ht
      have := (hc ha).2 ((t.map (Function.Embedding.subtype _)).subtype (· ∈ a)) η
      rw [Finset.sum_subtype_of_mem (fun p => ‖adjoint p.2 η‖ ^ 2) (fun p hp => hta hp)] at this
      simpa using this)
  obtain ⟨T, hR, hT⟩ := exists_hasSum_mul_adjoint (fun p : s => p.1.2) hle
  have hcomm : ∀ a, Commute (1 - T) (β a) := by
    intro a
    refine Commute.sub_left (Commute.one_left _) ?_
    ext η
    show T (β a η) = β a (T η)
    refine (hT (β a η)).unique ?_
    convert (β a).hasSum (hT η) using 1
    funext p
    obtain ⟨b, hb, hb'⟩ := hadj a
    have e : adjoint p.1.2 (β a η) = α a (adjoint p.1.2 η) := by
      have := congrArg adjoint (hint p.1 p.2 b)
      rw [adjoint_comp, adjoint_comp, hb, hb', adjoint_adjoint, adjoint_adjoint] at this
      exact (congrArg (fun f : H →L[ℂ] K => f η) this).symm
    rw [e]
    exact congrArg (fun f : K →L[ℂ] H => f (adjoint p.1.2 η)) (hint p.1 p.2 a)
  by_cases h0 : 1 - T = 0
  · refine ⟨s, hint, fun η => ?_⟩
    simpa [← sub_eq_zero.1 h0] using hT η
  exfalso
  set S := CFC.sqrt (1 - T) with hS
  have hSR : S * S = 1 - T := CFC.sqrt_mul_sqrt_self _ hR
  have hSsa : adjoint S = S := (CFC.sqrt_nonneg (1 - T)).isSelfAdjoint
  have hScomm : ∀ a, Commute S (β a) := fun a => by
    rw [hS, CFC.sqrt_eq_cfc]
    exact Commute.cfc_nnreal (hcomm a) _
  obtain ⟨L₀, hL₀, hne⟩ : ∃ L₀ : K →L[ℂ] H, (∀ a, L₀ ∘L α a = β a ∘L L₀) ∧ S ∘L L₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    refine h0 ?_
    have : S = 0 := by
      ext η
      refine htot _ fun L hL => ?_
      have := congrArg adjoint (hno L hL)
      rw [adjoint_comp, hSsa, map_zero] at this
      exact congrArg (fun f : H →L[ℂ] K => f η) this
    rw [← hSR, this, zero_mul]
  have hL₀ne : L₀ ≠ 0 := fun h => hne (by simp [h])
  set L := ((‖L₀‖⁻¹ : ℝ) : ℂ) • (S ∘L L₀) with hL
  have hLne : L ≠ 0 := smul_ne_zero (by simpa using hL₀ne) hne
  have hLint : ∀ a, L ∘L α a = β a ∘L L := fun a => by
    rw [hL, smul_comp, comp_smul, comp_assoc, hL₀ a, ← comp_assoc, ← comp_assoc]
    exact congrArg (fun f : H →L[ℂ] H => ((‖L₀‖⁻¹ : ℝ) : ℂ) • (f ∘L L₀)) (hScomm a).eq
  have hLle : ∀ η, ‖adjoint L η‖ ^ 2 ≤ ‖η‖ ^ 2 - (⟪T η, η⟫_ℂ).re := by
    intro η
    have h1 : ‖S η‖ ^ 2 = ‖η‖ ^ 2 - (⟪T η, η⟫_ℂ).re := by
      rw [← Complex.ofReal_re (‖S η‖ ^ 2), Complex.ofReal_pow]
      rw [← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, ← adjoint_inner_left,
        hSsa, show S (S η) = (S * S) η from rfl, hSR]
      simp [inner_sub_left, ← Complex.ofReal_pow]
    rw [← h1]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hL, map_smulₛₗ, adjoint_comp, hSsa]
    simp only [smul_apply, comp_apply, norm_smul, RCLike.norm_conj, Complex.norm_real, norm_inv,
      norm_norm]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hL₀ne)]
    exact ((adjoint L₀).le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  obtain ⟨n, hn⟩ : ∃ n, (n, L) ∉ s := by
    by_contra hall
    push Not at hall
    obtain ⟨η, hη⟩ : ∃ η, adjoint L η ≠ 0 := by
      by_contra hz
      push Not at hz
      exact hLne (adjoint.injective (by ext η; simpa using hz η))
    obtain ⟨m, hm⟩ := exists_nat_gt (‖η‖ ^ 2 / ‖adjoint L η‖ ^ 2)
    let f : ℕ ↪ s := ⟨fun i => ⟨(i, L), hall i⟩, fun i j h => congrArg (fun p : s => p.1.1) h⟩
    have hb := hle ((Finset.range m).map f) η
    rw [Finset.sum_map] at hb
    change ∑ _x ∈ Finset.range m, ‖adjoint L η‖ ^ 2 ≤ _ at hb
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith
  refine hn (hmax (y := insert (n, L) s) ⟨?_, ?_⟩ (Set.subset_insert _ _) (Set.mem_insert _ _))
  · rintro p (rfl | hp)
    · exact hLint
    · exact hint p hp
  intro t η
  have h2 := sum_sq_norm_le _ (hT η)
  obtain ⟨t', ht'⟩ : ∃ t' : Finset s, t'.map (Function.Embedding.subtype _) =
      (t.map (Function.Embedding.subtype _)).erase (n, L) := by
    refine ⟨((t.map (Function.Embedding.subtype _)).erase (n, L)).subtype _, ?_⟩
    rw [Finset.subtype_map_of_mem]
    intro p hp
    simp at hp
    exact hp.2.1.resolve_left hp.1
  have hUsum := h2 t'
  have e1 := Finset.sum_map t' (Function.Embedding.subtype _) (fun p => ‖adjoint p.2 η‖ ^ 2)
  have e2 := Finset.sum_map t (Function.Embedding.subtype _) (fun p => ‖adjoint p.2 η‖ ^ 2)
  simp only [Function.Embedding.subtype_apply] at e1 e2
  rw [ht'] at e1
  rw [← e2]
  by_cases hm : (n, L) ∈ t.map (Function.Embedding.subtype _)
  · rw [← Finset.add_sum_erase _ _ hm, e1]
    linarith [hLle η]
  · rw [Finset.erase_eq_of_notMem hm] at e1
    rw [e1]
    linarith [hLle η, sq_nonneg ‖adjoint L η‖]

/-- For a trace vector `Ω`, the sum of the squared norms of `L i Ω` is the same for all resolutions
of the identity by intertwiners. -/
theorem tsum_sq_norm_apply_eq {A : Type*} (α : A → K →L[ℂ] K) (β : A → H →L[ℂ] H)
    (hadj : ∀ a, ∃ b, β b = adjoint (β a) ∧ α b = adjoint (α a)) (Ω : K)
    (hswap : ∀ T : K →L[ℂ] K, (∀ a, T * α a = α a * T) → ‖adjoint T Ω‖ = ‖T Ω‖)
    {ι κ : Type*} (L : ι → K →L[ℂ] H) (L' : κ → K →L[ℂ] H)
    (hL : ∀ i a, L i ∘L α a = β a ∘L L i) (hL' : ∀ j a, L' j ∘L α a = β a ∘L L' j)
    (hs : ∀ η, HasSum (fun i => L i (adjoint (L i) η)) η)
    (hs' : ∀ η, HasSum (fun j => L' j (adjoint (L' j) η)) η) :
    ∑' i, ENNReal.ofReal (‖L i Ω‖ ^ 2) = ∑' j, ENNReal.ofReal (‖L' j Ω‖ ^ 2) := by
  have key : ∀ i j, ‖adjoint (L' j) (L i Ω)‖ = ‖adjoint (L i) (L' j Ω)‖ := by
    intro i j
    refine ((hswap (adjoint (L' j) ∘L L i) fun a => ?_).symm.trans ?_)
    · obtain ⟨b, hb, hb'⟩ := hadj a
      have e : α a ∘L adjoint (L' j) = adjoint (L' j) ∘L β a := by
        have := congrArg adjoint (hL' j b)
        rwa [adjoint_comp, adjoint_comp, hb, hb', adjoint_adjoint, adjoint_adjoint] at this
      calc (adjoint (L' j) ∘L L i) ∘L α a = adjoint (L' j) ∘L (β a ∘L L i) := by
            rw [comp_assoc, hL i a]
        _ = α a ∘L (adjoint (L' j) ∘L L i) := by rw [← comp_assoc, ← e, comp_assoc]
    · rw [adjoint_comp, adjoint_adjoint]; rfl
  calc ∑' i, ENNReal.ofReal (‖L i Ω‖ ^ 2)
      = ∑' i, ∑' j, ENNReal.ofReal (‖adjoint (L' j) (L i Ω)‖ ^ 2) := by
        simp only [tsum_ofReal_sq_norm L' _ (hs' _)]
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖adjoint (L i) (L' j Ω)‖ ^ 2) := by
        rw [ENNReal.tsum_comm]
        simp only [key]
    _ = ∑' j, ENNReal.ofReal (‖L' j Ω‖ ^ 2) := by
        simp only [tsum_ofReal_sq_norm L _ (hs _)]

/-- Resolutions of the identity compose. -/
theorem tsum_sq_norm_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {ι κ : Type*} (L : ι → K →L[ℂ] H) (L' : κ → H →L[ℂ] G)
    (hs : ∀ η, HasSum (fun i => L i (adjoint (L i) η)) η)
    (hs' : ∀ η, HasSum (fun j => L' j (adjoint (L' j) η)) η) (η : G) :
    ∑' p : κ × ι, ENNReal.ofReal (‖adjoint (L' p.1 ∘L L p.2) η‖ ^ 2) =
      ENNReal.ofReal (‖η‖ ^ 2) := by
  rw [ENNReal.tsum_prod', ← tsum_ofReal_sq_norm L' η (hs' η)]
  refine tsum_congr fun j => ?_
  simp only [adjoint_comp, comp_apply, tsum_ofReal_sq_norm L _ (hs _)]

end Canon.Intertwiner
