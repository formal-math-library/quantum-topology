import Canon.Other.Proofs.Lemmas.Subfactor.Index
import Canon.Other.Proofs.Lemmas.Subfactor.Averaging

/-!
# Multiplicativity of the Jones index

The weight `Q ↦ ∑ ⟪ηᵢ, Q ηᵢ⟫` of a module basis `ηᵢ = Lᵢ 1̂` of `L²(M)` over `N` is invariant under
conjugation by right multiplications with unitaries; averaging shows that it is `[M : N]` times
`⟪1̂, Q 1̂⟫`. Composing bases then gives `[P : N] = [P : M] [M : N]`.

## Main results

* `Canon.Subfactor.tsum_sq_norm_comp_basis`
* `Canon.Subfactor.index_eq_mul_of_chain`
* `Canon.Subfactor.index_eq_one_iff`
-/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ENNReal ComplexOrder

universe u v w

namespace Canon

namespace Intertwiner

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Resolutions of the identity can be recognised by the sums of squared norms. -/
theorem hasSum_of_tsum_sq_norm {ι : Type w} (L : ι → K →L[ℂ] H)
    (h : ∀ η, ∑' i, ENNReal.ofReal (‖adjoint (L i) η‖ ^ 2) = ENNReal.ofReal (‖η‖ ^ 2)) (η : H) :
    HasSum (fun i => L i (adjoint (L i) η)) η := by
  have hle : ∀ (t : Finset ι) η, ∑ i ∈ t, ‖adjoint (L i) η‖ ^ 2 ≤ ‖η‖ ^ 2 := fun t η => by
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← h η]
    exact ENNReal.sum_le_tsum t
  obtain ⟨T, hT0, hT⟩ := exists_hasSum_mul_adjoint L hle
  have hzero : ∀ ζ, (⟪ζ, (1 - T) ζ⟫_ℂ).re = 0 := fun ζ => by
    have h1 := hasSum_sq_norm L ζ (T ζ) (hT ζ)
    have h2 := h ζ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1.summable, h1.tsum_eq,
      ENNReal.ofReal_eq_ofReal_iff (h1.nonneg fun _ => sq_nonneg _) (sq_nonneg _)] at h2
    simp [h2, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  set S := CFC.sqrt (1 - T) with hS
  have hSsa : adjoint S = S := (CFC.sqrt_nonneg (1 - T)).isSelfAdjoint
  have hSR : S * S = 1 - T := CFC.sqrt_mul_sqrt_self _ hT0
  have hS0 : S = 0 := by
    ext ζ
    have h3 : ⟪S ζ, S ζ⟫_ℂ = ⟪ζ, (1 - T) ζ⟫_ℂ := by
      rw [← adjoint_inner_right, hSsa, ← hSR]; rfl
    have h4 := congrArg Complex.re h3
    rw [hzero, inner_self_eq_norm_sq_to_K] at h4
    simpa [← Complex.ofReal_pow] using h4
  have h1T : T = 1 := by
    rw [hS0, mul_zero] at hSR
    exact (sub_eq_zero.1 hSR.symm).symm
  simpa [h1T] using hT η

end Intertwiner

namespace FiniteVonNeumannAlgebra

variable {N : Type u} [CStarAlgebra N] [FiniteVonNeumannAlgebra N]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : N →⋆ₐ[ℂ] (H →L[ℂ] H)} {ι : Type w} {L : ι → L2 N →L[ℂ] H}

/-- For a module basis, the sums `∑ ‖S L i 1̂‖²` and `∑ ‖S⋆ L i 1̂‖²` agree, if `S` commutes with
the action. -/
theorem IsModuleBasis.tsum_sq_norm_apply_adjoint (h : IsModuleBasis π L) {S : H →L[ℂ] H}
    (hS : ∀ a, S * π a = π a * S) :
    ∑' i, ENNReal.ofReal (‖S (L i (toL2 1))‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖adjoint S (L i (toL2 1))‖ ^ 2) := by
  have hstar : ∀ i a, leftMul a ∘L adjoint (L i) = adjoint (L i) ∘L π a := fun i a => by
    have := congrArg adjoint (h.1 i (star a))
    rwa [adjoint_comp, adjoint_comp, leftMul_star, adjoint_adjoint,
      show π (star a) = adjoint (π a) from map_star π a, adjoint_adjoint] at this
  have key : ∀ i j, ‖adjoint (L j) (S (L i (toL2 1)))‖ =
      ‖adjoint (L i) (adjoint S (L j (toL2 1)))‖ := fun i j => by
    refine (norm_adjoint_apply_one (T := adjoint (L j) ∘L (S ∘L L i)) fun a => ?_).symm.trans ?_
    · calc (adjoint (L j) ∘L (S ∘L L i)) ∘L leftMul a
          = adjoint (L j) ∘L ((S ∘L π a) ∘L L i) := by
            rw [comp_assoc, comp_assoc, h.1 i a, ← comp_assoc S]
        _ = leftMul a ∘L (adjoint (L j) ∘L (S ∘L L i)) := by
            rw [show S ∘L π a = π a ∘L S from hS a, comp_assoc, ← comp_assoc (adjoint (L j)),
              ← hstar, comp_assoc]
    · rw [adjoint_comp, adjoint_comp, adjoint_adjoint]; rfl
  calc ∑' i, ENNReal.ofReal (‖S (L i (toL2 1))‖ ^ 2)
      = ∑' i, ∑' j, ENNReal.ofReal (‖adjoint (L j) (S (L i (toL2 1)))‖ ^ 2) := by
        simp only [Intertwiner.tsum_ofReal_sq_norm L _ (h.2 _)]
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖adjoint (L i) (adjoint S (L j (toL2 1)))‖ ^ 2) := by
        rw [ENNReal.tsum_comm]
        simp only [key]
    _ = _ := by simp only [Intertwiner.tsum_ofReal_sq_norm L _ (h.2 _)]

end FiniteVonNeumannAlgebra

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
variable {N : Subfactor M} {ι : Type w} {L : ι → L2 N →L[ℂ] L2 M}

/-- The weight of a module basis of `L²(M)` over `N`. -/
noncomputable def basisWeight (L : ι → L2 N →L[ℂ] L2 M) (Q : L2 M →L[ℂ] L2 M) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (⟪L i (toL2 1), Q (L i (toL2 1))⟫_ℂ).re

omit [IIOneFactor M] in
theorem re_inner_nonneg {Q : L2 M →L[ℂ] L2 M} (hQ : 0 ≤ Q) (η : L2 M) :
    0 ≤ (⟪η, Q η⟫_ℂ).re :=
  ((nonneg_iff_isPositive Q).1 hQ).re_inner_nonneg_right η

omit [IIOneFactor M] in
theorem re_inner_adjoint_mul_self {G : Type v} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (T : L2 M →L[ℂ] G) (η : L2 M) :
    (⟪η, (adjoint T ∘L T) η⟫_ℂ).re = ‖T η‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem basisWeight_eq_mul {Q : L2 M →L[ℂ] L2 M} (h : IsModuleBasis N.leftAction L)
    (hQ : ∀ a : M, Q * leftMul a = leftMul a * Q) (hQ0 : 0 ≤ Q) :
    basisWeight L Q = ENNReal.ofReal (⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ).re * N.index := by
  have hc : N.index = ∑' i, ENNReal.ofReal (‖L i (toL2 1)‖ ^ 2) := moduleDim_eq_tsum h
  have hadd : ∀ R S : L2 M →L[ℂ] L2 M, 0 ≤ R → 0 ≤ S →
      basisWeight L (R + S) = basisWeight L R + basisWeight L S := fun R S hR hS => by
    rw [basisWeight, basisWeight, basisWeight, ← ENNReal.tsum_add]
    exact tsum_congr fun i => by
      rw [add_apply, inner_add_right, Complex.add_re,
        ENNReal.ofReal_add (re_inner_nonneg hR _) (re_inner_nonneg hS _)]
  have hsmul : ∀ (r : ℝ) (R : L2 M →L[ℂ] L2 M), 0 ≤ r →
      basisWeight L (r • R) = ENNReal.ofReal r * basisWeight L R := fun r R hr => by
    rw [basisWeight, basisWeight, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => by
      rw [← ENNReal.ofReal_mul hr, ← Complex.coe_smul, smul_apply, inner_smul_right,
        Complex.re_ofReal_mul]
  have hone : ∀ r : ℝ, 0 ≤ r → basisWeight L (r • 1) = ENNReal.ofReal r * N.index :=
    fun r hr => by
      rw [hsmul r 1 hr, hc]
      congr 1
      exact tsum_congr fun i => by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  -- invariance under conjugation by unitaries
  have hconj : ∀ R : L2 M →L[ℂ] L2 M, (∀ a, R * leftMul a = leftMul a * R) → 0 ≤ R →
      ∀ u ∈ unitary M,
        0 ≤ rightConj u R ∧ basisWeight L (rightConj u R) = basisWeight L R := by
    intro R hRc hR u hu
    set A := CFC.sqrt R with hA
    have hAsa : adjoint A = A := (CFC.sqrt_nonneg R).isSelfAdjoint
    have hAR : A * A = R := CFC.sqrt_mul_sqrt_self _ hR
    have hAc : ∀ a : M, Commute A (leftMul a) := fun a => by
      rw [hA, CFC.sqrt_eq_cfc]
      exact Commute.cfc_nnreal (hRc a) _
    have hrc : rightConj u R = adjoint (A * rightMul u) ∘L (A * rightMul u) := by
      rw [rightConj_apply, ← hAR, show adjoint (A * rightMul u) = adjoint (rightMul u) * adjoint A
        from adjoint_comp _ _, adjoint_rightMul, hAsa]
      exact (congrArg (fun f => f * rightMul u) (mul_assoc _ _ _).symm).trans (mul_assoc _ _ _)
    refine ⟨by rw [hrc]; exact (nonneg_iff_isPositive _).2 (isPositive_adjoint_comp_self _), ?_⟩
    have hS : ∀ a, (A * rightMul u) * N.leftAction a = N.leftAction a * (A * rightMul u) :=
      fun a => ((Commute.mul_left (hAc (a : M))
        (Commute.symm (leftMul_comp_rightMul (a : M) u)))).eq
    calc basisWeight L (rightConj u R)
        = ∑' i, ENNReal.ofReal (‖(A * rightMul u) (L i (toL2 1))‖ ^ 2) :=
          tsum_congr fun i => by rw [hrc, re_inner_adjoint_mul_self]
      _ = ∑' i, ENNReal.ofReal (‖A (L i (toL2 1))‖ ^ 2) := by
          rw [h.tsum_sq_norm_apply_adjoint hS]
          refine tsum_congr fun i => ?_
          rw [show adjoint (A * rightMul u) = adjoint (rightMul u) * adjoint A from
              adjoint_comp _ _,
            adjoint_rightMul, hAsa]
          show ENNReal.ofReal (‖rightMul (star u) (A (L i (toL2 1)))‖ ^ 2) = _
          rw [norm_rightMul_apply_of_unitary (Unitary.star_mem hu)]
      _ = basisWeight L R := by
          refine tsum_congr fun i => ?_
          rw [← re_inner_adjoint_mul_self A, hAsa, ← hAR]
          rfl
  have haver : ∀ {Q}, (∀ a : M, Q * leftMul a = leftMul a * Q) → 0 ≤ Q → ∀ R ∈ averages Q,
      0 ≤ R ∧ basisWeight L R = basisWeight L Q := by
    intro Q hQ hQ0
    refine convexHull_min (t := {R | 0 ≤ R ∧ basisWeight L R = basisWeight L Q}) ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact hconj Q hQ hQ0 u hu
    · intro R hR S hS s t hs ht hst
      have h1 : 0 ≤ s • R := smul_nonneg hs hR.1
      have h2 : 0 ≤ t • S := smul_nonneg ht hS.1
      refine ⟨add_nonneg h1 h2, ?_⟩
      rw [hadd _ _ h1 h2, hsmul s R hs, hsmul t S ht, hR.2, hS.2, ← add_mul,
        ← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one, one_mul]
  have hlow : ∀ {Q}, (∀ a : M, Q * leftMul a = leftMul a * Q) → 0 ≤ Q →
      ENNReal.ofReal (⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ).re * N.index ≤ basisWeight L Q := by
    intro Q hQ hQ0
    obtain ⟨R, hR, hlim⟩ := exists_seq_tendsto_average hQ
    rw [hc, ← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have ht : Tendsto
        (fun n => ∑ i ∈ s, ENNReal.ofReal (⟪L i (toL2 1), R n (L i (toL2 1))⟫_ℂ).re) atTop
        (𝓝 (∑ i ∈ s, ENNReal.ofReal (⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ).re *
          ENNReal.ofReal (‖L i (toL2 1)‖ ^ 2))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have h1 := ((innerSL ℂ (L i (toL2 1))).continuous.tendsto _).comp (hlim (L i (toL2 1)))
      have h2 := (ENNReal.continuous_ofReal.comp Complex.continuous_re).tendsto _ |>.comp h1
      convert h2 using 2
      · rfl
      · rw [← ENNReal.ofReal_mul (re_inner_nonneg hQ0 _)]
        simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    refine le_of_tendsto' ht fun n => ?_
    rw [← (haver hQ hQ0 _ (hR n)).2]
    exact ENNReal.sum_le_tsum s
  refine le_antisymm ?_ (hlow hQ hQ0)
  set t := (⟪toL2 (1 : M), Q (toL2 1)⟫_ℂ).re with ht
  have ht0 : 0 ≤ t := re_inner_nonneg hQ0 _
  by_cases htop : N.index = ∞
  · rcases ht0.eq_or_lt with h0 | h0
    · have hz : Q = 0 := by
        set A := CFC.sqrt Q with hA
        have hAsa : adjoint A = A := (CFC.sqrt_nonneg Q).isSelfAdjoint
        have hAQ : A * A = Q := CFC.sqrt_mul_sqrt_self _ hQ0
        have hA1 : A (toL2 1) = 0 := by
          have h5 : ‖A (toL2 (1 : M))‖ ^ 2 = t := by
            rw [← re_inner_adjoint_mul_self A, hAsa, ht, ← hAQ]; rfl
          rw [← norm_eq_zero]; nlinarith [norm_nonneg (A (toL2 (1 : M)))]
        have hAc : ∀ a : M, Commute A (leftMul a) := fun a => by
          rw [hA, CFC.sqrt_eq_cfc]
          exact Commute.cfc_nnreal (hQ a) _
        have : A = 0 := by
          refine ContinuousLinearMap.ext fun ξ => ?_
          refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
            (ContinuousLinearMap.continuous _) (funext fun a => ?_)) ξ
          have := congrArg (fun f : L2 M →L[ℂ] L2 M => f (toL2 1)) (hAc a).eq
          simp only [mul_apply_toL2 A, mul_apply_toL2' A] at this
          simpa [hA1] using this
        rw [← hAQ, this, mul_zero]
      simp [basisWeight, hz]
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 h0).ne']
      exact le_top
  set k := ‖Q‖ with hk
  have hQk : Q ≤ k • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact hQ0.isSelfAdjoint.le_algebraMap_norm_self
  have hQ' : ∀ a : M, (k • 1 - Q) * leftMul a = leftMul a * (k • 1 - Q) := fun a => by
    rw [sub_mul, mul_sub, hQ, smul_one_mul, mul_smul_comm, mul_one]
  have h1 := hlow hQ' (sub_nonneg.2 hQk)
  have h2 : (⟪toL2 (1 : M), (k • 1 - Q) (toL2 1)⟫_ℂ).re = k - t := by
    rw [ht, ← Complex.coe_smul]
    simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right,
      Complex.sub_re]
    rw [show (1 : L2 M →L[ℂ] L2 M) (toL2 1) = toL2 1 from rfl, inner_toL2,
      star_one, one_mul, tr_one]
    simp
  have hkt : 0 ≤ k - t := h2 ▸ re_inner_nonneg (sub_nonneg.2 hQk) _
  have h3 : basisWeight L Q + basisWeight L (k • 1 - Q) = ENNReal.ofReal k * N.index := by
    rw [← hadd _ _ hQ0 (sub_nonneg.2 hQk), add_sub_cancel, hone k (norm_nonneg _)]
  have h4 : ENNReal.ofReal k * N.index =
      ENNReal.ofReal t * N.index + ENNReal.ofReal (k - t) * N.index := by
    rw [← add_mul, ← ENNReal.ofReal_add ht0 hkt, add_sub_cancel]
  rw [h2] at h1
  refine (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop : ENNReal.ofReal (k - t) * N.index ≠ ∞)).1 ?_
  rw [← h4, ← h3]
  gcongr
where
  mul_apply_toL2 (A : L2 M →L[ℂ] L2 M) {a : M} :
      (A * leftMul a) (toL2 1) = A (toL2 a) := by
    rw [← leftMul_apply_toL2_one a]; rfl
  mul_apply_toL2' (A : L2 M →L[ℂ] L2 M) {a : M} :
      (leftMul a * A) (toL2 1) = leftMul a (A (toL2 1)) := rfl

/-- Composing a module basis with an operator that intertwines `M` multiplies by the index. -/
theorem tsum_sq_norm_comp_basis (h : IsModuleBasis N.leftAction L) {G : Type v}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] (T : L2 M →L[ℂ] G)
    (hT : ∀ a : M, (adjoint T ∘L T) * leftMul a = leftMul a * (adjoint T ∘L T)) :
    ∑' i, ENNReal.ofReal (‖T (L i (toL2 1))‖ ^ 2) =
      ENNReal.ofReal (‖T (toL2 1)‖ ^ 2) * N.index := by
  have := basisWeight_eq_mul h hT ((nonneg_iff_isPositive _).2 (isPositive_adjoint_comp_self T))
  simpa only [basisWeight, re_inner_adjoint_mul_self] using this

section Chain

variable {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]
  {M' : Subfactor P} (N₁ : Subfactor M') (N₂ : Subfactor P)

/-- The index is multiplicative along a chain `N ⊆ M ⊆ P`. -/
theorem index_eq_mul_of_chain
    (hN : ∀ x : P, x ∈ N₂ ↔ ∃ y : M', y ∈ N₁ ∧ (y : P) = x) :
    N₂.index = M'.index * N₁.index := by
  classical
  obtain ⟨s, hs⟩ := N₁.exists_isModuleBasis
  obtain ⟨s', hs'⟩ := M'.exists_isModuleBasis
  have hex : ∀ z : N₂, ∃ y : N₁, ((y : M') : P) = z := fun z => by
    obtain ⟨y, hy, hyz⟩ := (hN z).1 z.2
    exact ⟨⟨y, hy⟩, hyz⟩
  choose f hf using hex
  have hfinj : ∀ y y' : N₁, ((y : M') : P) = ((y' : M') : P) → y = y' := fun y y' h =>
    Subtype.ext (Subtype.ext h)
  let φ : N₂ →ₗ[ℂ] N₁ :=
    { toFun := f
      map_add' := fun a b => hfinj _ _ (by simp [hf])
      map_smul' := fun c a => hfinj _ _ (by simp [hf]) }
  let ψ : N₁ →ₗ[ℂ] N₂ :=
    { toFun := fun y => ⟨((y : M') : P), (hN _).2 ⟨y, y.2, rfl⟩⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have hnorm : ∀ z : N₂, ‖toL2 (φ z)‖ = ‖toL2 z‖ := fun z => by
    rw [← norm_toL2_coe, ← norm_toL2_coe, ← norm_toL2_coe]
    exact congrArg (fun x : P => ‖toL2 x‖) (hf z)
  let U : L2 N₂ →L[ℂ] L2 N₁ :=
    LinearMap.extendOfNorm (toL2.comp φ) (toL2 (M := N₂))
  have hU : ∀ z, U (toL2 z) = toL2 (φ z) := fun z =>
    LinearMap.extendOfNorm_eq denseRange_toL2
      ⟨1, fun x => by rw [one_mul, LinearMap.comp_apply, hnorm]⟩ z
  have hUnorm : ∀ ξ, ‖U ξ‖ = ‖ξ‖ := congrFun (denseRange_toL2.equalizer
    (g := fun ξ : L2 N₂ => ‖U ξ‖) (h := fun ξ => ‖ξ‖) (by fun_prop) (by fun_prop)
    (funext fun z => by simp [hU, hnorm]))
  have hUsurj : Function.Surjective U := by
    have hiso : Isometry U := AddMonoidHomClass.isometry_of_norm U hUnorm
    have hclosed := hiso.isClosedEmbedding.isClosed_range
    intro ξ
    have hsub : Set.range (toL2 (M := N₁)) ⊆ Set.range U := by
      rintro _ ⟨y, rfl⟩
      refine ⟨toL2 (ψ y), ?_⟩
      rw [hU]
      exact congrArg toL2 (hfinj _ _ (hf (ψ y)))
    exact closure_minimal hsub hclosed (denseRange_toL2 ξ)
  have hUadj : ∀ ξ, ‖adjoint U ξ‖ = ‖ξ‖ := fun ξ => by
    obtain ⟨ζ, rfl⟩ := hUsurj ξ
    rw [← ContinuousLinearMap.comp_apply, (norm_map_iff_adjoint_comp_self U).1 hUnorm]
    exact (hUnorm ζ).symm
  let L₂ : s' × s → L2 N₂ →L[ℂ] L2 P := fun p => (p.1.1.2 ∘L p.2.1.2) ∘L U
  have hint : ∀ p a, L₂ p ∘L leftMul a = N₂.leftAction a ∘L L₂ p := by
    intro p a
    refine ContinuousLinearMap.ext fun ξ => ?_
    refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun z => ?_)) ξ
    have e1 : φ (a * z) = φ a * φ z := hfinj _ _ (by
      show ((f (a * z) : M') : P) = ((f a : M') : P) * ((f z : M') : P)
      rw [hf, hf, hf]; rfl)
    have e2 := congrArg (fun T : L2 N₁ →L[ℂ] L2 M' => T (toL2 (φ z))) (hs.1 p.2 (φ a))
    have e3 := congrArg (fun T : L2 M' →L[ℂ] L2 P => T (p.2.1.2 (toL2 (φ z))))
      (hs'.1 p.1 ((φ a : N₁) : M'))
    simp only [ContinuousLinearMap.comp_apply, leftMul_toL2] at e2 e3
    simp only [Function.comp_apply, L₂, ContinuousLinearMap.comp_apply, leftMul_toL2, hU, e1]
    rw [e2, show N₁.leftAction (φ a) = leftMul ((φ a : N₁) : M') from rfl, e3]
    show leftMul (((φ a : N₁) : M') : P) _ = leftMul (a : P) _
    rw [show (((φ a : N₁) : M') : P) = (a : P) from hf a]
  have hbasis : IsModuleBasis N₂.leftAction L₂ := by
    refine ⟨hint, Intertwiner.hasSum_of_tsum_sq_norm L₂ fun η => ?_⟩
    refine Eq.trans (tsum_congr fun p => ?_)
      (Intertwiner.tsum_sq_norm_comp (fun p : s => p.1.2) (fun q : s' => q.1.2) hs.2 hs'.2 η)
    simp only [L₂]
    rw [adjoint_comp, ContinuousLinearMap.comp_apply, hUadj]
  have hval : ∀ p, L₂ p (toL2 1) = p.1.1.2 (p.2.1.2 (toL2 1)) := fun p => by
    simp only [L₂, ContinuousLinearMap.comp_apply, hU]
    rw [show φ 1 = 1 from hfinj _ _ (hf 1)]
  rw [index, moduleDim_eq_tsum hbasis, ENNReal.tsum_prod', index, moduleDim_eq_tsum hs',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun q => ?_
  simp only [hval]
  refine tsum_sq_norm_comp_basis hs q.1.2 fun a => ?_
  have e4 := hs'.1 q a
  have e5 : leftMul a ∘L adjoint q.1.2 = adjoint q.1.2 ∘L M'.leftAction a := by
    have := congrArg adjoint (hs'.1 q (star a))
    rwa [adjoint_comp, adjoint_comp, leftMul_star, adjoint_adjoint,
      show M'.leftAction (star a) = adjoint (M'.leftAction a) from map_star _ a,
      adjoint_adjoint] at this
  show (adjoint q.1.2 ∘L q.1.2) ∘L leftMul a = leftMul a ∘L (adjoint q.1.2 ∘L q.1.2)
  rw [comp_assoc, e4, ← comp_assoc, ← e5, comp_assoc]

end Chain

theorem inclL2_comp_leftMul (N : Subfactor M) (a : N) :
    N.inclL2 ∘L leftMul a = N.leftAction a ∘L N.inclL2 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun c => ?_)) ξ
  simp [leftAction_apply]

theorem one_eq_tsum_sq_norm_adjoint_inclL2 (h : IsModuleBasis N.leftAction L) :
    ∑' i, ENNReal.ofReal (‖adjoint N.inclL2 (L i (toL2 1))‖ ^ 2) = 1 := by
  have key : ∀ i, ‖adjoint N.inclL2 (L i (toL2 1))‖ = ‖adjoint (L i) (toL2 (1 : M))‖ := fun i => by
    have hstar : ∀ a, leftMul a ∘L adjoint N.inclL2 = adjoint N.inclL2 ∘L N.leftAction a := by
      intro a
      have := congrArg adjoint (N.inclL2_comp_leftMul (star a))
      rwa [adjoint_comp, adjoint_comp, leftMul_star, adjoint_adjoint,
        show N.leftAction (star a) = adjoint (N.leftAction a) from map_star _ a,
        adjoint_adjoint] at this
    refine (norm_adjoint_apply_one (T := adjoint N.inclL2 ∘L L i) fun a => ?_).symm.trans ?_
    · show (adjoint N.inclL2 ∘L L i) ∘L leftMul a = leftMul a ∘L (adjoint N.inclL2 ∘L L i)
      rw [comp_assoc, h.1 i a, ← comp_assoc, ← hstar, comp_assoc]
    · rw [adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_apply, inclL2_toL2]
      rfl
  simp only [key]
  rw [Intertwiner.tsum_ofReal_sq_norm L _ (h.2 _), norm_toL2_sq, star_one, one_mul, tr_one]
  simp

theorem norm_adjoint_inclL2_le (N : Subfactor M) (η : L2 M) :
    ‖adjoint N.inclL2 η‖ ≤ ‖η‖ := by
  refine (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact opNorm_le_bound _ zero_le_one fun ξ => by rw [norm_inclL2, one_mul]

/-- The index is at least `1`. -/
theorem one_le_index (N : Subfactor M) : 1 ≤ N.index := by
  obtain ⟨s, hs⟩ := N.exists_isModuleBasis
  rw [index, moduleDim_eq_tsum hs, ← one_eq_tsum_sq_norm_adjoint_inclL2 hs]
  exact ENNReal.tsum_le_tsum fun i =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_inclL2_le N _) 2)

/-- The index is `1` only for `N = M`. -/
theorem index_eq_one_iff (N : Subfactor M) : N.index = 1 ↔ ∀ x, x ∈ N := by
  constructor
  · intro h1 x
    obtain ⟨s, hs⟩ := N.exists_isModuleBasis
    rw [index, moduleDim_eq_tsum hs] at h1
    have hone := one_eq_tsum_sq_norm_adjoint_inclL2 hs
    have heq : ∀ i : s, ‖adjoint N.inclL2 (i.1.2 (toL2 1))‖ = ‖i.1.2 (toL2 1)‖ := by
      intro i
      refine le_antisymm (norm_adjoint_inclL2_le N _) ?_
      by_contra hlt
      push Not at hlt
      have : ∑' i : s, ENNReal.ofReal (‖adjoint N.inclL2 (i.1.2 (toL2 1))‖ ^ 2) <
          ∑' i : s, ENNReal.ofReal (‖i.1.2 (toL2 1)‖ ^ 2) :=
        ENNReal.tsum_lt_tsum (hone.symm ▸ ENNReal.one_ne_top) (fun j => ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_inclL2_le N _) 2))
          (i := i) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).2
            (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero))
      rw [hone, h1] at this
      exact lt_irrefl _ this
    have hisom : adjoint N.inclL2 ∘L N.inclL2 = 1 :=
      (norm_map_iff_adjoint_comp_self _).1 N.norm_inclL2
    have hfix : ∀ i : s, N.inclL2 (adjoint N.inclL2 (i.1.2 (toL2 1))) = i.1.2 (toL2 1) := by
      intro i
      refine (sub_eq_zero.1 ?_).symm
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq (𝕜 := ℂ), norm_inclL2, ← adjoint_inner_left,
        inner_self_eq_norm_sq_to_K, heq]
      simp [← Complex.ofReal_pow]
      ring
    have hrange : ∀ (i : s) ξ, i.1.2 ξ = N.inclL2 (adjoint N.inclL2 (i.1.2 ξ)) := fun i =>
      congrFun (denseRange_toL2.equalizer
        (g := fun ξ => i.1.2 ξ) (h := fun ξ => N.inclL2 (adjoint N.inclL2 (i.1.2 ξ)))
        (by fun_prop) (by fun_prop) (funext fun a => by
          have e := congrArg (fun T : L2 N →L[ℂ] L2 M => T (toL2 1)) (hs.1 i a)
          simp only [ContinuousLinearMap.comp_apply, leftMul_toL2, mul_one] at e
          simp only [Function.comp_apply]
          rw [e, ← hfix i]
          have e2 := congrArg (fun T : L2 N →L[ℂ] L2 M => T (adjoint N.inclL2 (i.1.2 (toL2 1))))
            (N.inclL2_comp_leftMul a)
          simp only [ContinuousLinearMap.comp_apply] at e2
          rw [← e2]
          conv_rhs => rw [show adjoint N.inclL2 (N.inclL2 (leftMul a _)) = _ from
            congrArg (fun T : L2 N →L[ℂ] L2 N => T _) hisom]
          rfl))
    have hall : N.inclL2 (adjoint N.inclL2 (toL2 x)) = toL2 x := by
      refine HasSum.unique ?_ (hs.2 (toL2 x))
      have h6 := (N.inclL2 ∘L adjoint N.inclL2).hasSum (hs.2 (toL2 x))
      simpa only [ContinuousLinearMap.comp_apply, ← hrange] using h6
    rw [adjoint_inclL2_toL2, inclL2_toL2] at hall
    exact toL2_injective hall ▸ (N.condExp x).2
  · intro hall
    refine le_antisymm ?_ N.one_le_index
    have hb : IsModuleBasis N.leftAction fun _ : PUnit.{1} => N.inclL2 := by
      refine isModuleBasis_of_dense (fun _ => N.inclL2_comp_leftMul) denseRange_toL2 ?_
      rintro - ⟨x, rfl⟩
      have : N.inclL2 (adjoint N.inclL2 (toL2 x)) = toL2 x := by
        rw [adjoint_inclL2_toL2, inclL2_toL2]
        exact congrArg _ (congrArg Subtype.val (N.condExp_coe ⟨x, hall x⟩))
      simp [this]
    rw [index, moduleDim_eq_tsum hb, tsum_fintype]
    simp [norm_toL2_sq, tr_one]

end Subfactor

end Canon
