import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.MixedTower
import Canon.Lemmas.Subfactor.TowerPlanarExtremal
import Canon.Subfactor.SmallIndex.Proofs.GroupSubgroupExistence
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.TensorModel

/-!
# Models of free compositions

The tensor product of two irreducible inclusions has an intermediate factor in either order of the
two indices, so free compositions exist, in every universe, for each pair of indices of irreducible
inclusions. A free composition is irreducible and, when both loop values exceed one, not
Temperley–Lieb–Jones.

## Main results

* `FarTopology.Subfactor.exists_tensorChain`
* `FarTopology.Subfactor.FreeComposition.exists_model`
* `FarTopology.Subfactor.FreeComposition.exists_models_three_add_sqrt_five`
-/

open VonNeumannAlgebra (jonesIndex)
open PlanarAlgebraB TemperleyLiebB
open SmallIndexSubfactors
open scoped ENNReal

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u v

/-- **The intermediate factor of a tensor product.** Irreducible inclusions of indices `r` and `s`
give an irreducible inclusion with an intermediate factor of indices `r` below and `s` above. -/
theorem exists_tensorChain {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {N' M' : VonNeumannAlgebra H'}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hirr : IsIrreducible N M)
    (hN' : N'.IsIIOneFactor) (hM' : M'.IsIIOneFactor) (hirr' : IsIrreducible N' M') {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hidx : jonesIndex N M = ENNReal.ofReal r)
    (hidx' : jonesIndex N' M' = ENNReal.ofReal s) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P Q R : VonNeumannAlgebra K), P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ R.IsIIOneFactor ∧
        P ≤ Q ∧ Q ≤ R ∧ IsIrreducible P R ∧ jonesIndex P Q = ENNReal.ofReal r ∧
        jonesIndex Q R = ENNReal.ofReal s := by
  obtain ⟨E, _, _, _, A, hA, hAf, hAi, hAc⟩ := exists_vectorTower hN hM hirr hr hidx
  obtain ⟨F, _, _, _, B, hB, hBf, -, hBc⟩ := exists_vectorTower hN' hM' hirr' hs hidx'
  have hT := A.isJonesTower_tensor B hAf hBf hAi
  have hJ := isJonesTower_mixed A B hAf (hBf 0) hAi
  have hPQ : jonesIndex ((A.tensorData B).subAlg (mixedLevel A B 0 0))
      ((A.tensorData B).subAlg (mixedLevel A B 1 0)) = ENNReal.ofReal r := by
    rw [jonesIndex_mixed A B hAf (hBf 0) hAi, hA, Complex.ofReal_re, inv_inv]
  have hPR : jonesIndex ((A.tensorData B).subAlg (mixedLevel A B 0 0))
      ((A.tensorData B).subAlg (mixedLevel A B 1 1)) = ENNReal.ofReal (r * s) := by
    refine hT.jonesIndex_eq.trans ?_
    rw [TracialData.jonesProj_succ, TracialData.vecTr_apply, TracialData.inner_Ω_rep,
      A.tensorData_tr B, A.coe_tensorProj, A.inner_opTensor, hA, hB, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_inv, inv_inv, inv_inv]
  have hQR : (A.tensorData B).subAlg (mixedLevel A B 1 0) ≤
      (A.tensorData B).subAlg (mixedLevel A B 1 1) :=
    TracialData.subAlg_mono (mixedLevel_mono A B le_rfl zero_le_one)
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, _, _, hJ.isIIOneFactor_fst,
    hJ.isIIOneFactor_snd, hT.isIIOneFactor_snd, hJ.le, hQR,
    A.isIrreducible_tensor B hAc hBc, hPQ, ?_⟩
  have hR : ((A.tensorData B).subAlg (mixedLevel A B 1 1)).IsIIOneFactor := hT.isIIOneFactor_snd
  obtain ⟨τ, hτ⟩ := hR.2.2
  have h := jonesIndex_mul_of_basis
    (fun _ _ _ _ hM' hle hτ' hne =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM' hle hτ' hne)
    hJ.isIIOneFactor_fst.1 hJ.isIIOneFactor_snd.1 hR.1 hJ.le hQR hτ
  rw [hPQ, hPR, mul_comm r s, ENNReal.ofReal_mul hs.le] at h
  exact ((ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top).1 h).symm

namespace FreeComposition

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {a b : ℝ}

/-- A free composition is carried along by a unitary. -/
theorem IsFreeComposition.exists_conj {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : H ≃ₗᵢ[ℂ] K) (h : IsFreeComposition a b N M) :
    ∃ N' M' : VonNeumannAlgebra K, IsFreeComposition a b N' M' := by
  obtain ⟨B, i₁, i₂, i₃, i₄, T, e, tr, incl, Φ, Ψ, hI⟩ := h
  obtain ⟨N', hN'⟩ := VonNeumannAlgebra.exists_map_conj U N
  obtain ⟨M', hM'⟩ := VonNeumannAlgebra.exists_map_conj U M
  have eN := VonNeumannAlgebra.conj_mem_iff_of_coe_eq hN'
  have eM := VonNeumannAlgebra.conj_mem_iff_of_coe_eq hM'
  obtain ⟨hJ, hext, hδ, hidx⟩ := hI.planar.1
  obtain ⟨hNf, hMf, hle, hne, h1, h2, h3, h4, h5, ι, hι, hιtr⟩ := hJ
  have hidx' := (VonNeumannAlgebra.jonesIndex_conj eM eN).trans hidx
  have hJ' : IsJonesTower N' M' T e tr := by
    refine ⟨hNf.conj eN, hMf.conj eM, VonNeumannAlgebra.conj_le eM eN hle,
      by rw [hidx']; exact ENNReal.ofReal_ne_top, h1, h2, h3, h4, h5,
      (conjRestrict U eM).symm.trans ι, fun y => ?_, fun τ hτ y => ?_⟩
    · exact (hι _).trans (VonNeumannAlgebra.conj_symm_mem_iff eN y)
    · refine (hιtr _ (hτ.conj (fun z => VonNeumannAlgebra.conj_symm_mem_iff eM z)) _).trans ?_
      show τ (U.symm.symm.conjStarAlgEquiv (U.symm.conjStarAlgEquiv (y : K →L[ℂ] K))) = τ y
      rw [← U.symm.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
  obtain ⟨-, hP⟩ := hI.planar
  refine ⟨N', M', B, i₁, i₂, i₃, i₄, T, e, tr, incl, Φ, Ψ, ⟨⟨?_, hP⟩, hI.morphism,
    hI.map_adjoint, hI.map_eq_zero_iff, hI.surjective⟩⟩
  obtain ⟨-, hbox, hjones, E', E, hE', -, hclose⟩ := hP
  exact ⟨hJ', _root_.Subfactor.Tower.isExtremal_of_toFun_capLeft hJ' hδ hidx' Φ
    (fun k x => (hbox k x).1)
    (hjones 2 1 le_rfl le_rfl) hE' fun k x => (hclose k x).1, hδ, hidx'⟩

/-- A free composition is irreducible. -/
theorem IsFreeComposition.isIrreducible (h : IsFreeComposition a b N M) (ha : 0 < a) (hb : 0 < b) :
    IsIrreducible N M := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hI⟩ := h
  obtain ⟨-, -, hle, -, -, -, -, -, -, ι, hι, -⟩ := hI.planar.1.1
  refine ⟨hle, fun z hz hz' => ?_⟩
  obtain ⟨x, hx⟩ := hI.exists_map_eq (Tower.mem_relativeCommutant_iff.2 ⟨(ι ⟨z, hz⟩).2, fun y hy =>
    by
      obtain ⟨w, hw⟩ : ∃ w, ι w = ⟨y, hI.planar.1.1.isAlgebraic.mono 0 hy⟩ :=
        ⟨ι.symm _, ι.apply_symm_apply _⟩
      have hwN : (w : H →L[ℂ] H) ∈ N := (hι w).1 (by rw [hw]; exact hy)
      have hc : w * ⟨z, hz⟩ = ⟨z, hz⟩ * w := Subtype.ext
        (VonNeumannAlgebra.mem_commutant_iff.1 hz' _ hwN)
      have := congrArg Subtype.val (congrArg ι hc)
      rw [map_mul, map_mul, hw] at this
      exact this⟩)
  have hx' : x ∈ FussCatalanWords.wordAlg ℂ (Intermediate.normE a b 1)
      (Intermediate.normF a b 1) 0 := by
    have hg := (Intermediate.blockRelations ha hb).generate 1
    simp only [Nat.sub_self] at hg
    rw [hg]
    exact Algebra.mem_top
  rw [FussCatalanWords.wordAlg, show FussCatalanWords.gens (Intermediate.normE a b 1)
      (Intermediate.normF a b 1) 0 = ∅ from Set.eq_empty_of_forall_notMem
        fun _ ⟨j, hj, _⟩ => j.not_lt_zero hj, Algebra.adjoin_empty, Algebra.mem_bot] at hx'
  obtain ⟨c, rfl⟩ := hx'
  refine ⟨c, congrArg Subtype.val
    (show (⟨z, hz⟩ : M.toStarSubalgebra) = c • 1 from EquivLike.injective ι (Subtype.ext ?_))⟩
  rw [map_smul, _root_.map_one, ← hx, Algebra.algebraMap_eq_smul_one, map_smul, hI.map_one]
  rfl

/-- A free composition with loop values above one is not Temperley–Lieb–Jones, on a space of the
lowest universe. -/
theorem IsFreeComposition.not_isTemperleyLiebJones_zero {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (h : IsFreeComposition a b N M) (ha : 1 < a) (hb : 1 < b) : ¬ IsTemperleyLiebJones N M := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hI⟩ := h
  have ha0 : 0 < a := one_pos.trans ha
  have hb0 : 0 < b := one_pos.trans hb
  have hR := Intermediate.blockRelations ha0 hb0
  have hE : (Ψ 2 (Intermediate.normE a b 2 0) : B) = e 1 := by
    rw [Intermediate.normE, dif_pos (Nat.lt_succ_self (0 + 1) : 0 + 1 < 2), map_smul,
      ← FussCatalan.tangleMap_jonesE _ le_rfl one_lt_two]
    show _ • (Ψ 2 _ : B) = _
    rw [hI.coe_map_jonesE le_rfl one_lt_two,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (mul_pos ha0 hb0).ne')]
  -- the values of the trace on the generators and on the identity
  let φ : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] 2 →ₗ[ℂ] ℂ :=
    (((a * b : ℝ) : ℂ) ^ 2)⁻¹ • FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] 2
  have h1 : φ 1 = 1 := by
    rw [LinearMap.smul_apply, hR.trace_one 2, smul_eq_mul, inv_mul_cancel₀ (pow_ne_zero 2
      (Complex.ofReal_ne_zero.2 (mul_pos ha0 hb0).ne'))]
  have hφE : φ (Intermediate.normE a b 2 0) = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) := by
    have := (hR.markov 2).markov_e 0 one_pos 1 (one_mem _)
    rwa [one_mul, h1, mul_one] at this
  have hφF : φ (Intermediate.normF a b 2 0) = (((a ^ 2)⁻¹ : ℝ) : ℂ) := by
    have := (hR.markov 2).markov_f 0 one_pos 1 (one_mem _)
    rwa [one_mul, h1, mul_one, Intermediate.blockRho, if_pos (by decide : Even 0)] at this
  have hone : FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] 2 1 = 1 := by
    have := hR.adjoint_mul 2 (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] 2 1) 1
    rw [mul_one, hR.adjoint_adjoint, mul_one] at this
    exact this.symm
  have key : ∀ x y, (Ψ 2 x : B) = Ψ 2 y → φ x = φ y := fun x y hxy => by
    have h0 := (hI.map_eq_zero_iff 2 (x - y)).1 (by rw [map_sub, Subtype.ext hxy, sub_self]) 1
    rw [hone, one_mul, map_sub, sub_eq_zero] at h0
    simp only [φ, LinearMap.smul_apply, h0]
  refine not_isTemperleyLiebJones_of_projection hI.planar.1.1
    (f := (Ψ 2 (Intermediate.normF a b 2 0) : B)) (Ψ 2 _).2 ?_ ?_ (fun hf => ?_) (fun hf => ?_)
  · rw [← MulMemClass.coe_mul, ← hI.map_mul, (hR.family 2).f_mul_f 0 one_pos]
  · rw [← hE, ← MulMemClass.coe_mul, ← hI.map_mul, (hR.family 2).f_mul_e 0 one_pos]
  · have h0 := key _ _ (hf.trans hE.symm)
    rw [hφE, hφF, Complex.ofReal_inj, inv_inj, mul_pow, eq_comm, mul_eq_left₀ (by positivity)] at h0
    nlinarith
  · have h0 := key _ 1 (hf.trans (by rw [hI.map_one]; rfl))
    rw [h1, hφF, ← Complex.ofReal_one, Complex.ofReal_inj, inv_eq_one] at h0
    nlinarith

/-- **Models.** For two irreducible inclusions of indices `b² > 1` and `a² > 1` a free composition
with loop values `a`, `b` exists in every universe; it is irreducible of index `(a b)²` and not
Temperley–Lieb–Jones. -/
theorem exists_model {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] {N₁ M₁ : VonNeumannAlgebra H₁} {H₂ : Type v} [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {N₂ M₂ : VonNeumannAlgebra H₂}
    (hN₁ : N₁.IsIIOneFactor) (hM₁ : M₁.IsIIOneFactor) (hirr₁ : IsIrreducible N₁ M₁)
    (hN₂ : N₂.IsIIOneFactor) (hM₂ : M₂.IsIIOneFactor) (hirr₂ : IsIrreducible N₂ M₂)
    (ha : 1 < a) (hb : 1 < b) (hidx₁ : jonesIndex N₁ M₁ = ENNReal.ofReal (b ^ 2))
    (hidx₂ : jonesIndex N₂ M₂ = ENNReal.ofReal (a ^ 2)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), IsFreeComposition a b N M ∧ N.IsIIOneFactor ∧
        M.IsIIOneFactor ∧ IsIrreducible N M ∧ jonesIndex N M = ENNReal.ofReal ((a * b) ^ 2) ∧
        ¬ IsTemperleyLiebJones N M := by
  obtain ⟨K₀, _, _, _, P, Q, R, hP, hQ, hR, hPQ, hQR, hirr, hiPQ, hiQR⟩ := exists_tensorChain
    hN₁ hM₁ hirr₁ hN₂ hM₂ hirr₂ (pow_pos (one_pos.trans hb) 2) (pow_pos (one_pos.trans ha) 2)
    hidx₁ hidx₂
  have hfin : jonesIndex P R ≠ ⊤ := by
    rw [Intermediate.jonesIndex_eq_sq hP hQ hR hPQ hQR hiPQ hiQR]
    exact ENNReal.ofReal_ne_top
  obtain ⟨K₁, _, _, _, N₀, M₀, h₀⟩ := exists_isFreeComposition hP hQ hR hPQ hQR
    (one_pos.trans ha) (one_pos.trans hb) hiPQ hiQR
    (isExtremal_of_isIrreducible hirr hP hR hfin)
  obtain ⟨K, _, _, _, ⟨U⟩⟩ := exists_unitary_universe.{u} K₁
  obtain ⟨N, M, h⟩ := h₀.exists_conj U
  obtain ⟨hext, hidx⟩ := h.isExtremal_and_index
  refine ⟨K, inferInstance, inferInstance, inferInstance, N, M, h, hext.1, hext.2.1,
    h.isIrreducible (one_pos.trans ha) (one_pos.trans hb), hidx,
    fun hT => h₀.not_isTemperleyLiebJones_zero ha hb ?_⟩
  obtain ⟨𝔄, 𝔅, _, _, _, _, _, _, _, _, G, G', hG, hG', hiso⟩ :=
    h.haveIsomorphicStandardInvariants h₀
  obtain ⟨ℭ, _, _, _, _, G₁, hG₁, hT₁⟩ := hT
  exact ⟨𝔅, inferInstance, inferInstance, inferInstance, inferInstance, G', hG',
    isTemperleyLiebJones_of_isomorphic ((standardInvariant_isomorphic hG₁ hG).trans hiso) hT₁⟩

/-- The irreducible inclusions of indices `2` and `(3 + √5) / 2`. -/
theorem exists_irreducible_two_and_golden :
    (∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ IsIrreducible N M ∧
        jonesIndex N M = ENNReal.ofReal (√2 ^ 2)) ∧
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ IsIrreducible N M ∧
        jonesIndex N M = ENNReal.ofReal (Real.goldenRatio ^ 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlt : ∀ x : ℝ, x < 4 → ENNReal.ofReal x < 4 := fun x hx => by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hx
  refine ⟨?_, ?_⟩
  · obtain ⟨H, _, _, _, N, M, hN, hM, hNM, h⟩ :=
      _root_.Subfactor.exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq.{v} 4 (by norm_num)
    rw [show 4 * Real.cos (Real.pi / (4 : ℕ)) ^ 2 = √2 ^ 2 by
      rw [Nat.cast_ofNat, Real.cos_pi_div_four]; ring] at h
    exact ⟨H, inferInstance, inferInstance, inferInstance, N, M, hN, hM,
      isIrreducible_of_jonesIndex_lt_four hN hM hNM
        (h ▸ hlt _ (by rw [Real.sq_sqrt two_pos.le]; norm_num)), h⟩
  · obtain ⟨H, _, _, _, N, M, hN, hM, hNM, h⟩ :=
      _root_.Subfactor.exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq.{v} 5 (by norm_num)
    rw [show 4 * Real.cos (Real.pi / (5 : ℕ)) ^ 2 = Real.goldenRatio ^ 2 by
      rw [Nat.cast_ofNat, Real.cos_pi_div_five, Real.goldenRatio]; ring] at h
    exact ⟨H, inferInstance, inferInstance, inferInstance, N, M, hN, hM,
      isIrreducible_of_jonesIndex_lt_four hN hM hNM
        (h ▸ hlt _ (by linarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two])), h⟩

/-- **The free composition `A₃ * A₄` and its companion with the factors exchanged.** In every
universe they exist, irreducible of index `3 + √5` in `(5, 21/4]` and not Temperley–Lieb–Jones. -/
theorem exists_models_three_add_sqrt_five {a b : ℝ}
    (hab : a = √2 ∧ b = Real.goldenRatio ∨ a = Real.goldenRatio ∧ b = √2) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), IsFreeComposition a b N M ∧ N.IsIIOneFactor ∧
        M.IsIIOneFactor ∧ IsIrreducible N M ∧ jonesIndex N M = ENNReal.ofReal (3 + √5) ∧
        5 < jonesIndex N M ∧ jonesIndex N M ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ IsTemperleyLiebJones N M := by
  obtain ⟨⟨H₁, _, _, _, N₁, M₁, hN₁, hM₁, hi₁, h₁⟩, H₂, _, _, _, N₂, M₂, hN₂, hM₂, hi₂, h₂⟩ :=
    exists_irreducible_two_and_golden.{0}
  have h2 : 1 < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hφ := Real.one_lt_goldenRatio
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5lo : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5hi : √5 ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hval : (a * b) ^ 2 = 3 + √5 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [mul_pow, Real.sq_sqrt two_pos.le, Real.goldenRatio] <;> linear_combination (1 / 2) * h5
  obtain ⟨K, i₁, i₂, i₃, N, M, hI, hN, hM, hirr, hidx, hT⟩ :
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (N M : VonNeumannAlgebra K), IsFreeComposition a b N M ∧ N.IsIIOneFactor ∧
          M.IsIIOneFactor ∧ IsIrreducible N M ∧ jonesIndex N M = ENNReal.ofReal ((a * b) ^ 2) ∧
          ¬ IsTemperleyLiebJones N M := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [exists_model hN₂ hM₂ hi₂ hN₁ hM₁ hi₁ h2 hφ h₂ h₁,
      exists_model hN₁ hM₁ hi₁ hN₂ hM₂ hi₂ hφ h2 h₁ h₂]
  rw [hval] at hidx
  refine ⟨K, i₁, i₂, i₃, N, M, hI, hN, hM, hirr, hidx, ?_, ?_, hT⟩
  · rw [hidx, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  · rw [hidx]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end FreeComposition

end FarTopology.Subfactor
