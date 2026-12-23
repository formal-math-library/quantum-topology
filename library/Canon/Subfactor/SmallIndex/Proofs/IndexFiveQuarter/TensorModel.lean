import Canon.Lemmas.SmallIndexSubfactors.Composite.TensorTower
import Canon.Lemmas.SmallIndexSubfactors.Reducible
import Canon.Lemmas.Subfactor.JonesTowerTraceVector
import Canon.Lemmas.Subfactor.TowerVertical
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant
import Canon.Subfactor.Witnesses.RelativeCommutantLattice
import Canon.Subfactor.Witnesses.TemperleyLiebTower

/-!
# The tensor product of the subfactors with graphs `A₃` and `A₄`

The tensor product of two irreducible inclusions of index above one is irreducible, its index is
the product, and it is not Temperley–Lieb–Jones: the projection `e ⊠ 1` commutes with the bottom
level. For the indices `2` and `(3 + √5) / 2` this gives a model at index `3 + √5`, in
`(5, 21/4]`.

## Main results

* `SmallIndexSubfactors.not_isTemperleyLiebJones_of_projection`
* `SmallIndexSubfactors.exists_tensorProduct`
* `SmallIndexSubfactors.exists_irreducible_index_three_add_sqrt_five`
-/

open scoped InnerProductSpace ENNReal
open VonNeumannAlgebra (jonesIndex)
open Subfactor

namespace SmallIndexSubfactors

universe u v

/-- A projection of the second level that commutes with the bottom one, absorbs the Jones
projection and differs from it and from the identity excludes Temperley–Lieb–Jones. -/
theorem not_isTemperleyLiebJones_of_projection {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} {B : Type u} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (hT : IsJonesTower N M T e tr) {f : B}
    (hf : f ∈ relativeCommutant (T 0) (T 2)) (hff : f * f = f) (hfe : f * e 1 = e 1)
    (hne : f ≠ e 1) (hne1 : f ≠ 1) : ¬ IsTemperleyLiebJones N M := by
  rintro ⟨𝔄, _, _, _, _, G, hG, hTLJ⟩
  have hrefl : IsStandardInvariant N M (Tower.lattice hT) :=
    ⟨Tower.lattice_isStandard hT, B, inferInstance, inferInstance, inferInstance, inferInstance,
      T, e, tr, hT, StarAlgEquiv.refl ℂ _, fun _ _ _ => Iff.rfl, fun _ => rfl,
      fun i j y _ hz => Tower.tr_lattice_condR_mul hT i j y hz, fun i => by
        obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hT.isAlgebraic i
        exact ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j y => Tower.lattice_condL hT hab j y⟩⟩
  have hL := isTemperleyLiebJones_of_isomorphic (standardInvariant_isomorphic hG hrefl) hTLJ 0 2
  have hfU : f ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) :=
    le_iSup (fun j => relativeCommutant (T 0) (T j)) 2 hf
  have hmem : (⟨f, hfU⟩ : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)) ∈
      (Tower.lattice hT).alg 0 2 := hf
  rw [hL] at hmem
  have hee : e 1 * e 1 = e 1 := hT.isAlgebraic.e_mul_self 0
  have key : ∀ y ∈ StarAlgebra.adjoin ℂ {x | ∃ k, 0 < k ∧ k < 2 ∧ x = (Tower.lattice hT).e k},
      ∃ a b : ℂ, (y : B) = a • 1 + b • e 1 := by
    intro y hy
    induction hy using StarAlgebra.adjoin_induction
    case mem y hy =>
      obtain ⟨k, hk, hk', rfl⟩ := hy
      obtain rfl : k = 1 := by omega
      exact ⟨0, 1, by rw [zero_smul, zero_add, one_smul]; rfl⟩
    case algebraMap r => exact ⟨r, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
    case add y z _ _ hy hz =>
      obtain ⟨a, b, h⟩ := hy
      obtain ⟨a', b', h'⟩ := hz
      exact ⟨a + a', b + b', by push_cast; rw [h, h', add_smul, add_smul]; abel⟩
    case mul y z _ _ hy hz =>
      obtain ⟨a, b, h⟩ := hy
      obtain ⟨a', b', h'⟩ := hz
      refine ⟨a * a', a * b' + b * a' + b * b', ?_⟩
      push_cast
      rw [h, h']
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hee, add_smul]
      abel
    case star y _ hy =>
      obtain ⟨a, b, h⟩ := hy
      refine ⟨star a, star b, ?_⟩
      show star (y : B) = _
      rw [h, star_add, star_smul, star_smul, star_one, hT.isAlgebraic.star_e 0]
  obtain ⟨a, b, hab⟩ : ∃ a b : ℂ, f = a • 1 + b • e 1 := key _ hmem
  have he0 : e 1 ≠ 0 := hT.isAlgebraic.e_ne_zero 0
  have hsum : a + b = 1 := by
    have h : (a + b - 1) • e 1 = 0 := by
      rw [sub_smul, one_smul, add_smul]
      nth_rewrite 3 [← hfe]
      rw [hab, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hee, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right he0)
  obtain rfl : b = 1 - a := by rw [← hsum]; ring
  rcases eq_or_ne a 0 with rfl | ha
  · exact hne (by rw [hab]; simp)
  refine hne1 ?_
  have h : (a * (a - 1)) • ((1 : B) - e 1) = 0 := by
    have h1 := hff
    rw [hab] at h1
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hee] at h1
    rw [← sub_eq_zero] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.1 h with h | h
  · obtain rfl : a = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ha)
    rw [hab]; simp
  · rw [hab, ← sub_eq_zero.1 h, ← add_smul, hsum, one_smul]

/-- An inclusion of index below `4` is irreducible. -/
theorem isIrreducible_of_jonesIndex_lt_four {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : jonesIndex N M < 4) : IsIrreducible N M := by
  by_contra hred
  have h' : (4 : ℝ≥0∞) ≤ ENNReal.ofReal (3 + 2 * √2) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [show (1 : ℝ) ≤ √2 by rw [Real.one_le_sqrt]; norm_num]
  obtain ⟨-, p, t, -, -, -, ht0, ht1, -, -, hidx, -⟩ :=
    exists_corners_of_not_isIrreducible hN hM hNM hred (h.trans_le h') h.ne
  have h2 : (0 : ℝ) < 1 - t := by linarith
  rw [hidx, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num), inv_add_inv ht0.ne' h2.ne',
    div_lt_iff₀ (mul_pos ht0 h2)] at h
  nlinarith [sq_nonneg (2 * t - 1)]

/-- An inclusion of factors of type II₁ of finite index gives a tower on the space of its trace,
with the constant of the index, factors as levels, and the relative commutant carried along. -/
theorem exists_vectorTower {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hirr : IsIrreducible N M) {r : ℝ} (hr : 0 < r) (hidx : jonesIndex N M = ENNReal.ofReal r) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (A : VectorTower K), A.tr (A.proj 1) = ((r⁻¹ : ℝ) : ℂ) ∧ (∀ k, (A.level k).IsFactorB) ∧
        ¬ FiniteDimensional ℂ (A.level 0).toStarSubalgebra ∧ A.HasScalarCommutant 0 1 := by
  obtain ⟨K, i₁, i₂, i₃, L, e, tr, Ω, hT, htr, -, hfac⟩ :=
    exists_isJonesTower_cyclic_of_jonesIndex_ne_top hN hM hirr.1 (by rw [hidx]; simp)
  refine ⟨K, i₁, i₂, i₃, ⟨L, e, tr, Ω, hT.isAlgebraic, htr⟩, ?_, fun k => (hfac k).1,
    (hfac 0).2.1, fun z hz hzc => ?_⟩
  · obtain ⟨s, hs, hs'⟩ := hT.isAlgebraic.exists_tau_pos
    have h := hT.jonesIndex_eq
    rw [hidx, hs', Complex.ofReal_re, ENNReal.ofReal_eq_ofReal_iff hr.le (inv_pos.2 hs).le] at h
    show tr (e 1) = _
    rw [hs', h, inv_inv]
  · obtain ⟨ι, hι, -⟩ := hT.exists_equiv
    obtain ⟨y, hy⟩ : ∃ y, ι y = ⟨z, hz⟩ := ⟨ι.symm ⟨z, hz⟩, ι.apply_symm_apply _⟩
    obtain ⟨c, hc⟩ := hirr.2 y y.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun a ha => by
      have h := hzc _ ((hι ⟨a, hirr.1 ha⟩).2 ha)
      have h' : ι (y * ⟨a, hirr.1 ha⟩) = ι (⟨a, hirr.1 ha⟩ * y) := Subtype.ext <| by
        rw [map_mul, map_mul, hy]; exact h
      exact (congrArg Subtype.val (ι.injective h')).symm)
    refine ⟨c, ?_⟩
    have hy1 : y = c • 1 := Subtype.ext hc
    rw [hy1, map_smul, map_one] at hy
    exact (congrArg Subtype.val hy).symm

/-- **Tensor products of irreducible inclusions.** Two irreducible inclusions of factors of type
II₁ of indices `r, s > 1` give an irreducible one of index `r * s` that is not
Temperley–Lieb–Jones. -/
theorem exists_tensorProduct {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {N' M' : VonNeumannAlgebra H'}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hirr : IsIrreducible N M)
    (hN' : N'.IsIIOneFactor) (hM' : M'.IsIIOneFactor) (hirr' : IsIrreducible N' M') {r s : ℝ}
    (hr : 1 < r) (hs : 1 < s) (hidx : jonesIndex N M = ENNReal.ofReal r)
    (hidx' : jonesIndex N' M' = ENNReal.ofReal s) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P Q : VonNeumannAlgebra K), P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ IsIrreducible P Q ∧
        jonesIndex P Q = ENNReal.ofReal (r * s) ∧ ¬ IsTemperleyLiebJones P Q := by
  obtain ⟨E, _, _, _, A, hA, hAf, hAi, hAc⟩ :=
    exists_vectorTower hN hM hirr (by linarith) hidx
  obtain ⟨F, _, _, _, B, hB, hBf, -, hBc⟩ :=
    exists_vectorTower hN' hM' hirr' (by linarith) hidx'
  have hT := A.isJonesTower_tensor B hAf hBf hAi
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, _, hT.isIIOneFactor_fst,
    hT.isIIOneFactor_snd, A.isIrreducible_tensor B hAc hBc, ?_, ?_⟩
  · rw [hT.jonesIndex_eq, TracialData.jonesProj_succ, TracialData.vecTr_apply,
      TracialData.inner_Ω_rep, A.tensorData_tr B, A.coe_tensorProj, A.inner_opTensor, hA, hB,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_inv, inv_inv, inv_inv]
  have hval : (A.tensorData B).vecTr ((A.tensorData B).rep
      (A.pure B (A.mem_union (A.algebraic.e_mem 0)) (B.mem_union (one_mem (B.level 0))))) =
      ((r⁻¹ : ℝ) : ℂ) := by
    rw [TracialData.vecTr_apply, TracialData.inner_Ω_rep, A.tensorData_tr B]
    show ⟪_, opTensor (A.proj 1) 1 _⟫_ℂ = _
    rw [A.inner_opTensor, hA, B.algebraic.tr_one, mul_one]
  have hr1 : ((r⁻¹ : ℝ) : ℂ) ≠ 1 := by
    rw [← Complex.ofReal_one, Ne, Complex.ofReal_inj]
    exact (inv_lt_one_of_one_lt₀ hr).ne
  have hmem2 : A.pure B (A.mem_union (A.algebraic.e_mem 0)) (B.mem_union (one_mem (B.level 0))) ∈
      A.tensorLevel B 2 :=
    (A.mem_tensorLevel B).2 (opTensor_mem (A.algebraic.e_mem 0) (one_mem _))
  refine not_isTemperleyLiebJones_of_projection hT
    (Tower.mem_relativeCommutant_iff.2 ⟨TracialData.rep_mem_subAlg hmem2, fun x hx => ?_⟩) ?_ ?_
    (fun h => ?_) (fun h => hr1 ?_)
  · refine (TracialData.rep_mul_comm_of_mem_subAlg (fun b hb => Subtype.ext ?_) hx).symm
    show opTensor (A.proj 1) 1 * _ = _ * opTensor (A.proj 1) 1
    refine tensorAlg_induction (P := fun z => opTensor (A.proj 1) 1 * z = z * opTensor (A.proj 1) 1)
      (fun a ha b hb => ?_) (fun u v hu hv => by rw [mul_add, add_mul, hu, hv])
      ((A.mem_tensorLevel B).1 hb)
    rw [opTensor_mul, opTensor_mul, A.algebraic.e_commute 0 ha, one_mul, mul_one]
  · rw [← TracialData.rep_mul]
    refine congrArg (A.tensorData B).rep (Subtype.ext ?_)
    show opTensor (A.proj 1) 1 * opTensor (A.proj 1) 1 = opTensor (A.proj 1) 1
    rw [opTensor_mul, A.algebraic.e_mul_self, mul_one]
  · rw [TracialData.jonesProj_succ, ← TracialData.rep_mul]
    refine congrArg (A.tensorData B).rep (Subtype.ext ?_)
    show opTensor (A.proj 1) 1 * opTensor (A.proj 1) (B.proj 1) = opTensor (A.proj 1) (B.proj 1)
    rw [opTensor_mul, A.algebraic.e_mul_self, one_mul]
  · have h1 := congrArg (A.tensorData B).vecTr h
    rw [hval, TracialData.jonesProj_succ, TracialData.vecTr_apply, TracialData.inner_Ω_rep,
      A.tensorData_tr B, A.coe_tensorProj, A.inner_opTensor, hA, hB, ← Complex.ofReal_mul,
      Complex.ofReal_inj] at h1
    have := inv_pos.2 (lt_trans one_pos hr)
    nlinarith [inv_lt_one_of_one_lt₀ hs]
  · rw [← hval, h, TracialData.vecTr_apply, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, TracialData.norm_Ω]
    simp

/-- **The tensor product `A₃ ⊗ A₄`.** There is an irreducible inclusion of index `3 + √5` that is
not Temperley–Lieb–Jones. -/
theorem exists_irreducible_index_three_add_sqrt_five :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ IsIrreducible N M ∧
        jonesIndex N M = ENNReal.ofReal (3 + √5) ∧ 5 < jonesIndex N M ∧
        jonesIndex N M ≤ ENNReal.ofReal (21 / 4) ∧ ¬ IsTemperleyLiebJones N M := by
  obtain ⟨H, _, _, _, N, M, hN, hM, hNM, h2⟩ :=
    Subfactor.exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq.{u} 4 (by norm_num)
  obtain ⟨H', _, _, _, N', M', hN', hM', hNM', hφ⟩ :=
    Subfactor.exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq.{u} 5 (by norm_num)
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5lo : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5hi : √5 ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e2 : 4 * Real.cos (Real.pi / (4 : ℕ)) ^ 2 = 2 := by
    rw [Nat.cast_ofNat, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have eφ : 4 * Real.cos (Real.pi / (5 : ℕ)) ^ 2 = (3 + √5) / 2 := by
    rw [Nat.cast_ofNat, Real.cos_pi_div_five]
    linear_combination (1 / 4) * h5
  rw [e2] at h2
  rw [eφ] at hφ
  have hlt : ∀ x : ℝ, x < 4 → ENNReal.ofReal x < 4 := fun x hx => by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 hx
  obtain ⟨K, i₁, i₂, i₃, P, Q, hP, hQ, hirr, hidx, hT⟩ := exists_tensorProduct hN hM
    (isIrreducible_of_jonesIndex_lt_four hN hM hNM (h2 ▸ hlt 2 (by norm_num))) hN' hM'
    (isIrreducible_of_jonesIndex_lt_four hN' hM' hNM' (hφ ▸ hlt _ (by linarith)))
    (by norm_num) (by linarith) h2 hφ
  rw [show 2 * ((3 + √5) / 2) = 3 + √5 by ring] at hidx
  refine ⟨K, i₁, i₂, i₃, P, Q, hP, hQ, hirr, hidx, ?_, ?_, hT⟩
  · rw [hidx, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  · rw [hidx]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end SmallIndexSubfactors
