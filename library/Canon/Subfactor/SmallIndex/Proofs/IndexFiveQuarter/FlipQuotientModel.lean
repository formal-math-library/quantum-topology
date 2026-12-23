import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.CompositeSymmetry
import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.FixedPointOverfactor
import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.Flip
import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.FlipExtension
import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.TwistWitness
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.DyadicApprox
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FlipQuotientFree
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.IntermediateModel
import Canon.Subfactor.Witnesses.GroupSubgroupExamples

/-!
# The second quotient of `A₃ * A₄`: a flip composed with the subfactor of graph `A₄`

For an irreducible inclusion `Q ⊆ R` of index `r > 1` the flip acts outerly on `Q ⊠ Q`, and its
fixed points are irreducible in `R ⊠ Q`, with `Q ⊠ Q` as intermediate factor of indices `2` and
`r`. For `r = (3 + √5) / 2` this is an irreducible inclusion of index `3 + √5` that is not
Temperley–Lieb–Jones, only the identity of the large factor fixes the small one, and, unlike in a
free composition, its fourth relative commutant has more than the words of its intermediate
tower.

## Main results

* `FarTopology.Subfactor.exists_flipComposite`
* `FarTopology.Subfactor.exists_flipQuotient`
-/

open scoped InnerProductSpace ENNReal
open VonNeumannAlgebra (jonesIndex)
open Subfactor SmallIndexSubfactors

universe u v

namespace FarTopology.Subfactor

/-- The identity of a factor of type II₁ in a vector tower is a sum of `n` orthogonal projections
of trace `1 / n`, here stated for the bottom of the tower of an inclusion. -/
theorem exists_projections_bottom {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ (K →L[ℂ] K)} {e : ℕ → K →L[ℂ] K}
    {tr : (K →L[ℂ] K) →ₗ[ℂ] ℂ} (hT : IsJonesTower N M T e tr) (n : ℕ) (hn : 0 < n) :
    ∃ f : Fin n → K →L[ℂ] K, (∀ s, f s ∈ T 0) ∧ (∀ s, IsStarProjection (f s)) ∧
      (∀ s t, s ≠ t → f s * f t = 0) ∧ ∑ s, f s = 1 ∧ ∀ s, tr (f s) = ((n : ℝ)⁻¹ : ℝ) := by
  obtain ⟨ι, hι0, hιtr⟩ := hT.exists_equiv
  obtain ⟨τ, hτ⟩ := hT.isIIOneFactor_snd.2.2
  obtain ⟨Ξ, hΞ, hval⟩ := (hτ.of_le hT.le).exists_isTraceVector
  obtain ⟨f, hfN, hfp, -, hfo, hft, hfs⟩ :=
    hT.isIIOneFactor_fst.exists_orthogonal_family hΞ (c := (n : ℝ)⁻¹) (by positivity) n
      (one_mem N) (IsStarProjection.one _) (by
        rw [hΞ.vecSum_one, mul_inv_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0),
          Complex.ofReal_one])
  let g : Fin n → M.toStarSubalgebra := fun s => ⟨f s, hT.le (hfN s)⟩
  refine ⟨fun s => ι (g s), fun s => (hι0 _).2 (hfN s), fun s => ?_, fun s t hst => ?_, ?_,
    fun s => ?_⟩
  · have hg : IsStarProjection (g s) :=
      ⟨Subtype.ext (hfp s).isIdempotentElem.eq, Subtype.ext (hfp s).isSelfAdjoint.star_eq⟩
    exact ⟨congrArg Subtype.val (hg.map ι).isIdempotentElem.eq,
      congrArg Subtype.val (hg.map ι).isSelfAdjoint.star_eq⟩
  · rw [← MulMemClass.coe_mul, ← map_mul, show g s * g t = 0 from Subtype.ext (hfo s t hst),
      map_zero, ZeroMemClass.coe_zero]
  · rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum, show ∑ s, g s = 1 from Subtype.ext
      (by simpa only [AddSubmonoidClass.coe_finsetSum, g, OneMemClass.coe_one] using hfs),
      map_one, OneMemClass.coe_one]
  · rw [hιtr τ hτ, ← hft s]
    exact hval _ (hfN s)

/-- **An involution composed with an inclusion.** A self-adjoint unitary that preserves a factor
`Q` and is implemented by no element of an irreducible overfactor `R` gives fixed points of index
`2` in `Q` that are irreducible in `R`; below index `3`, unequal to `2`, no automorphism of `R`
other than `1` fixes them when the unitary does not extend to one of `R`. -/
theorem exists_involutionComposite {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] {Q R : VonNeumannAlgebra K} (hQ : Q.IsIIOneFactor)
    (hR : R.IsIIOneFactor) (hQR : IsIrreducible Q R) {r : ℝ} (hr : 1 < r)
    (hidx : jonesIndex Q R = ENNReal.ofReal r) {V : K →L[ℂ] K} (hV : star V = V)
    (hVV : V * V = 1) (hVQ : ∀ x ∈ Q, V * x * V ∈ Q)
    (hno : ∀ x ∈ R, (∀ z ∈ Q, x * z = V * z * V * x) → x = 0) :
    ∃ P : VonNeumannAlgebra K, P.IsIIOneFactor ∧ P ≤ Q ∧ jonesIndex P Q = 2 ∧
      IsIrreducible P R ∧ jonesIndex P R = ENNReal.ofReal (2 * r) ∧
      ¬ IsTemperleyLiebJones P R ∧ (∀ x ∈ P, V * x * V = x) ∧
      (r < 3 → r ≠ 2 → (∀ φ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra,
        (∀ z : R.toStarSubalgebra, (z : K →L[ℂ] K) ∈ Q → (φ z : K →L[ℂ] K) = V * z * V) → False) →
      ∀ θ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra,
        (∀ x : R.toStarSubalgebra, (x : K →L[ℂ] K) ∈ P → θ x = x) → ∀ x, θ x = x) := by
  classical
  let U : ℤˣ →* (K →L[ℂ] K) :=
    { toFun := fun g => if g = 1 then 1 else V
      map_one' := if_pos rfl
      map_mul' := fun g h => by
        rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
        all_goals simp [hVV] }
  have hU1 : U (-1) = V := by simp [U]
  have hU : ∀ g, star (U g) = U g⁻¹ := fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp
    · rw [show (-1 : ℤˣ)⁻¹ = -1 from by decide, hU1, hV]
  have hQU : ∀ g, ∀ x ∈ Q, U g * x * U g⁻¹ ∈ Q := fun g x hx => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa using hx
    · rw [show (-1 : ℤˣ)⁻¹ = -1 from by decide, hU1]
      exact hVQ x hx
  let α := GroupVonNeumann.conjAction U hU hQU
  have hno' : ∀ g, g ≠ 1 → ∀ x ∈ R, (∀ z : Q.toStarSubalgebra,
      x * (z : K →L[ℂ] K) = (α g z : K →L[ℂ] K) * x) → x = 0 := by
    intro g hg x hx hint
    obtain rfl : g = -1 := (Int.units_eq_one_or g).resolve_left hg
    refine hno x hx fun z hz => (hint ⟨z, hz⟩).trans ?_
    show U (-1) * z * U (-1)⁻¹ * x = _
    rw [show (-1 : ℤˣ)⁻¹ = -1 from by decide, hU1]
  have hα : IsOuterAction Q α := by
    rintro g hg ⟨u, hu, -, hux⟩
    have h0 := hno' g hg u (hQR.1 u.2) fun z => by
      rw [← MulMemClass.coe_mul, ← MulMemClass.coe_mul]
      refine congrArg Subtype.val ?_
      rw [hux, mul_assoc, hu, mul_one]
    rw [show u = 0 from Subtype.ext h0, mul_zero] at hu
    exact zero_ne_one (α := K →L[ℂ] K) (congrArg Subtype.val hu)
  obtain ⟨P, hP⟩ :=
    GroupVonNeumann.exists_isFixedPointAlgebra α U hU (fun g x => rfl) Set.univ
  have hPQ : jonesIndex P Q = 2 := by
    rw [jonesIndex_eq_subgroup_index hα hQ hP (Q := Q)
      (S := ⊥) ⟨le_rfl, fun x => ⟨fun _ g hg => by
        obtain rfl : g = 1 := hg
        exact action_one_apply x, fun _ => x.2⟩⟩, Subgroup.index_bot, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
    norm_num
  have hPf : P.IsIIOneFactor := isIIOneFactor_of_isFixedPointAlgebra hα hQ (S := ⊤)
    (by rwa [Subgroup.coe_top])
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  refine ⟨P, hPf, hP.1, hPQ, isIrreducible_fixedPoints_overfactor hα hQ hQR hno' hP, ?_,
    not_isTemperleyLiebJones_of_intermediate hPf hQ hR hP.1 hQR.1 one_lt_two hr
      (hPQ.trans h2) hidx, fun x hx => ?_, fun hr3 hr2 hext θ hθ =>
      eq_self_of_fixes_fixedPoints hα hQ hQR hno' hP θ
        hθ hR (fun g hg φ hφ => hext φ fun z hz => ?_) hr hr3 hr2 hidx⟩
  rotate_left
  · have h : U (-1) * x * U (-1)⁻¹ = x :=
      congrArg Subtype.val ((hP.2 ⟨x, hP.1 hx⟩).1 hx (-1) trivial)
    rwa [show (-1 : ℤˣ)⁻¹ = -1 from by decide, hU1] at h
  · obtain rfl : g = -1 := (Int.units_eq_one_or g).resolve_left hg
    refine (hφ ⟨z, hz⟩).trans ?_
    show U (-1) * z * U (-1)⁻¹ = _
    rw [show (-1 : ℤˣ)⁻¹ = -1 from by decide, hU1]
  have hr0 : 0 ≤ r := by linarith
  rw [Intermediate.jonesIndex_eq_sq (a := √r) (b := √2) hPf hQ hR hP.1 hQR.1
    (by rw [hPQ, Real.sq_sqrt two_pos.le, h2]) (by rw [hidx, Real.sq_sqrt hr0]), mul_pow,
    Real.sq_sqrt hr0, Real.sq_sqrt two_pos.le, mul_comm]

/-- **The flip composed with an inclusion.** An irreducible inclusion of index `r > 1` gives an
irreducible inclusion of index `2 * r` with an intermediate factor, which is not
Temperley–Lieb–Jones and has more than the words of its intermediate tower in the fourth relative
commutant. -/
theorem exists_flipComposite {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hirr : IsIrreducible N M) {r : ℝ} (hr : 1 < r) (hidx : jonesIndex N M = ENNReal.ofReal r) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P Q R : VonNeumannAlgebra K), P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ R.IsIIOneFactor ∧
        P ≤ Q ∧ Q ≤ R ∧ jonesIndex P Q = 2 ∧ jonesIndex Q R = ENNReal.ofReal r ∧
        IsIrreducible P R ∧ jonesIndex P R = ENNReal.ofReal (2 * r) ∧
        ¬ IsTemperleyLiebJones P R ∧
        (r < 3 → r ≠ 2 → ∀ θ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra,
          (∀ x : R.toStarSubalgebra, (x : K →L[ℂ] K) ∈ P → θ x = x) → ∀ x, θ x = x) ∧
        ∀ (B : Type v) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
          (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (S : ℕ → StarSubalgebra ℂ B)
          (f : ℕ → B), IsJonesTower P R T e tr → IsIntermediateTower P Q R T e tr S f →
            ∃ q z : B, (∀ k, 1 ≤ k → k < 4 → q * f k = 0) ∧
              z ∈ relativeCommutant (T 0) (T 4) ∧ ∀ c : ℂ, q * z ≠ c • q := by
  obtain ⟨E, _, _, _, L, e, tr, Ω, hT, htr, -, hfac⟩ :=
    exists_isJonesTower_cyclic_of_jonesIndex_ne_top hN hM hirr.1 (by rw [hidx]; simp)
  let A : VectorTower E := ⟨L, e, tr, Ω, hT.isAlgebraic, htr⟩
  have hsc : A.HasScalarCommutant 0 1 := fun z hz hzc => by
    obtain ⟨ι, hι, -⟩ := hT.exists_equiv
    obtain ⟨y, hy⟩ : ∃ y, ι y = ⟨z, hz⟩ := ⟨ι.symm ⟨z, hz⟩, ι.apply_symm_apply _⟩
    obtain ⟨c, hc⟩ := hirr.2 y y.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun a ha => by
      have h := hzc _ ((hι ⟨a, hirr.1 ha⟩).2 ha)
      have h' : ι (y * ⟨a, hirr.1 ha⟩) = ι (⟨a, hirr.1 ha⟩ * y) := Subtype.ext <| by
        rw [map_mul, map_mul, hy]; exact h
      exact (congrArg Subtype.val (ι.injective h')).symm)
    refine ⟨c, ?_⟩
    rw [show y = c • 1 from Subtype.ext hc, map_smul, map_one] at hy
    exact (congrArg Subtype.val hy).symm
  have hAfac : ∀ k, (A.level k).IsFactorB := fun k => (hfac k).1
  have hJ := isJonesTower_mixed A A hAfac (hAfac 0) (hfac 0).2.1
  have hQ := hJ.isIIOneFactor_fst
  have hR := hJ.isIIOneFactor_snd
  have hQR : jonesIndex ((A.tensorData A).subAlg (mixedLevel A A 0 0))
      ((A.tensorData A).subAlg (mixedLevel A A 1 0)) = ENNReal.ofReal r := by
    rw [jonesIndex_mixed A A hAfac (hAfac 0) (hfac 0).2.1]
    exact hT.jonesIndex_eq.symm.trans hidx
  have hQRirr := isIrreducible_mixedLevel A A (Nat.zero_le 1) le_rfl hsc
    (A.hasScalarCommutant_self (hAfac 0))
  have : Nontrivial (A.tensorData A).Space :=
    nontrivial_of_ne (A.tensorData A).Ω 0 fun h => by
      simpa [h] using (A.tensorData A).norm_Ω
  have hno : ∀ x ∈ (A.tensorData A).subAlg (mixedLevel A A 1 0),
      (∀ z ∈ (A.tensorData A).subAlg (mixedLevel A A 0 0),
        x * z = flipUnitary A * z * flipUnitary A * x) → x = 0 := fun x hx hint =>
    eq_zero_of_flip_intertwines A (exists_projections_bottom hT) hx fun b hb => by
      rw [hint _ (TracialData.rep_mem_subAlg
          (pure_mem_mixedLevel A A (one_mem (A.level 0)) hb)), flipUnitary_conj_rep]
      exact congrArg (· * x) (congrArg (A.tensorData A).rep
        (Subtype.ext (vectorFlip_conj_opTensor _ _)))
  obtain ⟨P, hP, hPQ, h2, hPR, hidx', hTLJ, hfix, hsym⟩ :=
    exists_involutionComposite hQ hR hQRirr hr hQR
    (star_flipUnitary A) (flipUnitary_mul_self A) (fun x hx => flip_conj_mem A hx)
    hno
  have hne : A.level 0 ≠ A.level 1 := fun he => by
    have e1 := A.algebraic.e_eq_one_of_eq 0 (congrArg VonNeumannAlgebra.toStarSubalgebra he)
    have e2 : jonesIndex N M = ENNReal.ofReal (A.tr (A.proj 1)).re⁻¹ := hT.jonesIndex_eq
    rw [zero_add] at e1
    rw [hidx, e1, A.algebraic.tr_one, Complex.one_re, inv_one,
      ENNReal.ofReal_eq_ofReal_iff (by linarith) zero_le_one] at e2
    exact hr.ne' e2
  refine ⟨_, inferInstance, inferInstance, inferInstance, P, _, _, hP, hQ, hR, hPQ, hQRirr.1,
    h2, hQR, hPR, hidx', hTLJ,
    fun hr3 hr2 => hsym hr3 hr2 fun φ hφ => false_of_flip_extends A hsc hne rfl hR.1 φ hφ,
    fun B _ _ _ _ U e' tr' S g hJ' hI' => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨f, hf0, hfp, hfo, -, hft⟩ := exists_projections_bottom hT 2 two_pos
  have htf : ∀ i, A.tr (f i) ≠ 0 := fun i => by
    rw [show A.tr (f i) = _ from hft i]
    exact Complex.ofReal_ne_zero.2 (by norm_num)
  have hτ1 : A.tr (A.proj 1) ≠ 1 := fun he => by
    have e2 : jonesIndex N M = ENNReal.ofReal (A.tr (A.proj 1)).re⁻¹ := hT.jonesIndex_eq
    rw [he, hidx, Complex.one_re, inv_one,
      ENNReal.ofReal_eq_ofReal_iff hr0 zero_le_one] at e2
    exact hr.ne' e2
  obtain ⟨x, hx, y, hy, hxQ, hyQ, hxy, hnz⟩ := exists_flipWitness A (hf0 0) (hf0 1)
    (hfp 0).isSelfAdjoint.star_eq (hfo 0 1 (by decide)) (htf 0) (htf 1) hτ1
  exact exists_not_word_of_twist (a := √r) (Real.sqrt_pos.2 (by linarith)) hQ hPQ hQRirr.1 h2
    (by rw [Real.sq_sqrt hr0]; exact hQR) (TracialData.subAlg_le_vnAlg _)
    ((innerSL ℂ (A.tensorData A).Ω).toLinearMap.comp
      (ContinuousLinearMap.apply ℂ (A.tensorData A).Space (A.tensorData A).Ω).toLinearMap)
    (A.tensorData A).isTrace_vnAlg (star_flipUnitary A) (flipUnitary_mul_self A)
    (fun z hz => flip_conj_mem_vnAlg A hz) hfix (fun z hz => flip_conj_mem A hz)
    (fun q hq hq' => hno q (hQRirr.1 hq) fun z hz => by
      refine ((hq' _ (flip_conj_mem A hz)).trans (congrArg (q * ·) ?_)).symm
      simp only [← mul_assoc, flipUnitary_mul_self, one_mul]
      rw [mul_assoc, flipUnitary_mul_self, mul_one]) hx hy hxQ hyQ hxy hnz hJ' hI'

/-- **The second quotient of `A₃ * A₄`.** An irreducible inclusion of index `3 + √5`, not
Temperley–Lieb–Jones, with an intermediate factor of indices `2` and `(3 + √5) / 2`, such
that only the identity of the large factor fixes the small one, with more than the words
of the intermediate tower in the fourth relative commutant. -/
theorem exists_flipQuotient :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P Q R : VonNeumannAlgebra K), P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ R.IsIIOneFactor ∧
        P ≤ Q ∧ Q ≤ R ∧ jonesIndex P Q = 2 ∧ jonesIndex Q R = ENNReal.ofReal ((3 + √5) / 2) ∧
        IsIrreducible P R ∧ jonesIndex P R = ENNReal.ofReal (3 + √5) ∧
        5 < jonesIndex P R ∧ jonesIndex P R ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ IsTemperleyLiebJones P R ∧
        (∀ θ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra,
          (∀ x : R.toStarSubalgebra, (x : K →L[ℂ] K) ∈ P → θ x = x) → ∀ x, θ x = x) ∧
        ∀ (B : Type v) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
          (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (S : ℕ → StarSubalgebra ℂ B)
          (f : ℕ → B), IsJonesTower P R T e tr → IsIntermediateTower P Q R T e tr S f →
            ∃ q z : B, (∀ k, 1 ≤ k → k < 4 → q * f k = 0) ∧
              z ∈ relativeCommutant (T 0) (T 4) ∧ ∀ c : ℂ, q * z ≠ c • q := by
  obtain ⟨H, _, _, _, N, M, hN, hM, hNM, hφ⟩ :=
    _root_.Subfactor.exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq.{u} 5 (by norm_num)
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5lo : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5hi : √5 ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [show 4 * Real.cos (Real.pi / (5 : ℕ)) ^ 2 = (3 + √5) / 2 by
    rw [Nat.cast_ofNat, Real.cos_pi_div_five]; linear_combination (1 / 4) * h5] at hφ
  have hlt : jonesIndex N M < 4 := by
    rw [hφ, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    linarith
  obtain ⟨K, _, _, _, P, Q, R, hP, hQ, hR, hPQ, hQR, h2, hr, hirr, hidx, hT, hsym,
      hword⟩ := exists_flipComposite.{u, v} hN hM
      (isIrreducible_of_jonesIndex_lt_four hN hM hNM hlt)
      (by linarith) hφ
  rw [show 2 * ((3 + √5) / 2) = 3 + √5 by ring] at hidx
  refine ⟨K, inferInstance, inferInstance, inferInstance, P, Q, R, hP, hQ, hR, hPQ, hQR, h2, hr,
    hirr, hidx, ?_, ?_, hT, hsym (by linarith) (by linarith),
    hword⟩
  · rw [hidx, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  · rw [hidx]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end FarTopology.Subfactor
