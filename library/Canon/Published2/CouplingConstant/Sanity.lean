/-
Tests for bases of Hilbert modules and for the coupling constant.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Index.Sanity
import Canon.Lemmas.Links2.CouplingConstant
import Canon.Lemmas.PlanarAlgebra.Annular.StarRep.Unitary
import Canon.Lemmas.Subfactor.CouplingConstantIndex
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Lemmas.VonNeumann.SmallProjection
import Canon.Published2.CouplingConstant
import Canon.Published2.GNS.Trace

/-!
# Tests for the coupling constant

A basis is the same as an isometry of modules to a sum of copies of the standard form,
and every such isometry computes the coupling constant.
-/

namespace Published2.CouplingConstantSanity

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap (adjoint)
open TracialState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {τ : TracialState A}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- Link. A module has a basis with a given index set exactly when it embeds in the sum
of as many copies of the standard form, by an isometry that commutes with the algebra. -/
theorem exists_isModuleBasis_iff {ι : Type*} :
    (∃ L : ι → τ.L2 →L[ℂ] H, τ.IsModuleBasis π L) ↔
      ∃ u : H →ₗᵢ[ℂ] lp (fun _ : ι => τ.L2) 2, ∀ a ξ i, u (π a ξ) i = τ.leftMul a (u ξ i) := by
  refine ⟨fun ⟨L, hL⟩ => ?_, fun ⟨u, hu⟩ => ⟨_, isModuleBasis_of_isometry hu⟩⟩
  obtain ⟨u, hu⟩ := exists_isometry_of_tsum hL.tsum_enorm_sq
  exact ⟨u, fun a ξ i => by rw [hu, hu, adjoint_map_of_map (hL.intertwines i)]⟩

/-- Property. The coupling constant is the trace of the projection `u u⋆`, for every isometry `u` of
modules to a sum of copies of the standard form: the sum over the copies of the squared lengths of
the vectors `u⋆ (δ i ⊗ 1)`. -/
theorem couplingConstant_eq_trace {ι : Type*} [DecidableEq ι]
    {u : H →ₗᵢ[ℂ] lp (fun _ : ι => τ.L2) 2}
    (hu : ∀ a ξ i, u (π a ξ) i = τ.leftMul a (u ξ i)) :
    τ.couplingConstant π =
      ∑' i, ‖adjoint u.toContinuousLinearMap (lp.single 2 i (τ.toL2 1))‖ₑ ^ 2 := by
  rw [(isModuleBasis_of_isometry hu).couplingConstant_eq]
  refine tsum_congr fun i => congrArg (‖·‖ₑ ^ 2) (ext_inner_left ℂ fun η => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_single_right]
  rfl

/-- Example. Two copies of the identity divided by `√2` are a basis of the standard form, whose
members are not orthogonal to each other. -/
theorem isModuleBasis_two :
    τ.IsModuleBasis τ.leftMul fun _ : Bool => ((√2)⁻¹ : ℝ) • (1 : τ.L2 →L[ℂ] τ.L2) := by
  have h : adjoint (((√2)⁻¹ : ℝ) • (1 : τ.L2 →L[ℂ] τ.L2)) = ((√2)⁻¹ : ℝ) • 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    simp
  refine ⟨fun _ a ξ => by simp, fun ξ => ?_⟩
  have h2 : ((√2)⁻¹ * (√2)⁻¹ : ℝ) = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  simpa [h, smul_smul, h2, ← Nat.cast_smul_eq_nsmul ℝ] using hasSum_fintype fun _ : Bool =>
    (((√2)⁻¹ : ℝ) • (1 : τ.L2 →L[ℂ] τ.L2))
      (adjoint (((√2)⁻¹ : ℝ) • (1 : τ.L2 →L[ℂ] τ.L2)) ξ)

/-- Value. The standard form has coupling constant one; the identity is a basis. -/
theorem couplingConstant_leftMul : τ.couplingConstant τ.leftMul = 1 := by
  have h : τ.IsModuleBasis τ.leftMul fun _ : Unit => (1 : τ.L2 →L[ℂ] τ.L2) := by
    refine isModuleBasis_iff_tsum.2 ⟨fun _ _ _ => rfl, fun ξ => ?_⟩
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
    simp
  simp [h.couplingConstant_eq, ← ofReal_norm, τ.norm_toL2_one]

/-- The norm of a square-summable family in the extended numbers. -/
theorem tsum_enorm_lp {κ : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)] (f : lp E 2) :
    ∑' k, ‖f k‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) h.summable, h.tsum_eq]

section Sum

variable {κ : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
  [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)] {j : ∀ k, E k →ₗᵢ[ℂ] H}

/-- Parseval's equation for a Hilbert space that is the sum of subspaces. -/
theorem tsum_adjoint (hV : IsHilbertSum ℂ E j) (ξ : H) :
    ∑' k, ‖adjoint (j k).toContinuousLinearMap ξ‖ₑ ^ 2 = ‖ξ‖ₑ ^ 2 := by
  classical
  have hk : ∀ k, adjoint (j k).toContinuousLinearMap ξ = hV.linearIsometryEquiv ξ k := fun k => by
    refine ext_inner_left ℂ fun η => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← lp.inner_single_left,
      ← hV.linearIsometryEquiv.symm.inner_map_map, hV.linearIsometryEquiv_symm_apply_single,
      LinearIsometryEquiv.symm_apply_apply]
    rfl
  simp only [hk, tsum_enorm_lp, LinearIsometryEquiv.enorm_map]

/-- Property. The coupling constant of a direct sum of modules is the sum of the coupling
constants. -/
theorem couplingConstant_sum (hV : IsHilbertSum ℂ E j) {σ : ∀ k, A →⋆ₐ[ℂ] (E k →L[ℂ] E k)}
    (hj : ∀ k a η, j k (σ k a η) = π a (j k η)) :
    τ.couplingConstant π = ∑' k, τ.couplingConstant (σ k) := by
  have hj' : ∀ k a ξ, adjoint (j k).toContinuousLinearMap (π a ξ) =
      σ k a (adjoint (j k).toContinuousLinearMap ξ) := fun k =>
    adjoint_map_of_map (T := (j k).toContinuousLinearMap) (hj k)
  by_cases h : ∀ k, ∃ L : ℕ → τ.L2 →L[ℂ] E k, τ.IsModuleBasis (σ k) L
  · choose L hL using h
    have hM : τ.IsModuleBasis π fun p : κ × ℕ => (j p.1).toContinuousLinearMap ∘L L p.1 p.2 := by
      refine isModuleBasis_iff_tsum.2 ⟨fun p a ξ => ?_, fun ξ => ?_⟩
      · exact (congrArg (j p.1) ((hL p.1).intertwines p.2 a ξ)).trans (hj _ _ _)
      · refine (ENNReal.tsum_prod (f := fun k n =>
          ‖adjoint ((j k).toContinuousLinearMap ∘L L k n) ξ‖ₑ ^ 2)).trans ?_
        simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
          (hL _).tsum_enorm_sq]
        exact tsum_adjoint hV ξ
    refine (hM.couplingConstant_eq.trans (ENNReal.tsum_prod (f := fun k n =>
      ‖((j k).toContinuousLinearMap ∘L L k n) (τ.toL2 1)‖ₑ ^ 2))).trans (tsum_congr fun k => ?_)
    rw [(hL k).couplingConstant_eq]
    refine tsum_congr fun n => ?_
    rw [ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ofReal_norm]
    exact congrArg (ENNReal.ofReal · ^ 2) ((j k).norm_map _)
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have h1 : τ.couplingConstant (σ k) = ∞ := iInf₂_eq_top.2 fun L hL => (hk L hL).elim
    rw [ENNReal.tsum_eq_top_of_eq_top ⟨k, h1⟩]
    refine iInf₂_eq_top.2 fun L hL => (hk (fun n => adjoint (j k).toContinuousLinearMap ∘L L n)
      (isModuleBasis_iff_tsum.2 ⟨fun n a ξ => ?_, fun η => ?_⟩)).elim
    · simp only [ContinuousLinearMap.comp_apply, hL.intertwines, hj']
    · simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply, hL.tsum_enorm_sq]
      rw [← ofReal_norm, ← ofReal_norm]
      exact congrArg (ENNReal.ofReal · ^ 2) ((j k).norm_map _)

/-- Value. A sum of copies of the standard form has as coupling constant the number of copies; for
infinitely many copies it is infinite. -/
theorem couplingConstant_copies {j : κ → τ.L2 →ₗᵢ[ℂ] H} (hV : IsHilbertSum ℂ (fun _ => τ.L2) j)
    (hj : ∀ k a η, j k (τ.leftMul a η) = π a (j k η)) : τ.couplingConstant π = ENat.card κ := by
  rw [couplingConstant_sum hV (σ := fun _ => τ.leftMul) hj]
  simp [couplingConstant_leftMul]

end Sum

section Projection

/-- The restriction of a representation to a closed invariant subspace. -/
noncomputable def restrict (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ a, ∀ ξ ∈ K, σ a ξ ∈ K) : A →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun a := (σ a ∘L K.subtypeL).codRestrict K fun ξ => hK a ξ ξ.2
  map_one' := by ext ξ; exact congrArg (· (ξ : H)) (map_one σ)
  map_mul' a b := by ext ξ; exact congrArg (· (ξ : H)) (map_mul σ a b)
  map_zero' := by ext ξ; exact congrArg (· (ξ : H)) (map_zero σ)
  map_add' a b := by ext ξ; exact congrArg (· (ξ : H)) (map_add σ a b)
  commutes' r := by ext ξ; exact congrArg (· (ξ : H)) (AlgHomClass.commutes σ r)
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    change ⟪σ (star a) ξ, (η : H)⟫_ℂ = ⟪(ξ : H), σ a η⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Value. For a projection `p` of the algebra, the vectors of the standard form that right
multiplication by `p` fixes are a module whose coupling constant is the trace of `p`. -/
theorem couplingConstant_restrict {p : A} (hp : IsStarProjection p) {K : Submodule ℂ τ.L2}
    [CompleteSpace K] (hK : ∀ η, η ∈ K ↔ (τ.rightMul p).unop η = η)
    (hinv : ∀ a, ∀ ξ ∈ K, τ.leftMul a ξ ∈ K) :
    τ.couplingConstant (restrict τ.leftMul K hinv) = ENNReal.ofReal (τ p).re := by
  let R : τ.L2 →L[ℂ] τ.L2 := (τ.rightMul p).unop
  have hRR : R * R = R := by
    rw [← MulOpposite.unop_mul, ← map_mul, hp.isIdempotentElem.eq]
  have hRs : adjoint R = R := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← MulOpposite.unop_star, ← map_star,
      hp.isSelfAdjoint.star_eq]
  -- the projection onto the module, as its one basis element
  let L : τ.L2 →L[ℂ] K := R.codRestrict K fun η => (hK _).2 (congrArg (· η) hRR)
  have hL : adjoint L = K.subtypeL := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun ξ η => ?_) |>.symm
    change ⟪(ξ : τ.L2), η⟫_ℂ = ⟪(ξ : τ.L2), R η⟫_ℂ
    rw [← hRs, ContinuousLinearMap.adjoint_inner_right, (hK _).1 ξ.2]
  have h : τ.IsModuleBasis (restrict τ.leftMul K hinv) fun _ : Unit => L := by
    refine isModuleBasis_iff_tsum.2 ⟨fun _ a ξ => Subtype.ext ?_, fun ξ => ?_⟩
    · change R (τ.leftMul a ξ) = τ.leftMul a (R ξ)
      exact congrArg (· ξ) (τ.ext_toL2 (S := R ∘L τ.leftMul a) (T := τ.leftMul a ∘L R) fun b => by
        simp [R, mul_assoc])
    · simp only [hL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      rfl
  rw [h.couplingConstant_eq, tsum_fintype, Finset.univ_unique, Finset.sum_singleton, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  change ‖R (τ.toL2 1)‖ ^ 2 = _
  rw [TracialState.rightMul_toL2, one_mul, norm_toL2_sq, hp.isSelfAdjoint.star_eq,
    hp.isIdempotentElem.eq]

/-- Example. For every projection of the algebra some module has as coupling constant its trace. -/
theorem exists_couplingConstant_eq {p : A} (hp : IsStarProjection p) :
    ∃ (K : Submodule ℂ τ.L2) (_ : CompleteSpace K) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)),
      τ.couplingConstant σ = ENNReal.ofReal (τ p).re := by
  let K : Submodule ℂ τ.L2 := LinearMap.eqLocus (τ.rightMul p).unop.toLinearMap LinearMap.id
  have hK : ∀ η, η ∈ K ↔ (τ.rightMul p).unop η = η := fun η => Iff.rfl
  have hc : IsClosed (K : Set τ.L2) := isClosed_eq (τ.rightMul p).unop.continuous continuous_id
  have : CompleteSpace K := hc.completeSpace_coe
  refine ⟨K, this, _, couplingConstant_restrict hp hK fun a ξ hξ => (hK _).2 ?_⟩
  rw [hK] at hξ
  conv_rhs => rw [← hξ]
  exact congrArg (· ξ) (τ.ext_toL2 (S := (τ.rightMul p).unop ∘L τ.leftMul a)
    (T := τ.leftMul a ∘L (τ.rightMul p).unop) fun b => by simp [mul_assoc])

/-- Small projections give small modules. -/
theorem exists_couplingConstant_lt_of {ε : ℝ} (hε : 0 < ε)
    (h : ∃ p : A, IsStarProjection p ∧ 0 < (τ p).re ∧ (τ p).re < ε) :
    ∃ (K : Submodule ℂ τ.L2) (_ : CompleteSpace K) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)),
      0 < τ.couplingConstant σ ∧ τ.couplingConstant σ < ENNReal.ofReal ε := by
  obtain ⟨p, hp, h0, hlt⟩ := h
  obtain ⟨K, hK, σ, hσ⟩ := exists_couplingConstant_eq (τ := τ) hp
  exact ⟨K, hK, σ, hσ ▸ ENNReal.ofReal_pos.2 h0, hσ ▸ (ENNReal.ofReal_lt_ofReal_iff hε).2 hlt⟩

end Projection

section FirstCoordinate

open scoped ComplexOrder

/-- The trace `(z, w) ↦ z` on the algebra `ℂ × ℂ`, which is not faithful. -/
def firstCoordinate : TracialState (ℂ × ℂ) where
  toLinearMap := LinearMap.fst ℂ ℂ ℂ
  nonneg a := star_mul_self_nonneg a.1
  bounded a := ⟨Complex.normSq a.1, fun b => le_of_eq <| by
    simp only [LinearMap.fst_apply, Prod.fst_mul, Prod.fst_star, star_mul,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring⟩
  map_one := rfl
  map_mul_comm a b := mul_comm a.1 b.1

/-- Non-example. For the trace `(z, w) ↦ z` of the algebra `ℂ × ℂ`, the space `ℂ` on which `(z, w)`
acts as `w` has no basis, and its coupling constant is infinite. -/
theorem couplingConstant_secondCoordinate :
    firstCoordinate.couplingConstant
      ((StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (StarAlgHom.snd ℂ ℂ ℂ)) = ∞ := by
  refine iInf₂_eq_top.2 fun L hL => ?_
  have h0 : firstCoordinate.toL2 (0, 1) = 0 := by
    have h := firstCoordinate.norm_toL2_sq (0, 1)
    rw [show (firstCoordinate (star (0, 1) * (0, 1))).re = 0 by simp [firstCoordinate]] at h
    simpa using h
  have h1 : ∀ n, L n = 0 := fun n => hL.eq_zero <| by
    have h := hL.intertwines n (0, 1) (firstCoordinate.toL2 1)
    rw [AdmissibleFunctional.leftMul_toL2, mul_one, h0, map_zero] at h
    simpa using h.symm
  have h2 := hL.hasSum 1
  simp only [h1, map_zero, zero_apply] at h2
  exact (one_ne_zero (h2.unique hasSum_zero)).elim

end FirstCoordinate

section Transport

variable {T T' : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [CompleteSpace T]
  [NormedAddCommGroup T'] [InnerProductSpace ℂ T'] [CompleteSpace T'] {ρ : A → T →L[ℂ] T}
  {ρ' : A → T' →L[ℂ] T'} {Ω : T'} {U : T ≃ₗᵢ[ℂ] H} {V : T' ≃ₗᵢ[ℂ] τ.L2}

/-- Property. The isometry that computes the coupling constant may go between spaces that are only
isomorphic to the module and to the standard form. -/
theorem couplingConstant_eq_of_isometry (hU : ∀ a ξ, U (ρ a ξ) = π a (U ξ))
    (hV : ∀ a ξ, V (ρ' a ξ) = τ.leftMul a (V ξ)) (hΩ : V Ω = τ.toL2 1)
    {u : T →ₗᵢ[ℂ] lp (fun _ : ℕ => T') 2} (hu : ∀ a ξ n, u (ρ a ξ) n = ρ' a (u ξ n)) :
    τ.couplingConstant π =
      ∑' n, ‖adjoint u.toContinuousLinearMap (lp.single 2 n Ω)‖ₑ ^ 2 := by
  let S (n : ℕ) : H →L[ℂ] τ.L2 := V.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    lp.evalCLM ℂ (fun _ : ℕ => T') 2 n ∘L u.toContinuousLinearMap ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hS : ∀ n ξ, S n ξ = V (u (U.symm ξ) n) := fun n ξ => rfl
  have hU' : ∀ a ξ, U.symm (π a ξ) = ρ a (U.symm ξ) := fun a ξ => by
    rw [U.symm_apply_eq, hU, U.apply_symm_apply]
  have hL : τ.IsModuleBasis π fun n => adjoint (S n) := by
    refine isModuleBasis_iff_tsum.2 ⟨fun n => adjoint_map_of_map fun a ξ => ?_, fun ξ => ?_⟩
    · rw [hS, hS, hU', hu, hV]
    · simp only [ContinuousLinearMap.adjoint_adjoint, hS, LinearIsometryEquiv.enorm_map,
        tsum_enorm_lp, LinearIsometry.enorm_map]
  rw [hL.couplingConstant_eq]
  refine tsum_congr fun n => ?_
  have h : adjoint (S n) (τ.toL2 1) =
      U (adjoint u.toContinuousLinearMap (lp.single 2 n Ω)) := by
    refine ext_inner_left ℂ fun ξ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hS, ← hΩ, V.inner_map_map,
      ← U.symm.inner_map_map, U.symm_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_single_right]
    rfl
  rw [h, LinearIsometryEquiv.enorm_map]

omit [CompleteSpace T] [CompleteSpace T'] in
/-- A module with a basis has such an isometry. -/
theorem exists_isometry (hU : ∀ a ξ, U (ρ a ξ) = π a (U ξ))
    (hV : ∀ a ξ, V (ρ' a ξ) = τ.leftMul a (V ξ)) {L : ℕ → τ.L2 →L[ℂ] H}
    (hL : τ.IsModuleBasis π L) :
    ∃ u : T →ₗᵢ[ℂ] lp (fun _ : ℕ => T') 2, ∀ a ξ n, u (ρ a ξ) n = ρ' a (u ξ n) := by
  let S (n : ℕ) : T →L[ℂ] T' := V.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    adjoint (L n) ∘L U.toContinuousLinearEquiv.toContinuousLinearMap
  have hS : ∀ n ξ, S n ξ = V.symm (adjoint (L n) (U ξ)) := fun n ξ => rfl
  obtain ⟨u, hu⟩ := exists_isometry_of_tsum (S := S) fun ξ => by
    simp only [hS, LinearIsometryEquiv.enorm_map, hL.tsum_enorm_sq]
  refine ⟨u, fun a ξ n => ?_⟩
  rw [hu, hu, hS, hS, hU, adjoint_map_of_map (hL.intertwines n), V.symm_apply_eq, hV,
    V.apply_symm_apply]

end Transport

section Index

open VonNeumannAlgebra

variable {N M : VonNeumannAlgebra H} {t : (H →L[ℂ] H) → ℂ}

/-- The Hilbert space `L²(M)` as a left module over a von Neumann subalgebra `N` of `M`. -/
noncomputable def subalgebraAction (ht : M.IsTrace t) (hNM : N ≤ M) :
    N.toStarSubalgebra →⋆ₐ[ℂ] ((ofIsTrace ht).L2 →L[ℂ] (ofIsTrace ht).L2) :=
  (ofIsTrace ht).leftMul.comp (StarSubalgebra.inclusion hNM)

/-- The two constructions of `L²(M)` in the library agree. -/
theorem exists_spaceEquiv (ht : M.IsTrace t) :
    ∃ U : ht.tracialData.Space ≃ₗᵢ[ℂ] (ofIsTrace ht).L2,
      ∀ a : M.toStarSubalgebra, U (ht.tracialData.vec a) = (ofIsTrace ht).toL2 a := by
  refine StarFamily.exists_linearIsometryEquiv_of_inner_eq (J := M.toStarSubalgebra) ?_ ?_
    fun a b => (TracialData.inner_vec ht.tracialData a b).trans
      (AdmissibleFunctional.inner_toL2 (φ := (ofIsTrace ht).toAdmissibleFunctional) a b).symm
  · exact Submodule.dense_iff_topologicalClosure_eq_top.1
      (ht.tracialData.denseRange_vec.mono Submodule.subset_span)
  · exact Submodule.dense_iff_topologicalClosure_eq_top.1
      ((ofIsTrace ht).denseRange_toL2.mono Submodule.subset_span)

/-- The identification of the two constructions respects the action of the algebra. -/
theorem spaceEquiv_rep {ht : M.IsTrace t} {U : ht.tracialData.Space ≃ₗᵢ[ℂ] (ofIsTrace ht).L2}
    (hU : ∀ a : M.toStarSubalgebra, U (ht.tracialData.vec a) = (ofIsTrace ht).toL2 a)
    (a : M.toStarSubalgebra) (ξ : ht.tracialData.Space) :
    U (ht.tracialData.rep a ξ) = (ofIsTrace ht).leftMul a (U ξ) := by
  refine ht.tracialData.denseRange_vec.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop))
    fun (b : M.toStarSubalgebra) => ?_
  exact (congrArg U (TracialData.rep_vec ht.tracialData a b)).trans ((hU (a * b)).trans
    ((AdmissibleFunctional.leftMul_toL2 _ a b).symm.trans (congrArg _ (hU b).symm)))

/-- Link. For factors `N` in `M` with a trace of `M`, the coupling constant of `L²(M)` over `N` is
the Jones index. -/
theorem couplingConstant_eq_subfactorIndex (hN : N.IsFactorB) (hM : M.IsFactorB)
    (ht : M.IsTrace t) (hNM : N ≤ M) :
    (ofIsTrace (ht.of_le hNM)).couplingConstant (subalgebraAction ht hNM) =
      subfactorIndex N M := by
  obtain ⟨U, hU⟩ := exists_spaceEquiv ht
  obtain ⟨V, hV⟩ := exists_spaceEquiv (ht.of_le hNM)
  have hU' := fun (a : N.toStarSubalgebra) => spaceEquiv_rep hU ⟨a, hNM a.2⟩
  have hV' := spaceEquiv_rep hV
  rw [subfactorIndex_eq_jonesIndex_of_isFactor hN hM ht hNM]
  by_cases h : ∃ u, IsModuleEmbedding ht hNM u
  · obtain ⟨u, hu⟩ := h
    rw [← hu.rangeTrace_eq hN hM]
    exact couplingConstant_eq_of_isometry hU' hV' (hV 1) fun a ξ n => hu a a.2 ξ n
  · have h1 : jonesIndex N M = ⊤ := by
      by_contra h1
      obtain ⟨m, b, r, -, hb, hr, -⟩ :=
        Subfactor.exists_isQuasiBasis_sum_mul_star_eq hN hM hNM ht h1
      obtain ⟨u, hu, -⟩ := exists_isModuleEmbedding_of_isQuasiBasis ht hNM hb hr
      exact h ⟨u, hu⟩
    rw [h1]
    refine iInf₂_eq_top.2 fun L hL => (h ?_).elim
    obtain ⟨u, hu⟩ := exists_isometry hU' hV' hL
    exact ⟨u, fun a ha ξ n => hu ⟨a, ha⟩ ξ n⟩

/-- Example. For every positive integer `n` some factor of type II₁ has a module with coupling
constant `n`. -/
theorem exists_couplingConstant_eq_natCast {n : ℕ} (hn : n ≠ 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K) (t : (K →L[ℂ] K) → ℂ) (ht : M.IsTrace t) (hNM : N ≤ M),
      N.IsIIOneFactor ∧
        (ofIsTrace (ht.of_le hNM)).couplingConstant (subalgebraAction ht hNM) = n := by
  obtain ⟨K, _, _, _, N, M, hN, hM, hNM, h⟩ := exists_subfactorIndex_eq_natCast hn
  obtain ⟨t, ht⟩ := hM.2.2
  exact ⟨K, _, _, _, N, M, t, ht, hNM, hN,
    (couplingConstant_eq_subfactorIndex hN.1 hM.1 ht hNM).trans h⟩

/-- A factor of type II₁ has projections of arbitrarily small positive trace. -/
theorem exists_projection_lt (hN : N.IsIIOneFactor) (ht : N.IsTrace t) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : N.toStarSubalgebra, IsStarProjection p ∧ 0 < (ofIsTrace ht p).re ∧
      (ofIsTrace ht p).re < ε := by
  obtain ⟨q, hq, hqq, hq0, hlt⟩ := VonNeumannAlgebra.IsIIOneFactor.exists_isStarProjection_trace_lt
    hN ht hε
  exact ⟨⟨q, hq⟩, ⟨Subtype.ext hqq.isIdempotentElem.eq, Subtype.ext hqq.isSelfAdjoint.star_eq⟩,
    ht.re_pos_of_isStarProjection hq hqq hq0, hlt⟩

/-- Example. A factor of type II₁ has modules with arbitrarily small positive coupling constant. -/
theorem exists_couplingConstant_lt (hN : N.IsIIOneFactor) (ht : N.IsTrace t) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (K : Submodule ℂ (ofIsTrace ht).L2) (_ : CompleteSpace K)
      (σ : N.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)),
      0 < (ofIsTrace ht).couplingConstant σ ∧
        (ofIsTrace ht).couplingConstant σ < ENNReal.ofReal ε :=
  exists_couplingConstant_lt_of hε (exists_projection_lt hN ht hε)

end Index

end Published2.CouplingConstantSanity
