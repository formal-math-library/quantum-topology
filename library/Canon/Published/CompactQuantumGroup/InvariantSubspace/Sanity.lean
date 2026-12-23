import Canon.Published.CompactQuantumGroup.InvariantSubspace
import Canon.StandardForms.CompactQuantumGroup.Compression.Sanity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Tests of invariant subspaces

For a unitary representation of a finite group the invariant subspaces are those that every element
of the group maps into itself.  An invariant subspace of a unitary corepresentation is minimal
exactly when the restriction to it is irreducible.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup
  CompactTensorWitnesses StandardForms.CompactQuantumGroup
open scoped InnerProductSpace CStarAlgebra

namespace Published.CompactQuantumGroup.InvariantSubspaceSanity

open StandardForms.CompactQuantumGroupCompressionSanity

variable {A : Type} [CStarAlgebra A] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {v : 𝓜(ℂ, compactTensor H A)} {K : Submodule ℂ H} [K.HasOrthogonalProjection]

/-- The coefficient at the zero vector is zero. -/
theorem isMatrixCoefficient_zero (v : 𝓜(ℂ, compactTensor H A)) (ξ : H) :
    IsMatrixCoefficient v 0 ξ 0 ∧ IsMatrixCoefficient v ξ 0 0 := by
  have h1 : ∀ e : H, ∀ a : A, rankOneTmul e (0 : H) a = 0 := fun e a =>
    Subtype.ext (by simp [rankOneTmul, CStarMinTensor.tmul])
  have h2 : ∀ e : H, ∀ a : A, rankOneTmul (0 : H) e a = 0 := fun e a =>
    Subtype.ext (by simp [rankOneTmul, CStarMinTensor.tmul])
  have h3 : ∀ e : H, rankOneTmul e e (0 : A) = 0 := fun e =>
    Subtype.ext (by simp [rankOneTmul, CStarMinTensor.tmul])
  exact ⟨⟨fun e => by rw [h1, h3, zero_mul], fun _ => rfl⟩,
    ⟨fun e => by rw [h2, h3, map_zero, mul_zero], fun _ => rfl⟩⟩

/-- A subspace is invariant when the corepresentation has no coefficient between a vector of it and
one orthogonal to it, in either order. -/
theorem isInvariant_iff :
    IsInvariant v K ↔
      ∀ ξ ∈ K, ∀ η ∈ Kᗮ, IsMatrixCoefficient v ξ η 0 ∧ IsMatrixCoefficient v η ξ 0 := by
  have hadj : ContinuousLinearMap.adjoint K.starProjection = K.starProjection :=
    (isSelfAdjoint_starProjection K).adjoint_eq
  constructor
  · intro h ξ hξ η hη
    have h1 := h ξ η 0
    have h2 := h η ξ 0
    rw [hadj, Submodule.starProjection_eq_self_iff.2 hξ,
      (Submodule.starProjection_apply_eq_zero_iff K).2 hη] at h1 h2
    exact ⟨h1.2 (isMatrixCoefficient_zero v ξ).2, h2.1 (isMatrixCoefficient_zero v ξ).1⟩
  · intro h
    rcases subsingleton_or_nontrivial H with hH | hH
    · intro ξ η c
      rw [Subsingleton.elim (ContinuousLinearMap.adjoint K.starProjection ξ) ξ,
        Subsingleton.elim (K.starProjection η) η]
    obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    intro ξ η c
    rw [hadj, isMatrixCoefficient_iff_coeff he, isMatrixCoefficient_iff_coeff he]
    have hξ := K.starProjection_add_starProjection_orthogonal ξ
    have hη := K.starProjection_add_starProjection_orthogonal η
    have h1 := (isMatrixCoefficient_iff_coeff he v _ _ _).1
      (h (K.starProjection ξ) (K.starProjection_apply_mem ξ) (Kᗮ.starProjection η)
        (Kᗮ.starProjection_apply_mem η)).1
    have h2 := (isMatrixCoefficient_iff_coeff he v _ _ _).1
      (h (K.starProjection η) (K.starProjection_apply_mem η) (Kᗮ.starProjection ξ)
        (Kᗮ.starProjection_apply_mem ξ)).2
    conv_lhs => rw [← hη, map_add, ← h1, add_zero]
    conv_rhs => rw [← hξ, map_add, add_apply, ← h2, add_zero]

/-- The slice of a multiplier by a functional on the algebra. -/
def slice (e : H) (v : 𝓜(ℂ, compactTensor H A)) (φ : StrongDual ℂ A) : H →L[ℂ] H :=
  continuousLinearMapOfBilin
    ((ContinuousLinearMap.compL ℂ H A ℂ φ).comp (QuantumCorep.coeff e v))

theorem inner_slice (e : H) (v : 𝓜(ℂ, compactTensor H A)) (φ : StrongDual ℂ A) (ξ η : H) :
    ⟪slice e v φ ξ, η⟫_ℂ = φ (QuantumCorep.coeff e v ξ η) := by
  rw [slice, continuousLinearMapOfBilin_apply]
  rfl

/-- A self-adjoint operator is an intertwiner when it commutes with every slice. -/
theorem isIntertwiner_iff_commute {e : H} (he : ‖e‖ = 1) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsIntertwiner v v T ↔ ∀ φ : StrongDual ℂ A, Commute T (slice e v φ) := by
  have h1 : IsIntertwiner v v T ↔
      ∀ ξ η, QuantumCorep.coeff e v (T ξ) η = QuantumCorep.coeff e v ξ (T η) := by
    simp only [IsIntertwiner, isMatrixCoefficient_iff_coeff he, hT.adjoint_eq]
    exact ⟨fun h ξ η => (h ξ η _).1 rfl, fun h ξ η c => by rw [h]⟩
  have h2 : ∀ (φ : StrongDual ℂ A) (ξ η : H),
      ⟪T (slice e v φ ξ), η⟫_ℂ = φ (QuantumCorep.coeff e v ξ (T η)) := fun φ ξ η => by
    rw [← inner_slice, ← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]
  rw [h1]
  constructor
  · intro h φ
    refine ContinuousLinearMap.ext fun ξ => ext_inner_right ℂ fun η => ?_
    exact (h2 φ ξ η).trans ((congrArg φ (h ξ η).symm).trans (inner_slice e v φ (T ξ) η).symm)
  · intro h ξ η
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ => ?_
    exact (inner_slice e v φ (T ξ) η).symm.trans
      ((congrArg (fun S : H →L[ℂ] H => ⟪S ξ, η⟫_ℂ) (h φ).eq).symm.trans (h2 φ ξ η))

/-- The kernel of a self-adjoint intertwiner is invariant. -/
theorem isInvariant_ker {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (h : IsIntertwiner v v T) :
    IsInvariant v T.ker := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine isInvariant_iff.2 fun ξ _ η _ => ?_
    rw [Subsingleton.elim η 0]
    exact (isMatrixCoefficient_zero v ξ).symm
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have h1 : ∀ ξ η, QuantumCorep.coeff e v (T ξ) η = QuantumCorep.coeff e v ξ (T η) := by
    simp only [IsIntertwiner, isMatrixCoefficient_iff_coeff he, hT.adjoint_eq] at h
    exact fun ξ η => (h ξ η _).1 rfl
  refine isInvariant_iff.2 fun ξ hξ η hη => ?_
  have hξ' : T ξ = 0 := hξ
  rw [ContinuousLinearMap.orthogonal_ker, hT.adjoint_eq] at hη
  rw [isMatrixCoefficient_iff_coeff he, isMatrixCoefficient_iff_coeff he]
  constructor
  · have h2 : T.range.topologicalClosure ≤ (QuantumCorep.coeff e v ξ).ker := by
      refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
      rintro _ ⟨ζ, rfl⟩
      exact (h1 ξ ζ).symm.trans (by rw [hξ']; simp)
    exact (h2 hη).symm
  · have h2 : T.range.topologicalClosure ≤ ((QuantumCorep.coeff e v).flip ξ).ker := by
      refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
      rintro _ ⟨ζ, rfl⟩
      exact (h1 ζ ξ).trans (by rw [hξ']; simp)
    exact (h2 hη).symm

/-- A self-adjoint intertwiner that is no scalar gives an invariant subspace. -/
theorem exists_isInvariant {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (h : IsIntertwiner v v T)
    (hs : ∀ c : ℂ, T ≠ c • 1) :
    ∃ S : H →L[ℂ] H, IsInvariant v S.ker ∧ S.ker ≠ ⊥ ∧ S.ker ≠ ⊤ := by
  have hH : Nontrivial H := by
    by_contra hH
    have := not_nontrivial_iff_subsingleton.1 hH
    exact hs 0 (Subsingleton.elim _ _)
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  obtain ⟨a, ha⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) T hT
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ spectrum ℝ T, b ≠ a := by
    by_contra! hc
    refine hs a ?_
    rw [← cfc_id' ℝ T, cfc_congr (g := fun _ => a) hc, cfc_const a T]
    exact Algebra.algebraMap_eq_smul_one a
  have hd : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hab)
  let f : ℝ → ℝ → ℝ := fun c x => max 0 (|b - a| / 2 - |x - c|)
  have hf : ∀ c, Continuous (f c) := fun c => by fun_prop
  have hne : ∀ c ∈ spectrum ℝ T, cfc (f c) T ≠ 0 := fun c hc h0 => by
    rw [← cfc_zero ℝ T, cfc_eq_cfc_iff_eqOn] at h0
    have h1 := h0 hc
    simp [f] at h1
    linarith
  have hmul : cfc (f a) T * cfc (f b) T = 0 := by
    rw [← cfc_mul (f a) (f b) T, ← cfc_zero ℝ T]
    refine cfc_congr fun x _ => ?_
    rcases le_total (|b - a| / 2) |x - a| with h1 | h1
    · simp [f, max_eq_left (sub_nonpos.2 h1)]
    · have h2 := abs_sub_le b x a
      rw [abs_sub_comm b x] at h2
      simp [f, max_eq_left (sub_nonpos.2 (by linarith : |b - a| / 2 ≤ |x - b|))]
  refine ⟨cfc (f a) T, isInvariant_ker (cfc_predicate _ _) ?_, fun h0 => ?_, fun h0 => ?_⟩
  · exact (isIntertwiner_iff_commute he (cfc_predicate _ _)).2 fun φ =>
      ((isIntertwiner_iff_commute he hT).1 h φ).cfc_real _
  · refine hne b hb (ContinuousLinearMap.ext fun x => ?_)
    have h1 : cfc (f b) T x ∈ (cfc (f a) T).ker := congrArg (fun S : H →L[ℂ] H => S x) hmul
    rw [h0] at h1
    exact h1
  · exact hne a ha (ContinuousLinearMap.ext fun x =>
      (h0 ▸ Submodule.mem_top : x ∈ (cfc (f a) T).ker))

/-- The coefficients of a multiplier determine its intertwiners. -/
theorem isIntertwiner_iff_coeff {e : H} (he : ‖e‖ = 1) {S : H →L[ℂ] H} :
    IsIntertwiner v v S ↔
      ∀ ξ η, QuantumCorep.coeff e v (star S ξ) η = QuantumCorep.coeff e v ξ (S η) := by
  simp only [IsIntertwiner, isMatrixCoefficient_iff_coeff he, ContinuousLinearMap.star_eq_adjoint]
  exact ⟨fun h ξ η => (h ξ η _).1 rfl, fun h ξ η c => by rw [h]⟩

/-- A corepresentation whose intertwiners are closed under adjoints is irreducible when the whole
space is minimal. -/
theorem isIrreducibleCorepresentation_of_star
    (hv : ∀ S, IsIntertwiner v v S → IsIntertwiner v v (star S)) (h : IsMinimalInvariant v ⊤) :
    IsIrreducibleCorepresentation v := by
  have hH : Nontrivial H := by
    by_contra hH
    have := not_nontrivial_iff_subsingleton.1 hH
    exact h.2.1 (Subsingleton.elim _ _)
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have key : ∀ T : H →L[ℂ] H, IsSelfAdjoint T → IsIntertwiner v v T → ∃ c : ℂ, T = c • 1 := by
    intro T hT hi
    by_contra! hc
    obtain ⟨S, h1, h2, h3⟩ := exists_isInvariant hT hi hc
    exact (h.2.2 _ le_top h1).elim h2 h3
  refine ⟨hH, fun S hS => ?_⟩
  have hS' := hv S hS
  rw [isIntertwiner_iff_coeff he] at hS hS'
  obtain ⟨a, ha⟩ := key (S + star S) (IsSelfAdjoint.add_star_self S)
    ((isIntertwiner_iff_coeff he).2 fun ξ η => by
      simp only [star_add, add_apply, map_add, hS, hS'])
  obtain ⟨b, hb⟩ := key (Complex.I • (S - star S))
    (by rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub])
    ((isIntertwiner_iff_coeff he).2 fun ξ η => by
      simp only [star_smul, star_sub, smul_apply, sub_apply, map_smulₛₗ, map_sub, hS, hS']
      simp)
  refine ⟨(a - Complex.I * b) / 2, ?_⟩
  have h2 : S = (1 / 2 : ℂ) • ((S + star S) - Complex.I • Complex.I • (S - star S)) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    rw [add_add_sub_cancel, ← two_smul ℂ S, smul_smul]
    norm_num
  rw [h2, ha, hb, smul_smul, ← sub_smul, smul_smul]
  congr 1
  ring

/-- The adjoint of a self-intertwiner of a unitary is one too. -/
theorem isIntertwiner_star (hv : v ∈ unitary (𝓜(ℂ, compactTensor H A))) {S : H →L[ℂ] H}
    (hS : IsIntertwiner v v S) : IsIntertwiner v v (star S) := by
  rw [CorepresentationSanity.isIntertwiner_self_iff] at hS ⊢
  have h1 : opMultiplier A (star S) = star (opMultiplier A S) := by
    refine DoubleCentralizer.ext_fst fun x => Subtype.ext ?_
    rw [DoubleCentralizer.star_fst]
    change tmul (star S) (1 : A) * (x : CStarMinTensor (H →L[ℂ] H) A) =
      star (star (x : CStarMinTensor (H →L[ℂ] H) A) * tmul S 1)
    rw [star_mul, star_star, star_tmul, star_one]
  have h2 : star v * opMultiplier A S = opMultiplier A S * star v := by
    have h3 := congrArg (fun x => star v * x * star v) hS
    simp only [mul_assoc] at h3
    rw [Unitary.mul_star_self_of_mem hv, mul_one, ← mul_assoc, ← mul_assoc,
      Unitary.star_mul_self_of_mem hv, one_mul] at h3
    exact h3
  have h4 := congrArg star h2
  rw [star_mul, star_mul, star_star, ← h1] at h4
  exact h4

/-- The zero space is invariant. -/
theorem isInvariant_bot : IsInvariant v ⊥ :=
  isInvariant_iff.2 fun ξ hξ η _ => by
    rw [(Submodule.mem_bot ℂ).1 hξ]
    exact isMatrixCoefficient_zero v η

/-- The orthogonal complement of an invariant subspace is invariant. -/
theorem isInvariant_orthogonal (h : IsInvariant v K) : IsInvariant v Kᗮ :=
  isInvariant_iff.2 fun ξ hξ η hη => by
    rw [Submodule.orthogonal_orthogonal] at hη
    exact (isInvariant_iff.1 h η hη ξ hξ).symm

/-- The whole space is invariant. -/
theorem isInvariant_top : IsInvariant v ⊤ :=
  isInvariant_iff.2 fun ξ _ η hη => by
    rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hη
    rw [hη]
    exact (isMatrixCoefficient_zero v ξ).symm

/-- On an irreducible corepresentation the whole space is minimal. -/
theorem isMinimalInvariant_top (h : IsIrreducibleCorepresentation v) : IsMinimalInvariant v ⊤ := by
  have := h.1
  refine ⟨isInvariant_top, top_ne_bot, fun L _ _ hL => ?_⟩
  obtain ⟨c, hc⟩ := h.2 _ hL
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L).1 h0
  have h1 := Submodule.starProjection_eq_self_iff.2 hx
  rw [hc] at h1
  have h2 : c = 1 := smul_left_injective ℂ hx0 (h1.trans (one_smul ℂ x).symm)
  refine Submodule.eq_top_iff'.2 fun y => Submodule.starProjection_eq_self_iff.1 ?_
  rw [hc, h2]
  simp

/-- Below an invariant subspace `K` the invariant subspaces are those of the restriction to `K`. -/
theorem isInvariant_comap_iff [CompleteSpace K] {w : 𝓜(ℂ, compactTensor K A)} (hK : IsInvariant v K)
    (hw : IsCompression v K w) {L : Submodule ℂ H} [L.HasOrthogonalProjection]
    [(L.comap K.subtype).HasOrthogonalProjection] (hL : L ≤ K) :
    IsInvariant w (L.comap K.subtype) ↔ IsInvariant v L := by
  constructor
  · intro h
    refine isInvariant_iff.2 fun ξ hξ η hη => ?_
    rcases subsingleton_or_nontrivial H with hH | hH
    · rw [Subsingleton.elim η 0]
      exact (isMatrixCoefficient_zero v ξ).symm
    obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    have h1 : K.orthogonalProjectionOnto η ∈ (L.comap K.subtype)ᗮ := fun x hx =>
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x η).trans (hη _ hx)
    have h2 := isInvariant_iff.1 h ⟨ξ, hL hξ⟩ hξ _ h1
    have h3 := isInvariant_iff.1 hK ξ (hL hξ) (Kᗮ.starProjection η) (Kᗮ.starProjection_apply_mem η)
    rw [hw, hw, isMatrixCoefficient_iff_coeff he, isMatrixCoefficient_iff_coeff he] at h2
    rw [isMatrixCoefficient_iff_coeff he, isMatrixCoefficient_iff_coeff he] at h3 ⊢
    rw [← K.starProjection_add_starProjection_orthogonal η, map_add, map_add, add_apply, ← h3.1,
      ← h3.2, add_zero, add_zero]
    exact h2
  · intro h
    refine isInvariant_iff.2 fun ξ hξ η hη => ?_
    rw [hw, hw]
    exact isInvariant_iff.1 h ξ hξ η fun x hx => hη ⟨x, hL hx⟩ hx

/-- An operator on an invariant subspace is an intertwiner of the restriction exactly when it is one
of the corepresentation, extended by zero. -/
theorem isIntertwiner_extend_iff [CompleteSpace K] (hK : IsInvariant v K)
    {w : 𝓜(ℂ, compactTensor K A)} (hw : IsCompression v K w) (S : K →L[ℂ] K) :
    IsIntertwiner w w S ↔
      IsIntertwiner v v (K.subtypeL.comp (S.comp K.orthogonalProjectionOnto)) := by
  have hadj : ∀ ξ : H, ContinuousLinearMap.adjoint
      (K.subtypeL.comp (S.comp K.orthogonalProjectionOnto)) ξ =
        ContinuousLinearMap.adjoint S (K.orthogonalProjectionOnto ξ) := fun ξ => by
    refine ext_inner_right ℂ fun η => ?_
    rw [ContinuousLinearMap.adjoint_inner_left,
      ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ ξ).symm
  constructor
  · intro h ξ η c
    have h1 := hK (ContinuousLinearMap.adjoint S (K.orthogonalProjectionOnto ξ)) η c
    have h2 := hK ξ (S (K.orthogonalProjectionOnto η)) c
    rw [(isSelfAdjoint_starProjection K).adjoint_eq,
      Submodule.starProjection_eq_self_iff.2 (Subtype.coe_prop _)] at h1 h2
    rw [hadj, h1]
    exact (hw _ _ c).symm.trans ((h _ _ c).trans ((hw _ _ c).trans h2))
  · intro h ξ η c
    have h1 := h ξ η c
    rw [hadj, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h1
    rw [hw, hw, h1]
    simp

/-- The minimal invariant subspaces of a unitary corepresentation are those invariant subspaces to
which it restricts as an irreducible one. -/
theorem isMinimalInvariant_iff [CompleteSpace K] (hv : v ∈ unitary (𝓜(ℂ, compactTensor H A)))
    (hK : IsInvariant v K) {w : 𝓜(ℂ, compactTensor K A)} (hw : IsCompression v K w) :
    IsMinimalInvariant v K ↔ IsIrreducibleCorepresentation w := by
  have hcl : ∀ (L : Submodule ℂ H) [L.HasOrthogonalProjection],
      (L.comap K.subtype).HasOrthogonalProjection := fun L _ => by
    have h1 : IsClosed ((L.comap K.subtype : Submodule ℂ K) : Set K) := by
      rw [← Submodule.orthogonal_orthogonal L]
      exact (Submodule.isClosed_orthogonal Lᗮ).preimage continuous_subtype_val
    have := h1.completeSpace_coe
    infer_instance
  constructor
  · intro h
    refine isIrreducibleCorepresentation_of_star (fun S hS => ?_) ⟨isInvariant_top, ?_, ?_⟩
    · rw [isIntertwiner_extend_iff hK hw] at hS ⊢
      convert isIntertwiner_star hv hS using 1
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, K.adjoint_subtypeL,
        K.adjoint_orthogonalProjectionOnto]
      rfl
    · intro h0
      exact h.2.1 ((Submodule.eq_bot_iff K).2 fun x hx => by
        simpa using (h0 ▸ Submodule.mem_top : (⟨x, hx⟩ : K) ∈ (⊥ : Submodule ℂ K)))
    · intro L _ _ hi
      have h1 : IsClosed (L : Set K) := by
        rw [← Submodule.orthogonal_orthogonal L]
        exact Submodule.isClosed_orthogonal Lᗮ
      have h2 : IsComplete ((L.map K.subtype : Submodule ℂ H) : Set H) :=
        Subtype.isComplete_iff.1 h1.isComplete
      have h3 : (L.map K.subtype).comap K.subtype = L :=
        Submodule.comap_map_eq_of_injective K.subtype_injective L
      have := h2.completeSpace_coe
      have := hcl (L.map K.subtype)
      have h4 : IsInvariant w ((L.map K.subtype).comap K.subtype) := by
        simpa only [h3] using hi
      have h5 := h.2.2 (L.map K.subtype) (Submodule.map_subtype_le K L)
        ((isInvariant_comap_iff hK hw (Submodule.map_subtype_le K L)).1 h4)
      rw [← h3]
      exact h5.imp (fun h6 => by rw [h6, Submodule.comap_bot, Submodule.ker_subtype])
        fun h6 => by rw [h6, Submodule.comap_subtype_self]
  · intro h
    have h1 := isMinimalInvariant_top h
    refine ⟨hK, fun h0 => ?_, fun L _ hL hi => ?_⟩
    · subst h0
      have := h.1
      exact false_of_nontrivial_of_subsingleton (⊥ : Submodule ℂ H)
    · have := hcl L
      have h2 := h1.2.2 _ le_top ((isInvariant_comap_iff hK hw hL).2 hi)
      rw [Submodule.comap_subtype_eq_top, ← Submodule.disjoint_iff_comap_eq_bot] at h2
      exact h2.imp (fun h3 => h3.symm.eq_bot_of_le hL) (le_antisymm hL)

/-- A unitary corepresentation is irreducible exactly when its whole space is a minimal invariant
subspace. -/
theorem isMinimalInvariant_top_iff (hv : v ∈ unitary (𝓜(ℂ, compactTensor H A))) :
    IsMinimalInvariant v ⊤ ↔ IsIrreducibleCorepresentation v :=
  ⟨isIrreducibleCorepresentation_of_star fun _ => isIntertwiner_star hv, isMinimalInvariant_top⟩

/-- The operator of a group element in a representation with matrix `v`. -/
def act {M : Type} [Fintype M] {m : ℕ} (v : Matrix (Fin m) (Fin m) (M → ℂ)) (g : M) :
    Vec m →ₗ[ℂ] Vec m :=
  Matrix.toEuclideanLin (v.map fun f => f g)

/-- For the functions on a finite set, as for a finite group, the invariant subspaces are those that
all points map into themselves. -/
theorem isInvariant_matrix_iff {M : Type} [Fintype M] {m : ℕ} {v : Matrix (Fin m) (Fin m) (M → ℂ)}
    (hv : v ∈ unitary (Matrix (Fin m) (Fin m) (M → ℂ))) (K : Submodule ℂ (Vec m)) :
    IsInvariant (matrixMultiplier v) K ↔ ∀ g, ∀ x ∈ K, act v g x ∈ K := by
  have hc : ∀ ξ η, IsMatrixCoefficient (matrixMultiplier v) ξ η 0 ↔ ∀ g, ⟪ξ, act v g η⟫_ℂ = 0 := by
    intro ξ η
    have h1 : ∀ g, (∑ i, ∑ j, ((starRingEnd ℂ) (ξ i) * η j) • v i j) g = ⟪ξ, act v g η⟫_ℂ :=
      fun g => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, act,
          Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
          Matrix.map_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨fun h g => ?_, fun h => ?_⟩
    · rw [← h1, ← CorepresentationSanity.eq_of_isMatrixCoefficient_matrix v h]
      rfl
    · convert CorepresentationSanity.isMatrixCoefficient_matrix v ξ η
      exact funext fun g => ((h1 g).trans (h g)).symm
  have hu : ∀ g x y, ⟪act v g x, act v g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro g x y
    have h1 : (v.map fun f => f g).conjTranspose * v.map (fun f => f g) = 1 := by
      ext i j
      have h2 := congrFun (congrFun (congrFun (Unitary.mem_iff.1 hv).1 i) j) g
      rw [Matrix.mul_apply, Finset.sum_apply] at h2
      rw [Matrix.mul_apply]
      refine Eq.trans h2 ?_
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> rfl
    have h2 : LinearMap.adjoint (act v g) (act v g y) = y := by
      rw [act, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, h1]
      simp
    rw [← LinearMap.adjoint_inner_right, h2]
  rw [isInvariant_iff]
  constructor
  · intro h g x hx
    rw [← K.orthogonal_orthogonal]
    exact fun η hη => (hc η x).1 (h x hx η hη).2 g
  · intro h ξ hξ η hη
    refine ⟨(hc ξ η).2 fun g => ?_,
      (hc η ξ).2 fun g => Submodule.inner_left_of_mem_orthogonal (h g ξ hξ) hη⟩
    have hle : K.map (act v g) ≤ K := Submodule.map_le_iff_le_comap.2 (h g)
    have hinj : Function.Injective (act v g) := (injective_iff_map_eq_zero _).2 fun x hx => by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← hu g, hx, inner_zero_left]
    have heq : K.map (act v g) = K :=
      Submodule.eq_of_le_of_finrank_eq hle (Submodule.equivMapOfInjective _ hinj K).symm.finrank_eq
    rw [← heq] at hξ
    obtain ⟨x, hx, rfl⟩ := hξ
    rw [hu]
    exact hη x hx

/-- An invariant line is minimal. -/
theorem isMinimalInvariant_span {x : H} (hx : x ≠ 0) (h : IsInvariant v (ℂ ∙ x)) :
    IsMinimalInvariant v (ℂ ∙ x) :=
  ⟨h, (nonzero_span_atom x hx).1, fun _ _ hL _ => (nonzero_span_atom x hx).le_iff.1 hL⟩

/-- The representation `diag(1, χ)` is unitary. -/
theorem diagMatrix_mem_unitary : diagMatrix ∈ unitary (Matrix (Fin 2) (Fin 2) (Fin 2 → ℂ)) := by
  rw [Unitary.mem_iff]
  constructor <;> ext i j k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [diagMatrix, Matrix.mul_apply, Matrix.star_apply, WoronowiczSanity.character]

/-- Example: each axis is a minimal invariant subspace of `diag(1, χ)`. -/
theorem isMinimalInvariant_axis (i : Fin 2) :
    IsMinimalInvariant (matrixMultiplier diagMatrix) (axis i) := by
  refine isMinimalInvariant_span (by simp) ((isInvariant_matrix_iff diagMatrix_mem_unitary _).2
    fun g x hx => ?_)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨diagMatrix i i g, ?_⟩)
  ext j
  fin_cases i <;> fin_cases j <;> simp [act, diagMatrix, Matrix.toLpLin_apply]

/-- Non-example: the diagonal line is not invariant. -/
theorem not_isInvariant_diagonal :
    ¬IsInvariant (matrixMultiplier diagMatrix) (ℂ ∙ (!₂[1, 1] : Vec 2)) := by
  intro h
  have h1 := (isInvariant_matrix_iff diagMatrix_mem_unitary _).1 h 1 _
    (Submodule.mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrArg (fun x : Vec 2 => x 0) ha
  have h3 := congrArg (fun x : Vec 2 => x 1) ha
  simp [act, diagMatrix, Matrix.toLpLin_apply, WoronowiczSanity.character,
    Matrix.mulVec_diagonal] at h2 h3
  norm_num [h2] at h3

/-- Every subspace is invariant under a scalar. -/
theorem isInvariant_smul_one (c : ℂ) : IsInvariant (opMultiplier A (c • (1 : H →L[ℂ] H))) K := by
  refine isInvariant_iff.2 fun ξ hξ η hη => ?_
  rw [isMatrixCoefficient_opMultiplier_iff, isMatrixCoefficient_opMultiplier_iff]
  simp [Submodule.inner_right_of_mem_orthogonal hξ hη,
    Submodule.inner_left_of_mem_orthogonal hξ hη]

/-- Non-example: the plane is not minimal for the sum of two trivial corepresentations. -/
theorem not_isMinimalInvariant_top :
    ¬IsMinimalInvariant (opMultiplier ℂ ((1 : ℂ) • (1 : Vec 2 →L[ℂ] Vec 2))) ⊤ := by
  intro h
  refine (h.2.2 (axis 0) le_top (isInvariant_smul_one 1)).elim (isMinimalInvariant_axis 0).2.1
    fun h1 => ?_
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (h1 ▸ Submodule.mem_top : (EuclideanSpace.single 1 1 : Vec 2) ∈ axis 0)
  simpa using congrArg (fun x : Vec 2 => x 1) ha

/-- For a representation that is not unitary it is not enough that the subspace is mapped into
itself: the first axis of the shear has no invariant orthogonal complement. -/
theorem not_isInvariant_shear :
    (∀ g, ∀ x ∈ axis 0, act WoronowiczSanity.shearMatrix g x ∈ axis 0) ∧
      ¬IsInvariant (matrixMultiplier WoronowiczSanity.shearMatrix) (axis 0) := by
  constructor
  · intro g x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
    ext j
    fin_cases j <;> simp [act, WoronowiczSanity.shearMatrix, Matrix.toLpLin_apply]
  · intro h
    have h1 := isInvariant_iff.1 h (EuclideanSpace.single 0 1) (Submodule.mem_span_singleton_self _)
      (EuclideanSpace.single 1 1) (fun x hx => by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        simp [inner_smul_left, EuclideanSpace.inner_single_left])
    have h2 := CorepresentationSanity.isMatrixCoefficient_unique _ _ _ h1.1
      (CorepresentationSanity.isMatrixCoefficient_matrixMultiplier WoronowiczSanity.shearMatrix 0 1)
    have h3 : (0 : ℂ) = -1 - 1 := congrFun h2 1
    norm_num at h3

end Published.CompactQuantumGroup.InvariantSubspaceSanity

end
