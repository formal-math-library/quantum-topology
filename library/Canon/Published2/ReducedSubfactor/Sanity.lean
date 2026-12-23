import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Published2.ReducedSubfactor
import Canon.Subfactor.PimsnerPopa
import Canon.Subfactor.Witnesses.MatrixAmplification

/-!
# Tests of reduced subfactors

The reduced algebra consists of the restrictions of the elements of `M` if the projection commutes
with `M`, and of the operators `pxp` if the projection is in `M`. For a projection `p` in the
relative commutant of `N ⊆ M` the trace, the conditional expectation and a finite basis of the
reduced subfactor are computed from those of `N ⊆ M`, and with them its index.
-/

namespace Published2.ReducedSubfactorSanity

open Published2.ReducedSubfactor MatrixAmplification Subfactor VonNeumannAlgebra

universe u

section Compression

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : Submodule ℂ H)
  [CompleteSpace W]

/-- The compression of an operator to `W`. -/
noncomputable def compress (x : H →L[ℂ] H) : W →L[ℂ] W :=
  W.orthogonalProjectionOnto ∘L x ∘L W.subtypeL

/-- The extension by zero of an operator on `W`. -/
noncomputable def extend (y : W →L[ℂ] W) : H →L[ℂ] H :=
  W.subtypeL ∘L y ∘L W.orthogonalProjectionOnto

theorem extend_apply (y : W →L[ℂ] W) (v : H) :
    extend W y v = y (W.orthogonalProjectionOnto v) := rfl

theorem coe_compress_apply (x : H →L[ℂ] H) (v : W) :
    (compress W x v : H) = W.starProjection (x v) := rfl

theorem compress_extend (y : W →L[ℂ] W) : compress W (extend W y) = y := by
  ext v
  simp [compress, extend]

theorem extend_compress (x : H →L[ℂ] H) :
    extend W (compress W x) = W.starProjection * x * W.starProjection := by
  ext v
  simp [compress, extend]

theorem star_compress [CompleteSpace H] (x : H →L[ℂ] H) :
    star (compress W x) = compress W (star x) := by
  rw [compress, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

theorem star_extend [CompleteSpace H] (y : W →L[ℂ] W) :
    star (extend W y) = extend W (star y) := by
  rw [extend, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

theorem extend_mul (y z : W →L[ℂ] W) : extend W (y * z) = extend W y * extend W z := by
  ext v
  simp [extend]

end Compression

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {W : Submodule ℂ H} [CompleteSpace W]

/-- If the projection commutes with `M`, the reduced algebra consists of the restrictions of the
elements of `M`. -/
theorem mem_iff_of_mem_commutant (hW : W.starProjection ∈ M.commutant) {y : W →L[ℂ] W} :
    y ∈ reducedAlgebra M W ↔ ∃ x ∈ M, ∀ v : W, (y v : H) = x v := by
  have key (x : H →L[ℂ] H) (hx : x ∈ M) (v : W) : (compress W x v : H) = x v := by
    rw [coe_compress_apply, ← mul_apply_eq_comp, ← mem_commutant_iff.1 hW x hx, mul_apply_eq_comp,
      Submodule.starProjection_eq_self_iff.2 v.2]
  constructor
  · intro hy
    have h := generated_le (M := IsNormalMap.range (reduceRep W hW) (isNormalMap_reduceRep W hW))
      (S := {y | ∃ x ∈ M, y = compress W x}) ?_ hy
    · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 h
      exact ⟨x, x.2, fun v => coe_reduceRep_apply W hW x v⟩
    · rintro - ⟨x, hx, rfl⟩
      exact IsNormalMap.mem_range.2 ⟨⟨x, hx⟩, ContinuousLinearMap.ext fun v => Subtype.ext
        ((coe_reduceRep_apply W hW _ v).trans (key x hx v).symm)⟩
  · rintro ⟨x, hx, h⟩
    exact subset_generated _ ⟨x, hx, ContinuousLinearMap.ext fun v => Subtype.ext
      ((h v).trans (key x hx v).symm)⟩

/-- If the projection `p` is in `M`, the reduced algebra is `pMp`: it consists of the operators
on `W` whose extension by zero is in `M`. -/
theorem mem_iff_of_mem (hW : W.starProjection ∈ M) {y : W →L[ℂ] W} :
    y ∈ reducedAlgebra M W ↔ extend W y ∈ M := by
  constructor
  · intro hy
    suffices h : extend W y ∈ M.commutant.commutant by rwa [commutant_commutant] at h
    refine mem_commutant_iff.2 fun b hb => ContinuousLinearMap.ext fun v => ?_
    -- an element of the commutant restricts to an operator that commutes with the compressions
    have hbW (v : H) : b (W.starProjection v) = W.starProjection (b v) :=
      (congrArg (fun T : H →L[ℂ] H => T v) (mem_commutant_iff.1 hb _ hW)).symm
    have hcoe (v : W) : (compress W b v : H) = b v := by
      rw [coe_compress_apply, ← hbW, Submodule.starProjection_eq_self_iff.2 v.2]
    have hcomm (x : H →L[ℂ] H) (hx : x ∈ M) : compress W x * compress W b =
        compress W b * compress W x := by
      refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hcoe, coe_compress_apply, hcoe, coe_compress_apply,
        hbW, ← mul_apply_eq_comp x, mem_commutant_iff.1 hb x hx, mul_apply_eq_comp]
    have hc : compress W b * y = y * compress W b := by
      refine ((StarSubalgebra.mem_centralizer_iff ℂ).1 hy (compress W b)
        ((StarSubalgebra.mem_centralizer_iff ℂ).2 ?_)).1
      rintro - ⟨x, hx, rfl⟩
      exact ⟨hcomm x hx, by rw [show star (_ ∘L x ∘L _) = compress W (star x) from
        star_compress W x]; exact hcomm _ (star_mem hx)⟩
    have h1 := congrArg (fun T : W →L[ℂ] W => (T (W.orthogonalProjectionOnto v) : H)) hc
    have h2 : compress W b (W.orthogonalProjectionOnto v) = W.orthogonalProjectionOnto (b v) :=
      Subtype.ext ((hcoe _).trans (hbW v))
    rw [mul_apply_eq_comp, mul_apply_eq_comp, extend_apply, extend_apply, ← h2, ← hcoe]
    exact h1
  · exact fun h => subset_generated _ ⟨_, h, (compress_extend W y).symm⟩

/-- A reduced algebra of a smaller algebra is smaller. -/
theorem reducedAlgebra_mono (h : N ≤ M) : reducedAlgebra N W ≤ reducedAlgebra M W :=
  generated_le fun _ ⟨x, hx, hy⟩ => subset_generated _ ⟨x, h hx, hy⟩

section Example

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (M₀ : VonNeumannAlgebra H)

/-- The projection onto the range of an isometry. -/
theorem starProjection_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {v : H →L[ℂ] K} (hv : ContinuousLinearMap.adjoint v ∘L v = 1)
    {W : Submodule ℂ K} [CompleteSpace W] (hW : W = v.range) :
    W.starProjection = v ∘L ContinuousLinearMap.adjoint v := by
  subst hW
  ext x
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ ?_)
  rintro - ⟨y, rfl⟩
  have h1 : ContinuousLinearMap.adjoint v (v (ContinuousLinearMap.adjoint v x)) =
      ContinuousLinearMap.adjoint v x :=
    congrArg (fun T : H →L[ℂ] H => T (ContinuousLinearMap.adjoint v x)) hv
  change inner ℂ (x - v (ContinuousLinearMap.adjoint v x)) (v y) = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, h1, sub_self, inner_zero_left]

/-- **Matrices over a factor.** The diagonal copy of a factor `M₀` in the `n × n` matrices over `M₀`
has the index `n ^ 2`. The projection onto one summand commutes with it, and it cuts out the trivial
subfactor `M₀ ⊆ M₀`. -/
theorem reducedAlgebra_diagonalAlgebra (i : ι) (W : Submodule ℂ (PiLp 2 fun _ : ι => H))
    [CompleteSpace W] (hW : W = (summand ι H i).range) :
    W.starProjection ∈ (diagonalAlgebra ι M₀).commutant ∧
      W.starProjection ∈ matrixAlgebra ι M₀ ∧
      reducedAlgebra (diagonalAlgebra ι M₀) W = reducedAlgebra (matrixAlgebra ι M₀) W := by
  have hv := isIsometryFamily_summand ι H
  have hp : W.starProjection = unit (summand ι H) i i :=
    starProjection_eq ((hv.1 i i).trans (if_pos rfl)) hW
  have hpM : W.starProjection ∈ matrixAlgebra ι M₀ := hp ▸ unit_mem_matrices hv M₀ i i
  have hpN : W.starProjection ∈ (diagonalAlgebra ι M₀).commutant := by
    have : Nonempty ι := ⟨i⟩
    refine mem_commutant_iff.2 fun a ha => ?_
    obtain ⟨x, -, rfl⟩ := (mem_diagonal_iff hv).1 ha
    rw [hp, unit_mul_diag hv]
  refine ⟨hpN, hpM, le_antisymm (reducedAlgebra_mono (diagonalAlgebra_le_matrixAlgebra ι)) ?_⟩
  intro y hy
  have : Nonempty ι := ⟨i⟩
  have hx := (mem_matrices_iff hv).1 ((mem_iff_of_mem hpM).1 hy) i i
  refine (mem_iff_of_mem_commutant hpN).2 ⟨_, (mem_diagonal_iff hv).2 ⟨_, hx, rfl⟩, fun w => ?_⟩
  have hmem (w : W) : (w : PiLp 2 fun _ : ι => H) ∈ (summand ι H i).range := hW ▸ w.2
  obtain ⟨ξ, hξ⟩ := hmem w
  obtain ⟨η, hη⟩ := hmem (y w)
  have h1 : entry (summand ι H) i i (extend W y) ξ = η := by
    rw [entry_apply, extend_apply, show summand ι H i ξ = w from hξ,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, ← hη]
    exact (hv.adjoint_apply i i η).trans (if_pos rfl)
  rw [← hξ, ← hη]
  exact (congrArg _ h1.symm).trans (diag_apply hv _ i ξ).symm

end Example

/-! ### Small cases -/

/-- The whole plane reduces the algebra of all operators on the plane to the algebra of all
operators. -/
theorem mem_reducedAlgebra_allOperators
    (y : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) →L[ℂ]
      (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) :
    y ∈ reducedAlgebra (allOperators (EuclideanSpace ℂ (Fin 2))) ⊤ :=
  (mem_iff_of_mem (mem_allOperators _)).2 (mem_allOperators _)

/-- It reduces the algebra of the scalars to the algebra of the scalars. -/
theorem exists_eq_smul_of_scalarOperators
    (y : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) →L[ℂ]
      (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))))
    (hy : y ∈ reducedAlgebra (scalarOperators (EuclideanSpace ℂ (Fin 2))) ⊤) :
    ∃ c : ℂ, y = c • 1 := by
  obtain ⟨x, hx, h⟩ := (mem_iff_of_mem_commutant (by
    rw [commutant_scalarOperators]; exact mem_allOperators _)).1 hy
  obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
  exact ⟨c, ContinuousLinearMap.ext fun v => Subtype.ext (h v)⟩

section Expectation

variable {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

omit [CompleteSpace H] in
theorem starProjection_mul_self : W.starProjection * W.starProjection = W.starProjection :=
  Submodule.isIdempotentElem_starProjection W

omit [CompleteSpace H] in
theorem extend_injective : Function.Injective (extend W) :=
  Function.LeftInverse.injective (compress_extend W)

omit [CompleteSpace H] in
theorem starProjection_mul_extend (y : W →L[ℂ] W) :
    W.starProjection * extend W y = extend W y := by
  rw [← compress_extend W y, extend_compress, ← mul_assoc, ← mul_assoc, starProjection_mul_self]

omit [CompleteSpace H] in
theorem extend_mul_starProjection (y : W →L[ℂ] W) :
    extend W y * W.starProjection = extend W y := by
  rw [← compress_extend W y, extend_compress, mul_assoc, starProjection_mul_self]

/-- **The conditional expectation of a reduced subfactor.** For a projection `p ≠ 0` in the relative
commutant of a factor `N ⊆ M`, the trace of `pMp` is `τ(p)⁻¹ τ` and the conditional expectation onto
`pN` is `x ↦ τ(p)⁻¹ E(x) p`. -/
theorem isConditionalExpectation (hN : N.IsFactorB) (h : IsConditionalExpectation N M τ E)
    (hWN : W.starProjection ∈ N.commutant) (hWM : W.starProjection ∈ M)
    (hW : W.starProjection ≠ 0) :
    IsConditionalExpectation (reducedAlgebra N W) (reducedAlgebra M W)
      (fun y => (τ W.starProjection)⁻¹ * τ (extend W y))
      (fun y => (τ W.starProjection)⁻¹ • compress W (E (extend W y))) := by
  obtain ⟨⟨hadd, hsmul, hone, hcomm, hpos⟩, ⟨hle, hmem, hEadd, hEsmul, hEpos, hEbim, -⟩, hEτ⟩ := h
  have hpx (y : W →L[ℂ] W) := starProjection_mul_extend (W := W) y
  have hxp (y : W →L[ℂ] W) := extend_mul_starProjection (W := W) y
  have hinj := extend_injective (W := W)
  have hpp := starProjection_mul_self (W := W)
  have hec := extend_compress W
  have hps : star W.starProjection = W.starProjection :=
    isStarProjection_starProjection.isSelfAdjoint.star_eq
  have hmem_iff {y : W →L[ℂ] W} := mem_iff_of_mem (M := M) hWM (y := y)
  have hmem_iff' {y : W →L[ℂ] W} := mem_iff_of_mem_commutant (M := N) hWN (y := y)
  have hext1 : extend W 1 = W.starProjection := rfl
  have hextadd (x y : W →L[ℂ] W) : extend W (x + y) = extend W x + extend W y := by
    ext v; simp [extend]
  have hextsmul (c : ℂ) (x : W →L[ℂ] W) : extend W (c • x) = c • extend W x := by
    ext v; simp [extend]
  have hcadd (x y : H →L[ℂ] H) : compress W (x + y) = compress W x + compress W y := by
    ext v; simp [compress]
  have hcsmul (c : ℂ) (x : H →L[ℂ] H) : compress W (c • x) = c • compress W x := by
    ext v; simp [compress]
  have hext (y : W →L[ℂ] W) (hy : y ∈ reducedAlgebra M W) : extend W y ∈ M := hmem_iff.1 hy
  have hextN (y : W →L[ℂ] W) (hy : y ∈ reducedAlgebra N W) :
      ∃ a ∈ N, extend W y = a * W.starProjection := by
    obtain ⟨a, ha, h⟩ := hmem_iff'.1 hy
    exact ⟨a, ha, ContinuousLinearMap.ext fun v => h _⟩
  have hcN (a : H →L[ℂ] H) (ha : a ∈ N) : compress W a ∈ reducedAlgebra N W :=
    subset_generated _ ⟨a, ha, rfl⟩
  set p := W.starProjection with hp
  have hcp (a : H →L[ℂ] H) (ha : a ∈ N) : a * p = p * a := mem_commutant_iff.1 hWN a ha
  obtain ⟨t, ht, hpt⟩ := hpos p hWM hW
  rw [hps, hpp] at hpt
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  -- the expectation of the projection is a scalar
  have hEp : E p = (t : ℂ) • (1 : H →L[ℂ] H) := by
    obtain ⟨c, hc⟩ := hN (E p) (hmem p hWM) (mem_commutant_iff.2 fun a ha => by
      have h1 := hEbim a ha p hWM 1 (one_mem _)
      have h2 := hEbim 1 (one_mem _) p hWM a ha
      rw [mul_one, mul_one] at h1
      rw [one_mul, one_mul] at h2
      rw [← h1, ← h2, hcp a ha])
    have h3 := hEτ p hWM
    rw [hc, hsmul c 1 (one_mem _), hone, mul_one, hpt] at h3
    rw [hc, h3]
  have hpos' (y : W →L[ℂ] W) (hy : 0 ≤ y) : 0 ≤ extend W y := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at hy ⊢
    have := hy.conj_adjoint W.subtypeL
    rwa [Submodule.adjoint_subtypeL] at this
  have hpos'' (y : H →L[ℂ] H) (hy : 0 ≤ y) : 0 ≤ compress W y := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at hy ⊢
    have := hy.conj_adjoint W.orthogonalProjectionOnto
    rwa [Submodule.adjoint_orthogonalProjectionOnto] at this
  simp only [hpt]
  refine ⟨⟨fun x hx y hy => ?_, fun c x hx => ?_, ?_, fun x hx y hy => ?_, fun x hx hx0 => ?_⟩,
    ⟨reducedAlgebra_mono hle, fun x hx => ?_, fun x hx y hy => ?_, fun c x hx => ?_,
      fun x hx hx0 => ?_, fun a ha x hx b hb => ?_, fun a ha => ?_⟩, fun x hx => ?_⟩ <;> beta_reduce
  · rw [hextadd, hadd _ (hext x hx) _ (hext y hy), mul_add]
  · rw [hextsmul, hsmul c _ (hext x hx), mul_left_comm]
  · rw [hext1, hpt, inv_mul_cancel₀ ht0]
  · rw [extend_mul, hcomm _ (hext x hx) _ (hext y hy), extend_mul]
  · obtain ⟨r, hr, h⟩ := hpos (extend W x) (hext x hx) fun h => hx0 (hinj (h.trans (by
      ext v; simp [extend])))
    refine ⟨t⁻¹ * r, by positivity, ?_⟩
    rw [extend_mul, ← star_extend, h]
    push_cast
    rfl
  · exact (reducedAlgebra N W).toStarSubalgebra.smul_mem (hcN _ (hmem _ (hext x hx))) _
  · rw [hextadd, hEadd _ (hext x hx) _ (hext y hy), hcadd, smul_add]
  · rw [hextsmul, hEsmul c _ (hext x hx), hcsmul, smul_comm]
  · rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ((ContinuousLinearMap.nonneg_iff_isPositive _).1
      (hpos'' _ (hEpos _ (hext x hx) (hpos' x hx0)))).smul_of_nonneg ?_
    rw [← Complex.ofReal_inv]
    exact_mod_cast inv_nonneg.2 ht.le
  · obtain ⟨a', ha', haa⟩ := hextN a ha
    obtain ⟨b', hb', hbb⟩ := hextN b hb
    have h1 : extend W (a * x * b) = a' * extend W x * b' := by
      rw [extend_mul, extend_mul, haa, hbb, mul_assoc a', hpx, hcp b' hb', ← mul_assoc,
        mul_assoc a', hxp]
    refine hinj ?_
    rw [h1, hEbim a' ha' _ (hext x hx) b' hb', hextsmul, hec, extend_mul, extend_mul, hextsmul, hec,
      haa, hbb, mul_smul_comm, smul_mul_assoc]
    congr 1
    calc p * (a' * E (extend W x) * b') * p = p * a' * E (extend W x) * (b' * p) := by
          simp only [mul_assoc]
      _ = a' * (p * p) * E (extend W x) * (p * p * b') := by rw [← hcp a' ha', hcp b' hb', hpp]
      _ = a' * p * (p * E (extend W x) * p) * (p * b') := by simp only [mul_assoc]
      _ = _ := by rw [hcp b' hb']
  · obtain ⟨a', ha', haa⟩ := hextN a ha
    refine hinj ?_
    have h1 := hEbim a' ha' p hWM 1 (one_mem _)
    rw [mul_one, mul_one] at h1
    rw [hextsmul, hec, haa, h1, hEp, mul_smul_comm, mul_one, mul_smul_comm, smul_mul_assoc,
      smul_smul, inv_mul_cancel₀ ht0, one_smul, ← hcp a' ha', mul_assoc, hpp]
  · have h1 := hEbim _ (hmem _ (hext x hx)) p hWM 1 (one_mem _)
    have hm : E (extend W x) ∈ M := hle (hmem _ (hext x hx))
    rw [mul_one, mul_one, hEp, mul_smul_comm, mul_one] at h1
    rw [hextsmul, hec, hsmul _ _ (mul_mem (mul_mem hWM hm) hWM), mul_assoc,
      hcomm _ hWM _ (mul_mem hm hWM), mul_assoc, hpp, ← hEτ _ (mul_mem hm hWM), h1, hsmul _ _ hm,
      hEτ _ (hext x hx), inv_mul_cancel_left₀ ht0]

/-- A projection in the relative commutant can be moved from one side to the other under the
conditional expectation. -/
theorem map_mul_comm (h : IsConditionalExpectation N M τ E) {p x : H →L[ℂ] H} (hp : p ∈ N.commutant)
    (hpM : p ∈ M) (hx : x ∈ M) : E (p * x) = E (x * p) := by
  obtain ⟨⟨hadd, hsmul, -, hcomm, hpos⟩, ⟨hle, hmem, hEadd, hEsmul, -, hEbim, -⟩, hEτ⟩ := h
  have hpx := mul_mem hpM hx
  have hxp := mul_mem hx hpM
  by_contra hne
  have hd : E (p * x) - E (x * p) ∈ N := sub_mem (hmem _ hpx) (hmem _ hxp)
  obtain ⟨r, hr, h0⟩ := hpos _ (hle hd) (sub_ne_zero.2 hne)
  set d := E (p * x) - E (x * p)
  have hds := star_mem hd
  have key (y : H →L[ℂ] H) (hy : y ∈ M) : τ (star d * E y) = τ (star d * y) := by
    have h1 := hEbim _ hds y hy 1 (one_mem _)
    rw [mul_one, mul_one] at h1
    rw [← h1, hEτ _ (mul_mem (hle hds) hy)]
  have h2 : τ (star d * d) = τ (star d * E (p * x)) + -1 * τ (star d * E (x * p)) := by
    rw [← hsmul (-1) _ (mul_mem (hle hds) (hle (hmem _ hxp))),
      ← hadd _ (mul_mem (hle hds) (hle (hmem _ hpx))) _ ?_]
    · congr 1
      rw [neg_one_smul, ← sub_eq_add_neg, ← mul_sub]
    · exact M.toStarSubalgebra.smul_mem (mul_mem (hle hds) (hle (hmem _ hxp))) _
  rw [key _ hpx, key _ hxp, ← mul_assoc (star d), ← mul_assoc (star d),
    hcomm _ (mul_mem (hle hds) hx) _ hpM, ← mul_assoc p, mem_commutant_iff.1 hp _ hds,
    neg_one_mul, add_neg_cancel] at h2
  exact hr.ne' (Complex.ofReal_eq_zero.1 (h0.symm.trans h2))

omit [CompleteSpace H] in
theorem compress_mul_compress (x y : H →L[ℂ] H) :
    compress W x * compress W y = compress W (x * W.starProjection * y) := by
  refine extend_injective ?_
  rw [extend_mul, extend_compress, extend_compress, extend_compress]
  have h := starProjection_mul_self (W := W)
  calc _ = W.starProjection * x * (W.starProjection * W.starProjection) * y * W.starProjection := by
        simp only [mul_assoc]
    _ = _ := by rw [h]; simp only [mul_assoc]

/-- **The index of a reduced subfactor.** Let `b` be a finite basis of `M` over the factor `N` and
`p ≠ 0` a projection in the relative commutant, with trace `t`. Then the operators `√t p b p` form a
basis of `pMp` over `pN`. If the sum of the operators `b p b⋆` is the scalar `s`, then the reduced
subfactor has the index `t s`. -/
theorem isQuasiBasis (h : IsConditionalExpectation N M τ E)
    (hWN : W.starProjection ∈ N.commutant) (hWM : W.starProjection ∈ M)
    (hW : W.starProjection ≠ 0) {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) :
    ∃ t : ℝ, 0 < t ∧ τ W.starProjection = t ∧
      IsQuasiBasis (reducedAlgebra M W)
        (fun y => (τ W.starProjection)⁻¹ • compress W (E (extend W y)))
        (fun i => (√t : ℂ) • compress W (b i)) ∧
      ∀ s : ℂ, ∑ i, b i * W.starProjection * star (b i) = s • (1 : H →L[ℂ] H) →
        ∑ i, (√t : ℂ) • compress W (b i) * star ((√t : ℂ) • compress W (b i)) =
          (t * s) • (1 : W →L[ℂ] W) := by
  have hc (x : H →L[ℂ] H) (hx : x ∈ M) := map_mul_comm h hWN hWM hx
  obtain ⟨⟨-, -, -, -, hpos⟩, ⟨-, hmem, -, hEsmul, -, -, -⟩, -⟩ := h
  have hmem_iff {y : W →L[ℂ] W} := mem_iff_of_mem (M := M) hWM (y := y)
  have hpp := starProjection_mul_self (W := W)
  have hps : star W.starProjection = W.starProjection :=
    isStarProjection_starProjection.isSelfAdjoint.star_eq
  obtain ⟨t, ht, hpt⟩ := hpos _ hWM hW
  rw [hps, hpp] at hpt
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have htt : (√t : ℂ) * (√t : ℂ) = t := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
  have hsum (z : ι → H →L[ℂ] H) : ∑ i, compress W (z i) = compress W (∑ i, z i) :=
    (map_sum (AddMonoidHom.mk' (compress W) fun x y => by ext v; simp [compress]) z _).symm
  have hcsmul (c : ℂ) (x : H →L[ℂ] H) : compress W (c • x) = c • compress W x := by
    ext v; simp [compress]
  have hstar (i : ι) : star ((√t : ℂ) • compress W (b i)) = (√t : ℂ) • compress W (star (b i)) := by
    rw [star_smul, star_compress, Complex.star_def, Complex.conj_ofReal]
  have hsm (c d : ℂ) (x y : W →L[ℂ] W) : c • x * d • y = (c * d) • (x * y) := by
    ext v; simp [smul_smul, mul_comm]
  refine ⟨t, ht, hpt, ⟨fun i => ?_, fun y hy => ?_⟩, fun s hs => ?_⟩
  · exact (reducedAlgebra M W).toStarSubalgebra.smul_mem (subset_generated _ ⟨_, hb.1 i, rfl⟩) _
  · have hX := hmem_iff.1 hy
    have key (i : ι) : (√t : ℂ) • compress W (b i) * ((τ W.starProjection)⁻¹ • compress W
        (E (extend W (star ((√t : ℂ) • compress W (b i)) * y)))) =
          compress W (b i * E (star (b i) * extend W y)) := by
      have hbX := mul_mem (star_mem (hb.1 i)) hX
      have h1 : extend W (star ((√t : ℂ) • compress W (b i)) * y) =
          (√t : ℂ) • (W.starProjection * (star (b i) * extend W y)) := by
        rw [hstar, ← hcsmul, extend_mul, extend_compress, mul_assoc, starProjection_mul_extend,
          mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [h1, hEsmul _ _ (mul_mem hWM hbX), hc _ hbX, mul_assoc, extend_mul_starProjection, hpt,
        hcsmul, smul_smul, hsm, compress_mul_compress, ← mul_assoc, mul_right_comm, htt,
        mul_inv_cancel₀ ht0, one_smul]
      refine extend_injective ?_
      have hE := mem_commutant_iff.1 hWN _ (hmem _ hbX)
      rw [extend_compress, extend_compress, mul_assoc (b i), ← hE, ← mul_assoc (b i),
        ← mul_assoc W.starProjection, mul_assoc _ W.starProjection W.starProjection, hpp]
    simp only [key]
    rw [hsum, hb.2 _ hX, compress_extend]
  · have key (i : ι) : (√t : ℂ) • compress W (b i) * star ((√t : ℂ) • compress W (b i)) =
        (t : ℂ) • compress W (b i * W.starProjection * star (b i)) := by
      rw [hstar, hsm, htt, compress_mul_compress]
    simp only [key]
    rw [← Finset.smul_sum, hsum, hs, hcsmul, smul_smul]
    congr 1
    ext v
    simp [compress]

end Expectation

end Published2.ReducedSubfactorSanity
