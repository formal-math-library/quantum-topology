/-
Tests for the dimension of a module over a ring with a trace.
-/
import Canon.Published.Subfactor.ModuleDimension
import Canon.LinearAlgebra.Trace.Noncommutative
import Canon.Lemmas.Links.Subfactor.ModuleDimension
import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Subfactor.Witnesses.GroupVonNeumann

/-!
# Tests for the dimension of a module over a ring with a trace

* The dimension of a free module is its rank times the trace of `1`. The dimension is additive on
  direct sums and depends only on the isomorphism class of the module.
* The left ideal of an idempotent `e` has dimension `τ e`. So the dimension need not be an integer:
  a column of `2 × 2` matrices has dimension `1 / 2` for the normalised trace.
* For an inclusion `N ≤ M` of von Neumann algebras, where `N` is a factor with a trace, the
  dimension of `M` over `N` is the Jones index. The permutations of `ℕ` give a factor of type II₁
  with modules of every dimension `n`.
-/

namespace Published.Subfactor

namespace ModuleDimensionSanity

section Ring

variable {N A V W : Type*} [Ring N] [AddCommGroup A] (τ : N →+ A)
  (hτ : ∀ a b, τ (a * b) = τ (b * a))
  [AddCommGroup V] [Module N V] [Module.Finite N V] [Module.Projective N V]
  [AddCommGroup W] [Module N W] [Module.Finite N W] [Module.Projective N W]

/-- Property. The dimension is the sum of the traces of the diagonal entries of every idempotent
matrix `p` over `N` such that the module is isomorphic to the range of `x ↦ x p`. -/
theorem moduleDimension_eq_of_idempotent {n : ℕ} (p : Matrix (Fin n) (Fin n) N) (hp : p * p = p)
    (e : V ≃ₗ[N] LinearMap.range p.vecMulLinear) : moduleDimension τ hτ V = ∑ i, τ (p i i) := by
  have h (v : V) : p.vecMulLinear (e v) = e v := by
    obtain ⟨c, hc⟩ := (e v).2
    rw [← hc, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hp]
  rw [moduleDimension_eq_sum τ hτ (fun i => e.symm (p.vecMulLinear.rangeRestrict (Pi.single i 1)))
    (fun i => LinearMap.proj i ∘ₗ (LinearMap.range p.vecMulLinear).subtype ∘ₗ e.toLinearMap)]
  · simp
  · intro v
    apply e.injective
    rw [map_sum]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, map_smul, LinearEquiv.apply_symm_apply,
      Submodule.subtype_apply, LinearEquiv.coe_coe]
    rw [← (Submodule.subtype_injective _).eq_iff, map_sum]
    simp only [map_smul, Submodule.subtype_apply, LinearMap.codRestrict_apply]
    simp_rw [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    exact h v

/-- Property. The rank element of `V` is the trace of the identity in the quotient of `N` by the
additive commutators. If `t` is the map that a trace `τ` induces on this quotient, the dimension is
the value of `t` at the rank element. -/
theorem moduleDimension_eq_hattoriStallingsTrace (t : Ring.CommutatorQuotient N →+ A)
    (ht : ∀ a, t (QuotientAddGroup.mk a) = τ a) :
    moduleDimension τ hτ V = t (LinearMap.hattoriStallingsTrace N V LinearMap.id) := by
  simp only [moduleDimension, LinearMap.hattoriStallingsTrace, Module.Basis.hattoriStallingsTrace,
    ht, map_sum, Pi.basisFun_apply, Pi.basisFun_repr]
  rfl

/-- Value. A free module of rank `n` has dimension `n` times the trace of `1`. -/
theorem moduleDimension_pi (ι : Type*) [Fintype ι] :
    moduleDimension τ hτ (ι → N) = Fintype.card ι • τ 1 := by
  classical
  rw [moduleDimension_eq_sum τ hτ (fun i => Pi.single i 1) fun i => LinearMap.proj i]
  · simp
  · intro v
    simp_rw [LinearMap.proj_apply, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

/-- Value. The ring itself has the dimension `τ 1`. -/
theorem moduleDimension_self : moduleDimension τ hτ N = τ 1 := by
  rw [moduleDimension_eq_sum τ hτ (fun _ : Unit => 1) fun _ => LinearMap.id]
  · simp
  · simp

/-- Property. The dimension is `∑ i, τ (φ i (y i))` for every finite dual basis `(y, φ)`, so it does
not depend on a choice. -/
theorem moduleDimension_eq_sum_dualBasis {ι : Type*} [Fintype ι] (y : ι → V) (φ : ι → V →ₗ[N] N)
    (h : ∀ v, ∑ i, φ i v • y i = v) : moduleDimension τ hτ V = ∑ i, τ (φ i (y i)) :=
  moduleDimension_eq_sum τ hτ y φ h

/-- Property. Isomorphic modules have the same dimension. -/
theorem moduleDimension_congr (e : V ≃ₗ[N] W) :
    moduleDimension τ hτ V = moduleDimension τ hτ W := by
  obtain ⟨n, y, φ, h⟩ := exists_dualBasis N V
  rw [moduleDimension_eq_sum τ hτ y φ h, moduleDimension_eq_sum τ hτ (fun i => e (y i))
    fun i => φ i ∘ₗ e.symm.toLinearMap]
  · simp
  · intro w
    simp_rw [LinearMap.comp_apply, ← map_smul, ← map_sum, LinearEquiv.coe_coe, h]
    exact e.apply_symm_apply w

/-- Property. The dimension is additive on direct sums. -/
theorem moduleDimension_prod :
    moduleDimension τ hτ (V × W) = moduleDimension τ hτ V + moduleDimension τ hτ W := by
  obtain ⟨n, y, φ, h⟩ := exists_dualBasis N V
  obtain ⟨m, z, ψ, k⟩ := exists_dualBasis N W
  rw [moduleDimension_eq_sum τ hτ y φ h, moduleDimension_eq_sum τ hτ z ψ k,
    moduleDimension_eq_sum τ hτ (Sum.elim (fun i => (y i, 0)) fun j => ((0, z j) : V × W))
      (Sum.elim (fun i => φ i ∘ₗ LinearMap.fst N V W) fun j => ψ j ∘ₗ LinearMap.snd N V W)]
  · simp
  · rintro ⟨v, w⟩
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, h, k]

/-- The left ideal of an idempotent is a projective module. -/
theorem projective_span {e : N} (he : e * e = e) : Module.Projective N (Submodule.span N {e}) := by
  refine Module.Projective.of_split (Submodule.subtype _)
    (LinearMap.toSpanSingleton N _ ⟨e, Submodule.mem_span_singleton_self e⟩) ?_
  ext ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  simp [mul_assoc, he]

/-- Value. The left ideal of an idempotent `e` has dimension `τ e`. -/
theorem moduleDimension_span {e : N} (he : e * e = e)
    [Module.Projective N (Submodule.span N {e})] :
    moduleDimension τ hτ (Submodule.span N {e}) = τ e := by
  rw [moduleDimension_eq_sum τ hτ
    (fun _ : Unit => (⟨e, Submodule.mem_span_singleton_self e⟩ : Submodule.span N {e}))
    fun _ => Submodule.subtype _]
  · simp
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [mul_assoc, he]

end Ring

/-- Example. The `2 × 2` matrices with vanishing second column have dimension `1 / 2` over the ring
of `2 × 2` matrices for the normalised trace, so they are not a free module. -/
theorem moduleDimension_column {e : Matrix (Fin 2) (Fin 2) ℚ} (he : e = !![1, 0; 0, 0])
    (τ : Matrix (Fin 2) (Fin 2) ℚ →+ ℚ) (h : ∀ a, τ a = a.trace / 2)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    [Module.Projective (Matrix (Fin 2) (Fin 2) ℚ) (Submodule.span (Matrix (Fin 2) (Fin 2) ℚ) {e})] :
    moduleDimension τ hτ (Submodule.span (Matrix (Fin 2) (Fin 2) ℚ) {e}) = 1 / 2 := by
  rw [moduleDimension_span τ hτ (by ext i j; fin_cases i <;> fin_cases j <;> simp [he]), h, he]
  simp [Matrix.trace]

section VonNeumann

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The restriction of a trace of a von Neumann algebra to its elements. -/
noncomputable def traceHom (hτ : N.IsTrace τ) : N.toStarSubalgebra →+ ℂ :=
  AddMonoidHom.mk' (fun a => τ a) fun a b => hτ.map_add a.2 b.2

/-- A trace of a von Neumann algebra is a trace in the sense of rings. -/
theorem traceHom_mul_comm (hτ : N.IsTrace τ) (a b : N.toStarSubalgebra) :
    traceHom hτ (a * b) = traceHom hτ (b * a) :=
  hτ.mul_comm a.2 b.2

/-- Left multiplication makes a von Neumann algebra a module over a smaller one. -/
noncomputable abbrev leftModule (hNM : N ≤ M) : Module N.toStarSubalgebra M.toStarSubalgebra :=
  Module.compHom _ (StarSubalgebra.inclusion (S₁ := N.toStarSubalgebra) (S₂ := M.toStarSubalgebra)
    fun _ hx => hNM hx).toAlgHom.toRingHom

/-- Property. Let `N ≤ M` be von Neumann algebras, where `N` is a factor with a trace
and `M` is a finitely generated projective left module over `N`. The dimension of this module is the
Jones index of `N` in `M`. -/
theorem jonesIndex_eq_moduleDimension (hNM : N ≤ M) (hN : N.IsFactorB) (hτ : N.IsTrace τ) :
    letI := leftModule hNM
    ∀ [Module.Finite N.toStarSubalgebra M.toStarSubalgebra]
      [Module.Projective N.toStarSubalgebra M.toStarSubalgebra],
      jonesIndex N M = ENNReal.ofReal
        (moduleDimension (traceHom hτ) (traceHom_mul_comm hτ) M.toStarSubalgebra).re := by
  let := leftModule hNM
  intro _ _
  classical
  obtain ⟨n, y, φ, h⟩ := exists_dualBasis N.toStarSubalgebra M.toStarSubalgebra
  have hsmul (a : N.toStarSubalgebra) (x : M.toStarSubalgebra) :
      ((a • x : M.toStarSubalgebra) : H →L[ℂ] H) = a * x := rfl
  obtain ⟨f, hf⟩ : ∃ f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H,
      ∀ i (x : M.toStarSubalgebra), f i x = φ i x :=
    ⟨fun i x => if hx : x ∈ M then φ i ⟨x, hx⟩ else 0, fun i x => dif_pos x.2⟩
  have hb : IsDualBasis N M (fun i => y i) f := by
    refine ⟨fun i => (y i).2, fun i x hx => ?_, fun i x hx z hz => ?_, fun i a ha x hx => ?_,
      fun x hx => ?_⟩
    · exact hf i ⟨x, hx⟩ ▸ (φ i ⟨x, hx⟩).2
    · rw [hf i ⟨x, hx⟩, hf i ⟨z, hz⟩]
      exact (hf i (⟨x, hx⟩ + ⟨z, hz⟩)).trans (congrArg Subtype.val (map_add (φ i) _ _))
    · rw [hf i ⟨x, hx⟩]
      let a' : N.toStarSubalgebra := ⟨a, ha⟩
      exact (hf i (a' • ⟨x, hx⟩)).trans (congrArg Subtype.val (map_smul (φ i) a' ⟨x, hx⟩))
    · simpa [hsmul, ← hf] using congrArg Subtype.val (h ⟨x, hx⟩)
  have hsum : moduleDimension (traceHom hτ) (traceHom_mul_comm hτ) M.toStarSubalgebra =
      ∑ i, τ (f i (y i)) := by
    rw [moduleDimension_eq_sum _ _ y φ h]
    exact Finset.sum_congr rfl fun i _ => congrArg τ (hf i (y i)).symm
  rw [hsum]
  refine le_antisymm (iInf_le_of_le n <| iInf_le_of_le _ <| iInf_le_of_le _ <| iInf_le_of_le τ <|
    iInf_le_of_le hb <| iInf_le_of_le hτ le_rfl) ?_
  refine le_iInf fun m => le_iInf fun c => le_iInf fun g => le_iInf fun τ' =>
    le_iInf fun hcg => le_iInf fun hτ' => ?_
  rw [IsDualBasis.sum_trace_eq hNM hb hcg hτ]
  refine le_of_eq (congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_)))
  exact (IsTrace.eq_of_isFactor hN hτ hτ' (hcg.2.1 j _ (hcg.1 j))).symm

/-- Example. Over a factor of type II₁ with normalised trace the free module of rank `n` has
dimension `n`; such a factor is the group von Neumann algebra of the permutations of `ℕ`. -/
theorem exists_factor_moduleDimension (n : ℕ) :
    ∃ (N : VonNeumannAlgebra (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)))
      (τ : N.toStarSubalgebra →+ ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a)), N.IsIIOneFactor ∧
        moduleDimension τ hτ (Fin n → N.toStarSubalgebra) = n := by
  have h := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  obtain ⟨τ, hτ⟩ := h.2.2
  refine ⟨_, traceHom hτ, traceHom_mul_comm hτ, h, ?_⟩
  rw [moduleDimension_pi, Fintype.card_fin, nsmul_eq_mul]
  exact (congrArg _ hτ.map_one).trans (mul_one _)

end VonNeumann

end ModuleDimensionSanity

end Published.Subfactor
