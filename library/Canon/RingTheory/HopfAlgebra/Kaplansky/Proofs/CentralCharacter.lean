/-
Divisibility for characters which are central in the dual.
-/
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.DualIntegral
import Canon.RingTheory.HopfAlgebra.Kaplansky.Proofs

/-!
# Characters central in the dual

This is a special case of Kaplansky's sixth conjecture, due to Zhu and to Schneider; the
conjecture itself is not proved here. If the character `χ` of a block of a semisimple Hopf algebra
`H` is central in `H*`, the dimension of the block divides `dim H`. The element
`u = ∑ χ(T₁) T₂`, for the trace element `T`, is sent by the antipode to `dim H / dim V` times the
central idempotent of the block; it lies in a ring which is finite over `ℤ`, spanned by the
characters of `H*` with coefficients the eigenvalues of `χ`, so it is integral.
-/

namespace ConjectureProofs.Kaplansky

open Coalgebra HopfAlgebra TensorProduct Module SplitAlgebra

universe u v

attribute [local instance high] Module.Free.of_divisionRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type v} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} [∀ i, NeZero (d i)]

/-- The evaluation at the trace element is a trace form on the dual whose values at idempotents
are integers. -/
theorem traceElement_traceForm :
    (∀ f g : Hopf.Dual k H, (f * g) (Hopf.traceElement k H) = (g * f) (Hopf.traceElement k H)) ∧
      ∀ f : Hopf.Dual k H, IsIdempotentElem f → ∃ N : ℤ, f (Hopf.traceElement k H) = (N : k) := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  let E : Hopf.Dual k H → Module.End k H := fun f => Hopf.evalLeft (Hopf.Dual.linearEquiv k H f)
  have hT : ∀ f : Hopf.Dual k H, f (Hopf.traceElement k H) = LinearMap.trace k H (E f) :=
    fun f => by
      rw [← Hopf.Dual.linearEquiv_apply, Hopf.apply_traceElement,
        Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
  have hE : ∀ f g : Hopf.Dual k H, E (f * g) = E g * E f := fun f g => by
    rw [Module.End.mul_eq_comp, Hopf.evalLeft_comp_evalLeft]
    refine congrArg Hopf.evalLeft (LinearMap.ext fun y => ?_)
    rw [LinearMap.comp_apply, Hopf.evalLeft_eq_sum _ _ _ _ (ℛ k y).eq, map_sum,
      Hopf.Dual.linearEquiv_apply, Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k y).eq.symm]
    simp
  refine ⟨fun f g => by rw [hT, hT, hE, hE, LinearMap.trace_mul_comm], fun f hf => ?_⟩
  rw [hT]
  exact exists_intCast_trace (show IsIdempotentElem (E f) by
    rw [IsIdempotentElem, ← hE, hf.eq])

/-- The element `∑ χ(T₁) T₂` of a central trace form `χ` on a split semisimple algebra with an
integral expansion, for the trace element `T`, is integral over `ℤ`. -/
theorem isIntegral_evalLeft_traceElement (e : H ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)
    (i : ι) (hcen : ∀ f : Hopf.Dual k H, (Hopf.Dual.linearEquiv k H).symm (blockTrace e i) * f =
      f * (Hopf.Dual.linearEquiv k H).symm (blockTrace e i)) :
    IsIntegral ℤ (Hopf.evalLeft (blockTrace e i) (Hopf.traceElement k H)) := by
  classical
  have : Nontrivial H :=
    nontrivial_of_ne 1 0 fun h => by simpa using congrArg (Coalgebra.counit (R := k)) h
  have hdim : finrank k (Hopf.Dual k H) = finrank k H := by
    rw [(Hopf.Dual.linearEquiv k H).finrank_eq, Subspace.dual_finrank_eq]
  have : IsSemisimpleRing (Hopf.Dual k H) := Hopf.isSemisimpleRing_of_involutive
    (Hopf.Dual.isInvolutory (Hopf.isInvolutory_of_isSemisimpleRing k H))
    (by rw [hdim]; exact Nat.cast_ne_zero.2 finrank_pos.ne')
  obtain ⟨m, d', hd', ⟨e'⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (Hopf.Dual k H)
  let χ : ι → Hopf.Dual k H := fun l => (Hopf.Dual.linearEquiv k H).symm (blockTrace e l)
  -- the character is integral in the dual
  let M : Submodule ℤ (Hopf.Dual k H) := Submodule.span ℤ (Set.range χ)
  have hsum : ∀ p : Module.Dual k H, (∀ x y, p (x * y) = p (y * x)) →
      (∀ l, ∃ N : ℤ, p (blockUnit e l) = (N : k)) →
        (Hopf.Dual.linearEquiv k H).symm p ∈ M := by
    intro p hp hint
    rw [eq_sum_smul_blockTrace e hp, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    obtain ⟨N, hN⟩ := hint l
    rw [hN, map_smul, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ N (Submodule.subset_span ⟨l, rfl⟩)
  have hone : (1 : Hopf.Dual k H) ∈ M := by
    have h := hsum (counit (R := k) (A := H)) (fun x y => by simp [mul_comm])
      (exists_intCast_counit e)
    convert h using 1
    exact Hopf.Dual.ext fun x => by simp
  have hmul : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact M.add_mem hu hv
    | smul n u _ hu => rw [smul_mul_assoc]; exact M.smul_mem n hu
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | zero => simp
      | add v w _ _ hv hw => rw [mul_add]; exact M.add_mem hv hw
      | smul n v _ hv => rw [mul_smul_comm]; exact M.smul_mem n hv
      | mem v hv =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨b, rfl⟩ := hv
        exact hsum _ (Hopf.traceForm_convMul (blockTrace_mul_comm e a) (blockTrace_mul_comm e b))
          (fun l => exists_intCast_convMul e a b l)
  have hχ : IsIntegral ℤ (χ i) := by
    refine IsIntegral.of_mem_of_fg (M.toSubalgebra hone hmul) ?_ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.toSubalgebra_toSubmodule]
    exact Submodule.fg_span (Set.finite_range χ)
  let a : Fin m → k := fun j => blockHom e' j (χ i) 0 0
  have hblock : ∀ j, blockHom e' j (χ i) = algebraMap k _ (a j) := fun j => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact blockHom_eq_scalar e' hcen j
  have ha : ∀ j, IsIntegral ℤ (a j) := fun j => by
    have h := hχ.map (blockHom e' j).toRingHom.toIntAlgHom
    have hinj : Function.Injective
        (algebraMap k (Matrix (Fin (d' j)) (Fin (d' j)) k)) := RingHom.injective _
    refine (isIntegral_algebraMap_iff hinj).1 ?_
    rw [← hblock]
    exact h
  -- the characters of the dual as elements of `H`
  choose b hb using fun j => Hopf.Dual.exists_eq_eval k H (blockTrace e' j)
  have hbf : ∀ j (f : Hopf.Dual k H), f (b j) = blockTrace e' j f := fun j f => by
    rw [hb j, Hopf.Dual.eval_apply]
  let O : Subalgebra ℤ k := Algebra.adjoin ℤ (Set.range a)
  let M' : Submodule O H := Submodule.span O (Set.range b)
  have hsum' : ∀ (z : H) (p : Module.Dual k (Hopf.Dual k H)), (∀ f, p f = f z) →
      (∀ f g : Hopf.Dual k H, p (f * g) = p (g * f)) →
      (∀ l, ∃ N : ℤ, p (blockUnit e' l) = (N : k)) → z ∈ M' := by
    intro z p hpz hp hint
    choose N hN using hint
    have hz : z = ∑ l, (N l) • b l := by
      refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
      have h := LinearMap.congr_fun (eq_sum_smul_blockTrace e' hp)
        ((Hopf.Dual.linearEquiv k H).symm φ)
      rw [hpz, LinearMap.sum_apply] at h
      rw [map_sum]
      refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [map_zsmul, zsmul_eq_mul, LinearMap.smul_apply, smul_eq_mul, hN, ← hbf]
      rfl
    rw [hz]
    exact Submodule.sum_mem _ fun l _ => zsmul_mem
      (Submodule.subset_span (s := Set.range b) ⟨l, rfl⟩) _
  have hone' : (1 : H) ∈ M' := by
    refine hsum' 1 (Coalgebra.counit (R := k) (A := Hopf.Dual k H)) (fun f => rfl)
      (fun f g => ?_) (exists_intCast_counit e')
    rw [Bialgebra.counit_mul, Bialgebra.counit_mul, mul_comm]
  have hmul' : ∀ x y, x ∈ M' → y ∈ M' → x * y ∈ M' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact M'.add_mem hu hv
    | smul n u _ hu => rw [smul_mul_assoc]; exact M'.smul_mem n hu
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | zero => simp
      | add v w _ _ hv hw => rw [mul_add]; exact M'.add_mem hv hw
      | smul n v _ hv => rw [mul_smul_comm]; exact M'.smul_mem n hv
      | mem v hv =>
        obtain ⟨p, rfl⟩ := hu
        obtain ⟨q, rfl⟩ := hv
        refine hsum' _ _ (fun f => ?_)
          (Hopf.traceForm_convMul (blockTrace_mul_comm e' p) (blockTrace_mul_comm e' q))
          (fun l => exists_intCast_convMul e' p q l)
        rw [← Hopf.Dual.dualDistrib_comul_tmul k H f (b p) (b q), LinearMap.convMul_apply,
          hb p, hb q, Hopf.Dual.mul'_map_eval]
        rfl
  -- the expansion
  choose N hN using fun j => traceElement_traceForm.2 _ (isIdempotentElem_blockUnit e' j)
  have hu : Hopf.evalLeft (blockTrace e i) (Hopf.traceElement k H) =
      ∑ j, ((N j : k) * a j) • b j := by
    refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
    let f : Hopf.Dual k H := (Hopf.Dual.linearEquiv k H).symm φ
    have h1 : φ (Hopf.evalLeft (blockTrace e i) (Hopf.traceElement k H)) =
        (χ i * f) (Hopf.traceElement k H) := by
      rw [Hopf.evalLeft_eq_sum _ _ _ _ (ℛ k _).eq, map_sum,
        Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k _).eq.symm]
      simp [χ, f]
    have h2 := LinearMap.congr_fun (eq_sum_smul_blockTrace e'
      (p := Hopf.Dual.eval k H (Hopf.traceElement k H))
      (fun f g => traceElement_traceForm.1 f g)) (χ i * f)
    simp only [Hopf.Dual.eval_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hN] at h2
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : blockTrace e' j (χ i * f) = a j * blockTrace e' j f := by
      rw [blockTrace_apply, blockTrace_apply, map_mul, hblock, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h3, ← hbf, map_smul, smul_eq_mul, mul_assoc]
    rfl
  have hmem : Hopf.evalLeft (blockTrace e i) (Hopf.traceElement k H) ∈ M' := by
    rw [hu]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hj : (N j : k) * a j ∈ O :=
      mul_mem (intCast_mem O (N j)) (Algebra.subset_adjoin (Set.mem_range_self j))
    exact M'.smul_mem (⟨_, hj⟩ : O) (Submodule.subset_span ⟨j, rfl⟩)
  have hO : IsIntegral O (Hopf.evalLeft (blockTrace e i) (Hopf.traceElement k H)) := by
    refine IsIntegral.of_mem_of_fg (M'.toSubalgebra hone' hmul') ?_ _ hmem
    rw [Submodule.toSubalgebra_toSubmodule]
    exact Submodule.fg_span (Set.finite_range b)
  have : Algebra.IsIntegral ℤ O :=
    ⟨fun x => (isIntegral_algHom_iff O.val Subtype.val_injective).1
      (Algebra.adjoin_le (S := integralClosure ℤ k) (by rintro _ ⟨j, rfl⟩; exact ha j) x.2)⟩
  exact isIntegral_trans _ hO

omit [Fintype ι] in
/-- The element `∑ χ(T₁) S(T₂)` of a block, for the trace element `T`, is `dim H / dim V` on the
block. -/
theorem blockHom_antipode_evalLeft_traceElement
    (e : H ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) (i : ι) :
    blockHom e i (antipode k (Hopf.evalLeft (blockTrace e i) (Hopf.traceElement k H))) =
      algebraMap k _ ((finrank k H : k) / (d i : k)) := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  obtain ⟨Λ, hΛ, hΛ', h1⟩ :=
    Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  replace hΛ : Hopf.IsLeftIntegral k Λ := hΛ
  replace hΛ' : Hopf.IsRightIntegral k Λ := hΛ'
  replace h1 : counit (R := k) Λ = 1 := h1
  have hT : Hopf.traceElement k H = (finrank k H : k) • Λ := by
    have h : Hopf.IsLeftIntegral k (Hopf.traceElement k H) := Hopf.mul_traceElement_of_field
    rw [h.eq_smul_of_counit_eq_one hΛ' h1, Hopf.counit_traceElement_of_involutive hS]
  let u := (antipode k).lTensor H (comul (R := k) Λ)
  have hu1 : ∀ h : H, (h ⊗ₜ[k] (1 : H)) * u = u * ((1 : H) ⊗ₜ[k] h) :=
    Hopf.tmul_one_mul_lTensor_antipode_comul hΛ
  have hSΛ : antipode k Λ = Λ := by
    refine Hopf.IsLeftIntegral.eq_of_counit_eq_one (fun x => ?_) hΛ'
      (by rw [counit_antipode, h1]) h1
    have h := congrArg (antipode k) (hΛ' (antipode k x))
    rw [antipode_mul_antidistrib, hS x, map_smul, counit_antipode] at h
    exact h
  have hsym : TensorProduct.comm k H H u = u := by
    have h := Hopf.comul_antipode_eq_sum (R := k) _ _ _ (ℛ k Λ).eq.symm
    rw [hSΛ] at h
    conv_rhs => rw [show u = (antipode k).lTensor H (comul (R := k) Λ) from rfl, h]
    simp only [u, map_sum, LinearMap.lTensor_tmul, hS _]
    rw [← (ℛ k Λ).eq]
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
  have hu2 : ∀ h : H, ((1 : H) ⊗ₜ[k] h) * u = u * (h ⊗ₜ[k] (1 : H)) := fun h => by
    have h2 := congrArg (Algebra.TensorProduct.comm k H H) (hu1 h)
    rw [map_mul, map_mul, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul] at h2
    have hsym' : Algebra.TensorProduct.comm k H H u = u := hsym
    rwa [hsym'] at h2
  let L : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ (blockTrace e i).rTensor H
  have hL1 : ∀ h w, L ((h ⊗ₜ[k] (1 : H)) * w) = L (w * (h ⊗ₜ[k] (1 : H))) := fun h w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
    | tmul x y => simp [L, blockTrace_mul_comm e i h x]
  have hL2 : ∀ h w, L (w * ((1 : H) ⊗ₜ[k] h)) = L w * h ∧
      L (((1 : H) ⊗ₜ[k] h) * w) = h * L w := fun h w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, add_mul, map_add, hx.1, hy.1, hx.2, hy.2, and_self]
    | tmul x y => simp [L]
  let y := L u
  have hy : ∀ h, y * h = h * y := fun h => by
    rw [← (hL2 h u).1, ← hu1, hL1, ← hu2, (hL2 h u).2]
  have htr : ∀ l, blockTrace e l y = if i = l then 1 else 0 := fun l => by
    rw [← Hopf.convMul_blockTrace_antipode_apply e hΛ h1 i l, LinearMap.convMul_apply]
    simp only [y, u, L]
    generalize comul (R := k) Λ = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, hx, hz]
    | tmul x z => simp
  have hSy : antipode k (Hopf.evalLeft (blockTrace e i) (Hopf.traceElement k H)) =
      (finrank k H : k) • y := by
    rw [hT, map_smul, map_smul, Hopf.evalLeft_apply]
    refine congrArg ((finrank k H : k) • ·) ?_
    simp only [y, u, L]
    generalize comul (R := k) Λ = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, hx, hz]
    | tmul x z => simp
  have h := htr i
  rw [if_pos rfl, blockTrace_apply, blockHom_eq_scalar e hy i, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
  rw [hSy, map_smul, blockHom_eq_scalar e hy i, Algebra.algebraMap_eq_smul_one, smul_smul,
    eq_one_div_of_mul_eq_one_left h]
  ring_nf

/-- If the character of a block is central in the dual, the size of the block divides the
dimension. -/
theorem dvd_finrank_of_central (e : H ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) (i : ι)
    (hcen : ∀ f : Hopf.Dual k H, (Hopf.Dual.linearEquiv k H).symm (blockTrace e i) * f =
      f * (Hopf.Dual.linearEquiv k H).symm (blockTrace e i)) :
    d i ∣ finrank k H := by
  let φ : H →ₐ[k] (Matrix (Fin (d i)) (Fin (d i)) k)ᵐᵒᵖ :=
    AlgHom.ofLinearMap
      ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ (blockHom e i).toLinearMap ∘ₗ antipode k)
      (by simp) (fun x y => by simp [antipode_mul_antidistrib])
  have h := (isIntegral_evalLeft_traceElement e i hcen).map φ.toRingHom.toIntAlgHom
  have hφ : φ (Hopf.evalLeft (blockTrace e i) (Hopf.traceElement k H)) =
      algebraMap k _ ((finrank k H : k) / (d i : k)) := by
    change MulOpposite.op (blockHom e i (antipode k _)) = _
    rw [blockHom_antipode_evalLeft_traceElement]
    rfl
  refine Hopf.dvd_of_isIntegral_div (k := k) (NeZero.ne (d i)) ?_
  refine (isIntegral_algebraMap_iff
    (B := (Matrix (Fin (d i)) (Fin (d i)) k)ᵐᵒᵖ) (RingHom.injective _)).1 ?_
  rw [← hφ]
  exact h

omit [Fintype ι] [DecidableEq ι] in
/-- **Zhu's case of Kaplansky's sixth conjecture**: a semisimple Hopf algebra all of whose trace
forms are central in the dual is of Frobenius type. This is a special case of
`HopfAlgebra.isOfFrobeniusType_of_isSemisimpleRing`, not a proof of it.

Route: the published proof shows that `dim H / dim V` is integral from the character ring of the
dual; here that ring is `isIntegral_evalLeft_traceElement`. -/
theorem isOfFrobeniusType_of_traceForm_central
    (hcen : ∀ p f : Hopf.Dual k H, (∀ x y, p (x * y) = p (y * x)) → p * f = f * p) :
    Algebra.IsOfFrobeniusType k H := by
  classical
  intro V _ _ _ _ hV
  obtain ⟨m, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  obtain ⟨i, hi⟩ := exists_finrank_eq e V
  rw [hi]
  exact dvd_finrank_of_central e i fun f => hcen _ f fun x y => by
    simpa using blockTrace_mul_comm e i x y

/-- A cocommutative semisimple Hopf algebra is of Frobenius type. -/
theorem isOfFrobeniusType_of_isCocomm [Coalgebra.IsCocomm k H] :
    Algebra.IsOfFrobeniusType k H :=
  isOfFrobeniusType_of_traceForm_central fun p f _ => Hopf.Dual.ext fun x => by
    have h := congrArg (fun z => LinearMap.mul' k k (TensorProduct.map
      (Hopf.Dual.linearEquiv k H p) (Hopf.Dual.linearEquiv k H f) z))
        (Coalgebra.comm_comul (R := k) x)
    rw [← (ℛ k x).eq] at h
    rw [Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k x).eq.symm, Hopf.Dual.mul_apply _ _ _ _ _
      (ℛ k x).eq.symm]
    simpa [mul_comm] using h.symm

end ConjectureProofs.Kaplansky
