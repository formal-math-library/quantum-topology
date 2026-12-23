import Canon.RingTheory.GradedAlgebra.Biangular
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace

noncomputable section

open TensorProduct

namespace BiangularSanity

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L]

/-- Reuse: the trace of a piece is the trace of projective modules `LinearMap.projectiveTrace`
of `Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra`, by definition. -/
theorem pieceTrace_eq_projectiveTrace {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜)
    (α : π) :
    haveI := h.finite α; haveI := h.projective α
    h.pieceTrace α = LinearMap.projectiveTrace K (𝒜 α) :=
  rfl

/-- On a free piece, the trace of a piece is Mathlib's `LinearMap.trace`. -/
theorem pieceTrace_eq_trace {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) (α : π)
    [Module.Free K (𝒜 α)] : h.pieceTrace α = LinearMap.trace K (𝒜 α) :=
  have := h.finite α
  (LinearMap.trace_eq_contract' K (𝒜 α)).symm

/-- The trace of the rank-one operator `x ↦ g x • m` of a piece is `g m`. -/
theorem pieceTrace_dualTensorHom {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) (α : π)
    (g : Module.Dual K (𝒜 α)) (m : 𝒜 α) :
    h.pieceTrace α (dualTensorHom K (𝒜 α) (𝒜 α) (g ⊗ₜ m)) = g m := by
  have := h.finite α
  have := h.projective α
  have key : (dualTensorHomEquiv K (𝒜 α) (𝒜 α)).symm
      (dualTensorHom K (𝒜 α) (𝒜 α) (g ⊗ₜ m)) = g ⊗ₜ m :=
    (dualTensorHomEquiv K (𝒜 α) (𝒜 α)).symm_apply_apply (g ⊗ₜ m)
  simp only [IsGroupGradedAlgebra.pieceTrace, LinearMap.projectiveTrace, LinearMap.comp_apply,
    LinearEquiv.coe_coe, key,
    contractLeft_apply]

/-- On a piece identified with `K` by `e`, the trace of `f` is `e (f (e⁻¹ 1))`. -/
theorem pieceTrace_of_equiv {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) (α : π)
    (e : 𝒜 α ≃ₗ[K] K) (f : Module.End K (𝒜 α)) : h.pieceTrace α f = e (f (e.symm 1)) := by
  have hf : f = dualTensorHom K (𝒜 α) (𝒜 α) (e.toLinearMap ⊗ₜ f (e.symm 1)) := by
    refine LinearMap.ext fun x => ?_
    rw [dualTensorHom_apply, LinearEquiv.coe_coe, ← f.map_smul, ← e.symm.map_smul, smul_eq_mul,
      mul_one, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [hf]
  rw [pieceTrace_dualTensorHom, LinearEquiv.coe_coe]

/-- The trace on a zero piece vanishes. -/
theorem pieceTrace_of_subsingleton {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) (α : π)
    [Subsingleton (𝒜 α)] (f : Module.End K (𝒜 α)) : h.pieceTrace α f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _, map_zero]

/-- Left multiplication by `1` is the identity of every piece. -/
theorem mulLeftOn_one {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) (α : π) :
    h.mulLeftOn α ⟨1, h.one_mem⟩ = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (one_mul (x : L))

/-- A projective `K`-algebra of finite type, graded by the trivial group, is a π-algebra. -/
theorem isGroupGradedAlgebra_top [Module.Projective K L] [Module.Finite K L] :
    IsGroupGradedAlgebra (fun _ : Unit => (⊤ : Submodule K L)) where
  independent := iSupIndep_subsingleton _
  iSup_eq_top := iSup_const
  one_mem := Submodule.mem_top
  mul_mem _ _ _ _ _ _ := Submodule.mem_top
  projective _ := Module.Projective.of_equiv Submodule.topEquiv.symm
  finite _ := Module.Finite.equiv Submodule.topEquiv.symm

/-- An element of the top piece. -/
abbrev top' (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] (m : A) :
    ↥(⊤ : Submodule R A) :=
  ⟨m, Submodule.mem_top⟩

/-- `ℚ × ℚ` acting on `ℚ` through the first projection. -/
abbrev fstAlgebra : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra

attribute [local instance] fstAlgebra

/-- The splitting `x ↦ (x, 0)` of the first projection `ℚ × ℚ → ℚ`. -/
def fstIncl : ℚ →ₗ[ℚ × ℚ] ℚ × ℚ where
  toFun x := (x, 0)
  map_add' x y := by simp only [Prod.mk_add_mk, add_zero]
  map_smul' c x := Prod.ext (show c.1 * x = c.1 * x from rfl)
    (by simp only [RingHom.id_apply, smul_eq_mul, Prod.snd_mul, mul_zero])

local instance : Module.Projective (ℚ × ℚ) ℚ :=
  Module.Projective.of_split fstIncl (Algebra.linearMap (ℚ × ℚ) ℚ)
    (LinearMap.ext fun x => show x = x from rfl)

local instance : Module.Finite (ℚ × ℚ) ℚ :=
  Module.Finite.of_surjective (Algebra.linearMap (ℚ × ℚ) ℚ) fun x => ⟨(x, 0), rfl⟩

/-- Agreement with the trace of projective modules: the trace of the identity of `ℚ` over
`ℚ × ℚ` is its rank idempotent `(1, 0)` (Mathlib's `LinearMap.trace`, zero off free modules,
gives `0`). -/
theorem pieceTrace_id_nonfree :
    (isGroupGradedAlgebra_top (K := ℚ × ℚ) (L := ℚ)).pieceTrace () LinearMap.id = (1, 0) := by
  have hid : (LinearMap.id : Module.End (ℚ × ℚ) ↥(⊤ : Submodule (ℚ × ℚ) ℚ)) =
      dualTensorHom _ _ _ ((fstIncl ∘ₗ (⊤ : Submodule (ℚ × ℚ) ℚ).subtype) ⊗ₜ top' (ℚ × ℚ) 1) := by
    refine LinearMap.ext fun x => ?_
    rw [dualTensorHom_apply]
    exact Subtype.ext (show (x : ℚ) = (x : ℚ) * 1 from (mul_one _).symm)
  rw [hid, pieceTrace_dualTensorHom]
  rfl

/-- The pairing `η (1, 1) = Tr (μ₁ | L₁)` of `ℚ` over `ℚ × ℚ` is `(1, 0)`, not `0`. -/
theorem traceForm_nonfree :
    (isGroupGradedAlgebra_top (K := ℚ × ℚ) (L := ℚ)).traceForm () (top' (ℚ × ℚ) 1)
      (top' (ℚ × ℚ) 1) = (1, 0) := by
  rw [IsGroupGradedAlgebra.traceForm_apply]
  have hmul : ∀ hm, (isGroupGradedAlgebra_top (K := ℚ × ℚ) (L := ℚ)).mulLeftOn 1
      ⟨((top' (ℚ × ℚ) (1 : ℚ) : ℚ)) * (top' (ℚ × ℚ) (1 : ℚ) : ℚ), hm⟩ = LinearMap.id :=
    fun _ => LinearMap.ext fun x => Subtype.ext (show (1 * 1) * (x : ℚ) = x by ring)
  rw [hmul]
  exact pieceTrace_id_nonfree

/-- Non-instance of (7.1.a): over a non-trivial group, `K` concentrated in degree `1` is not
biangular (argued, not stated: it is a π-algebra, `η` is perfect on every piece, and (7.1.a) is
the clause that fails, `Tr (id | L₁) = 1 ≠ 0 = Tr (id | L_g)`; the statement is only the
negation). -/
theorem not_isBiangularAlgebra_concentrated [Nontrivial K] [Nontrivial π] [DecidableEq π] :
    ¬ IsBiangularAlgebra (fun γ : π => if γ = 1 then (⊤ : Submodule K K) else ⊥) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : π)
  have key := h.trace_eq ⟨1, h.toIsGroupGradedAlgebra.one_mem⟩ g
  have : Subsingleton ↥((fun γ : π => if γ = 1 then (⊤ : Submodule K K) else ⊥) g) :=
    ⟨fun x y => Subtype.ext (by
      have hx := x.2
      have hy := y.2
      simp only [if_neg hg, Submodule.mem_bot] at hx hy
      rw [hx, hy])⟩
  let e : ↥((fun γ : π => if γ = 1 then (⊤ : Submodule K K) else ⊥) 1) ≃ₗ[K] K :=
    (LinearEquiv.ofEq _ ⊤ (by simp only [↓reduceIte])).trans Submodule.topEquiv
  rw [pieceTrace_of_subsingleton, mulLeftOn_one, pieceTrace_of_equiv _ 1 e] at key
  simp only [LinearMap.id_coe, id_eq, LinearEquiv.apply_symm_apply, zero_ne_one] at key

/-- Non-instance of (7.1.b): the dual numbers `ℚ[ε]` graded by `ℤ/2` with `ε` in the odd degree
satisfy (7.1.a) (not proved here; the statement is only the negation) but
`η (ε, ε) = Tr (μ_{ε²}) = 0`, so the pairing on the odd piece is degenerate. -/
theorem not_isBiangularAlgebra_dualNumber :
    ¬ IsBiangularAlgebra (fun γ : Multiplicative (ZMod 2) =>
      if γ = 1 then Submodule.span ℚ {(1 : DualNumber ℚ)}
      else Submodule.span ℚ {DualNumber.eps}) := by
  intro h
  have hg : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by rw [Ne, ofAdd_eq_one]; decide
  have hg' : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ ≠ 1 := inv_ne_one.2 hg
  have hε : (DualNumber.eps : DualNumber ℚ) ∈ (fun γ : Multiplicative (ZMod 2) =>
      if γ = 1 then Submodule.span ℚ {(1 : DualNumber ℚ)} else Submodule.span ℚ {DualNumber.eps})
      (Multiplicative.ofAdd 1) := by
    simp only [if_neg hg]
    exact Submodule.mem_span_singleton_self _
  have hzero : h.toIsGroupGradedAlgebra.traceForm (Multiplicative.ofAdd 1) ⟨_, hε⟩ = 0 := by
    refine LinearMap.ext fun b => ?_
    have hb := b.2
    simp only [if_neg hg'] at hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
    rw [IsGroupGradedAlgebra.traceForm_apply, LinearMap.zero_apply]
    convert map_zero (h.toIsGroupGradedAlgebra.pieceTrace 1)
    refine LinearMap.ext fun x => Subtype.ext ?_
    show DualNumber.eps * (b : DualNumber ℚ) * (x : DualNumber ℚ) = 0
    rw [← hc, mul_smul_comm, DualNumber.eps_mul_eps, smul_zero, zero_mul]
  have h0 := (h.isPerfPair (Multiplicative.ofAdd 1)).1.1 (hzero.trans (map_zero _).symm)
  have := congrArg (fun x => TrivSqZeroExt.snd (Subtype.val x)) h0
  simp only [DualNumber.snd_eps, ofAdd_eq_one, one_ne_zero, ↓dreduceIte, ZeroMemClass.coe_zero,
    TrivSqZeroExt.snd_zero] at this

/-- `μ_ℓ` is left multiplication: `μ_{E₁₂} (E₂₁) = E₁₁` (right multiplication gives `E₂₂`). -/
theorem mulLeftOn_matrix :
    ((isGroupGradedAlgebra_top (K := ℚ) (L := Matrix (Fin 2) (Fin 2) ℚ)).mulLeftOn ()
      (top' ℚ !![0, 1; 0, 0]) (top' ℚ !![0, 0; 1, 0]) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1, 0; 0, 0] := by
  show !![(0 : ℚ), 1; 0, 0] * !![0, 0; 1, 0] = !![1, 0; 0, 0]
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, zero_smul, Matrix.tail_cons, one_smul, Matrix.empty_vecMul, add_zero,
    zero_add, Matrix.empty_mul, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
    Matrix.vecCons_inj, and_true, true_and]
  funext i
  fin_cases i <;> rfl

/-- The bracket multiplies in the order `p p' q q'`:
`[E₁₂ ⊗ E₁₁, E₂₁ ⊗ E₁₁] = E₁₂ E₂₁ E₁₁ E₁₁ = E₁₁` (the order `p q p' q'` gives `0`). -/
theorem canonicalBracket_matrix :
    GroupGrading.canonicalBracket (fun _ : Unit => (⊤ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
      () () (top' ℚ !![0, 1; 0, 0] ⊗ₜ top' ℚ !![1, 0; 0, 0])
      (top' ℚ !![0, 0; 1, 0] ⊗ₜ top' ℚ !![1, 0; 0, 0]) = !![1, 0; 0, 0] := by
  simp only [GroupGrading.canonicalBracket, PUnit.inv_eq, LinearMap.compl₁₂_apply, map_tmul,
    Submodule.subtype_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.vecMul_cons, Matrix.head_cons, zero_smul, Matrix.tail_cons, one_smul,
    Matrix.empty_vecMul, add_zero, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
    LinearMap.mul'_apply, smul_zero, Matrix.zero_vecMul, EmbeddingLike.apply_eq_iff_eq,
    Matrix.vecCons_inj, and_true, true_and]
  funext i
  fin_cases i <;> rfl

/-- The coordinates of the standard basis of `M₂(ℚ)` are the entries. -/
theorem matrix_stdBasis_repr (X : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) :
    (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).repr X (i, j) = X i j := by
  simp only [Matrix.stdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Matrix.coe_ofLinearEquiv_symm, Module.Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    Equiv.sigmaEquivProd_symm_apply, Pi.basis_repr, Pi.basisFun_repr, Matrix.of_symm_apply]

/-- The trace of left multiplication by `a` on `M₂(ℚ)` is `2 tr a`. -/
theorem trace_mulLeft_matrix (a : Matrix (Fin 2) (Fin 2) ℚ) :
    LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ a) = 2 * a.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Matrix.stdBasis ℚ (Fin 2) (Fin 2))]
  simp only [Matrix.trace, Algebra.toMatrix_lmul_eq, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type, Matrix.stdBasis_eq_single,
    matrix_stdBasis_repr, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.single_apply_same, mul_one, zero_ne_one, and_true, not_false_eq_true,
    Matrix.single_apply_of_ne, mul_zero, add_zero, one_ne_zero, zero_add]
  ring

/-- In `M₂(ℚ)`, trivially graded, `Tr (μ_ℓ | L₁) = 2 tr ℓ`. -/
theorem matrix_pieceTrace_mulLeftOn (ℓ : ↥(⊤ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))) :
    (isGroupGradedAlgebra_top (K := ℚ) (L := Matrix (Fin 2) (Fin 2) ℚ)).pieceTrace ()
      ((isGroupGradedAlgebra_top (K := ℚ) (L := Matrix (Fin 2) (Fin 2) ℚ)).mulLeftOn () ℓ) =
      2 * (ℓ : Matrix (Fin 2) (Fin 2) ℚ).trace := by
  rw [pieceTrace_eq_trace, ← LinearMap.trace_conj' _ Submodule.topEquiv, ← trace_mulLeft_matrix]
  rfl

/-- In `M₂(ℚ)`, trivially graded, `η (a, b) = 2 tr (a b)`. -/
theorem matrix_traceForm (a b : ↥(⊤ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))) :
    (isGroupGradedAlgebra_top (K := ℚ) (L := Matrix (Fin 2) (Fin 2) ℚ)).traceForm () a b =
      2 * ((a : Matrix (Fin 2) (Fin 2) ℚ) * b).trace := by
  rw [IsGroupGradedAlgebra.traceForm_apply, matrix_pieceTrace_mulLeftOn]

/-- `M₂(ℚ)`, graded by the trivial group, is a biangular algebra: (7.1.a) is vacuous and
`η (a, b) = 2 tr (a b)` is perfect over `ℚ`. -/
theorem matrix_isBiangularAlgebra :
    IsBiangularAlgebra (fun _ : Unit => (⊤ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))) where
  toIsGroupGradedAlgebra := isGroupGradedAlgebra_top
  trace_eq _ _ := rfl
  isPerfPair _ := by
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
      ((injective_iff_map_eq_zero _).2 fun b hb => ?_)
    · refine Subtype.ext (Matrix.ext fun i j => ?_)
      have := LinearMap.congr_fun ha (top' ℚ (Matrix.single j i 1))
      rw [matrix_traceForm] at this
      simpa only [ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.trace_mul_single,
        MulOpposite.op_one, one_smul, LinearMap.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or] using this
    · refine Subtype.ext (Matrix.ext fun i j => ?_)
      have := LinearMap.congr_fun hb (top' ℚ (Matrix.single j i 1))
      rw [LinearMap.flip_apply, matrix_traceForm] at this
      simpa only [ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.trace_single_mul, smul_eq_mul,
        one_mul, LinearMap.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using this

/-- The canonical element of `M₂(ℚ)` is `b₁ = ½ Σᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ`. -/
theorem matrix_canonicalElement :
    matrix_isBiangularAlgebra.canonicalElement () =
      ∑ i : Fin 2, ∑ j : Fin 2, top' ℚ (Matrix.single i j (1 : ℚ)) ⊗ₜ
        top' ℚ (Matrix.single j i (1 / 2 : ℚ)) := by
  have := matrix_isBiangularAlgebra.toIsGroupGradedAlgebra.finite ()
  have := matrix_isBiangularAlgebra.toIsGroupGradedAlgebra.projective ()
  have := matrix_isBiangularAlgebra.isPerfPair ()
  let c : Fin 2 → Fin 2 → Module.Dual ℚ ↥(⊤ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
    fun i j => Matrix.entryLinearMap ℚ ℚ i j ∘ₗ Submodule.subtype _
  have hid : (dualTensorHomEquiv ℚ _ _).symm LinearMap.id =
      ∑ i : Fin 2, ∑ j : Fin 2, c i j ⊗ₜ[ℚ] top' ℚ (Matrix.single i j (1 : ℚ)) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [LinearMap.id_coe, id_eq, dualTensorHomEquiv, Fin.sum_univ_two, Fin.isValue,
      LinearEquiv.ofBijective_apply, map_add, LinearMap.add_apply, dualTensorHom_apply,
      LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply, Matrix.entryLinearMap_apply,
      SetLike.mk_smul_mk, Matrix.smul_single, smul_eq_mul, mul_one, AddMemClass.mk_add_mk, c]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (x : Matrix (Fin 2) (Fin 2) ℚ)]
    simp only [Fin.sum_univ_two, add_assoc]
  have hq : ∀ i j,
      (matrix_isBiangularAlgebra.toIsGroupGradedAlgebra.traceForm ()).flip.toPerfPair.symm
        (c i j) = top' ℚ (Matrix.single j i (1 / 2 : ℚ)) := by
    intro i j
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply, matrix_traceForm]
    simp only [c, LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
      Matrix.entryLinearMap_apply, one_div, Matrix.trace_mul_single, MulOpposite.op_inv,
      MulOpposite.op_ofNat, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_inv,
      MulOpposite.unop_ofNat]
    ring
  rw [IsBiangularAlgebra.canonicalElement, hid]
  simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_tmul, LinearEquiv.coe_coe, hq, one_div,
    LinearMap.id_coe, id_eq, comm_tmul]

/-- In `M₂(ℚ)`, `ψ₁ (a) = ½ Σᵢⱼ Eᵢⱼ a Eⱼᵢ = ½ tr (a) · 1`. -/
theorem matrix_conjHom_apply (a : Matrix (Fin 2) (Fin 2) ℚ) :
    matrix_isBiangularAlgebra.conjHom () a = (a.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [IsBiangularAlgebra.conjHom, matrix_canonicalElement]
  simp only [one_div, Fin.sum_univ_two, Fin.isValue, map_add, map_tmul, Submodule.subtype_apply,
    lift.tmul, LinearMap.compl₁₂_apply, LinearMap.add_apply, LinearMap.llcomp_apply,
    LinearMap.flip_apply, LinearMap.mul_apply_apply]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply,
      Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne,
      Matrix.mul_single_apply_of_ne, one_mul, mul_one, mul_zero, zero_add, add_zero, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Nat.reduceAdd, Matrix.one_apply_eq,
      Matrix.one_apply_ne, smul_eq_mul] <;>
    ring

/-- Sanity of `qt-def-center-of-a-biangular-algebra` with `ψ₁ ≠ id`: in `M₂(ℚ)`, trivially graded,
`ψ₁ (E₁₁) = ½ · 1` and the π-center `C₁ = ψ₁ (L₁)` is the centre `ℚ · 1`, neither `L₁` itself
nor anything else of the form `ψα (Lα)` with `ψ₁ = id`. -/
theorem matrix_conjHom_centerPiece :
    matrix_isBiangularAlgebra.conjHom () !![1, 0; 0, 0] = !![1 / 2, 0; 0, 1 / 2] ∧
      matrix_isBiangularAlgebra.centerPiece () = Submodule.span ℚ {1} := by
  refine ⟨?_, ?_⟩
  · rw [matrix_conjHom_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_zero, one_div, Fin.zero_eta, Fin.mk_one, Matrix.smul_apply,
        Nat.reduceAdd, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_eq,
        Matrix.one_apply_ne, smul_eq_mul, mul_one, mul_zero]
  · rw [IsBiangularAlgebra.centerPiece, Submodule.map_top]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      rw [matrix_conjHom_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨1, ?_⟩
      rw [matrix_conjHom_apply, Matrix.trace_one]
      norm_num

section GroupRing

variable (K π)

omit [Group π] in
/-- The map `c ↦ c · α` from `K` to `K[π]` is injective. -/
theorem lsingle_injective (α : π) :
    Function.Injective (MonoidAlgebra.lsingle (R := K) (S := K) α) :=
  (MonoidAlgebra.coeffLinearEquiv K (S := K) (M := π)).symm.injective.comp
    (Finsupp.single_injective α)

/-- The group ring `K[π]` is a π-algebra. -/
theorem groupRing_isGroupGradedAlgebra :
    IsGroupGradedAlgebra (MonoidAlgebra.grade K (A := K) π) := by
  let f : (π →₀ K) →ₗ[K] MonoidAlgebra K π :=
    (MonoidAlgebra.coeffLinearEquiv K (S := K) (M := π)).symm.toLinearMap
  have hrange : ∀ α : π, MonoidAlgebra.grade K (A := K) π α =
      (LinearMap.range (Finsupp.lsingle (R := K) (M := K) α)).map f :=
    fun α => LinearMap.range_comp _ _
  refine
    { independent := ?_
      iSup_eq_top := ?_
      one_mem := LinearMap.mem_range.2 ⟨1, rfl⟩
      mul_mem := fun α β x y hx hy => ?_
      projective := fun α => Module.Projective.of_equiv
        (LinearEquiv.ofInjective _ (lsingle_injective π K α))
      finite := fun α => Module.Finite.equiv (LinearEquiv.ofInjective _ (lsingle_injective π K α)) }
  · rw [show MonoidAlgebra.grade K (A := K) π = _ from funext hrange]
    exact f.iSupIndep_map (MonoidAlgebra.coeffLinearEquiv K).symm.injective
      (iSupIndep_range_lsingle π K K)
  · rw [iSup_congr hrange, ← Submodule.map_iSup, Finsupp.iSup_lsingle_range, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (MonoidAlgebra.coeffLinearEquiv K (S := K) (M := π)).symm.surjective
  · obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hx
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hy
    exact LinearMap.mem_range.2 ⟨a * b, by
      simp only [MonoidAlgebra.lsingle_apply, MonoidAlgebra.single_mul_single]⟩

/-- The element `c · α` of the piece `K · α` of `K[π]`. -/
abbrev gsingle (α : π) (c : K) : MonoidAlgebra.grade K (A := K) π α :=
  ⟨MonoidAlgebra.single α c, LinearMap.mem_range.2 ⟨c, MonoidAlgebra.lsingle_apply _ _⟩⟩

/-- The identification `K · α ≅ K`. -/
abbrev gequiv (α : π) : MonoidAlgebra.grade K (A := K) π α ≃ₗ[K] K :=
  (LinearEquiv.ofInjective _ (lsingle_injective π K α)).symm

/-- The identification `K · α ≅ K` sends `c · α` to `c`. -/
theorem gequiv_gsingle (α : π) (c : K) : gequiv π K α (gsingle π K α c) = c :=
  (LinearEquiv.ofInjective _ (lsingle_injective π K α)).symm_apply_eq.2
    (Subtype.ext (by rw [LinearEquiv.ofInjective_apply, MonoidAlgebra.lsingle_apply]))

/-- The identification `K · α ≅ K` sends `α` to `1`. -/
theorem gequiv_symm_one (α : π) : (gequiv π K α).symm 1 = gsingle π K α 1 :=
  Subtype.ext (MonoidAlgebra.lsingle_apply (R := K) α 1)

/-- Every element of the piece `K · α` of `K[π]` is `c · α` for some `c`. -/
theorem exists_gsingle {α : π} (x : MonoidAlgebra.grade K (A := K) π α) :
    ∃ c, x = gsingle π K α c := by
  obtain ⟨c, hc⟩ := LinearMap.mem_range.1 x.2
  exact ⟨c, Subtype.ext (by rw [← hc, MonoidAlgebra.lsingle_apply])⟩

/-- In `K[π]`, `Tr (μ_{k · 1} | K · α) = k` for every `α`. -/
theorem groupRing_pieceTrace_mulLeftOn (α : π) (k : K) :
    (groupRing_isGroupGradedAlgebra π K).pieceTrace α
      ((groupRing_isGroupGradedAlgebra π K).mulLeftOn α (gsingle π K 1 k)) = k := by
  rw [pieceTrace_of_equiv _ α (gequiv π K α), gequiv_symm_one]
  have : (groupRing_isGroupGradedAlgebra π K).mulLeftOn α (gsingle π K 1 k) (gsingle π K α 1) =
      gsingle π K α k := Subtype.ext (by
    show MonoidAlgebra.single 1 k * MonoidAlgebra.single α 1 = MonoidAlgebra.single α k
    rw [MonoidAlgebra.single_mul_single, one_mul, mul_one])
  rw [this, gequiv_gsingle]

/-- In `K[π]`, `η (c · α, d · α⁻¹) = c d`; in particular `η (α, α⁻¹) = 1`. -/
theorem groupRing_traceForm (α : π) (c d : K) :
    (groupRing_isGroupGradedAlgebra π K).traceForm α (gsingle π K α c) (gsingle π K α⁻¹ d) =
      c * d := by
  rw [IsGroupGradedAlgebra.traceForm_apply]
  have hx : ∀ hm, (⟨((gsingle π K α c : MonoidAlgebra.grade K (A := K) π α) : MonoidAlgebra K π) *
      (gsingle π K α⁻¹ d : MonoidAlgebra.grade K (A := K) π α⁻¹), hm⟩ :
        MonoidAlgebra.grade K (A := K) π 1) = gsingle π K 1 (c * d) := fun _ =>
    Subtype.ext (by
      show MonoidAlgebra.single α c * MonoidAlgebra.single α⁻¹ d = MonoidAlgebra.single 1 (c * d)
      rw [MonoidAlgebra.single_mul_single, mul_inv_cancel])
  rw [hx, groupRing_pieceTrace_mulLeftOn]

/-- The group ring `K[π]` is a biangular π-algebra. -/
theorem groupRing_isBiangularAlgebra :
    IsBiangularAlgebra (MonoidAlgebra.grade K (A := K) π) where
  toIsGroupGradedAlgebra := groupRing_isGroupGradedAlgebra π K
  trace_eq ℓ α := by
    obtain ⟨k, rfl⟩ := exists_gsingle π K ℓ
    rw [groupRing_pieceTrace_mulLeftOn, groupRing_pieceTrace_mulLeftOn]
  isPerfPair α := by
    have hmul : Function.Bijective (LinearMap.mul K K) :=
      ⟨fun a b hab => by
        simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun hab 1,
        fun g => ⟨g 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
    have := LinearMap.IsPerfPair.of_bijective _ hmul
    refine LinearMap.IsPerfPair.congr (LinearMap.mul K K) (gequiv π K α) (gequiv π K α⁻¹) _ ?_
    ext
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, gequiv_symm_one, groupRing_traceForm,
      LinearMap.mul_apply']

/-- The canonical element of `K[π]` is `bα = α ⊗ α⁻¹`. -/
theorem groupRing_canonicalElement (α : π) :
    (groupRing_isBiangularAlgebra π K).canonicalElement α =
      gsingle π K α 1 ⊗ₜ gsingle π K α⁻¹ 1 := by
  have := (groupRing_isGroupGradedAlgebra π K).finite α
  have := (groupRing_isGroupGradedAlgebra π K).projective α
  have := (groupRing_isBiangularAlgebra π K).isPerfPair α
  have hid : (dualTensorHomEquiv K _ _).symm LinearMap.id =
      (gequiv π K α).toLinearMap ⊗ₜ[K] gsingle π K α 1 := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, rfl⟩ := exists_gsingle π K x
    show _ = (gequiv π K α (gsingle π K α c)) • gsingle π K α 1
    rw [gequiv_gsingle]
    exact Subtype.ext (by
      simp only [LinearMap.id_coe, id_eq, SetLike.val_smul, MonoidAlgebra.smul_single, smul_eq_mul,
        mul_one])
  have hq : ((groupRing_isGroupGradedAlgebra π K).traceForm α).flip.toPerfPair.symm
      (gequiv π K α).toLinearMap = gsingle π K α⁻¹ 1 := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, rfl⟩ := exists_gsingle π K x
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply, groupRing_traceForm, LinearEquiv.coe_coe,
      gequiv_gsingle, mul_one]
  rw [IsBiangularAlgebra.canonicalElement, hid, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.comm_tmul, LinearEquiv.coe_coe, hq]

/-- Characterisation: in `K[π]`, `Σᵢ pᵢ^α qᵢ^α = α α⁻¹ = 1`. -/
theorem groupRing_mul'_canonicalElement (α : π) :
    LinearMap.mul' K (MonoidAlgebra K π)
      (TensorProduct.map (MonoidAlgebra.grade K (A := K) π α).subtype
        (MonoidAlgebra.grade K (A := K) π α⁻¹).subtype
        ((groupRing_isBiangularAlgebra π K).canonicalElement α)) = 1 := by
  rw [groupRing_canonicalElement, TensorProduct.map_tmul, LinearMap.mul'_apply]
  simp only [Submodule.subtype_apply, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
    MonoidAlgebra.one_def]

/-- In `K[π]`, `ψα (c · β) = c · α β α⁻¹` (conjugation, not the identity when `π` is
non-abelian). -/
theorem groupRing_conjHom (α β : π) (c : K) :
    (groupRing_isBiangularAlgebra π K).conjHom α (MonoidAlgebra.single β c) =
      MonoidAlgebra.single (α * β * α⁻¹) c := by
  rw [IsBiangularAlgebra.conjHom, groupRing_canonicalElement]
  simp only [map_tmul, Submodule.subtype_apply, lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.llcomp_apply, LinearMap.flip_apply, LinearMap.mul_apply_apply,
    MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_assoc]

/-- Test (Turaev, §7.1, p. 43, the case of the unit element of `π`): in `K[π]`, the
conjugation homomorphism `ψ₁` attached to `1 ∈ π` is the identity, `ψ₁ = id`. -/
theorem groupRing_conjHom_one :
    (groupRing_isBiangularAlgebra π K).conjHom 1 = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy =>
    rw [map_add, hx, hy, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply]
  | single β c => rw [groupRing_conjHom, one_mul, inv_one, mul_one, LinearMap.id_apply]

/-- The π-center of `K[π]` is all of `K[π]`: `Cα = Lα` for every `α`. -/
theorem groupRing_centerPiece (α : π) :
    (groupRing_isBiangularAlgebra π K).centerPiece α = MonoidAlgebra.grade K (A := K) π α := by
  rw [IsBiangularAlgebra.centerPiece, groupRing_conjHom_one, Submodule.map_id]

/-- The consequence of (7.1.d) in `K[π]` (Turaev, §7.1, p. 42, after Formula (7.1.d)): the unit
lies in the centre piece indexed by `1`, i.e. `1 ∈ C₁`. -/
theorem groupRing_one_mem_centerPiece :
    (1 : MonoidAlgebra K π) ∈ (groupRing_isBiangularAlgebra π K).centerPiece 1 := by
  rw [groupRing_centerPiece]
  exact (groupRing_isGroupGradedAlgebra π K).one_mem

/-- In `K[π]`, `[bα, bβ] = α β α⁻¹ β⁻¹`. -/
theorem groupRing_canonicalBracket (α β : π) :
    GroupGrading.canonicalBracket (MonoidAlgebra.grade K (A := K) π) α β
      (gsingle π K α 1 ⊗ₜ gsingle π K α⁻¹ 1) (gsingle π K β 1 ⊗ₜ gsingle π K β⁻¹ 1) =
      MonoidAlgebra.single (α * β * α⁻¹ * β⁻¹) 1 := by
  simp only [GroupGrading.canonicalBracket, LinearMap.compl₁₂_apply, map_tmul,
    Submodule.subtype_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply,
    Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, mul_one,
    LinearMap.mul'_apply, mul_assoc]

end GroupRing

section MatrixGroupRing

variable (π)

omit [Group π] in
/-- The map `a ↦ a · α` from `M₂(ℚ)` to `M₂(ℚ)[π]` is injective. -/
theorem matrix_lsingle_injective (α : π) :
    Function.Injective (MonoidAlgebra.lsingle (R := ℚ) (S := Matrix (Fin 2) (Fin 2) ℚ) α) :=
  (MonoidAlgebra.coeffLinearEquiv ℚ (S := Matrix (Fin 2) (Fin 2) ℚ) (M := π)).symm.injective.comp
    (Finsupp.single_injective α)

/-- `M₂(ℚ)[π]`, graded by the copies `M₂(ℚ) · α`, is a π-algebra. -/
theorem matrixGroupRing_isGroupGradedAlgebra :
    IsGroupGradedAlgebra (MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π) := by
  let f : (π →₀ Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ] MonoidAlgebra (Matrix (Fin 2) (Fin 2) ℚ) π :=
    (MonoidAlgebra.coeffLinearEquiv ℚ (S := Matrix (Fin 2) (Fin 2) ℚ) (M := π)).symm.toLinearMap
  have hrange : ∀ α : π, MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π α =
      (LinearMap.range (Finsupp.lsingle (R := ℚ) (M := Matrix (Fin 2) (Fin 2) ℚ) α)).map f :=
    fun α => LinearMap.range_comp _ _
  refine
    { independent := ?_
      iSup_eq_top := ?_
      one_mem := LinearMap.mem_range.2 ⟨1, rfl⟩
      mul_mem := fun α β x y hx hy => ?_
      projective := fun α => Module.Projective.of_equiv
        (LinearEquiv.ofInjective _ (matrix_lsingle_injective π α))
      finite := fun α => Module.Finite.equiv
        (LinearEquiv.ofInjective _ (matrix_lsingle_injective π α)) }
  · rw [show MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π = _ from funext hrange]
    exact f.iSupIndep_map (MonoidAlgebra.coeffLinearEquiv ℚ).symm.injective
      (iSupIndep_range_lsingle π ℚ (Matrix (Fin 2) (Fin 2) ℚ))
  · rw [iSup_congr hrange, ← Submodule.map_iSup, Finsupp.iSup_lsingle_range, Submodule.map_top,
      LinearMap.range_eq_top]
    exact
      (MonoidAlgebra.coeffLinearEquiv ℚ (S := Matrix (Fin 2) (Fin 2) ℚ) (M := π)).symm.surjective
  · obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hx
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hy
    exact LinearMap.mem_range.2 ⟨a * b, by
      simp only [MonoidAlgebra.lsingle_apply, MonoidAlgebra.single_mul_single]⟩

/-- The element `a · α` of the piece `M₂(ℚ) · α` of `M₂(ℚ)[π]`. -/
abbrev msingle (α : π) (a : Matrix (Fin 2) (Fin 2) ℚ) :
    MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π α :=
  ⟨MonoidAlgebra.single α a, LinearMap.mem_range.2 ⟨a, MonoidAlgebra.lsingle_apply _ _⟩⟩

/-- The identification `M₂(ℚ) · α ≅ M₂(ℚ)`. -/
abbrev mequiv (α : π) :
    MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π α ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  (LinearEquiv.ofInjective _ (matrix_lsingle_injective π α)).symm

/-- The identification `M₂(ℚ) · α ≅ M₂(ℚ)` sends `a · α` to `a`. -/
theorem mequiv_msingle (α : π) (a : Matrix (Fin 2) (Fin 2) ℚ) :
    mequiv π α (msingle π α a) = a :=
  (LinearEquiv.ofInjective _ (matrix_lsingle_injective π α)).symm_apply_eq.2
    (Subtype.ext (by rw [LinearEquiv.ofInjective_apply, MonoidAlgebra.lsingle_apply]))

/-- The inverse identification sends `a` to `a · α`. -/
theorem mequiv_symm_apply (α : π) (a : Matrix (Fin 2) (Fin 2) ℚ) :
    (mequiv π α).symm a = msingle π α a :=
  Subtype.ext (MonoidAlgebra.lsingle_apply (R := ℚ) α a)

/-- Every element of the piece `M₂(ℚ) · α` is `a · α` for some `a`. -/
theorem exists_msingle {α : π} (x : MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π α) :
    ∃ a, x = msingle π α a := by
  obtain ⟨c, hc⟩ := LinearMap.mem_range.1 x.2
  exact ⟨c, Subtype.ext (by rw [← hc, MonoidAlgebra.lsingle_apply])⟩

/-- In `M₂(ℚ)[π]`, `Tr (μ_{a · 1} | M₂(ℚ) · α) = 2 tr a` for every `α`. -/
theorem matrixGroupRing_pieceTrace_mulLeftOn (α : π) (a : Matrix (Fin 2) (Fin 2) ℚ) :
    (matrixGroupRing_isGroupGradedAlgebra π).pieceTrace α
      ((matrixGroupRing_isGroupGradedAlgebra π).mulLeftOn α (msingle π 1 a)) = 2 * a.trace := by
  have : Module.Free ℚ (MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π α) :=
    Module.Free.of_equiv (mequiv π α).symm
  rw [pieceTrace_eq_trace, ← LinearMap.trace_conj' _ (mequiv π α), ← trace_mulLeft_matrix]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearEquiv.conj_apply_apply, mequiv_symm_apply]
  have hx : (matrixGroupRing_isGroupGradedAlgebra π).mulLeftOn α (msingle π 1 a)
      (msingle π α x) = msingle π α (a * x) := Subtype.ext (by
    show MonoidAlgebra.single 1 a * MonoidAlgebra.single α x = MonoidAlgebra.single α (a * x)
    rw [MonoidAlgebra.single_mul_single, one_mul])
  rw [hx, mequiv_msingle]
  rfl

/-- In `M₂(ℚ)[π]`, `η (a · α, b · α⁻¹) = 2 tr (a b)`. -/
theorem matrixGroupRing_traceForm (α : π) (a b : Matrix (Fin 2) (Fin 2) ℚ) :
    (matrixGroupRing_isGroupGradedAlgebra π).traceForm α (msingle π α a) (msingle π α⁻¹ b) =
      2 * (a * b).trace := by
  rw [IsGroupGradedAlgebra.traceForm_apply]
  have hx : ∀ hm, (⟨MonoidAlgebra.single α a * MonoidAlgebra.single α⁻¹ b, hm⟩ :
      MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π 1) = msingle π 1 (a * b) :=
    fun _ => Subtype.ext (by
      show MonoidAlgebra.single α a * MonoidAlgebra.single α⁻¹ b = MonoidAlgebra.single 1 (a * b)
      rw [MonoidAlgebra.single_mul_single, mul_inv_cancel])
  rw [hx, matrixGroupRing_pieceTrace_mulLeftOn]

/-- `M₂(ℚ)[π]`, graded by the copies `M₂(ℚ) · α`, is a biangular π-algebra. The statement is only
`IsBiangularAlgebra`; `Tr (μ_{a · 1} | Lα) = 2 tr a` is `matrixGroupRing_pieceTrace_mulLeftOn`,
`η (a · α, b · α⁻¹) = 2 tr (a b)` is `matrixGroupRing_traceForm`; that `L₁` is not `ℚ · 1` is not
proved here. -/
theorem matrixGroupRing_isBiangularAlgebra :
    IsBiangularAlgebra (MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) π) :=
  { toIsGroupGradedAlgebra := matrixGroupRing_isGroupGradedAlgebra π
    trace_eq := fun ℓ α => by
      obtain ⟨a, rfl⟩ := exists_msingle π ℓ
      rw [matrixGroupRing_pieceTrace_mulLeftOn, matrixGroupRing_pieceTrace_mulLeftOn]
    isPerfPair := fun α => by
      have := (matrixGroupRing_isGroupGradedAlgebra π).finite α
      have := (matrixGroupRing_isGroupGradedAlgebra π).finite α⁻¹
      refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
        ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
      · obtain ⟨a, rfl⟩ := exists_msingle π x
        have ha : a = 0 := Matrix.ext fun i j => by
          have := LinearMap.congr_fun hx (msingle π α⁻¹ (Matrix.single j i 1))
          rw [matrixGroupRing_traceForm] at this
          simpa only [Matrix.zero_apply, Matrix.trace_mul_single, MulOpposite.op_one, one_smul,
            LinearMap.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using this
        rw [ha]
        exact Subtype.ext (MonoidAlgebra.single_zero α)
      · obtain ⟨b, rfl⟩ := exists_msingle π y
        have hb : b = 0 := Matrix.ext fun i j => by
          have := LinearMap.congr_fun hy (msingle π α (Matrix.single j i 1))
          rw [LinearMap.flip_apply, matrixGroupRing_traceForm] at this
          simpa only [Matrix.zero_apply, Matrix.trace_single_mul, smul_eq_mul, one_mul,
            LinearMap.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using this
        rw [hb]
        exact Subtype.ext (MonoidAlgebra.single_zero α⁻¹) }

end MatrixGroupRing

/-- `M₂(ℚ)[ℤ/2]`, the algebra `A[π]` at `A = M₂(ℚ)` and `π = ℤ/2`, with pieces `M₂(ℚ) · α`, is a
biangular π-algebra. It is realised as `MonoidAlgebra.grade`; that it is the pull-back
`GroupGrading.pullback` of the trivially graded `M₂(ℚ)` along `ℤ/2 → 1` (cf. Turaev, §7.1,
p. 42) is not stated here. -/
theorem matrixGroupRing_zmod2_isBiangularAlgebra :
    IsBiangularAlgebra
      (MonoidAlgebra.grade ℚ (A := Matrix (Fin 2) (Fin 2) ℚ) (Multiplicative (ZMod 2))) :=
  matrixGroupRing_isBiangularAlgebra (Multiplicative (ZMod 2))

/-- (7.1.a) at the non-scalar `ℓ = E₁₁ · 1` of `M₂(ℚ)[ℤ/2]`, on the piece at the generator
`α ≠ 1` and on `L₁`: `Tr (μ_ℓ | Lα) = Tr (μ_ℓ | L₁) = 2`. -/
theorem matrixGroupRing_zmod2_trace_single :
    (matrixGroupRing_isGroupGradedAlgebra (Multiplicative (ZMod 2))).pieceTrace
        (Multiplicative.ofAdd 1)
        ((matrixGroupRing_isGroupGradedAlgebra _).mulLeftOn _
          (msingle _ 1 (Matrix.single 0 0 1))) = 2 ∧
      (matrixGroupRing_isGroupGradedAlgebra (Multiplicative (ZMod 2))).pieceTrace 1
        ((matrixGroupRing_isGroupGradedAlgebra _).mulLeftOn 1
          (msingle _ 1 (Matrix.single 0 0 1))) = 2 := by
  refine ⟨?_, ?_⟩ <;>
    rw [matrixGroupRing_pieceTrace_mulLeftOn] <;>
    norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.single_apply]

section Inhabitants

/-- Turaev's example (HQFTs in dimension 2, §7.1, p. 42) at `K = ℚ`, `π = ℤ` written
multiplicatively: the Laurent polynomials `ℚ[ℤ] = ℚ[t, t⁻¹]`, graded by the lines `Lₙ = ℚ · tⁿ`,
form a biangular π-algebra: `η (tᵐ, t⁻ᵐ) = 1` and every piece has rank `1`.
Catalogue: qt-def-biangular-algebra. -/
theorem groupRing_rat_int_isBiangularAlgebra :
    IsBiangularAlgebra (MonoidAlgebra.grade ℚ (A := ℚ) (Multiplicative ℤ)) :=
  groupRing_isBiangularAlgebra (Multiplicative ℤ) ℚ

/-- Turaev's example (HQFTs in dimension 2, §7.1, p. 42) at `K = ℚ`, `π = S₃`:
`ℚ[S₃]` with pieces `ℚ · σ` is a biangular π-algebra. Here `L₁ = ℚ · 1`, so (7.1.a) says only
that the pieces have equal rank, and (7.1.b) is a rank-one pairing; `ψα` is not the identity
(`groupRing_rat_perm3_conjHom_ne`): non-commutativity shows in `ψα` and `[bα, bβ]`, not in
(7.1.a) or (7.1.b).
Catalogue: qt-def-biangular-algebra. -/
theorem groupRing_rat_perm3_isBiangularAlgebra :
    IsBiangularAlgebra (MonoidAlgebra.grade ℚ (A := ℚ) (Equiv.Perm (Fin 3))) :=
  groupRing_isBiangularAlgebra (Equiv.Perm (Fin 3)) ℚ

/-- Helper, not evidence about `IsBiangularAlgebra` (the statement names no declaration of the
module): the grading of `ℚ[t, t⁻¹]` is not concentrated in degree `1`: `t ∉ L₁`. -/
theorem single_t_notMem_grade_one :
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ) ∉
      MonoidAlgebra.grade ℚ (A := ℚ) (Multiplicative ℤ) 1 := by
  intro h
  obtain ⟨c, hc⟩ := LinearMap.mem_range.1 h
  have h1 : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1 := by decide
  have := congrArg
    (fun f : MonoidAlgebra ℚ (Multiplicative ℤ) => f.coeff (Multiplicative.ofAdd 1)) hc
  rw [MonoidAlgebra.lsingle_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, if_neg h1, Finsupp.single_apply, if_pos rfl] at this
  exact zero_ne_one this

/-- On the model (the remark after (7.1.a): `Dim Lα = Tr (μ₁ | Lα)` is independent of `α`):
in `ℚ[t, t⁻¹]`, `Tr (μ₁ | Lₙ) = 1` for every `n`. -/
theorem groupRing_rat_int_pieceTrace_one (n : Multiplicative ℤ) :
    (groupRing_isGroupGradedAlgebra (Multiplicative ℤ) ℚ).pieceTrace n
      ((groupRing_isGroupGradedAlgebra (Multiplicative ℤ) ℚ).mulLeftOn n
        (gsingle (Multiplicative ℤ) ℚ 1 1)) = 1 :=
  groupRing_pieceTrace_mulLeftOn (Multiplicative ℤ) ℚ n 1

/-- On the model: `η (t, t⁻¹) = 1` in `ℚ[t, t⁻¹]`, with `t = ofAdd 1`. -/
theorem groupRing_rat_int_traceForm_t :
    (groupRing_isGroupGradedAlgebra (Multiplicative ℤ) ℚ).traceForm (Multiplicative.ofAdd 1)
      (gsingle (Multiplicative ℤ) ℚ (Multiplicative.ofAdd 1) 1)
      (gsingle (Multiplicative ℤ) ℚ (Multiplicative.ofAdd 1)⁻¹ 1) = 1 := by
  rw [groupRing_traceForm, mul_one]

/-- Identification of the term `groupRing_rat_perm3_isBiangularAlgebra` (the example of Turaev,
HQFTs in dimension 2, §7.1, p. 42): at `K = ℚ`, `π = S₃`, every element of the piece at `σ` is
`c · σ` (a fact about `MonoidAlgebra.grade`, not about the module; it is `exists_gsingle`) and
the pairing of (7.1.b) on the term is `η (c · σ, d · σ⁻¹) = c d`. -/
theorem groupRing_rat_perm3_identification (σ : Equiv.Perm (Fin 3)) :
    (∀ x : MonoidAlgebra.grade ℚ (A := ℚ) (Equiv.Perm (Fin 3)) σ,
      ∃ c : ℚ, x = gsingle (Equiv.Perm (Fin 3)) ℚ σ c) ∧
    ∀ c d : ℚ, groupRing_rat_perm3_isBiangularAlgebra.toIsGroupGradedAlgebra.traceForm σ
      (gsingle (Equiv.Perm (Fin 3)) ℚ σ c) (gsingle (Equiv.Perm (Fin 3)) ℚ σ⁻¹ d) = c * d :=
  ⟨exists_gsingle (Equiv.Perm (Fin 3)) ℚ, groupRing_traceForm (Equiv.Perm (Fin 3)) ℚ σ⟩

/-- The source's first assertion after the definition (Turaev, §7.1, p. 41): every piece has
the same dimension, `Dim (Lα) = Tr (μ₁ | Lα) = Tr (μ₁ | L₁)`. At the term
`groupRing_rat_perm3_isBiangularAlgebra` it is drawn from the term's own clause (7.1.a) at
`ℓ = 1` (this half holds of every biangular π-algebra); the content here is the value: each of
the six pieces of `ℚ[S₃]` has `Dim = Tr (id | Lσ) = 1`. -/
theorem groupRing_rat_perm3_dim (σ : Equiv.Perm (Fin 3)) :
    groupRing_rat_perm3_isBiangularAlgebra.toIsGroupGradedAlgebra.pieceTrace σ LinearMap.id =
      groupRing_rat_perm3_isBiangularAlgebra.toIsGroupGradedAlgebra.pieceTrace 1
        LinearMap.id ∧
    groupRing_rat_perm3_isBiangularAlgebra.toIsGroupGradedAlgebra.pieceTrace σ
      LinearMap.id = 1 := by
  have hone : (⟨1, groupRing_rat_perm3_isBiangularAlgebra.toIsGroupGradedAlgebra.one_mem⟩ :
      MonoidAlgebra.grade ℚ (A := ℚ) (Equiv.Perm (Fin 3)) 1) =
      gsingle (Equiv.Perm (Fin 3)) ℚ 1 1 :=
    Subtype.ext MonoidAlgebra.one_def
  have key := groupRing_rat_perm3_isBiangularAlgebra.trace_eq
    ⟨1, groupRing_rat_perm3_isBiangularAlgebra.toIsGroupGradedAlgebra.one_mem⟩ σ
  rw [mulLeftOn_one, mulLeftOn_one] at key
  refine ⟨key, ?_⟩
  rw [← mulLeftOn_one, hone]
  exact groupRing_pieceTrace_mulLeftOn (Equiv.Perm (Fin 3)) ℚ σ 1

/-- Helper, not evidence about `IsBiangularAlgebra` (the statement names no declaration of the
module; a remark on the grading of `ℚ[S₃]`, not a separation): in `ℚ[S₃]` the transposition
`(0 1)` does not lie in `L₁`. That the piece at `(0 1)` is not zero is in
`groupRing_rat_perm3_dim`. -/
theorem groupRing_rat_perm3_swap_notMem_grade_one :
    MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) ∉
      MonoidAlgebra.grade ℚ (A := ℚ) (Equiv.Perm (Fin 3)) 1 := by
  intro h
  obtain ⟨c, hc⟩ := LinearMap.mem_range.1 h
  have h1 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
  have := congrArg
    (fun f : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) => f.coeff (Equiv.swap 0 1)) hc
  rw [MonoidAlgebra.lsingle_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, if_neg h1, Finsupp.single_apply, if_pos rfl] at this
  exact zero_ne_one this

/-- At the term `groupRing_rat_perm3_isBiangularAlgebra` the conjugation `ψα` is not the
identity (`S₃` is not abelian): `ψ_{(0 1)} ((1 2)) ≠ (1 2)` (its value is `(0 1)(1 2)(0 1)⁻¹`,
by `groupRing_conjHom`); this separates `S₃` from abelian `π` for `conjHom` and tests neither
(7.1.a) nor (7.1.b). -/
theorem groupRing_rat_perm3_conjHom_ne :
    groupRing_rat_perm3_isBiangularAlgebra.conjHom (Equiv.swap 0 1)
        (MonoidAlgebra.single (Equiv.swap 1 2) 1) ≠
      MonoidAlgebra.single (Equiv.swap 1 2) (1 : ℚ) := by
  intro h
  rw [groupRing_conjHom (Equiv.Perm (Fin 3)) ℚ] at h
  have h1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ ≠ Equiv.swap 1 2 := by
    decide
  have := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) =>
    f.coeff (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹)) h
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg h1.symm] at this
  exact one_ne_zero this

/-- A failing competitor over the same group: `ℚ`, graded by `S₃` and concentrated in degree
`1`, is not biangular. The statement is only `¬ IsBiangularAlgebra`; that it is a π-algebra
with perfect pairings and that the failing clause is (7.1.a) (`Tr (id | L₁) = 1 ≠ 0 = Tr (id | Lσ)`,
`σ ≠ 1`) is the proof's argument, not proved here (see
`perm3_concentrated_isGroupGradedAlgebra_perfect`). `ℚ[S₃]` passes (7.1.a):
`groupRing_rat_perm3_dim`. -/
theorem perm3_concentrated_not_isBiangularAlgebra :
    ¬ IsBiangularAlgebra (fun γ : Equiv.Perm (Fin 3) =>
      if γ = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) :=
  haveI : Nontrivial (Equiv.Perm (Fin 3)) := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  not_isBiangularAlgebra_concentrated

/-- In `K` graded by `π` and concentrated in degree `1`, the piece at `γ ≠ 1` is zero. -/
theorem concentrated_subsingleton [DecidableEq π] {γ : π} (hγ : γ ≠ 1) :
    Subsingleton ↥((fun γ : π => if γ = 1 then (⊤ : Submodule K K) else ⊥) γ) :=
  ⟨fun x y => Subtype.ext (by
    have hx := x.2
    have hy := y.2
    simp only [if_neg hγ, Submodule.mem_bot] at hx hy
    rw [hx, hy])⟩

/-- `K`, graded by a group `π` and concentrated in degree `1`, is a π-algebra. -/
theorem isGroupGradedAlgebra_concentrated [DecidableEq π] :
    IsGroupGradedAlgebra (fun γ : π => if γ = 1 then (⊤ : Submodule K K) else ⊥) := by
  refine
    { independent := fun i => ?_
      iSup_eq_top := top_le_iff.1 (le_iSup_of_le 1 (if_pos rfl).ge)
      one_mem := ?_
      mul_mem := fun α β a b ha hb => ?_
      projective := fun γ => ?_
      finite := fun γ => ?_ }
  · by_cases hi : i = 1
    · subst hi
      exact Disjoint.mono_right (iSup₂_le fun j hj =>
        show (if j = 1 then (⊤ : Submodule K K) else ⊥) ≤ ⊥ from (if_neg hj).le) disjoint_bot_right
    · exact Disjoint.mono_left
        (show (if i = 1 then (⊤ : Submodule K K) else ⊥) ≤ ⊥ from (if_neg hi).le) disjoint_bot_left
  · show (1 : K) ∈ (if (1 : π) = 1 then (⊤ : Submodule K K) else ⊥)
    rw [if_pos rfl]
    exact Submodule.mem_top
  · by_cases hα : α = 1
    · by_cases hβ : β = 1
      · show a * b ∈ (if α * β = 1 then (⊤ : Submodule K K) else ⊥)
        rw [if_pos (by rw [hα, hβ, mul_one])]
        exact Submodule.mem_top
      · simp only [if_neg hβ, Submodule.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [if_neg hα, Submodule.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _
  · by_cases hγ : γ = 1
    · exact Module.Projective.of_equiv
        ((LinearEquiv.ofEq _ ⊤ (if_pos hγ)).trans Submodule.topEquiv).symm
    · exact Module.Projective.of_equiv (LinearEquiv.ofEq ⊥ _ (if_neg hγ).symm)
  · by_cases hγ : γ = 1
    · exact Module.Finite.equiv ((LinearEquiv.ofEq _ ⊤ (if_pos hγ)).trans Submodule.topEquiv).symm
    · exact Module.Finite.equiv (LinearEquiv.ofEq ⊥ _ (if_neg hγ).symm)

/-- The identification with `K` of the piece at `1` of `K` concentrated in degree `1`. -/
def concentratedEquivOne [DecidableEq π] :
    ↥((fun γ : π => if γ = 1 then (⊤ : Submodule K K) else ⊥) 1) ≃ₗ[K] K :=
  (LinearEquiv.ofEq _ ⊤ (by simp only [↓reduceIte])).trans Submodule.topEquiv

/-- In `ℚ` concentrated in degree `1`, the pairing `η` at the neutral element is the product. -/
theorem concentrated_traceForm_one [DecidableEq π]
    (h : IsGroupGradedAlgebra (fun γ : π => if γ = 1 then (⊤ : Submodule ℚ ℚ) else ⊥))
    (a : ↥((fun γ : π => if γ = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) 1))
    (b : ↥((fun γ : π => if γ = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) 1⁻¹)) :
    h.traceForm 1 a b = (a : ℚ) * b := by
  rw [IsGroupGradedAlgebra.traceForm_apply,
    pieceTrace_of_equiv _ 1 (concentratedEquivOne (π := π) (K := ℚ))]
  exact mul_one ((a : ℚ) * b)

/-- In `ℚ` concentrated in degree `1`, every pairing `η` of (7.1.b) is perfect. -/
theorem concentrated_isPerfPair [DecidableEq π]
    (h : IsGroupGradedAlgebra (fun γ : π => if γ = 1 then (⊤ : Submodule ℚ ℚ) else ⊥)) (α : π) :
    (h.traceForm α).IsPerfPair := by
  have := h.finite α
  have := h.finite α⁻¹
  by_cases hα : α = 1
  · subst hα
    have h1 : (1 : ℚ) ∈ (fun γ : π => if γ = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) 1⁻¹ := by
      show (1 : ℚ) ∈ (if (1 : π)⁻¹ = 1 then (⊤ : Submodule ℚ ℚ) else ⊥)
      rw [if_pos inv_one]
      exact Submodule.mem_top
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
      ((injective_iff_map_eq_zero _).2 fun b hb => ?_)
    · have := LinearMap.congr_fun ha ⟨1, h1⟩
      simp only [concentrated_traceForm_one, LinearMap.zero_apply, mul_one] at this
      exact Subtype.ext this
    · have := LinearMap.congr_fun hb ⟨1, h.one_mem⟩
      simp only [LinearMap.flip_apply, concentrated_traceForm_one, LinearMap.zero_apply,
        one_mul] at this
      exact Subtype.ext this
  · have := concentrated_subsingleton (K := ℚ) hα
    have := concentrated_subsingleton (K := ℚ) (inv_ne_one.2 hα)
    exact LinearMap.IsPerfPair.of_injective (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _)

/-- The failing competitor over `S₃`, as a statement: `ℚ` concentrated in degree `1` is a
π-algebra whose pairings `η` are all perfect, and (7.1.a) fails there at `ℓ = 1`:
`Tr (id | L_{(0 1)}) ≠ Tr (id | L₁)`. -/
theorem perm3_concentrated_isGroupGradedAlgebra_perfect :
    ∃ h : IsGroupGradedAlgebra (fun γ : Equiv.Perm (Fin 3) =>
        if γ = 1 then (⊤ : Submodule ℚ ℚ) else ⊥),
      (∀ α, (h.traceForm α).IsPerfPair) ∧
        h.pieceTrace (Equiv.swap 0 1) LinearMap.id ≠ h.pieceTrace 1 LinearMap.id := by
  refine ⟨isGroupGradedAlgebra_concentrated, concentrated_isPerfPair _, ?_⟩
  have := concentrated_subsingleton (K := ℚ)
    (show Equiv.swap (0 : Fin 3) 1 ≠ 1 by decide)
  rw [pieceTrace_of_subsingleton,
    pieceTrace_of_equiv _ 1 (concentratedEquivOne (π := Equiv.Perm (Fin 3)) (K := ℚ))]
  simp only [LinearMap.id_coe, id_eq, LinearEquiv.apply_symm_apply]
  exact zero_ne_one

end Inhabitants

end BiangularSanity
