import Canon.RingTheory.Frobenius.Basic
import Canon.Lemmas.LieSuper.Supertrace
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.CategoryTheory.Iso
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section

namespace FrobeniusBasicSanity

open LinearMap

universe u

variable {K : Type u} [Field K]

section Form

variable {A : Type*} [CommRing A] [Algebra K A]

/-- The kernel of a functional contains no nonzero ideal exactly when the pairing
`(a, b) ↦ f (a b)` has no nonzero `a` orthogonal to everything: an ideal inside the kernel is
made of such elements, and such an element spans an ideal inside the kernel. So a Frobenius form
is a functional on a finite-dimensional algebra whose pairing is non-degenerate. -/
theorem isFrobeniusForm_iff_pairing (f : A →ₗ[K] K) :
    f.IsFrobeniusForm ↔ Module.Finite K A ∧ ∀ a : A, (∀ b : A, f (a * b) = 0) → a = 0 := by
  constructor
  · rintro ⟨hfin, hker⟩
    refine ⟨hfin, fun a ha => ?_⟩
    have h := hker (Ideal.span {a}) fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [mul_comm]
      exact ha c
    exact Ideal.span_singleton_eq_bot.1 h
  · rintro ⟨hfin, hpair⟩
    refine ⟨hfin, fun I hI => (Submodule.eq_bot_iff I).2 fun a ha => hpair a fun b => ?_⟩
    exact hI _ (I.mul_mem_right b ha)

/-- A Frobenius form does not vanish on a nonzero algebra: the zero functional contains the unit
ideal in its kernel. -/
theorem not_isFrobeniusForm_zero [Nontrivial A] : ¬ (0 : A →ₗ[K] K).IsFrobeniusForm := fun h =>
  top_ne_bot (h.eq_bot_of_le_ker ⊤ fun _ _ => rfl)

/-- The degenerate case: on the zero algebra the (zero) functional is a Frobenius form. -/
theorem isFrobeniusForm_of_subsingleton [Subsingleton A] (f : A →ₗ[K] K) : f.IsFrobeniusForm :=
  ⟨inferInstance, fun _ _ => Subsingleton.elim _ _⟩

/-- On a field extension of finite degree every nonzero functional is a Frobenius form, a field
having no ideals but `0` and itself. -/
theorem isFrobeniusForm_of_field {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    {f : L →ₗ[K] K} (hf : f ≠ 0) : f.IsFrobeniusForm := by
  refine ⟨inferInstance, fun I hI => (Ideal.eq_bot_or_top I).resolve_right fun htop => hf ?_⟩
  exact LinearMap.ext fun x => hI x (htop ▸ Submodule.mem_top)

end Form

/-- The ground field with the identity functional is a Frobenius algebra. -/
theorem isFrobeniusForm_id : (LinearMap.id : K →ₗ[K] K).IsFrobeniusForm :=
  isFrobeniusForm_of_field fun h => one_ne_zero (α := K) (by simpa using LinearMap.congr_fun h 1)

/-- A finite separable field extension `L/K` with its trace `Tr_{L/K}` is a Frobenius algebra. -/
theorem isFrobeniusForm_trace (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : (Algebra.trace K L).IsFrobeniusForm :=
  isFrobeniusForm_of_field (Algebra.trace_ne_zero K L)

/-- `K × K` with `f (a, b) = a + b`: the group algebra of the group with two elements in its
basis of idempotents. -/
theorem isFrobeniusForm_fst_add_snd :
    (LinearMap.fst K K K + LinearMap.snd K K K).IsFrobeniusForm := by
  refine (isFrobeniusForm_iff_pairing _).2 ⟨inferInstance, fun a ha => ?_⟩
  have h1 := ha (1, 0)
  have h2 := ha (0, 1)
  simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_mul,
    Prod.snd_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact Prod.ext h1 h2

/-- `K × K` with `f (a, b) = a` is not a Frobenius algebra: the ideal `0 × K` lies in the
kernel. -/
theorem not_isFrobeniusForm_fst : ¬ (LinearMap.fst K K K).IsFrobeniusForm := fun h => by
  have h0 := ((isFrobeniusForm_iff_pairing _).1 h).2 (0, 1) fun b => by simp
  exact one_ne_zero (congrArg Prod.snd h0)

/-- The truncated polynomial algebra `K[x]/(x²)` (the dual numbers) with `f (a + b x) = b`, the
functional dual to `x`, is a Frobenius algebra. -/
theorem isFrobeniusForm_dualNumber_snd :
    (TrivSqZeroExt.sndHom K K : DualNumber K →ₗ[K] K).IsFrobeniusForm := by
  refine (isFrobeniusForm_iff_pairing _).2
    ⟨inferInstanceAs (Module.Finite K (K × K)), fun a ha => ?_⟩
  have h1 := ha 1
  have h2 := ha DualNumber.eps
  rw [mul_one, TrivSqZeroExt.sndHom_apply] at h1
  rw [TrivSqZeroExt.sndHom_apply, DualNumber.snd_mul] at h2
  simp only [DualNumber.fst_eps, DualNumber.snd_eps, mul_zero, mul_one, add_zero] at h2
  exact TrivSqZeroExt.ext h2 h1

/-- The dual numbers with `f (a + b x) = a`, the functional dual to `1`, are not a Frobenius
algebra: the ideal `(x)` lies in the kernel. -/
theorem not_isFrobeniusForm_dualNumber_fst :
    ¬ (TrivSqZeroExt.fstHom K K K : DualNumber K →ₐ[K] K).toLinearMap.IsFrobeniusForm := fun h => by
  have h0 := ((isFrobeniusForm_iff_pairing _).1 h).2 DualNumber.eps fun b => by
    simp [TrivSqZeroExt.fst_mul]
  exact one_ne_zero (α := K) (by simpa using congrArg TrivSqZeroExt.snd h0)

/-- No functional makes the field of rational functions `K(x)` a Frobenius algebra over `K`: it is
not finite-dimensional, although its only ideals are `0` and itself. -/
theorem not_isFrobeniusForm_ratFunc (f : RatFunc K →ₗ[K] K) : ¬ f.IsFrobeniusForm := fun h =>
  haveI : Module.Finite K (RatFunc K) := h.finite
  Algebra.transcendental_iff_not_isAlgebraic.1 (RatFunc.transcendental (K := K))
    (Algebra.IsAlgebraic.of_finite K (RatFunc K))

section Bundled

universe v

/-- The ground field as a Frobenius algebra, with the identity functional. -/
def ofField (K : Type u) [Field K] : CommFrobeniusAlgebra.{u, u} K where
  carrier := K
  form := LinearMap.id
  isFrobeniusForm := isFrobeniusForm_id

/-- `K × K` as a Frobenius algebra, with `f (a, b) = a + b`. -/
def prodSum (K : Type u) [Field K] : CommFrobeniusAlgebra.{u, u} K where
  carrier := K × K
  form := LinearMap.fst K K K + LinearMap.snd K K K
  isFrobeniusForm := isFrobeniusForm_fst_add_snd

/-- The dual numbers `K[x]/(x²)` as a Frobenius algebra, with `f (a + b x) = b`. -/
def dualNumber (K : Type u) [Field K] : CommFrobeniusAlgebra.{u, u} K where
  carrier := DualNumber K
  form := TrivSqZeroExt.sndHom K K
  isFrobeniusForm := isFrobeniusForm_dualNumber_snd

/-- The algebra of a Frobenius algebra is finite-dimensional. -/
theorem finite_carrier (A : CommFrobeniusAlgebra.{u, v} K) : Module.Finite K A :=
  A.isFrobeniusForm.finite

/-- The pairing `(a, b) ↦ f (a b)` of a Frobenius algebra is non-degenerate. -/
theorem eq_zero_of_form_mul_eq_zero (A : CommFrobeniusAlgebra.{u, v} K) (a : A)
    (h : ∀ b : A, A.form (a * b) = 0) : a = 0 :=
  ((isFrobeniusForm_iff_pairing A.form).1 A.isFrobeniusForm).2 a h

/-- The form of a nonzero Frobenius algebra is not the zero functional. -/
theorem form_ne_zero (A : CommFrobeniusAlgebra.{u, v} K) [Nontrivial A] : A.form ≠ 0 := fun h =>
  not_isFrobeniusForm_zero (h ▸ A.isFrobeniusForm)

/-- `K × K` as a Frobenius algebra with `f (a, b) = a + 2 b`, when `2 ≠ 0` in `K`. -/
def prodWeighted (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) : CommFrobeniusAlgebra.{u, u} K where
  carrier := K × K
  form := LinearMap.fst K K K + (2 : K) • LinearMap.snd K K K
  isFrobeniusForm := by
    refine (isFrobeniusForm_iff_pairing _).2 ⟨inferInstance, fun a ha => ?_⟩
    have h1 := ha (1, 0)
    have h3 := ha (0, 1)
    simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.smul_apply,
      LinearMap.snd_apply, Prod.fst_mul, Prod.snd_mul, mul_one, mul_zero, smul_eq_mul, add_zero,
      zero_add] at h1 h3
    exact Prod.ext h1 ((mul_eq_zero.1 h3).resolve_left h2)

/-- The form is part of the data: on the one algebra `K × K` the Frobenius forms
`(a, b) ↦ a + b` and `(a, b) ↦ a + 2 b` differ. -/
theorem prodSum_form_ne_prodWeighted_form (h2 : (2 : K) ≠ 0) :
    (prodSum K).form ≠ (prodWeighted K h2).form := fun h => by
  have h1 : (LinearMap.fst K K K + LinearMap.snd K K K) ((0, 1) : K × K) =
      (LinearMap.fst K K K + (2 : K) • LinearMap.snd K K K) ((0, 1) : K × K) :=
    LinearMap.congr_fun h (0, 1)
  simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_one, zero_add] at h1
  exact one_ne_zero (α := K) (by linear_combination -h1)

end Bundled

section SuperTrace

section Graded

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]

/-- The parity involution sends a vector to its even component minus its odd component. -/
theorem parityInvolution_apply (v : V) :
    parityInvolution 𝒱 v = (DirectSum.decompose 𝒱 v 0 : V) - (DirectSum.decompose 𝒱 v 1 : V) :=
  rfl

/-- The parity involution fixes even vectors. -/
theorem parityInvolution_apply_of_mem_zero {v : V} (hv : v ∈ 𝒱 0) : parityInvolution 𝒱 v = v := by
  rw [parityInvolution_apply, DirectSum.decompose_of_mem_same 𝒱 hv,
    DirectSum.decompose_of_mem_ne 𝒱 hv (by decide), sub_zero]

/-- The parity involution negates odd vectors. -/
theorem parityInvolution_apply_of_mem_one {v : V} (hv : v ∈ 𝒱 1) : parityInvolution 𝒱 v = -v := by
  rw [parityInvolution_apply, DirectSum.decompose_of_mem_same 𝒱 hv,
    DirectSum.decompose_of_mem_ne 𝒱 hv (by decide), zero_sub]

/-- The supertrace of `f` is the trace of `f` composed with the parity involution. -/
theorem superTrace_apply (f : Module.End R V) :
    superTrace 𝒱 f = LinearMap.trace R V (parityInvolution 𝒱 * f) :=
  rfl

/-- Every vector is the sum of its even and its odd component. -/
theorem decompose_zero_add_decompose_one (v : V) :
    (DirectSum.decompose 𝒱 v 0 : V) + (DirectSum.decompose 𝒱 v 1 : V) = v := by
  have h := congrArg (DirectSum.decompose 𝒱).symm (DirectSum.sum_univ_of (DirectSum.decompose 𝒱 v))
  rw [DirectSum.decompose_symm_sum, Equiv.symm_apply_apply] at h
  simp only [DirectSum.decompose_symm_of] at h
  exact (Fin.sum_univ_two (fun i : ZMod 2 => (DirectSum.decompose 𝒱 v i : V))).symm.trans h

/-- The parity involution squares to the identity. -/
theorem parityInvolution_mul_self : parityInvolution 𝒱 * parityInvolution 𝒱 = 1 := by
  ext v
  rw [Module.End.mul_apply, Module.End.one_apply]
  conv_lhs => rw [← decompose_zero_add_decompose_one 𝒱 v]
  rw [map_add, parityInvolution_apply_of_mem_zero 𝒱 (SetLike.coe_mem _),
    parityInvolution_apply_of_mem_one 𝒱 (SetLike.coe_mem _), map_add, map_neg,
    parityInvolution_apply_of_mem_zero 𝒱 (SetLike.coe_mem _),
    parityInvolution_apply_of_mem_one 𝒱 (SetLike.coe_mem _), neg_neg]
  exact decompose_zero_add_decompose_one 𝒱 v

/-- An even endomorphism, one that maps each `V_j` into `V_j`, commutes with the parity
involution. -/
theorem parityInvolution_mul_of_even (f : Module.End R V) (hf : ∀ i, ∀ v ∈ 𝒱 i, f v ∈ 𝒱 i) :
    parityInvolution 𝒱 * f = f * parityInvolution 𝒱 := by
  ext v
  rw [Module.End.mul_apply, Module.End.mul_apply]
  conv_lhs => rw [← decompose_zero_add_decompose_one 𝒱 v]
  conv_rhs => rw [← decompose_zero_add_decompose_one 𝒱 v]
  rw [map_add, map_add, map_add, map_add,
    parityInvolution_apply_of_mem_zero 𝒱 (SetLike.coe_mem _),
    parityInvolution_apply_of_mem_one 𝒱 (SetLike.coe_mem _),
    parityInvolution_apply_of_mem_zero 𝒱 (hf 0 _ (SetLike.coe_mem _)),
    parityInvolution_apply_of_mem_one 𝒱 (hf 1 _ (SetLike.coe_mem _)), map_neg]

/-- An odd endomorphism, one that maps each `V_j` into `V_{j+1}`, anticommutes with the parity
involution. -/
theorem parityInvolution_mul_of_odd (f : Module.End R V)
    (hf : ∀ i, ∀ v ∈ 𝒱 i, f v ∈ 𝒱 (i + 1)) :
    parityInvolution 𝒱 * f = -(f * parityInvolution 𝒱) := by
  ext v
  rw [LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply]
  conv_lhs => rw [← decompose_zero_add_decompose_one 𝒱 v]
  conv_rhs => rw [← decompose_zero_add_decompose_one 𝒱 v]
  rw [map_add, map_add, map_add, map_add,
    parityInvolution_apply_of_mem_zero 𝒱 (SetLike.coe_mem _),
    parityInvolution_apply_of_mem_one 𝒱 (SetLike.coe_mem _),
    parityInvolution_apply_of_mem_one 𝒱 (hf 0 _ (SetLike.coe_mem _)),
    parityInvolution_apply_of_mem_zero 𝒱 (hf 1 _ (SetLike.coe_mem _)), map_neg]
  abel

/-- Supersymmetry, even case: an even endomorphism may be moved across a product under the
supertrace. -/
theorem superTrace_mul_comm_of_even (f g : Module.End R V) (hf : ∀ i, ∀ v ∈ 𝒱 i, f v ∈ 𝒱 i) :
    superTrace 𝒱 (f * g) = superTrace 𝒱 (g * f) := by
  rw [superTrace_apply, superTrace_apply, ← mul_assoc, parityInvolution_mul_of_even 𝒱 f hf,
    mul_assoc, trace_mul_comm, mul_assoc]

/-- Supersymmetry, odd case: moving an odd endomorphism across a product changes the sign of the
supertrace, so the supertrace is not a trace in the ordinary sense. -/
theorem superTrace_mul_anticomm_of_odd (f g : Module.End R V)
    (hf : ∀ i, ∀ v ∈ 𝒱 i, f v ∈ 𝒱 (i + 1)) :
    superTrace 𝒱 (f * g) = -superTrace 𝒱 (g * f) := by
  rw [superTrace_apply, superTrace_apply, ← mul_assoc, parityInvolution_mul_of_odd 𝒱 f hf,
    neg_mul, map_neg, mul_assoc, trace_mul_comm, mul_assoc]

/-- The even and the odd part of a decomposition are complementary submodules. -/
theorem isCompl_zero_one : IsCompl (𝒱 0) (𝒱 1) :=
  (DirectSum.isInternal_submodule_iff_isCompl 𝒱 (i := 0) (j := 1) (by decide)
    (Set.ext fun i => by
      have h : i = 0 ∨ i = 1 := by revert i; decide
      simpa using h)).1 (DirectSum.Decomposition.isInternal 𝒱)

/-- Link with the supertrace `LieSuper.supertrace` of the library's Lie superalgebras, which takes
the even and the odd part as two complementary submodules: the two agree. -/
theorem superTrace_eq_lieSuper_supertrace (hc : IsCompl (𝒱 0) (𝒱 1)) :
    superTrace 𝒱 = LieSuper.supertrace 𝒱 hc := by
  have hP : LieSuper.parityOperator 𝒱 hc = parityInvolution 𝒱 :=
    LieSuper.linearMap_ext_of_parts 𝒱 hc fun a x hx => by
      rcases ZMod.two_eq_zero_or_one a with rfl | rfl
      · rw [LieSuper.parityOperator_apply_of_mem_zero 𝒱 hc hx,
          parityInvolution_apply_of_mem_zero 𝒱 hx]
      · rw [LieSuper.parityOperator_apply_of_mem_one 𝒱 hc hx,
          parityInvolution_apply_of_mem_one 𝒱 hx]
  ext f
  rw [LieSuper.supertrace_apply, hP, superTrace_apply]

/-- Link with the supertrace `Matrix.supertrace` of square matrices: in a basis of homogeneous
vectors, `b a` of degree `ε a`, the supertrace of an endomorphism is the supertrace of its
matrix, the sum of the diagonal entries at even basis vectors minus the sum of those at odd
ones. -/
theorem superTrace_eq_matrix_supertrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) (ε : ι → ZMod 2) (hb : ∀ a, b a ∈ 𝒱 (ε a)) (f : Module.End R V) :
    superTrace 𝒱 f = Matrix.supertrace ε (LinearMap.toMatrix b b f) := by
  rw [superTrace_eq_lieSuper_supertrace 𝒱 (isCompl_zero_one 𝒱),
    LieSuper.supertrace_eq_matrix_supertrace 𝒱 (isCompl_zero_one 𝒱) b ε hb]

end Graded

section Blocks

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱]

/-- The diagonal block `f_{jj} : V_j → V_j` of an endomorphism `f`: restrict `f` to `V_j` and
project the result onto `V_j` along the other summand. -/
def diagonalBlock (j : ZMod 2) (f : Module.End K V) : Module.End K (𝒱 j) :=
  (DirectSum.component K (ZMod 2) (fun i => 𝒱 i) j ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap) ∘ₗ f ∘ₗ (𝒱 j).subtype

omit [FiniteDimensional K V] in
/-- The diagonal block is the projection of the restriction, vector by vector. -/
theorem diagonalBlock_apply (j : ZMod 2) (f : Module.End K V) (v : 𝒱 j) :
    diagonalBlock 𝒱 j f v = DirectSum.decompose 𝒱 (f v) j :=
  rfl

/-- The supertrace is the trace of the even diagonal block minus the trace of the odd one:
`sTr f = Tr f₀₀ − Tr f₁₁`. -/
theorem superTrace_eq_trace_sub_trace (f : Module.End K V) :
    superTrace 𝒱 f =
      LinearMap.trace K (𝒱 0) (diagonalBlock 𝒱 0 f) - LinearMap.trace K (𝒱 1) (diagonalBlock 𝒱 1 f) := by
  unfold diagonalBlock
  rw [trace_comp_comm' (f ∘ₗ (𝒱 0).subtype) _, trace_comp_comm' (f ∘ₗ (𝒱 1).subtype) _, ← map_sub]
  change LinearMap.trace K V (parityInvolution 𝒱 * f) = _
  rw [trace_mul_comm]
  congr 1
  change f ∘ₗ parityInvolution 𝒱 = _
  unfold parityInvolution
  rw [comp_sub]
  rfl

/-- The supertrace of the identity is the super dimension `dim V₀ − dim V₁` (for the cohomology
of a manifold graded by parity of degree: the Euler characteristic), whereas its trace is the
dimension `dim V`. -/
theorem superTrace_one :
    superTrace 𝒱 1 = (Module.finrank K (𝒱 0) : K) - (Module.finrank K (𝒱 1) : K) := by
  have h : ∀ j : ZMod 2, diagonalBlock 𝒱 j 1 = 1 := fun j => by
    ext v
    exact DirectSum.decompose_of_mem_same 𝒱 v.2
  rw [superTrace_eq_trace_sub_trace, h, h, trace_one, trace_one]

end Blocks

section OneOne

variable (K)

/-- The grading of `K × K` of super dimension `(1|1)`: the first coordinate axis is even and the
second one is odd. -/
def oneOneGrading : ZMod 2 → Submodule K (K × K) := fun i =>
  if i = 0 then LinearMap.range (LinearMap.inl K K K) else LinearMap.range (LinearMap.inr K K K)

/-- The two coordinate axes are complementary. -/
theorem oneOneGrading_isInternal : DirectSum.IsInternal (oneOneGrading K) :=
  (DirectSum.isInternal_submodule_iff_isCompl (oneOneGrading K) (i := 0) (j := 1) (by decide)
    (Set.ext fun i => by
      have h : i = 0 ∨ i = 1 := by revert i; decide
      simpa using h)).2 LinearMap.isCompl_range_inl_inr

/-- The decomposition of `K × K` into its two coordinate axes. -/
@[instance_reducible]
def oneOneDecomposition : DirectSum.Decomposition (oneOneGrading K) :=
  (oneOneGrading_isInternal K).chooseDecomposition

attribute [local instance] oneOneDecomposition

/-- The endomorphism of `K × K` with matrix `!![a, b; c, d]`. -/
def blockEnd (a b c d : K) : Module.End K (K × K) :=
  (LinearMap.inl K K K).comp (a • LinearMap.fst K K K + b • LinearMap.snd K K K) +
    (LinearMap.inr K K K).comp (c • LinearMap.fst K K K + d • LinearMap.snd K K K)

theorem blockEnd_apply (a b c d : K) (x : K × K) :
    blockEnd K a b c d x = (a * x.1 + b * x.2, c * x.1 + d * x.2) := by
  simp [blockEnd]

/-- On `K^{1|1}` the parity involution is `(x, y) ↦ (x, -y)`. -/
theorem parityInvolution_oneOneGrading_apply (x : K × K) :
    parityInvolution (oneOneGrading K) x = (x.1, -x.2) := by
  have h0 : ((x.1, 0) : K × K) ∈ oneOneGrading K 0 := ⟨x.1, rfl⟩
  have h1 : ((0, x.2) : K × K) ∈ oneOneGrading K 1 := ⟨x.2, rfl⟩
  have hx : x = (x.1, 0) + (0, x.2) := by simp
  conv_lhs => rw [hx]
  rw [map_add, parityInvolution_apply_of_mem_zero _ h0, parityInvolution_apply_of_mem_one _ h1]
  simp

/-- The supertrace on `gl(1|1)`: the matrix `!![a, b; c, d]` has supertrace `a - d`. -/
theorem superTrace_blockEnd (a b c d : K) :
    superTrace (oneOneGrading K) (blockEnd K a b c d) = a - d := by
  rw [superTrace_apply, trace_eq_matrix_trace K (Module.Basis.finTwoProd K), Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, parityInvolution_oneOneGrading_apply, blockEnd_apply]
  ring

/-- The ordinary trace of the same matrix is `a + d`. -/
theorem trace_blockEnd (a b c d : K) : LinearMap.trace K (K × K) (blockEnd K a b c d) = a + d := by
  rw [trace_eq_matrix_trace K (Module.Basis.finTwoProd K), Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, blockEnd_apply]

/-- The form `⟨x, y⟩ = sTr (x y)` on `gl(1|1)` in coordinates. -/
theorem superTrace_blockEnd_mul (a b c d a' b' c' d' : K) :
    superTrace (oneOneGrading K) (blockEnd K a b c d * blockEnd K a' b' c' d') =
      a * a' + b * c' - c * b' - d * d' := by
  have h : blockEnd K a b c d * blockEnd K a' b' c' d' =
      blockEnd K (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
    ext <;> simp [blockEnd_apply]
  rw [h, superTrace_blockEnd]
  ring

/-- A value that tells the supertrace from the trace and fixes its sign: the projection onto the
odd axis of `ℚ^{1|1}` has supertrace `-1` (and trace `1`). -/
theorem superTrace_oddProjection :
    superTrace (oneOneGrading ℚ) (blockEnd ℚ 0 0 0 1) = -1 := by
  rw [superTrace_blockEnd]
  norm_num

/-- The projection onto the even axis of `ℚ^{1|1}` has supertrace `1`. -/
theorem superTrace_evenProjection :
    superTrace (oneOneGrading ℚ) (blockEnd ℚ 1 0 0 0) = 1 := by
  rw [superTrace_blockEnd]
  norm_num

/-- The identity of `ℚ^{1|1}` has supertrace `0`, although its trace is `2`. -/
theorem superTrace_oneOne_one : superTrace (oneOneGrading ℚ) 1 = 0 := by
  have h : (1 : Module.End ℚ (ℚ × ℚ)) = blockEnd ℚ 1 0 0 1 := by
    ext <;> simp [blockEnd_apply]
  rw [h, superTrace_blockEnd]
  norm_num

/-- The supertrace is not symmetric: for the odd matrices `E₁₂` and `E₂₁` of `gl(1|1)` the two
products have supertraces `1` and `-1`. -/
theorem superTrace_not_symmetric :
    superTrace (oneOneGrading ℚ) (blockEnd ℚ 0 1 0 0 * blockEnd ℚ 0 0 1 0) ≠
      superTrace (oneOneGrading ℚ) (blockEnd ℚ 0 0 1 0 * blockEnd ℚ 0 1 0 0) := by
  rw [superTrace_blockEnd_mul, superTrace_blockEnd_mul]
  norm_num

end OneOne

end SuperTrace

end FrobeniusBasicSanity

end

noncomputable section

namespace CommFrobeniusAlgebra.HomSanity

open CategoryTheory FrobeniusBasicSanity

universe u v

variable {K : Type u} [Field K]

/-- The identity morphism is the identity map. -/
theorem id_toAlgEquiv_apply (A : CommFrobeniusAlgebra.{u, v} K) (a : A) :
    (𝟙 A : A ⟶ A).toAlgEquiv a = a := rfl

/-- Composition of morphisms is composition of maps. -/
theorem comp_toAlgEquiv_apply {A B C : CommFrobeniusAlgebra.{u, v} K} (f : A ⟶ B) (g : B ⟶ C)
    (a : A) : (f ≫ g).toAlgEquiv a = g.toAlgEquiv (f.toAlgEquiv a) := rfl

/-- A morphism carries the Frobenius form of its source to that of its target:
`f' ∘ ψ = f`. -/
theorem form_comp_toAlgEquiv {A B : CommFrobeniusAlgebra.{u, v} K} (f : A ⟶ B) :
    B.form ∘ₗ f.toAlgEquiv.toLinearMap = A.form :=
  LinearMap.ext f.form_apply

/-- A morphism is a bijective map. -/
theorem bijective_toAlgEquiv {A B : CommFrobeniusAlgebra.{u, v} K} (f : A ⟶ B) :
    Function.Bijective f.toAlgEquiv :=
  f.toAlgEquiv.bijective

/-- The inverse map of a morphism is a morphism: it preserves the forms in the other
direction. -/
theorem form_symm_apply {A B : CommFrobeniusAlgebra.{u, v} K} (f : A ⟶ B) (b : B) :
    A.form (f.toAlgEquiv.symm b) = B.form b := by
  rw [← f.form_apply, AlgEquiv.apply_symm_apply]

/-- Every morphism of `Frob/K` is an isomorphism of the category: `Frob/K` is a groupoid. -/
theorem isIso_hom {A B : CommFrobeniusAlgebra.{u, v} K} (f : A ⟶ B) : IsIso f :=
  ⟨⟨⟨f.toAlgEquiv.symm, form_symm_apply f⟩,
    Hom.ext (AlgEquiv.ext fun a => f.toAlgEquiv.symm_apply_apply a),
    Hom.ext (AlgEquiv.ext fun b => f.toAlgEquiv.apply_symm_apply b)⟩⟩

/-- A morphism preserves the value of the form on the unit. -/
theorem form_one_eq_of_hom {A B : CommFrobeniusAlgebra.{u, v} K} (f : A ⟶ B) :
    B.form 1 = A.form 1 := by
  rw [← f.form_apply, map_one f.toAlgEquiv]

/-- The same, over the rationals: a morphism preserves the value of the form on the unit. -/
theorem form_one_eq_of_hom_rat {A B : CommFrobeniusAlgebra.{0, 0} ℚ} (f : A ⟶ B) :
    B.form 1 = A.form 1 :=
  form_one_eq_of_hom f

/-- The same, over the rationals: every morphism is an isomorphism of the category. -/
theorem isIso_hom_rat {A B : CommFrobeniusAlgebra.{0, 0} ℚ} (f : A ⟶ B) : IsIso f :=
  isIso_hom f

/-- Example: exchanging the two factors is a morphism from `K × K` with the form
`(a, b) ↦ a + b` to itself, and it is not the identity. -/
theorem exists_hom_prodSum_swap :
    ∃ f : prodSum K ⟶ prodSum K, ∀ a b : K, f.toAlgEquiv (a, b) = (b, a) :=
  ⟨⟨AlgEquiv.ofAlgHom (AlgHom.prod (AlgHom.snd K K K) (AlgHom.fst K K K))
      (AlgHom.prod (AlgHom.snd K K K) (AlgHom.fst K K K)) (AlgHom.ext fun _ => rfl)
      (AlgHom.ext fun _ => rfl), fun _ => add_comm _ _⟩, fun _ _ => rfl⟩

/-- Non-example: the forms `(a, b) ↦ a + b` and `(a, b) ↦ a + 2 b` make the one algebra `K × K`
into two objects of `Frob/K` with no morphism between them, since they take the values `2` and
`3` on the unit. -/
theorem isEmpty_hom_prodSum_prodWeighted (h2 : (2 : K) ≠ 0) :
    IsEmpty (prodSum K ⟶ prodWeighted K h2) := by
  refine ⟨fun f => ?_⟩
  have h := form_one_eq_of_hom f
  have h1 : (prodWeighted K h2).form 1 = 1 + 2 * 1 := rfl
  have h3 : (prodSum K).form 1 = 1 + 1 := rfl
  rw [h1, h3] at h
  exact one_ne_zero (α := K) (by linear_combination h)

/-- Non-example: there is no morphism from the ground field to `K × K`, whatever the forms,
because a morphism is bijective and the dimensions differ. -/
theorem isEmpty_hom_ofField_prodSum : IsEmpty (ofField K ⟶ prodSum K) := by
  refine ⟨fun f => ?_⟩
  have h := f.toAlgEquiv.toLinearEquiv.finrank_eq
  have h1 : Module.finrank K (ofField K) = 1 := Module.finrank_self K
  have h2 : Module.finrank K (prodSum K) = 2 := by
    show Module.finrank K (K × K) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  omega

end CommFrobeniusAlgebra.HomSanity

end

noncomputable section

namespace CommFrobeniusAlgebra.PiSanity

open CategoryTheory FrobeniusBasicSanity

universe u v

section Laws

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The functional of the direct sum: `μ (a_1, …, a_n) = Σ_i μ_i (a_i)`. -/
theorem pi_form_apply (A : ι → CommFrobeniusAlgebra.{u, v} K) (a : pi A) :
    (pi A).form a = ∑ i, (A i).form (a i) := by
  have h : ∀ b : ∀ i, A i,
      (LinearMap.lsum K (fun i => A i) K fun i => (A i).form) b = ∑ i, (A i).form (b i) :=
    fun b => by simp [LinearMap.lsum_apply, LinearMap.sum_apply]
  exact h a

/-- Multiplication in the direct sum is componentwise. -/
theorem pi_mul_apply (A : ι → CommFrobeniusAlgebra.{u, v} K) (a b : pi A) (i : ι) :
    (a * b) i = a i * b i := rfl

/-- Addition in the direct sum is componentwise. -/
theorem pi_add_apply (A : ι → CommFrobeniusAlgebra.{u, v} K) (a b : pi A) (i : ι) :
    (a + b) i = a i + b i := rfl

/-- Scalars act on the direct sum componentwise. -/
theorem pi_smul_apply (A : ι → CommFrobeniusAlgebra.{u, v} K) (c : K) (a : pi A) (i : ι) :
    (c • a) i = c • a i := rfl

/-- The unit of the direct sum is `(1, …, 1)`. -/
theorem pi_one_apply (A : ι → CommFrobeniusAlgebra.{u, v} K) (i : ι) :
    (1 : pi A) i = 1 := rfl

/-- On the `i`-th summand, embedded as the families that vanish away from `i`, the functional of
the direct sum restricts to `μ_i`. -/
theorem pi_form_single (A : ι → CommFrobeniusAlgebra.{u, v} K) (i : ι) (x : A i) :
    (pi A).form (Pi.single i x) = (A i).form x := by
  refine (pi_form_apply A (Pi.single i x)).trans ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

/-- The value of the functional on the unit is the sum of the values on the units of the
summands. -/
theorem pi_form_one (A : ι → CommFrobeniusAlgebra.{u, v} K) :
    (pi A).form 1 = ∑ i, (A i).form 1 :=
  pi_form_apply A 1

/-- The dimension of the direct sum is the sum of the dimensions of the summands. -/
theorem finrank_pi (A : ι → CommFrobeniusAlgebra.{u, v} K) :
    Module.finrank K (pi A) = ∑ i, Module.finrank K (A i) := by
  have : ∀ i, Module.Finite K (A i) := fun i => (A i).isFrobeniusForm.finite
  exact Module.finrank_pi_fintype K

/-- The direct sum is functorial: isomorphisms of Frobenius algebras `A_i → B_i` assemble to an
isomorphism of the direct sums that acts componentwise. -/
theorem exists_hom_pi_of_hom {A B : ι → CommFrobeniusAlgebra.{u, v} K} (f : ∀ i, A i ⟶ B i) :
    ∃ g : pi A ⟶ pi B, ∀ (a : pi A) (i : ι), g.toAlgEquiv a i = (f i).toAlgEquiv (a i) :=
  ⟨⟨AlgEquiv.piCongrRight fun i => (f i).toAlgEquiv, fun a => by
      rw [pi_form_apply, pi_form_apply]
      exact Finset.sum_congr rfl fun i _ => (f i).form_apply (a i)⟩, fun _ _ => rfl⟩

/-- The direct sum does not depend on the order of the summands: renumbering them along a
bijection of index sets gives an isomorphic Frobenius algebra. -/
theorem exists_hom_pi_comp_equiv {κ : Type v} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (A : ι → CommFrobeniusAlgebra.{u, v} K) :
    ∃ g : pi A ⟶ pi fun k => A (e k), ∀ (a : pi A) (k : κ), g.toAlgEquiv a k = a (e k) :=
  ⟨⟨AlgEquiv.piCongrLeft' K (fun i => A i) e.symm, fun a => by
      rw [pi_form_apply, pi_form_apply]
      exact Equiv.sum_comp e fun i => (A i).form (a i)⟩, fun _ _ => rfl⟩

/-- The direct sum of a single Frobenius algebra is that algebra, with its own functional. -/
theorem exists_hom_pi_of_unique [Unique ι] (A : ι → CommFrobeniusAlgebra.{u, v} K) :
    ∃ g : pi A ⟶ A default, ∀ a : pi A, g.toAlgEquiv a = a default :=
  ⟨⟨AlgEquiv.ofRingEquiv (f := RingEquiv.piUnique fun i => A i) fun _ => rfl, fun a => by
      rw [pi_form_apply, Fintype.sum_unique]
      rfl⟩, fun _ => rfl⟩

/-- The degenerate case: the empty direct sum is the zero algebra. -/
theorem subsingleton_pi_of_isEmpty [IsEmpty ι] (A : ι → CommFrobeniusAlgebra.{u, v} K) :
    Subsingleton (pi A) :=
  inferInstanceAs (Subsingleton (∀ i, A i))

/-- The zero algebra is neutral for the direct sum: a summand that is zero may be left out. -/
theorem exists_hom_pi_subtype_of_subsingleton (A : ι → CommFrobeniusAlgebra.{u, v} K) (i₀ : ι)
    [Subsingleton (A i₀)] :
    ∃ g : pi A ⟶ pi fun j : {j // j ≠ i₀} => A j,
      ∀ (a : pi A) (j : {j // j ≠ i₀}), g.toAlgEquiv a j = a j := by
  let φ : (∀ i, A i) →ₐ[K] ∀ j : {j // j ≠ i₀}, A j :=
    AlgHom.pi fun j : {j // j ≠ i₀} => Pi.evalAlgHom K (fun i => A i) j
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b hab => funext fun i => ?_, fun b => ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        exact Subsingleton.elim _ _
      · exact congrFun hab ⟨i, hi⟩
    · refine ⟨fun i => if hi : i = i₀ then 0 else b ⟨i, hi⟩, funext fun j => ?_⟩
      exact dif_neg j.2
  refine ⟨⟨AlgEquiv.ofBijective φ hφ, fun a => ?_⟩, fun _ _ => rfl⟩
  rw [pi_form_apply, pi_form_apply]
  have h0 : (A i₀).form (a i₀) = 0 := by rw [Subsingleton.elim (a i₀) 0, map_zero]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ i₀) fun i => (A i).form (a i)]
  have h1 : ∑ j : {j // ¬ j ≠ i₀}, (A j).form (a j) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj : (j : ι) = i₀ := not_not.1 j.2
      rw [hj]
      exact h0
  rw [h1, add_zero]
  rfl

end Laws

section Examples

/-- The value of the functional on a direct sum of two summands:
`f (x', x'') = f' (x') + f'' (x'')`. -/
theorem pi_fin_two_form_apply {K : Type u} [Field K] (A : Fin 2 → CommFrobeniusAlgebra.{u, 0} K)
    (a : pi A) : (pi A).form a = (A 0).form (a 0) + (A 1).form (a 1) := by
  rw [pi_form_apply, Fin.sum_univ_two]

/-- Example: `ℚ × ℚ` with the functional `(x, y) ↦ x + y`, the group algebra of the group with two
elements in its basis of idempotents, decomposes as the direct sum of two copies of the ground
field with the identity functional. -/
theorem exists_hom_prodSum_pi :
    ∃ g : prodSum ℚ ⟶ pi fun _ : Fin 2 => ofField ℚ,
      ∀ x y : ℚ, g.toAlgEquiv (x, y) 0 = x ∧ g.toAlgEquiv (x, y) 1 = y := by
  let φ : ℚ × ℚ →ₐ[ℚ] Fin 2 → ℚ :=
    AlgHom.pi (A := fun _ : Fin 2 => ℚ) ![AlgHom.fst ℚ ℚ ℚ, AlgHom.snd ℚ ℚ ℚ]
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b hab => Prod.ext (congrFun hab 0) (congrFun hab 1), fun b => ⟨(b 0, b 1), ?_⟩⟩
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨AlgEquiv.ofBijective φ hφ, fun a => ?_⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  rw [pi_fin_two_form_apply]
  rfl

/-- Non-example: the same algebra `ℚ × ℚ` with the functional `(x, y) ↦ x + 2 y` is not the direct
sum of two copies of the ground field with the identity functional: on the unit the first
functional is `3` and the second is `1 + 1`. -/
theorem isEmpty_hom_prodWeighted_pi :
    IsEmpty (prodWeighted ℚ two_ne_zero ⟶ pi fun _ : Fin 2 => ofField ℚ) := by
  refine ⟨fun f => ?_⟩
  have h := HomSanity.form_one_eq_of_hom f
  rw [pi_form_one, Fin.sum_univ_two] at h
  have h1 : (prodWeighted ℚ two_ne_zero).form 1 = 1 + 2 * 1 := rfl
  have h2 : (ofField ℚ).form 1 = 1 := rfl
  rw [h1, h2] at h
  norm_num at h

/-- Non-example: the dual numbers `K[x]/(x²)` are indecomposable. Whatever the functionals, they
are not a direct sum in which two summands are nonzero, because their only idempotents are `0`
and `1`. -/
theorem isEmpty_hom_dualNumber_pi {K : Type u} [Field K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : ι → CommFrobeniusAlgebra.{u, u} K) {i j : ι} (hij : i ≠ j) [Nontrivial (A i)]
    [Nontrivial (A j)] : IsEmpty (dualNumber K ⟶ pi A) := by
  refine ⟨fun f => ?_⟩
  have key : ∀ φ : DualNumber K ≃ₐ[K] ∀ k, A k, False := fun φ => by
    have hs : (Pi.single i 1 : ∀ k, A k) * Pi.single i 1 = Pi.single i 1 := by
      rw [← Pi.single_mul, mul_one]
    obtain ⟨e, he⟩ : ∃ e : DualNumber K, φ e = Pi.single i 1 := φ.surjective _
    have hee : e * e = e := φ.injective (by rw [map_mul, he, hs])
    have h1 : e.fst * e.fst = e.fst := by
      rw [← TrivSqZeroExt.fst_mul, hee]
    have h2 : e.fst * e.snd + e.snd * e.fst = e.snd := by
      rw [← DualNumber.snd_mul, hee]
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h1 with h | h
    · rw [h, zero_mul, mul_zero, add_zero] at h2
      have he0 : e = 0 := TrivSqZeroExt.ext h h2.symm
      rw [he0, map_zero] at he
      have := congrFun he i
      rw [Pi.single_eq_same] at this
      exact zero_ne_one this
    · rw [h, one_mul, mul_one] at h2
      have he1 : e = 1 := TrivSqZeroExt.ext h (by simpa using h2)
      rw [he1, map_one] at he
      have := congrFun he j
      rw [Pi.single_eq_of_ne hij.symm] at this
      exact one_ne_zero this
  exact key f.toAlgEquiv

end Examples

end CommFrobeniusAlgebra.PiSanity

end
