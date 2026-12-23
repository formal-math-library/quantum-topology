import Canon.RingTheory.GradedAlgebra.NonDegenerate
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith

noncomputable section

open TensorProduct GroupGrading

namespace NonDegenerateSanity

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L]

/-- The group algebra `kH` of a subgroup `H ≤ G`, graded by `H ⊆ G`, is a `G`-graded
algebra (Mathlib's `GradedAlgebra`, indexed by `Additive G`), with zero pieces off `H`.
Catalogue: qt-def-g-graded-algebra. -/
theorem subgroupAlgebra_gradedAlgebra (k : Type*) [CommRing k] {G : Type*} [Group G]
    [DecidableEq G] (H : Subgroup G) :
    Nonempty (GradedAlgebra (AddMonoidAlgebra.gradeBy k (MonoidHom.toAdditive H.subtype))) ∧
      ∀ g : G, g ∉ H →
        AddMonoidAlgebra.gradeBy k (MonoidHom.toAdditive H.subtype) (Additive.ofMul g) = ⊥ := by
  refine ⟨⟨inferInstance⟩, fun g hg => (Submodule.eq_bot_iff _).2 fun a ha => ?_⟩
  rw [← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_zero, ← Finsupp.support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have hm' : ((Additive.toMul m : H) : G) = g := (AddMonoidAlgebra.mem_gradeBy_iff ..).1 ha hm
  exact hg (hm' ▸ (Additive.toMul m).2)

/-- Non-instance: shifting the grading of `k[G]` by `c ≠ 1` (`single m r` placed in degree `m c`)
still splits `k[G]` into lines, but `1 = single 1 1` then lies in degree `c`, not in degree `1`:
this is not a `G`-graded algebra.
Catalogue: qt-def-g-graded-algebra. -/
theorem not_gradedAlgebra_shift (k : Type*) [CommRing k] [Nontrivial k] {G : Type*} [Group G]
    [DecidableEq G] {c : G} (hc : c ≠ 1) :
    IsEmpty (GradedAlgebra
      (AddMonoidAlgebra.gradeBy k fun m : Additive G => m + Additive.ofMul c)) := by
  refine ⟨fun inst => hc ?_⟩
  have h1 : (1 : AddMonoidAlgebra k (Additive G)) ∈
      AddMonoidAlgebra.gradeBy k (fun m : Additive G => m + Additive.ofMul c) 0 :=
    inst.toGradedMonoid.one_mem
  have h0 : (0 : Additive G) ∈ (1 : AddMonoidAlgebra k (Additive G)).coeff.support := by
    simp [AddMonoidAlgebra.one_def]
  have := (AddMonoidAlgebra.mem_gradeBy_iff ..).1 h1 h0
  simpa using this

/-- Agreement (EGNO 7.8.3(3)): an algebra in `Vec_G` is a `G`-graded algebra. A family
`𝒜 : Additive G → Submodule k A` carries Mathlib's `GradedAlgebra` exactly when
`A = ⊕_g A_g` (internal direct sum), `1 ∈ A_1` and `A_g A_h ⊆ A_{gh}`, the multiplicative index
`g` being `Additive.ofMul g`.
Catalogue: qt-def-g-graded-algebra. -/
theorem nonempty_gradedAlgebra_iff (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    {G : Type*} [Group G] [DecidableEq G] (𝒜 : Additive G → Submodule k A) :
    Nonempty (GradedAlgebra 𝒜) ↔
      DirectSum.IsInternal 𝒜 ∧ (1 : A) ∈ 𝒜 (Additive.ofMul 1) ∧
        ∀ g h : G, ∀ a ∈ 𝒜 (Additive.ofMul g), ∀ b ∈ 𝒜 (Additive.ofMul h),
          a * b ∈ 𝒜 (Additive.ofMul (g * h)) := by
  constructor
  · rintro ⟨inst⟩
    exact ⟨DirectSum.Decomposition.isInternal 𝒜, SetLike.one_mem_graded 𝒜,
      fun g h a ha b hb => SetLike.mul_mem_graded ha hb⟩
  · rintro ⟨hint, h1, hmul⟩
    have : SetLike.GradedMonoid 𝒜 :=
      { one_mem := h1
        mul_mem := fun i j a b ha hb => hmul (Additive.toMul i) (Additive.toMul j) a ha b hb }
    exact ⟨hint.gradedAlgebra⟩

/-- On a free module of finite rank the regular trace is Mathlib's `LinearMap.trace`. -/
theorem regularTrace_eq_trace {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) [Finite π]
    [Module.Free K L] [Module.Finite K L] : h.regularTrace = LinearMap.trace K L :=
  (LinearMap.trace_eq_contract' K L).symm

/-- The trace of projective modules of the rank-one map `g ⊗ m` is `g m`. -/
theorem projectiveTrace_dualTensorHom {M : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M] [Module.Projective K M] (g : Module.Dual K M) (m : M) :
    LinearMap.projectiveTrace K M (dualTensorHom K M M (g ⊗ₜ m)) = g m := by
  have key : (dualTensorHomEquiv K M M).symm (dualTensorHom K M M (g ⊗ₜ m)) = g ⊗ₜ m :=
    (dualTensorHomEquiv K M M).symm_apply_apply (g ⊗ₜ m)
  simp only [LinearMap.projectiveTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, key,
    contractLeft_apply]

/-- The projection onto `Lα` is the identity on `Lα`. -/
theorem decompose_of_mem {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) {α : π} {x : L}
    (hx : x ∈ 𝒜 α) : h.decompose α x = ⟨x, hx⟩ := by
  rw [IsGroupGradedAlgebra.decompose, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← DirectSum.apply_eq_component, IsGroupGradedAlgebra.decomposition]
  exact DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem (dec_ι := Classical.decEq π) _ hx

/-- A projective `K`-algebra of finite type, graded by the trivial group, is a π-algebra. -/
theorem isGroupGradedAlgebra_top [Module.Projective K L] [Module.Finite K L] :
    IsGroupGradedAlgebra (fun _ : Unit => (⊤ : Submodule K L)) where
  independent := iSupIndep_subsingleton _
  iSup_eq_top := iSup_const
  one_mem := Submodule.mem_top
  mul_mem _ _ _ _ _ _ := Submodule.mem_top
  projective _ := Module.Projective.of_equiv Submodule.topEquiv.symm
  finite _ := Module.Finite.equiv Submodule.topEquiv.symm

/-- The projection of the trivial grading is the identity. -/
theorem decompose_top [Module.Projective K L] [Module.Finite K L] (α : Unit) (x : L) :
    (isGroupGradedAlgebra_top (K := K) (L := L)).decompose α x = ⟨x, Submodule.mem_top⟩ :=
  decompose_of_mem (𝒜 := fun _ : Unit => (⊤ : Submodule K L)) isGroupGradedAlgebra_top
    (α := α) (x := x) Submodule.mem_top

section GroupRing

variable (π K)

omit [Group π] in
/-- `a ↦ a · α` is injective on `K[π]`. -/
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

omit [Group π] in
/-- The coordinates of the standard basis of `K[π]` are the coefficients. -/
theorem basis_repr (x : MonoidAlgebra K π) (g : π) :
    (MonoidAlgebra.basis π K).repr x g = x.coeff g :=
  rfl

variable [Fintype π]

/-- In `K[π]`, `Tr (μ_z | K[π]) = |π| z(1)`. -/
theorem groupRing_regularTrace (z : MonoidAlgebra K π) :
    (groupRing_isGroupGradedAlgebra π K).regularTrace (Algebra.lmul K _ z) =
      Fintype.card π * z.coeff 1 := by
  classical
  have := Module.Free.of_basis (MonoidAlgebra.basis π K)
  have := Module.Finite.of_basis (MonoidAlgebra.basis π K)
  rw [regularTrace_eq_trace, show Algebra.lmul K (MonoidAlgebra K π) z = LinearMap.mulLeft K z
    from rfl, LinearMap.trace_eq_matrix_trace K (MonoidAlgebra.basis π K)]
  simp only [Matrix.trace, Algebra.toMatrix_lmul_eq, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul, MonoidAlgebra.basis_apply, basis_repr,
    MonoidAlgebra.coeff_mul_single_apply, mul_inv_cancel, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- In `K[π]`, `η (x, y) = |π| (x y)(1)`. -/
theorem groupRing_regularTraceForm (x y : MonoidAlgebra K π) :
    (groupRing_isGroupGradedAlgebra π K).regularTraceForm x y =
      Fintype.card π * (x * y).coeff 1 :=
  groupRing_regularTrace π K (x * y)

end GroupRing

/-- The group ring `K[π]` of a finite group over a field with `|π| ≠ 0` is a
non-degenerate π-algebra (`η (x, y) = |π| · (x y)(1)`).
Catalogue: qt-def-non-degenerate-algebra. -/
theorem groupRing_isNonDegenerateAlgebra (K π : Type*) [Field K] [Group π] [Fintype π]
    (hπ : (Fintype.card π : K) ≠ 0) :
    IsNonDegenerateAlgebra (MonoidAlgebra.grade K (A := K) π) where
  toIsGroupGradedAlgebra := groupRing_isGroupGradedAlgebra π K
  isPerfPair := by
    have := Module.Finite.of_basis (MonoidAlgebra.basis π K)
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
      ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    · rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_zero]
      ext g
      have := LinearMap.congr_fun hx (MonoidAlgebra.single g⁻¹ 1)
      rw [groupRing_regularTraceForm, MonoidAlgebra.coeff_mul_single_apply, one_mul, inv_inv,
        mul_one, LinearMap.zero_apply, mul_eq_zero] at this
      exact this.resolve_left hπ
    · rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_zero]
      ext g
      have := LinearMap.congr_fun hy (MonoidAlgebra.single g⁻¹ 1)
      rw [LinearMap.flip_apply, groupRing_regularTraceForm, MonoidAlgebra.coeff_single_mul_apply,
        one_mul, inv_inv, mul_one, LinearMap.zero_apply, mul_eq_zero] at this
      exact this.resolve_left hπ

/-- Inhabitant at concrete parameters: the group ring `ℚ[C₂]` of the cyclic
group of order 2, with its natural `C₂`-grading, is a non-degenerate π-algebra
(`η (x, y) = 2 (x y)(1)`).
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered (pdf p. 55).
Catalogue: qt-def-non-degenerate-algebra. -/
theorem groupRing_ratC2_nonDeg :
    IsNonDegenerateAlgebra (MonoidAlgebra.grade ℚ (A := ℚ) (Multiplicative (ZMod 2))) :=
  groupRing_isNonDegenerateAlgebra ℚ (Multiplicative (ZMod 2))
    (by rw [show Fintype.card (Multiplicative (ZMod 2)) = 2 from rfl]; norm_num)

/-- Non-instance: `ℤ[ℤ/2]` over `ℤ` is not non-degenerate: `η (x, y) = 2 (x y)(1)` is injective
(non-degenerate in the weak sense) but the coefficient of `1` is not of the form `η (y, ·)`.
Catalogue: qt-def-non-degenerate-algebra. -/
theorem not_isNonDegenerateAlgebra_int :
    ¬ IsNonDegenerateAlgebra (MonoidAlgebra.grade ℤ (A := ℤ) (Multiplicative (ZMod 2))) := by
  intro h
  have := h.isPerfPair
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_left
    h.toIsGroupGradedAlgebra.regularTraceForm).2
      ((MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ).coord 1)
  have := LinearMap.congr_fun hy ((MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ) 1)
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    MonoidAlgebra.basis_apply, groupRing_regularTraceForm, MonoidAlgebra.coeff_mul_single_apply,
    mul_inv_cancel, mul_one] at this
  have hc : (Fintype.card (Multiplicative (ZMod 2)) : ℤ) = 2 := rfl
  rw [hc] at this
  omega

section Self

/-- On `K`, trivially graded, the regular trace is evaluation at `1`. -/
theorem regularTrace_self (f : Module.End K K) :
    (isGroupGradedAlgebra_top (K := K) (L := K)).regularTrace f = f 1 := by
  have hf : f = dualTensorHom K K K (LinearMap.id ⊗ₜ f 1) := LinearMap.ext_ring (by
    rw [dualTensorHom_apply, LinearMap.id_apply, one_smul])
  conv_lhs => rw [hf]
  exact projectiveTrace_dualTensorHom _ _

/-- On `K`, trivially graded, `η (x, y) = x y`. -/
theorem self_regularTraceForm (x y : K) :
    (isGroupGradedAlgebra_top (K := K) (L := K)).regularTraceForm x y = x * y :=
  (regularTrace_self _).trans (mul_one _)

/-- `K`, trivially graded, is non-degenerate: `η (x, y) = x y`. -/
theorem self_isNonDegenerateAlgebra :
    IsNonDegenerateAlgebra (fun _ : Unit => (⊤ : Submodule K K)) where
  toIsGroupGradedAlgebra := isGroupGradedAlgebra_top
  isPerfPair := by
    have heq : (isGroupGradedAlgebra_top (K := K) (L := K)).regularTraceForm = LinearMap.mul K K :=
      LinearMap.ext₂ fun x y => self_regularTraceForm x y
    rw [heq]
    exact LinearMap.IsPerfPair.of_bijective _
      ⟨fun a b hab => by simpa only [LinearMap.mul_apply', mul_one] using LinearMap.congr_fun hab 1,
        fun g => ⟨g 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply', mul_one])⟩⟩

/-- The copairing of `K` is `1 ⊗ 1`. -/
theorem self_copairing : (self_isNonDegenerateAlgebra (K := K)).copairing = (1 : K) ⊗ₜ (1 : K) := by
  have := (self_isNonDegenerateAlgebra (K := K)).isPerfPair
  have hid : (dualTensorHomEquiv K K K).symm LinearMap.id =
      (LinearMap.id : Module.Dual K K) ⊗ₜ[K] (1 : K) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext_ring ?_
    rw [dualTensorHomEquiv, LinearEquiv.ofBijective_apply, dualTensorHom_apply, LinearMap.id_apply,
      one_smul]
  have hq : (LinearMap.flip
      (self_isNonDegenerateAlgebra (K := K)).toIsGroupGradedAlgebra.regularTraceForm
        ).toPerfPair.symm LinearMap.id = (1 : K) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext_ring ?_
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply, self_regularTraceForm, mul_one,
      LinearMap.id_apply]
  rw [IsNonDegenerateAlgebra.copairing, hid, TensorProduct.map_tmul, LinearEquiv.coe_coe, hq,
    LinearMap.id_apply, TensorProduct.comm_tmul]

/-- On `K`, every `ψα` is the identity. -/
theorem self_conjHom (α : Unit) (a : K) :
    (self_isNonDegenerateAlgebra (K := K)).conjHom α a = a := by
  rw [IsNonDegenerateAlgebra.conjHom, IsNonDegenerateAlgebra.canonicalElement, self_copairing,
    TensorProduct.map_tmul, decompose_top, TensorProduct.map_tmul]
  simp only [Submodule.subtype_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.llcomp_apply, LinearMap.flip_apply, LinearMap.mul_apply', one_mul, mul_one]

/-- Test: for trivial π and the commutative algebra `L = K`, `Ψ₁ = id` and the
π-center is all of `P = L`.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center. -/
theorem self_centerPiece :
    (self_isNonDegenerateAlgebra (K := K)).centerMap 1 = LinearMap.id ∧
      (self_isNonDegenerateAlgebra (K := K)).centerPiece () = ⊤ := by
  have hmap : (self_isNonDegenerateAlgebra (K := K)).centerMap 1 = LinearMap.id := by
    refine LinearMap.ext fun x => funext fun ω' => ?_
    show (∑ ω : Unit, (self_isNonDegenerateAlgebra (K := K)).conjHom (ω' * 1 * ω⁻¹) ∘ₗ
      LinearMap.proj ω) x = x ω'
    rw [LinearMap.sum_apply, Fintype.sum_unique]
    exact self_conjHom _ _
  refine ⟨hmap, ?_⟩
  rw [IsNonDegenerateAlgebra.centerPiece, hmap, Submodule.map_id, GroupGrading.conjugatePiece,
    Submodule.pi_top]

end Self

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℚ

/-- The coordinates of the standard basis of `M₂(ℚ)` are the entries. -/
theorem matrix_stdBasis_repr (X : M₂) (i j : Fin 2) :
    (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).repr X (i, j) = X i j := by
  simp only [Matrix.stdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Matrix.coe_ofLinearEquiv_symm, Module.Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    Equiv.sigmaEquivProd_symm_apply, Pi.basis_repr, Pi.basisFun_repr, Matrix.of_symm_apply]

/-- `Tr (μ_a | M₂(ℚ)) = 2 tr a`. -/
theorem trace_lmul_matrix (a : M₂) : LinearMap.trace ℚ M₂ (Algebra.lmul ℚ M₂ a) = 2 * a.trace := by
  rw [show Algebra.lmul ℚ M₂ a = LinearMap.mulLeft ℚ a from rfl,
    LinearMap.trace_eq_matrix_trace ℚ (Matrix.stdBasis ℚ (Fin 2) (Fin 2))]
  simp only [Matrix.trace, Algebra.toMatrix_lmul_eq, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type, Matrix.stdBasis_eq_single,
    matrix_stdBasis_repr, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.single_apply_same, mul_one, zero_ne_one, and_true, not_false_eq_true,
    Matrix.single_apply_of_ne, mul_zero, add_zero, one_ne_zero, zero_add]
  ring

/-- On `M₂(ℚ)`, trivially graded, `η (x, y) = 2 tr (x y)`. -/
theorem matrix_regularTraceForm (x y : M₂) :
    (isGroupGradedAlgebra_top (K := ℚ) (L := M₂)).regularTraceForm x y = 2 * (x * y).trace := by
  show (isGroupGradedAlgebra_top (K := ℚ) (L := M₂)).regularTrace (Algebra.lmul ℚ M₂ (x * y)) = _
  rw [regularTrace_eq_trace, trace_lmul_matrix]

/-- `M₂(ℚ)`, trivially graded, is non-degenerate: `η (a, b) = 2 tr (a b)`. -/
theorem matrix_isNonDegenerateAlgebra :
    IsNonDegenerateAlgebra (fun _ : Unit => (⊤ : Submodule ℚ M₂)) where
  toIsGroupGradedAlgebra := isGroupGradedAlgebra_top
  isPerfPair := by
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
      ((injective_iff_map_eq_zero _).2 fun b hb => ?_)
    · refine Matrix.ext fun i j => ?_
      have := LinearMap.congr_fun ha (Matrix.single j i 1)
      rw [matrix_regularTraceForm] at this
      simpa only [Matrix.zero_apply, Matrix.trace_mul_single, MulOpposite.op_one, one_smul,
        LinearMap.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using this
    · refine Matrix.ext fun i j => ?_
      have := LinearMap.congr_fun hb (Matrix.single j i 1)
      rw [LinearMap.flip_apply, matrix_regularTraceForm] at this
      simpa only [Matrix.zero_apply, Matrix.trace_single_mul, smul_eq_mul, one_mul,
        LinearMap.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using this

/-- The copairing of `M₂(ℚ)` is `Σᵢⱼ Eᵢⱼ ⊗ ½ Eⱼᵢ`. -/
theorem matrix_copairing :
    matrix_isNonDegenerateAlgebra.copairing =
      ∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 / 2 : ℚ) := by
  have := matrix_isNonDegenerateAlgebra.isPerfPair
  let c : Fin 2 → Fin 2 → Module.Dual ℚ M₂ := fun i j => Matrix.entryLinearMap ℚ ℚ i j
  have hid : (dualTensorHomEquiv ℚ M₂ M₂).symm LinearMap.id =
      ∑ i : Fin 2, ∑ j : Fin 2, c i j ⊗ₜ[ℚ] Matrix.single i j (1 : ℚ) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.id_coe, id_eq, dualTensorHomEquiv, Fin.sum_univ_two, Fin.isValue,
      LinearEquiv.ofBijective_apply, map_add, LinearMap.add_apply, dualTensorHom_apply,
      Matrix.entryLinearMap_apply, Matrix.smul_single, smul_eq_mul, mul_one, c]
    conv_lhs => rw [Matrix.matrix_eq_sum_single x]
    simp only [Fin.sum_univ_two, add_assoc]
  have hq : ∀ i j, (LinearMap.flip
      matrix_isNonDegenerateAlgebra.toIsGroupGradedAlgebra.regularTraceForm).toPerfPair.symm
        (c i j) = Matrix.single j i (1 / 2 : ℚ) := by
    intro i j
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply, matrix_regularTraceForm]
    simp only [c, Matrix.entryLinearMap_apply, one_div, Matrix.trace_mul_single,
      MulOpposite.op_inv, MulOpposite.op_ofNat, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_inv, MulOpposite.unop_ofNat]
    ring
  rw [IsNonDegenerateAlgebra.copairing, hid]
  simp only [Fin.sum_univ_two, Fin.isValue, map_add, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    hq, LinearMap.id_coe, id_eq, TensorProduct.comm_tmul]

/-- On `M₂(ℚ)`, `ψ₁ (a) = ½ tr (a) · 1`. -/
theorem matrix_conjHom_apply (α : Unit) (a : M₂) :
    matrix_isNonDegenerateAlgebra.conjHom α a = (a.trace / 2) • (1 : M₂) := by
  rw [IsNonDegenerateAlgebra.conjHom, IsNonDegenerateAlgebra.canonicalElement, matrix_copairing]
  simp only [one_div, Fin.sum_univ_two, Fin.isValue, map_add, TensorProduct.map_tmul,
    decompose_top, Submodule.subtype_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.add_apply, LinearMap.llcomp_apply, LinearMap.flip_apply, LinearMap.mul_apply']
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply,
      Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne,
      Matrix.mul_single_apply_of_ne, one_mul, mul_one, mul_zero, zero_add, add_zero, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Nat.reduceAdd, Matrix.one_apply_eq,
      Matrix.one_apply_ne, smul_eq_mul] <;>
    ring

/-- Non-commutative, trivial π: in `M₂(ℚ)`, `Ψ₁ (x) = ½ tr (x) · 1`, so the π-center is the
centre `ℚ · 1`, not `L` (for trivial π, `C = Z(L)`; `C = L` only for commutative `L`):
the constant `1` lies in `C`, the constant `E₁₁` does not.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center. -/
theorem matrix_centerPiece :
    (fun _ => (1 : M₂)) ∈ matrix_isNonDegenerateAlgebra.centerPiece () ∧
      (fun _ => !![(1 : ℚ), 0; 0, 0]) ∉ matrix_isNonDegenerateAlgebra.centerPiece () := by
  have hmap : ∀ x : Unit → M₂,
      matrix_isNonDegenerateAlgebra.centerMap 1 x = fun _ => ((x ()).trace / 2) • (1 : M₂) := by
    intro x
    funext ω'
    show (∑ ω : Unit, matrix_isNonDegenerateAlgebra.conjHom (ω' * 1 * ω⁻¹) ∘ₗ
      LinearMap.proj ω) x = _
    rw [LinearMap.sum_apply, Fintype.sum_unique]
    exact matrix_conjHom_apply _ _
  rw [IsNonDegenerateAlgebra.centerPiece, GroupGrading.conjugatePiece, Submodule.pi_top,
    Submodule.map_top]
  refine ⟨LinearMap.mem_range.2 ⟨fun _ => 1, ?_⟩, fun hx => ?_⟩
  · rw [hmap]
    funext ω
    norm_num [Matrix.trace_one]
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hx
    rw [hmap] at hx
    have h00 := congr_fun (congr_fun (congr_fun hx ()) 0) 0
    have h11 := congr_fun (congr_fun (congr_fun hx ()) 1) 1
    norm_num at h00 h11
    linarith

section NonFree

/-- `ℚ × ℚ` acting on `ℚ` through the first projection. -/
abbrev fstAlgebra : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra

attribute [local instance] fstAlgebra

/-- The splitting `x ↦ (x, 0)` of the first projection `ℚ × ℚ → ℚ`. -/
def fstIncl : ℚ →ₗ[ℚ × ℚ] ℚ × ℚ where
  toFun x := (x, 0)
  map_add' x y := by simp only [Prod.mk_add_mk, add_zero]
  map_smul' c x := Prod.ext (show c.1 * x = c.1 * x from rfl)
    (by simp only [RingHom.id_apply, smul_eq_mul, Prod.snd_mul, mul_zero])

/-- `ℚ` is a projective `ℚ × ℚ`-module (a direct summand). -/
instance : Module.Projective (ℚ × ℚ) ℚ :=
  Module.Projective.of_split fstIncl (Algebra.linearMap (ℚ × ℚ) ℚ)
    (LinearMap.ext fun x => show x = x from rfl)

/-- `ℚ` is a `ℚ × ℚ`-module of finite type. -/
instance : Module.Finite (ℚ × ℚ) ℚ :=
  Module.Finite.of_surjective (Algebra.linearMap (ℚ × ℚ) ℚ) fun x => ⟨(x, 0), rfl⟩

/-- Agreement with the trace of projective modules: for `ℚ` over `ℚ × ℚ` (projective, not free),
trivially graded, `η (1, 1) = Tr (id | ℚ) = (1, 0)`; Mathlib's `LinearMap.trace` gives `0`.
Catalogue: qt-def-non-degenerate-algebra. -/
theorem regularTraceForm_nonfree :
    (isGroupGradedAlgebra_top (K := ℚ × ℚ) (L := ℚ)).regularTraceForm 1 1 = (1, 0) := by
  have hid : Algebra.lmul (ℚ × ℚ) ℚ (1 * 1) = dualTensorHom (ℚ × ℚ) ℚ ℚ (fstIncl ⊗ₜ 1) := by
    refine LinearMap.ext fun x => ?_
    rw [dualTensorHom_apply]
    show (1 * 1) * x = x * 1
    ring
  show (isGroupGradedAlgebra_top (K := ℚ × ℚ) (L := ℚ)).regularTrace
    (Algebra.lmul (ℚ × ℚ) ℚ (1 * 1)) = (1, 0)
  rw [hid]
  exact projectiveTrace_dualTensorHom _ _

end NonFree

/-- The trace of projective modules is invariant under conjugation by a linear
equivalence. -/
theorem projectiveTrace_conj {M N : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [Module.Projective K M] [AddCommGroup N] [Module K N] [Module.Finite K N]
    [Module.Projective K N] (e : M ≃ₗ[K] N) (f : Module.End K M) :
    LinearMap.projectiveTrace K N (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) =
      LinearMap.projectiveTrace K M f := by
  obtain ⟨x, rfl⟩ := (dualTensorHomEquiv K M M).surjective f
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  | tmul g m =>
    have key : e.toLinearMap ∘ₗ dualTensorHomEquiv K M M (g ⊗ₜ m) ∘ₗ e.symm.toLinearMap =
        dualTensorHom K N N ((g ∘ₗ e.symm.toLinearMap) ⊗ₜ e m) := by
      refine LinearMap.ext fun n => ?_
      simp [dualTensorHomEquiv, dualTensorHom_apply]
    rw [key, projectiveTrace_dualTensorHom,
      show dualTensorHomEquiv K M M (g ⊗ₜ m) = dualTensorHom K M M (g ⊗ₜ m) from rfl,
      projectiveTrace_dualTensorHom]
    simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add] at hx hy ⊢
    rw [hx, hy]

/-- The projection onto `Lα` kills the other pieces. -/
theorem decompose_of_mem_ne {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) {α β : π}
    (hαβ : β ≠ α) {x : L} (hx : x ∈ 𝒜 β) : h.decompose α x = 0 := by
  rw [IsGroupGradedAlgebra.decompose, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← DirectSum.apply_eq_component, IsGroupGradedAlgebra.decomposition]
  exact DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem_ne (dec_ι := Classical.decEq π) _
    hαβ hx

/-- The subalgebra generated by multiplicative pieces with `1` in the neutral piece lies,
as a submodule, in their sum. -/
theorem toSubmodule_carrier_le {𝒜 : π → Submodule K L} (h1 : (1 : L) ∈ 𝒜 1)
    (hmul : ∀ ⦃α β : π⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → a * b ∈ 𝒜 (α * β)) :
    Subalgebra.toSubmodule (GroupGrading.carrier 𝒜) ≤ ⨆ α, 𝒜 α := by
  have hm : ∀ x y : L, x ∈ ⨆ α, 𝒜 α → y ∈ ⨆ α, 𝒜 α → x * y ∈ ⨆ α, 𝒜 α := by
    intro x y hx hy
    induction hx using Submodule.iSup_induction' with
    | mem α a ha =>
      induction hy using Submodule.iSup_induction' with
      | mem β b hb => exact Submodule.mem_iSup_of_mem (α * β) (hmul ha hb)
      | zero => rw [mul_zero]; exact zero_mem _
      | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  intro x hx
  exact Algebra.adjoin_le (S := Submodule.toSubalgebra _ (Submodule.mem_iSup_of_mem 1 h1) hm)
    (Set.iUnion_subset fun α y hy => Submodule.mem_iSup_of_mem α hy) hx

/-- Independent multiplicative pieces with `1` in the neutral piece, projective of finite
type, make `GroupGrading.restrict` a π-algebra on `GroupGrading.carrier`. -/
theorem isGroupGradedAlgebra_restrict {𝒜 : π → Submodule K L} (hind : iSupIndep 𝒜)
    (h1 : (1 : L) ∈ 𝒜 1)
    (hmul : ∀ ⦃α β : π⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → a * b ∈ 𝒜 (α * β))
    (hproj : ∀ α, Module.Projective K (𝒜 α)) (hfin : ∀ α, Module.Finite K (𝒜 α)) :
    IsGroupGradedAlgebra (GroupGrading.restrict 𝒜) := by
  let f := (GroupGrading.carrier 𝒜).val.toLinearMap
  have hinj : Function.Injective f := Subtype.val_injective
  have hle : ∀ α, 𝒜 α ≤ LinearMap.range f := fun α x hx =>
    ⟨⟨x, Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨α, hx⟩)⟩, rfl⟩
  have hmap : ∀ α, (GroupGrading.restrict 𝒜 α).map f = 𝒜 α := fun α => by
    rw [GroupGrading.restrict, Submodule.map_comap_eq, inf_eq_right.2 (hle α)]
  have e : ∀ α, GroupGrading.restrict 𝒜 α ≃ₗ[K] 𝒜 α := fun α =>
    (Submodule.equivMapOfInjective f hinj _).trans (LinearEquiv.ofEq _ _ (hmap α))
  refine
    { independent := fun α => ?_
      iSup_eq_top := ?_
      one_mem := show (1 : L) ∈ 𝒜 1 from h1
      mul_mem := fun α β a b ha hb => show (a : L) * b ∈ 𝒜 (α * β) from hmul ha hb
      projective := fun α => haveI := hproj α; Module.Projective.of_equiv (e α).symm
      finite := fun α => haveI := hfin α; Module.Finite.equiv (e α).symm }
  · refine Disjoint.mono_right (iSup₂_le fun β hβ =>
      Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ α) => 𝒜 j) β hβ)) ?_
    rw [disjoint_iff]
    change Submodule.comap f (𝒜 α) ⊓ Submodule.comap f _ = ⊥
    rw [← Submodule.comap_inf, disjoint_iff.1 (hind α), Submodule.comap_bot]
    exact LinearMap.ker_eq_bot_of_injective hinj
  · refine eq_top_iff.2 ?_
    rw [← Submodule.map_le_map_iff_of_injective hinj, Submodule.map_iSup, iSup_congr hmap,
      Submodule.map_top]
    rintro _ ⟨x, rfl⟩
    exact toSubmodule_carrier_le h1 hmul x.2

section GroupRingCenter

local notation "C₂" => Multiplicative (ZMod 2)

/-- The copairing of `ℚ[C₂]` is `Σ_g g ⊗ ½ g⁻¹`. -/
theorem groupRing_ratC2_copairing :
    groupRing_ratC2_nonDeg.copairing =
      ∑ g : C₂, MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g⁻¹ (1 / 2 : ℚ) := by
  have := groupRing_ratC2_nonDeg.isPerfPair
  let c : C₂ → Module.Dual ℚ (MonoidAlgebra ℚ C₂) := fun g => (MonoidAlgebra.basis C₂ ℚ).coord g
  have hid : (dualTensorHomEquiv ℚ (MonoidAlgebra ℚ C₂) (MonoidAlgebra ℚ C₂)).symm LinearMap.id =
      ∑ g : C₂, c g ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    have hx := (MonoidAlgebra.basis C₂ ℚ).sum_repr x
    simp only [MonoidAlgebra.basis_apply] at hx
    simp only [map_sum, LinearMap.sum_apply, dualTensorHomEquiv, LinearEquiv.ofBijective_apply,
      dualTensorHom_apply, c, Module.Basis.coord_apply, LinearMap.id_apply]
    exact hx.symm
  have hq : ∀ g : C₂, (LinearMap.flip
      groupRing_ratC2_nonDeg.toIsGroupGradedAlgebra.regularTraceForm).toPerfPair.symm (c g) =
        MonoidAlgebra.single g⁻¹ (1 / 2 : ℚ) := by
    intro g
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply]
    rw [show groupRing_ratC2_nonDeg.toIsGroupGradedAlgebra =
      groupRing_isGroupGradedAlgebra C₂ ℚ from rfl, groupRing_regularTraceForm,
      MonoidAlgebra.coeff_mul_single_apply, one_mul, inv_inv]
    simp only [c, Module.Basis.coord_apply, basis_repr,
      show Fintype.card C₂ = 2 from rfl]
    ring
  rw [IsNonDegenerateAlgebra.copairing, hid]
  simp only [map_sum, TensorProduct.map_tmul, LinearEquiv.coe_coe, hq, LinearMap.id_coe, id_eq,
    TensorProduct.comm_tmul]

/-- In `ℚ[C₂]` every `ψα` is `½ id`: `ψα (a) = α a (½ α⁻¹) = ½ a`. -/
theorem groupRing_ratC2_conjHom (α : C₂) (a : MonoidAlgebra ℚ C₂) :
    groupRing_ratC2_nonDeg.conjHom α a = (1 / 2 : ℚ) • a := by
  have hmem : ∀ (g : C₂) (r : ℚ), MonoidAlgebra.single g r ∈ MonoidAlgebra.grade ℚ (A := ℚ) C₂ g :=
    fun g r => LinearMap.mem_range.2 ⟨r, rfl⟩
  have hdec : ∀ (β g : C₂) (r : ℚ),
      (groupRing_ratC2_nonDeg.toIsGroupGradedAlgebra.decompose β (MonoidAlgebra.single g r) :
        MonoidAlgebra ℚ C₂) = if g = β then MonoidAlgebra.single g r else 0 := by
    intro β g r
    split_ifs with h
    · subst h; rw [decompose_of_mem _ (hmem g r)]
    · rw [decompose_of_mem_ne _ h (hmem g r), Submodule.coe_zero]
  rw [IsNonDegenerateAlgebra.conjHom, IsNonDegenerateAlgebra.canonicalElement,
    groupRing_ratC2_copairing]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.sum_apply, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.llcomp_apply, LinearMap.flip_apply, LinearMap.mul_apply', Submodule.subtype_apply, hdec, inv_inj]
  rw [Finset.sum_eq_single α (fun g _ hg => by simp [hg]) (by simp)]
  simp only [if_true]
  have hhalf : MonoidAlgebra.single (1 : C₂) (1 / 2 : ℚ) = (1 / 2 : ℚ) • 1 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]
  rw [mul_left_comm, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, hhalf,
    mul_smul_comm, mul_one]

/-- Non-trivial π: in `ℚ[C₂]` (`η (x, y) = 2 (x y)(1)`), every `ψα` is `½ id`, so the block matrix
`Ψ₁` sends `x ∈ P = (C₂ → ℚ[C₂])` to the constant `½ Σω xω`, its off-diagonal blocks included. The
constant `g` (the generator) lies in the π-center piece `C_g`; `x ∈ P_g` with `x₁ = g`, `x_g = 0`
does not.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center. -/
theorem groupRing_ratC2_centerPiece :
    (∀ x : C₂ → MonoidAlgebra ℚ C₂,
      groupRing_ratC2_nonDeg.centerMap 1 x = fun _ => (1 / 2 : ℚ) • ∑ ω, x ω) ∧
    (fun _ => MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ)) ∈
      groupRing_ratC2_nonDeg.centerPiece (Multiplicative.ofAdd 1) ∧
    (Pi.single 1 (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ)) : C₂ → _) ∉
      groupRing_ratC2_nonDeg.centerPiece (Multiplicative.ofAdd 1) := by
  have hmap : ∀ x : C₂ → MonoidAlgebra ℚ C₂,
      groupRing_ratC2_nonDeg.centerMap 1 x = fun _ => (1 / 2 : ℚ) • ∑ ω, x ω := by
    intro x
    funext ω'
    show (∑ ω : C₂, groupRing_ratC2_nonDeg.conjHom (ω' * 1 * ω⁻¹) ∘ₗ LinearMap.proj ω) x = _
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      groupRing_ratC2_conjHom, Finset.smul_sum]
  have hP : ∀ α : C₂, GroupGrading.conjugatePiece (MonoidAlgebra.grade ℚ (A := ℚ) C₂) α =
      Submodule.pi Set.univ fun _ => MonoidAlgebra.grade ℚ (A := ℚ) C₂ α := fun α => by
    simp only [GroupGrading.conjugatePiece, mul_inv_cancel_comm]
  refine ⟨hmap, ?_, fun hx => ?_⟩
  · rw [IsNonDegenerateAlgebra.centerPiece, hP]
    refine ⟨fun _ => MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ),
      fun _ _ => LinearMap.mem_range.2 ⟨1, rfl⟩, ?_⟩
    rw [hmap]
    funext ω
    simp only [Finset.sum_const, Finset.card_univ, show Fintype.card C₂ = 2 from rfl]
    norm_num
  · rw [IsNonDegenerateAlgebra.centerPiece] at hx
    obtain ⟨x, -, hx⟩ := hx
    rw [hmap] at hx
    have h1 := congr_fun hx 1
    have hg := congr_fun hx (Multiplicative.ofAdd 1)
    rw [Pi.single_eq_same] at h1
    rw [Pi.single_eq_of_ne (by decide), h1] at hg
    simp at hg

end GroupRingCenter

section Skew

variable {A : Type*} [Ring A] [Algebra K A]

/-- `φ` acts `K`-linearly, so its action `GroupGrading.skewAction φ` commutes with the
scalars. -/
theorem skewAction_smulCommClass (φ : π →* A ≃ₐ[K] A) :
    letI := skewAction φ
    SMulCommClass π K A :=
  letI := skewAction φ
  ⟨fun g k a => map_smul (φ g) k a⟩

/-- Test (the source's product): in `SkewMonoidAlgebra A π` with the action of `φ`,
`(a α)(b β) = (a · α(b)) (α β)`.
Catalogue: qt-con-biangular-group-algebra-from-a-group-of-algebra-automorphism. -/
theorem skew_single_mul_single (φ : π →* A ≃ₐ[K] A) (α β : π) (a b : A) :
    letI := skewAction φ
    SkewMonoidAlgebra.single α a * SkewMonoidAlgebra.single β b =
      SkewMonoidAlgebra.single (α * β) (a * φ α b) :=
  letI := skewAction φ
  SkewMonoidAlgebra.single_mul_single

/-- Characterisation: for `A` projective of finite type and any action of π on `A` by
`K`-algebra automorphisms, `SkewMonoidAlgebra A π` graded by the pieces `A α` is a π-algebra.
Catalogue: qt-con-biangular-group-algebra-from-a-group-of-algebra-automorphism. -/
theorem skewPiece_isGroupGradedAlgebra [MulSemiringAction π A] [SMulCommClass π K A]
    [Module.Projective K A] [Module.Finite K A] :
    IsGroupGradedAlgebra (skewPiece K A (π := π)) := by
  let f : (π →₀ A) →ₗ[K] SkewMonoidAlgebra A π :=
    (SkewMonoidAlgebra.coeffLinearEquiv (S := K) (k := A) (G := π)).symm.toLinearMap
  have hrange : ∀ α : π, skewPiece K A α =
      (LinearMap.range (Finsupp.lsingle (R := K) (M := A) α)).map f :=
    fun α => LinearMap.range_comp (Finsupp.lsingle α) f
  have hinj : ∀ α : π, Function.Injective (SkewMonoidAlgebra.lsingle K (M := A) α) :=
    fun α => SkewMonoidAlgebra.single_injective α
  refine
    { independent := ?_
      iSup_eq_top := ?_
      one_mem := LinearMap.mem_range.2 ⟨1, rfl⟩
      mul_mem := fun α β x y hx hy => ?_
      projective := fun α => Module.Projective.of_equiv (LinearEquiv.ofInjective _ (hinj α))
      finite := fun α => Module.Finite.equiv (LinearEquiv.ofInjective _ (hinj α)) }
  · rw [show skewPiece K A = _ from funext hrange]
    exact f.iSupIndep_map
      (SkewMonoidAlgebra.coeffLinearEquiv (S := K) (k := A) (G := π)).symm.injective
      (iSupIndep_range_lsingle π K A)
  · rw [iSup_congr hrange, ← Submodule.map_iSup, Finsupp.iSup_lsingle_range, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (SkewMonoidAlgebra.coeffLinearEquiv (S := K) (k := A) (G := π)).symm.surjective
  · obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hx
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hy
    exact LinearMap.mem_range.2 ⟨a * α • b, by
      simp only [SkewMonoidAlgebra.lsingle_apply, SkewMonoidAlgebra.single_mul_single]⟩

/-- Test (trivial π): for a trivial group π and any `φ : π →* Aut A`, the π-algebra
`SkewMonoidAlgebra A π` is `A` (`a ↦ a · 1` is a `K`-algebra isomorphism), and its form is the
trace form of `A`: `η (a · 1, b · 1) = Tr (μ_{ab} | A)`.
Catalogue: qt-con-biangular-group-algebra-from-a-group-of-algebra-automorphism. -/
theorem skew_trivial_test [Subsingleton π] [Finite π] [Module.Projective K A]
    [Module.Finite K A] (φ : π →* A ≃ₐ[K] A) :
    letI := skewAction φ
    haveI : SMulCommClass π K A := skewAction_smulCommClass φ
    ∃ e : A ≃ₐ[K] SkewMonoidAlgebra A π, ∀ a b : A,
      (skewPiece_isGroupGradedAlgebra (K := K) (A := A) (π := π)).regularTraceForm (e a) (e b) =
        LinearMap.projectiveTrace K A (LinearMap.mulLeft K (a * b)) := by
  let := skewAction φ
  have : SMulCommClass π K A := skewAction_smulCommClass φ
  let e : A ≃ₐ[K] SkewMonoidAlgebra A π :=
    { toFun := SkewMonoidAlgebra.single 1
      invFun := fun f => f.coeff 1
      left_inv := fun a => by simp [SkewMonoidAlgebra.coeff_single]
      right_inv := fun f => SkewMonoidAlgebra.ext fun u => by
        simp [SkewMonoidAlgebra.coeff_single, Subsingleton.elim u 1]
      map_mul' := fun a b => by
        simp only [SkewMonoidAlgebra.single_mul_single, one_mul, one_smul]
      map_add' := fun a b => SkewMonoidAlgebra.single_add 1 a b
      commutes' := fun k => rfl }
  refine ⟨e, fun a b => ?_⟩
  have h := skewPiece_isGroupGradedAlgebra (K := K) (A := A) (π := π)
  have hconj : Algebra.lmul K (SkewMonoidAlgebra A π) (e a * e b) =
      e.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft K (a * b) ∘ₗ
        e.symm.toLinearEquiv.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    show e a * e b * x = e (a * b * e.symm x)
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
  have : Module.Projective K (SkewMonoidAlgebra A π) := Module.Projective.of_equiv e.toLinearEquiv
  have : Module.Finite K (SkewMonoidAlgebra A π) := Module.Finite.equiv e.toLinearEquiv
  show h.regularTrace (Algebra.lmul K _ (e a * e b)) = _
  rw [hconj]
  exact projectiveTrace_conj e.toLinearEquiv _

end Skew

section Operators

/-- An element of `ShiftAmbient K π W` as the endomorphism of `π → W` it is. -/
abbrev toEnd {W : Type*} [AddCommGroup W] [Module K W] (x : ShiftAmbient K π W) :
    Module.End K (π → W) :=
  x

omit [Group π] in
/-- Extensionality in `ShiftAmbient K π W`. -/
theorem shiftAmbient_ext {W : Type*} [AddCommGroup W] [Module K W] {x y : ShiftAmbient K π W}
    (h : ∀ F γ, toEnd x F γ = toEnd y F γ) : x = y :=
  LinearMap.ext fun F => funext (h F)

/-- `shiftOp α A` acts by `F ↦ (γ ↦ A (F (α⁻¹ γ)))`. -/
theorem shiftOp_apply {W : Type*} [AddCommGroup W] [Module K W] (α : π) (A : Module.End K W)
    (F : π → W) (γ : π) : toEnd (shiftOp W α A) F γ = A (F (α⁻¹ * γ)) :=
  rfl

/-- The ranges of the shifts `shiftOp α` are independent (the degree-`α` component
`F ↦ (γ ↦ T (δ_{α⁻¹γ} F (α⁻¹ γ)) γ)` is the identity on degree `α` and kills the others). -/
theorem iSupIndep_range_shiftOp (W : Type*) [AddCommGroup W] [Module K W] :
    iSupIndep fun α : π => LinearMap.range (shiftOp (K := K) W α) := by
  classical
  intro α
  have key : ∀ T ∈ ⨆ (j : π) (_ : j ≠ α), LinearMap.range (shiftOp (K := K) W j),
      ∀ (F : π → W) γ, toEnd T (Pi.single (α⁻¹ * γ) (F (α⁻¹ * γ))) γ = 0 := by
    intro T hT F γ
    induction hT using Submodule.iSup_induction' with
    | mem j T hT =>
      by_cases hj : j = α
      · subst hj
        rw [iSup_neg (not_not.2 rfl), Submodule.mem_bot] at hT
        rw [hT]
        rfl
      · rw [iSup_pos hj] at hT
        obtain ⟨B, rfl⟩ := hT
        have hne : j⁻¹ * γ ≠ α⁻¹ * γ := fun e => hj (inv_injective (mul_right_cancel e))
        rw [shiftOp_apply, Pi.single_eq_of_ne hne, map_zero]
    | zero => rfl
    | add T T' _ _ hT hT' => exact (congrArg₂ (· + ·) hT hT').trans (add_zero 0)
  refine (Submodule.disjoint_def).2 fun x hx hx' => ?_
  obtain ⟨A, rfl⟩ := hx
  refine shiftAmbient_ext fun F γ => ?_
  have := key _ hx' F γ
  rw [shiftOp_apply, Pi.single_eq_same] at this
  rw [shiftOp_apply, this]
  rfl

/-- Operators of different degrees agree only when they vanish. -/
theorem shiftOp_eq_zero_of_eq {W : Type*} [AddCommGroup W] [Module K W] {α β : π} (hαβ : α ≠ β)
    {A B : Module.End K W} (h : shiftOp W α A = shiftOp W β B) : shiftOp W α A = 0 :=
  (Submodule.disjoint_def.1 ((iSupIndep_range_shiftOp (K := K) W).pairwiseDisjoint hαβ))
    _ ⟨A, rfl⟩ ⟨B, h.symm⟩

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `homOp α a` acts by `F ↦ (γ ↦ Σₛ δ_{αs} (aₛ (F (α⁻¹ γ))ₛ))`. -/
theorem homOp_apply [MulAction π S] (V : S → Type*) [∀ s, AddCommGroup (V s)]
    [∀ s, Module K (V s)] (α : π) (a : ∀ s, V s →ₗ[K] V (α • s)) (F : π → ∀ s, V s) (γ : π) :
    toEnd (homOp V α a) F γ = ∑ s, Pi.single (α • s) (a s (F (α⁻¹ * γ) s)) := by
  rw [GroupGrading.homOp, LinearMap.comp_apply, shiftOp_apply, LinearMap.sum_apply,
    LinearMap.sum_apply]
  rfl

/-- Characterisation: `(a b)ₛ = a_{β s} bₛ` in the π-algebra of Hom-spaces, transported along
`(α β) s = α (β s)`, for every action of π on `S` (non-trivial ones included) and every π:
`homOp α a · homOp β b = homOp (α β) c` with `cₛ = a_{β s} ∘ bₛ`.
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite. -/
theorem homOp_mul [MulAction π S] (V : S → Type*) [∀ s, AddCommGroup (V s)]
    [∀ s, Module K (V s)] (α β : π) (a : ∀ s, V s →ₗ[K] V (α • s))
    (b : ∀ s, V s →ₗ[K] V (β • s)) :
    homOp V α a * homOp V β b = homOp V (α * β) fun s =>
      LinearMap.proj ((α * β) • s) ∘ₗ LinearMap.single K V (α • β • s) ∘ₗ a (β • s) ∘ₗ b s := by
  refine shiftAmbient_ext fun F γ => ?_
  change toEnd (homOp V α a) (toEnd (homOp V β b) F) γ = _
  simp only [homOp_apply, LinearMap.comp_apply, LinearMap.coe_proj, Function.eval,
    LinearMap.coe_single, mul_inv_rev, mul_assoc]
  conv_lhs => rw [← Equiv.sum_comp (MulAction.toPerm β)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hG : (∑ t', Pi.single (β • t') (b t' (F (β⁻¹ * (α⁻¹ * γ)) t')) : ∀ s, V s) (β • t) =
      b t (F (β⁻¹ * (α⁻¹ * γ)) t) := by
    rw [Finset.sum_apply, Finset.sum_eq_single t
      (fun t' _ ht' => Pi.single_eq_of_ne ((MulAction.injective β).ne (Ne.symm ht')) _)
      (fun h => absurd (Finset.mem_univ t) h), Pi.single_eq_same]
  rw [MulAction.toPerm_apply, hG, mul_smul, Pi.single_eq_same]

/-- Characterisation: the unit of the π-algebra of Hom-spaces is `(id_{Vₛ})ₛ ∈ L₁`, for every
action of π on `S`.
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite. -/
theorem homOp_one [MulAction π S] (V : S → Type*) [∀ s, AddCommGroup (V s)]
    [∀ s, Module K (V s)] :
    homOp V (1 : π) (fun s => LinearMap.proj ((1 : π) • s) ∘ₗ LinearMap.single K V s) = 1 := by
  refine shiftAmbient_ext fun F γ => ?_
  rw [homOp_apply]
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
    inv_one, one_mul]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (Finset.univ_sum_single (F γ))
  rw [one_smul, Pi.single_eq_same]

/-- Non-instance: the pieces `Lα`, `Lβ` (`α ≠ β`) of the π-algebra of Hom-spaces meet in `0`
(a carrier without the π-shift identifies them when π acts trivially).
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite. -/
theorem homPiece_disjoint [MulAction π S] (V : S → Type*) [∀ s, AddCommGroup (V s)]
    [∀ s, Module K (V s)] {α β : π} (hαβ : α ≠ β) : homPiece (K := K) V α ⊓ homPiece V β = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ := hx
  exact shiftOp_eq_zero_of_eq hαβ hb.symm

/-- The π-algebra claim of §10.2 (direct sums), for free `Vₛ` of finite rank (finite-dimensional
over a field `K`) and every action of π on `S`: `GroupGrading.restrict (homPiece V)` is a
π-algebra on `GroupGrading.carrier (homPiece V)`.
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite. -/
theorem homPiece_isGroupGradedAlgebra {F : Type*} [Field F] [MulAction π S] (V : S → Type*)
    [∀ s, AddCommGroup (V s)] [∀ s, Module F (V s)] [∀ s, FiniteDimensional F (V s)] :
    IsGroupGradedAlgebra (GroupGrading.restrict (homPiece (K := F) (π := π) V)) :=
  isGroupGradedAlgebra_restrict
    ((iSupIndep_range_shiftOp _).mono fun α => LinearMap.range_comp_le_range _ _)
    ⟨_, homOp_one V⟩
    (by
      rintro α β _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨_, (homOp_mul V α β a b).symm⟩)
    (fun _ => inferInstance)
    (fun α => Module.Finite.range (homOp V α))

omit [Fintype S] [DecidableEq S] in
/-- `tensorHomOp α x` acts by the reindexed `PiTensorProduct.map`, shifted. -/
theorem tensorHomOp_apply [MulAction π S] (V : S → Type*) [∀ s, AddCommGroup (V s)]
    [∀ s, Module K (V s)] (α : π) (x : ⨂[K] s, (V s →ₗ[K] V (α • s))) (F : π → ⨂[K] s, V s)
    (γ : π) :
    toEnd (tensorHomOp V α x) F γ = (PiTensorProduct.reindex K V (MulAction.toPerm α).symm).symm
      (PiTensorProduct.lift (PiTensorProduct.mapMultilinear K V fun s => V (α • s)) x
        (F (α⁻¹ * γ))) :=
  rfl

omit [Fintype S] [DecidableEq S] in
/-- Characterisation: `(⊗ₛ aₛ)(⊗ₛ bₛ) = ⊗ₛ a_{β s} bₛ` in the π-algebra of tensor Hom-spaces of a
constant family `Vₛ = M`, for every action of π on `S` (non-trivial ones included) and every π.
Catalogue: qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
theorem tensorHomOp_mul [MulAction π S] (M : Type*) [AddCommGroup M] [Module K M] (α β : π)
    (a b : S → M →ₗ[K] M) :
    tensorHomOp (fun _ : S => M) α (PiTensorProduct.tprod K a) *
        tensorHomOp (fun _ : S => M) β (PiTensorProduct.tprod K b) =
      tensorHomOp (fun _ : S => M) (α * β)
        (PiTensorProduct.tprod K fun s => a (β • s) ∘ₗ b s) := by
  refine shiftAmbient_ext fun F γ => ?_
  change toEnd (tensorHomOp _ α _) (toEnd (tensorHomOp _ β _) F) γ = _
  rw [tensorHomOp_apply, tensorHomOp_apply, tensorHomOp_apply, mul_inv_rev, mul_assoc]
  simp only [PiTensorProduct.lift.tprod, PiTensorProduct.mapMultilinear_apply]
  generalize F (β⁻¹ * (α⁻¹ * γ)) = v
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.reindex_symm,
      PiTensorProduct.reindex_tprod, Equiv.symm_symm, LinearMap.comp_apply]
    congr 2
    funext t
    simp only [MulAction.toPerm, Equiv.coe_fn_symm_mk]
    rw [mul_inv_rev, mul_smul, smul_inv_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype S] [DecidableEq S] in
/-- Characterisation: the unit of the π-algebra of tensor Hom-spaces of a constant family is
`⊗ₛ id`: `tensorHomOp 1 (⊗ₛ id) = 1`, for every action of π on `S`.
Catalogue: qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
theorem tensorHomOp_one [MulAction π S] (M : Type*) [AddCommGroup M] [Module K M] :
    tensorHomOp (fun _ : S => M) (1 : π) (PiTensorProduct.tprod K fun _ => LinearMap.id) = 1 := by
  refine shiftAmbient_ext fun F γ => ?_
  rw [tensorHomOp_apply, inv_one, one_mul]
  simp only [PiTensorProduct.lift.tprod, PiTensorProduct.mapMultilinear_apply]
  change _ = F γ
  induction F γ using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.reindex_symm,
      PiTensorProduct.reindex_tprod, Equiv.symm_symm, LinearMap.id_apply]
    congr 2
    funext t
    simp only [MulAction.toPerm, Equiv.coe_fn_symm_mk]
    rw [inv_one, one_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype S] [DecidableEq S] in
/-- Non-instance: distinct pieces of the π-algebra of tensor Hom-spaces meet in `0`.
Catalogue: qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
theorem tensorHomPiece_disjoint [MulAction π S] (V : S → Type*) [∀ s, AddCommGroup (V s)]
    [∀ s, Module K (V s)] {α β : π} (hαβ : α ≠ β) :
    tensorHomPiece (K := K) V α ⊓ tensorHomPiece V β = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ := hx
  exact shiftOp_eq_zero_of_eq hαβ hb.symm

omit [DecidableEq S] in
/-- The π-algebra claim of §10.2 (tensor products), for the constant family `Vₛ = M` free of finite
rank (finite-dimensional over a field `K`) and every action of π on `S`:
`GroupGrading.restrict (tensorHomPiece V)` is a π-algebra with unit `⊗ₛ id`.
Catalogue: qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
theorem tensorHomPiece_isGroupGradedAlgebra {F : Type*} [Field F] [MulAction π S] (M : Type*)
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] :
    IsGroupGradedAlgebra
      (GroupGrading.restrict (tensorHomPiece (K := F) (π := π) fun _ : S => M)) := by
  refine isGroupGradedAlgebra_restrict
    ((iSupIndep_range_shiftOp _).mono fun α => LinearMap.range_comp_le_range _ _)
    ⟨_, tensorHomOp_one M⟩ ?_ (fun _ => inferInstance)
    (fun α => Module.Finite.range (tensorHomOp (fun _ : S => M) α))
  rintro α β _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r' b =>
      rw [map_smul, map_smul, smul_mul_smul_comm, tensorHomOp_mul]
      exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
    | add y y' hy hy' => rw [map_add, mul_add]; exact add_mem hy hy'
  | add x x' hx hx' => rw [map_add, add_mul]; exact add_mem hx hx'

end Operators

end NonDegenerateSanity
