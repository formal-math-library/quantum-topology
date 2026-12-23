import Canon.RepresentationTheory.Soergel.Classical.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RepresentationTheory.Rep.Basic

universe u₁ u₂

open CategoryTheory CategoryTheory.Limits Module TensorProduct MvPolynomial ChangeOfRings
open scoped LaurentPolynomial

namespace SoergelClassical.Sanity

/-- The test ring `ℚ[x]`. -/
abbrev A : Type := MvPolynomial Unit ℚ

/-- The weight putting `x` in degree `1`. -/
abbrev wt : Unit → ℤ := fun _ => 1

/-- The grading of `ℚ[x]` by degree. -/
abbrev 𝒜 : ℤ → Submodule ℚ A := weightedHomogeneousSubmodule ℚ wt

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- `p ↦ p(0)`, as an endomorphism of `ℚ[x]`. -/
noncomputable def evalZero : A →ₐ[ℚ] A := (Algebra.ofId ℚ A).comp (aeval fun _ => (0 : ℚ))

theorem evalZero_apply (p : A) : evalZero p = algebraMap ℚ A (coeff 0 p) := by
  simp only [evalZero, AlgHom.coe_comp, aeval_eq_eval, eval_zero', Function.comp_apply,
    Algebra.ofId_apply, algebraMap_eq, C_inj]; rfl

/-- `a ⊗ op b ↦ ψ(a) φ(b)`. -/
noncomputable def twistHom (ψ φ : A →ₐ[ℚ] A) : A ⊗[ℚ] Aᵐᵒᵖ →ₐ[ℚ] A :=
  Algebra.TensorProduct.lift ψ (φ.comp (AlgEquiv.toOpposite ℚ A).symm.toAlgHom)
    fun _ _ => Commute.all _ _

theorem twistHom_tmul (ψ φ : A →ₐ[ℚ] A) (a : A) (b : Aᵐᵒᵖ) :
    twistHom ψ φ (a ⊗ₜ b) = ψ a * φ b.unop := by
  rw [twistHom, Algebra.TensorProduct.lift_tmul]; rfl

/-- `ℚ[x]` as a bimodule with left action through `ψ` and right action through `φ`. -/
noncomputable def twisted (ψ φ : A →ₐ[ℚ] A) : ModuleCat.{0} (A ⊗[ℚ] Aᵐᵒᵖ) :=
  letI := Module.compHom A (twistHom ψ φ).toRingHom
  ModuleCat.of _ A

theorem twisted_smul (ψ φ : A →ₐ[ℚ] A) (x : A ⊗[ℚ] Aᵐᵒᵖ) (m : twisted ψ φ) :
    @id A (x • m) = twistHom ψ φ x * @id A m := rfl

/-- The underlying left `A`-module of a bimodule. -/
noncomputable abbrev leftRes (M : ModuleCat.{0} (A ⊗[ℚ] Aᵐᵒᵖ)) : ModuleCat.{0} A :=
  (ModuleCat.restrictScalars (Algebra.TensorProduct.includeLeftRingHom (R := ℚ))).obj M

/-- The underlying right `A`-module (`Aᵐᵒᵖ`-module) of a bimodule. -/
noncomputable abbrev rightRes (M : ModuleCat.{0} (A ⊗[ℚ] Aᵐᵒᵖ)) : ModuleCat.{0} Aᵐᵒᵖ :=
  (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := Aᵐᵒᵖ)).toRingHom).obj M

theorem twisted_leftSmul (ψ φ : A →ₐ[ℚ] A) (r : A) (m : leftRes (twisted ψ φ)) :
    @id A (r • m) = ψ r * @id A m := by
  change twistHom ψ φ (r ⊗ₜ 1) * @id A m = _
  rw [twistHom_tmul]; simp only [MulOpposite.unop_one, map_one, mul_one]

theorem twisted_rightSmul (ψ φ : A →ₐ[ℚ] A) (r : Aᵐᵒᵖ) (m : rightRes (twisted ψ φ)) :
    @id A (r • m) = φ r.unop * @id A m := by
  change twistHom ψ φ (1 ⊗ₜ r) * @id A m = _
  rw [twistHom_tmul]; simp only [map_one, one_mul]

/-- Left multiplication with any right action is finitely generated (by `1`) on the left. -/
theorem isLeftFinite_twisted_id (φ : A →ₐ[ℚ] A) :
    Bimodule.IsLeftFinite ℚ (twisted (AlgHom.id ℚ A) φ) := by
  let f : A →ₗ[A] leftRes (twisted (AlgHom.id ℚ A) φ) :=
    { toFun := fun a => (show leftRes (twisted (AlgHom.id ℚ A) φ) from a)
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        change r * a = @id A (r • (show leftRes (twisted (AlgHom.id ℚ A) φ) from a))
        rw [twisted_leftSmul]; rfl }
  exact Module.Finite.of_surjective f fun m => ⟨@id A m, rfl⟩

/-- Right multiplication with any left action is finitely generated (by `1`) on the right. -/
theorem isRightFinite_twisted_id (ψ : A →ₐ[ℚ] A) :
    Bimodule.IsRightFinite ℚ (twisted ψ (AlgHom.id ℚ A)) := by
  let f : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] rightRes (twisted ψ (AlgHom.id ℚ A)) :=
    { toFun := fun a => (show rightRes (twisted ψ (AlgHom.id ℚ A)) from a.unop)
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        change (r * a).unop = @id A (r • (show rightRes (twisted ψ (AlgHom.id ℚ A)) from a.unop))
        rw [twisted_rightSmul]
        simp only [MulOpposite.unop_mul, mul_comm, AlgHom.coe_id, id_eq] }
  exact Module.Finite.of_surjective f fun m => ⟨MulOpposite.op (@id A m), rfl⟩

/-- If `A` acts on the right through `p ↦ p(0)`, the right module is `ℚ[x]` with `x` acting by
zero: finitely generated would make `ℚ[x]` finite-dimensional over `ℚ`. -/
theorem not_isRightFinite_twisted_evalZero (ψ : A →ₐ[ℚ] A) :
    ¬ Bimodule.IsRightFinite ℚ (twisted ψ evalZero) := by
  intro hfin
  obtain ⟨s, hs⟩ := (hfin : Module.Finite Aᵐᵒᵖ (rightRes (twisted ψ evalZero))).fg_top
  let N : Submodule ℚ A :=
    Submodule.span ℚ ((fun m : rightRes (twisted ψ evalZero) => @id A m) '' (s : Set _))
  let Q : Submodule Aᵐᵒᵖ (rightRes (twisted ψ evalZero)) :=
    { carrier := {m | @id A m ∈ N}
      add_mem' := fun ha hb => N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun r m hm => by
        change @id A (r • m) ∈ N
        rw [twisted_rightSmul, evalZero_apply, ← Algebra.smul_def]
        exact N.smul_mem _ hm }
  have hQ : Q = ⊤ := by
    rw [eq_top_iff, ← hs, Submodule.span_le]
    intro m hm
    show @id A m ∈ N
    exact Submodule.subset_span ⟨m, hm, rfl⟩
  have hA : Module.Finite ℚ A := by
    refine ⟨Submodule.fg_def.mpr ⟨(fun m : rightRes (twisted ψ evalZero) => @id A m) '' (s : Set _),
      s.finite_toSet.image _, eq_top_iff.mpr fun a _ => ?_⟩⟩
    have ha : (show rightRes (twisted ψ evalZero) from a) ∈ Q := by rw [hQ]; exact Submodule.mem_top
    exact ha
  exact Polynomial.not_finite (R := ℚ)
    (Module.Finite.equiv (MvPolynomial.uniqueAlgEquiv (R := ℚ) Unit).toLinearEquiv)

/-- The grading of `twisted ψ φ` by degree. -/
noncomputable def degGrading (ψ φ : A →ₐ[ℚ] A) : ℤ → AddSubgroup (twisted ψ φ) :=
  fun i => (𝒜 i).toAddSubgroup

theorem mem_degGrading {ψ φ : A →ₐ[ℚ] A} {i : ℤ} {m : twisted ψ φ} :
    m ∈ degGrading ψ φ i ↔ @id A m ∈ 𝒜 i := Iff.rfl

theorem isInternal_degGrading (ψ φ : A →ₐ[ℚ] A) : DirectSum.IsInternal (degGrading ψ φ) :=
  DirectSum.Decomposition.isInternal 𝒜

/-- The regular bimodule `ℚ[x]` with its degree grading is a graded bimodule. -/
theorem isGrading_regular :
    Bimodule.IsGrading 𝒜 (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)) (degGrading _ _) where
  isInternal := isInternal_degGrading _ _
  left_mem {i j r m} hr hm := by
    rw [mem_degGrading, twisted_smul, twistHom_tmul]
    rw [mem_degGrading] at hm
    simpa using SetLike.mul_mem_graded hr hm
  right_mem {i j r m} hr hm := by
    rw [mem_degGrading, twisted_smul, twistHom_tmul]
    rw [mem_degGrading] at hm
    simpa [mul_comm] using SetLike.mul_mem_graded hm hr

/-- The degree grading is compatible with right action through `x ↦ 0`. -/
theorem isGrading_id_evalZero :
    Bimodule.IsGrading 𝒜 (twisted (AlgHom.id ℚ A) evalZero) (degGrading _ _) where
  isInternal := isInternal_degGrading _ _
  left_mem {i j r m} hr hm := by
    rw [mem_degGrading, twisted_smul, twistHom_tmul]
    rw [mem_degGrading] at hm
    simpa using SetLike.mul_mem_graded hr hm
  right_mem {i j r m} hr hm := by
    rw [mem_degGrading, twisted_smul, twistHom_tmul]
    rw [mem_degGrading] at hm
    simp only [MulOpposite.unop_op, map_one, one_mul, evalZero_apply]
    by_cases hi : i = 0
    · subst hi
      rw [add_zero, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hm
    · have hc : coeff 0 r = 0 := by
        by_contra hc
        exact hi (by simpa using (hr hc).symm)
      rw [hc, map_zero, zero_mul]
      exact zero_mem _

/-- `ℚ[x]` as a graded bimodule over itself. -/
noncomputable def regular :=
  GradedBimodule.mk (𝒜 := 𝒜) (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)) (degGrading _ _)
    isGrading_regular

/-- `ℚ[x]` with right action through `x ↦ 0`, graded by degree. -/
noncomputable def idEvalZero :=
  GradedBimodule.mk (𝒜 := 𝒜) (twisted (AlgHom.id ℚ A) evalZero) (degGrading _ _)
    isGrading_id_evalZero

/-- Sanity (`R_V`): the regular graded bimodule `R = ℚ[x]` is an object of `R_V`.
Catalogue: rt-con-category-graded-r-bimodules-r-v. -/
theorem exists_bothFinite_regular : ∃ M : GradedBimodule.BothFinite 𝒜, M.obj = regular :=
  ⟨⟨regular, isLeftFinite_twisted_id _, isRightFinite_twisted_id _⟩, rfl⟩

/-- Sanity (`R_V`, non-instance): `ℚ[x]` with left multiplication and right action through
`x ↦ 0` is finitely generated on the left but not on the right, so it is in `R-molf^ℤ-R` and not
in `R_V`.
Catalogue: rt-con-category-graded-r-bimodules-r-v. -/
theorem leftFinite_not_bothFinite_idEvalZero :
    (∃ M : GradedBimodule.LeftFinite 𝒜, M.obj = idEvalZero) ∧
      ¬ ∃ M : GradedBimodule.BothFinite 𝒜, M.obj = idEvalZero := by
  refine ⟨⟨⟨idEvalZero, isLeftFinite_twisted_id _⟩, rfl⟩, ?_⟩
  rintro ⟨M, hM⟩
  have h := M.property.2
  rw [hM] at h
  exact not_isRightFinite_twisted_evalZero _ h

section Realization

variable {B : Type*} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- `1 ∈ R` as an element of the diagonal bimodule `B_∅ = R`. -/
noncomputable abbrev diagOf (f : 𝓡) : P.bottSamelson cs [] := f

omit [Module.Free k h] [Module.Finite k h] in
theorem one_mem_doubledGrading_zero :
    (1 : 𝓡) ∈ SymmetricAlgebra.doubledGrading k (Dual k h) 0 := by
  rw [SymmetricAlgebra.doubledGrading, if_pos ⟨0, rfl⟩, Nat.zero_div, pow_zero]
  exact Submodule.mem_one.mpr ⟨1, map_one _⟩

omit [Module.Free k h] [Module.Finite k h] in
theorem ι_mem_doubledGrading_two (α : Dual k h) :
    SymmetricAlgebra.ι k (Dual k h) α ∈ SymmetricAlgebra.doubledGrading k (Dual k h) 2 := by
  rw [SymmetricAlgebra.doubledGrading, if_pos even_two, Nat.div_self two_pos, pow_one]
  exact LinearMap.mem_range_self _ _

/-- Degenerate case of `R(A)`: `Gr(∅) = ∅`, so its ideal is everything and `R(∅) = 0`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem graphIdeal_empty : P.graphIdeal cs ∅ = ⊤ := by
  simp only [CoxeterMatrix.Realization.graphIdeal, Set.mem_empty_iff_false, not_false_eq_true,
    iInf_neg, iInf_top]

/-- Sanity (`R(A)`): `Gr({e})` is the diagonal, `R({e}) = (R ⊗ R)/ker(mult) ≅ R`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem graphIdeal_one :
    P.graphIdeal cs {1} = RingHom.ker (Algebra.TensorProduct.lmul' k : 𝓡 ⊗[k] 𝓡 →ₐ[k] 𝓡) := by
  have h1 : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
    rw [CoxeterMatrix.Realization.polyAction, inv_one, map_one, Module.End.one_eq_id,
      LinearMap.dualMap_id, LinearMap.comp_id, SymmetricAlgebra.lift_ι]
  rw [CoxeterMatrix.Realization.graphIdeal, iInf_singleton, h1,
    Algebra.TensorProduct.productMap_eq_comp_map, Algebra.TensorProduct.map_id, AlgHom.comp_id]

/-- Sanity (`R(A)`, characterisation): `Gr(A ∪ A') = Gr(A) ∪ Gr(A')`, so
`I(Gr(A ∪ A')) = I(Gr(A)) ∩ I(Gr(A'))`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem graphIdeal_union (X Y : Set W) :
    P.graphIdeal cs (X ∪ Y) = P.graphIdeal cs X ⊓ P.graphIdeal cs Y := by
  simp only [CoxeterMatrix.Realization.graphIdeal]
  exact iInf_union

/-- Characterisation of `θ_s`: for `f ∈ R` of degree `a` and `m` of degree `b`,
`f ⊗ m ∈ θ_s M = R[1] ⊗_{R^s} M` has degree `a + b - 1`.
Catalogue: rt-con-bott-samelson-functor-s. -/
theorem tmul_mem_bottSamelsonStepGrading (s : B) (N : ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡))
    (ℳ : ℤ → AddSubgroup N) (a : ℕ) (b : ℤ) :
    {x : (P.bottSamelsonStep cs s).obj N | ∃ (f : 𝓡) (m : N),
      f ∈ SymmetricAlgebra.doubledGrading k (Dual k h) a ∧ m ∈ ℳ b ∧
      x = (f ⊗ₜ[k] (1 : 𝓡)) ⊗ₜ[P.invariantSubalgebra cs s ⊗[k] 𝓡,
        (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡)).toRingHom]
        (show (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
          (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val
            (AlgHom.id k 𝓡)).toRingHom).obj N from m)} ⊆
      (P.bottSamelsonStepGrading cs s N ℳ (a + b - 1) : Set ((P.bottSamelsonStep cs s).obj N)) := by
  rintro x ⟨f, m, hf, hm, hx⟩
  exact AddSubgroup.subset_closure ⟨a, b, f, m, hf, hm, by ring, hx⟩

/-- Sanity (`R(A)`, characterisation): `𝔥^*` sits in degree two: the class of `ι(α) ⊗ 1` lies in
degree `2` of `R(A)`, and the class of `1 ⊗ 1` in degree `0`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem mk_tmul_mem_graphBimoduleGrading (A : Set W) (α : Dual k h) :
    (show P.graphBimodule cs A from Ideal.Quotient.mk (P.graphIdeal cs A)
      (SymmetricAlgebra.ι k (Dual k h) α ⊗ₜ[k] (1 : 𝓡))) ∈ P.graphBimoduleGrading cs A 2 ∧
    (show P.graphBimodule cs A from Ideal.Quotient.mk (P.graphIdeal cs A)
      ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡))) ∈ P.graphBimoduleGrading cs A 0 :=
  ⟨AddSubgroup.subset_closure ⟨2, 0, _, 1, ι_mem_doubledGrading_two α,
      one_mem_doubledGrading_zero, by norm_num, rfl⟩,
    AddSubgroup.subset_closure ⟨0, 0, 1, 1, one_mem_doubledGrading_zero,
      one_mem_doubledGrading_zero, by norm_num, rfl⟩⟩

/-- Sanity (`R(A)`, exclusion): `R` has nothing in odd degrees (`𝔥^*` in degree two), so neither
has `R(A)`: its degree-`i` piece is `0` for `i` odd.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem graphBimoduleGrading_eq_bot_of_odd (A : Set W) {i : ℤ} (hi : Odd i) :
    P.graphBimoduleGrading cs A i = ⊥ := by
  rw [CoxeterMatrix.Realization.graphBimoduleGrading, AddSubgroup.closure_eq_bot_iff]
  rintro x ⟨a, b, f, g, hf, hg, hab, rfl⟩
  change Ideal.Quotient.mk (P.graphIdeal cs A) (f ⊗ₜ[k] g) = 0
  by_cases ha : Even a
  · have hb : ¬ Even b := fun hb => Int.not_even_iff_odd.mpr hi
      (hab ▸ ((Int.even_coe_nat a).mpr ha).add ((Int.even_coe_nat b).mpr hb))
    rw [SymmetricAlgebra.doubledGrading, if_neg hb, Submodule.mem_bot] at hg
    rw [hg, TensorProduct.tmul_zero, map_zero]
  · rw [SymmetricAlgebra.doubledGrading, if_neg ha, Submodule.mem_bot] at hf
    rw [hf, TensorProduct.zero_tmul, map_zero]

/-- Sanity (`R(A)`, exclusion): `R(A)` has nothing in negative degrees.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem graphBimoduleGrading_eq_bot_of_neg (A : Set W) {i : ℤ} (hi : i < 0) :
    P.graphBimoduleGrading cs A i = ⊥ := by
  rw [CoxeterMatrix.Realization.graphBimoduleGrading, AddSubgroup.closure_eq_bot_iff]
  rintro x ⟨a, b, f, g, -, -, hab, -⟩
  omega

/-- Sanity (`θ_s`, exclusion): `θ_s` of the zero grading is the zero grading: every generator
`f ⊗ m` has `m = 0`.
Catalogue: rt-con-bott-samelson-functor-s. -/
theorem bottSamelsonStepGrading_bot (s : B) (N : ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)) (i : ℤ) :
    P.bottSamelsonStepGrading cs s N (fun _ ↦ ⊥) i = ⊥ := by
  rw [CoxeterMatrix.Realization.bottSamelsonStepGrading, AddSubgroup.closure_eq_bot_iff]
  rintro x ⟨a, b, f, m, -, hm, -, rfl⟩
  rw [AddSubgroup.mem_bot] at hm
  subst hm
  let _ : Module (P.invariantSubalgebra cs s ⊗[k] 𝓡) (𝓡 ⊗[k] 𝓡) := Module.compHom _
    (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡)).toRingHom
  exact TensorProduct.tmul_zero _ _

/-- `R` graded by degree, as a family of subgroups of the diagonal bimodule `B_∅ = R`. -/
noncomputable def diagGrading : ℤ → AddSubgroup (P.bottSamelson cs []) := fun j ↦
  if 0 ≤ j then (SymmetricAlgebra.doubledGrading k (Dual k h) j.toNat).toAddSubgroup else ⊥

/-- A homogeneous `f ∈ R` of degree `j` lies in degree `j` of the diagonal bimodule `R`. -/
theorem diagOf_mem {j : ℕ} {f : 𝓡} (hf : f ∈ SymmetricAlgebra.doubledGrading k (Dual k h) j) :
    diagOf P cs f ∈ diagGrading P cs j := by
  show f ∈ (if (0 : ℤ) ≤ (j : ℤ) then
    (SymmetricAlgebra.doubledGrading k (Dual k h) (j : ℤ).toNat).toAddSubgroup else ⊥)
  rw [if_pos (Int.natCast_nonneg j)]
  exact hf

/-- Sanity (`θ_s R = B_s`): the generator `1 ⊗ 1` of `θ_s R = R ⊗_{R^s} R(1)` has degree
`-1`.
Catalogue: rt-con-bott-samelson-functor-s. -/
theorem one_tmul_one_mem_bottSamelsonStepGrading_diag (s : B) :
    {x : (P.bottSamelsonStep cs s).obj (P.bottSamelson cs []) | ∃ m : P.bottSamelson cs [],
      m = diagOf P cs 1 ∧
      x = ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡)) ⊗ₜ[P.invariantSubalgebra cs s ⊗[k] 𝓡,
        (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡)).toRingHom]
        (show (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
          (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val
            (AlgHom.id k 𝓡)).toRingHom).obj (P.bottSamelson cs []) from m)} ⊆
      (P.bottSamelsonStepGrading cs s (P.bottSamelson cs []) (diagGrading P cs) (-1) :
        Set ((P.bottSamelsonStep cs s).obj (P.bottSamelson cs []))) := by
  rintro x ⟨m, rfl, hx⟩
  exact AddSubgroup.subset_closure ⟨0, 0, 1, diagOf P cs 1, one_mem_doubledGrading_zero,
    diagOf_mem P cs one_mem_doubledGrading_zero, by norm_num, hx⟩

/-- Characterisation of `θ_s R = B_s`: `1 ⊗ α_s ∈ θ_s R` has degree `1` (`𝔥^*` in degree
two, minus the shift).
Catalogue: rt-con-bott-samelson-functor-s. -/
theorem one_tmul_root_mem_bottSamelsonStepGrading_diag (s : B) :
    {x : (P.bottSamelsonStep cs s).obj (P.bottSamelson cs []) | ∃ m : P.bottSamelson cs [],
      m = diagOf P cs (SymmetricAlgebra.ι k (Dual k h) (P.root s)) ∧
      x = ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡)) ⊗ₜ[P.invariantSubalgebra cs s ⊗[k] 𝓡,
        (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡)).toRingHom]
        (show (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
          (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val
            (AlgHom.id k 𝓡)).toRingHom).obj (P.bottSamelson cs []) from m)} ⊆
      (P.bottSamelsonStepGrading cs s (P.bottSamelson cs []) (diagGrading P cs) 1 :
        Set ((P.bottSamelsonStep cs s).obj (P.bottSamelson cs []))) := by
  rintro x ⟨m, rfl, hx⟩
  exact AddSubgroup.subset_closure
    ⟨0, 2, 1, diagOf P cs (SymmetricAlgebra.ι k (Dual k h) (P.root s)),
    one_mem_doubledGrading_zero, diagOf_mem P cs (ι_mem_doubledGrading_two _), by norm_num, hx⟩

end Realization

section Categories

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]

/-- Sanity (`B^{⊕p}`, degenerate): `B^{⊕0} = 0`.
Catalogue: rt-def-bimodule-b-p-polynomial-p. -/
theorem isZero_laurentSum_zero [HasShift C ℤ] (X : C) :
    IsZero (laurentSum (0 : ℕ[T;T⁻¹]) X) := by
  have : IsEmpty (Σ i : (0 : ℕ[T;T⁻¹]).coeff.support, Fin ((0 : ℕ[T;T⁻¹]).coeff i)) :=
    ⟨fun ⟨⟨i, hi⟩, _⟩ => by
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.notMem_empty] at hi⟩
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j => isEmptyElim j

/-- Sanity (`B^{⊕p}`, characterisation): `B^{⊕vⁿ} ≅ B(n)` — `vⁿ` is the shift by `+n`.
Catalogue: rt-def-bimodule-b-p-polynomial-p. -/
theorem nonempty_laurentSum_T_iso [HasShift C ℤ] (n : ℤ) (X : C) :
    Nonempty (laurentSum (LaurentPolynomial.T n : ℕ[T;T⁻¹]) X ≅ X⟦n⟧) := by
  have hc : (LaurentPolynomial.T n : ℕ[T;T⁻¹]).coeff = Finsupp.single n 1 := rfl
  have hn : n ∈ (LaurentPolynomial.T n : ℕ[T;T⁻¹]).coeff.support := by
    simp only [hc, ne_eq, one_ne_zero, not_false_eq_true, Finsupp.support_single,
      Finset.mem_singleton]
  let _ : Unique (Σ i : (LaurentPolynomial.T n : ℕ[T;T⁻¹]).coeff.support,
      Fin ((LaurentPolynomial.T n : ℕ[T;T⁻¹]).coeff i)) :=
    { default := ⟨⟨n, hn⟩, ⟨0, by simp only [hc, Finsupp.single_eq_same, Order.lt_one_iff]⟩⟩
      uniq := by
        rintro ⟨⟨i, hi⟩, j⟩
        obtain rfl : i = n := by simpa [hc] using hi
        have hj : (j : ℕ) = 0 := by simpa [hc] using j.2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hj)) }
  exact ⟨biproductUniqueIso _⟩

/-- Degenerate case: `C^∅` consists of the zero objects (the empty sum only).
Catalogue: rt-con-truncated-soergel-bimodule-category-c-c-subcategories-c-x. -/
theorem finiteSums_empty_iff {W : Type*} (b : W → C) (N : C) :
    Soergel.finiteSums b ∅ N ↔ IsZero N := by
  constructor
  · rintro ⟨n, x, hx, ⟨e⟩⟩
    have : IsEmpty (Fin n) := ⟨fun a => by simpa using hx a⟩
    refine IsZero.of_iso ?_ e
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun a => isEmptyElim a
  · intro hN
    refine ⟨0, Fin.elim0, fun a => a.elim0, ⟨hN.iso ?_⟩⟩
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun a => a.elim0

/-- Sanity (`C^X`, characterisation): `B_x ∈ C^X` for `x ∈ X`.
Catalogue: rt-con-truncated-soergel-bimodule-category-c-c-subcategories-c-x. -/
theorem finiteSums_of_mem {W : Type*} (b : W → C) {X : Set W} {x : W} (hx : x ∈ X) :
    Soergel.finiteSums b X (b x) :=
  ⟨1, fun _ => x, fun _ => hx, ⟨(biproductUniqueIso (fun _ : Fin 1 => b x)).symm⟩⟩

end Categories

/-- Sanity (`E_z^M`, degenerate): `E_z^M = 0` when `M` is a zero object.
Catalogue: rt-con-coefficient-vector-spaces-e-z-m-objects-c-c. -/
theorem subsingleton_coefficientSpace_of_isZero {C : Type*} [Category C] [Preadditive C]
    {k : Type*} [Ring k] [Linear k C] {W : Type*} (b : W → C) [Soergel.IsHomOrthonormal b k]
    (z : W) {N : C} (hN : IsZero N) :
    Subsingleton (Soergel.coefficientSpace b k z N) :=
  ⟨fun f g => hN.eq_of_tgt f g⟩

/-- `Hom(B_z, B_y)` is finite over `k`, of rank `1` for `y = z` and `0` otherwise. -/
theorem finite_and_finrank_hom {C : Type*} [Category C] [Preadditive C] {k : Type*} [Field k]
    [Linear k C] {W : Type*} [DecidableEq W] (b : W → C) [hb : Soergel.IsHomOrthonormal b k]
    (z y : W) :
    Module.Finite k (b z ⟶ b y) ∧ finrank k (b z ⟶ b y) = if y = z then 1 else 0 := by
  by_cases hyz : y = z
  · subst hyz
    let e : k ≃ₗ[k] (b y ⟶ b y) :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (b y))) (hb.bijective_smul_id y)
    exact ⟨Module.Finite.equiv e, by rw [if_pos rfl, ← e.finrank_eq, Module.finrank_self]⟩
  · have := hb.subsingleton_hom z y (Ne.symm hyz)
    exact ⟨inferInstance, by rw [if_neg hyz, Module.finrank_zero_of_subsingleton]⟩

/-- `Hom(B_z, ⨁ₐ Mₐ) ≅ ∏ₐ Hom(B_z, Mₐ)` as `k`-modules. -/
noncomputable def homBiproductLinearEquiv {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] (k : Type*) [Ring k] [Linear k C] {n : ℕ} (X : C) (F : Fin n → C) :
    (X ⟶ ⨁ F) ≃ₗ[k] ((a : Fin n) → (X ⟶ F a)) where
  toFun f a := f ≫ biproduct.π F a
  invFun g := biproduct.lift g
  map_add' _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := funext fun _ => Linear.smul_comp _ _ _ _ _ _
  left_inv _ := biproduct.hom_ext _ _ fun _ => biproduct.lift_π _ _
  right_inv _ := funext fun _ => biproduct.lift_π _ _

/-- Sanity (`E_z^M`, characterisation): `E_z^M` is the multiplicity space: for
`M = ⨁ₐ B_{x a}` and `Hom(B_x, B_y) = δ_{xy} k`, `dim E_z^M = #{a | x a = z}`.
Catalogue: rt-con-coefficient-vector-spaces-e-z-m-objects-c-c. -/
theorem finrank_coefficientSpace_biproduct {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] {k : Type*} [Field k] [Linear k C] {W : Type*} [DecidableEq W]
    (b : W → C) [Soergel.IsHomOrthonormal b k] {n : ℕ} (x : Fin n → W) (z : W) :
    finrank k (Soergel.coefficientSpace b k z (⨁ fun a ↦ b (x a))) =
      (Finset.univ.filter fun a ↦ x a = z).card := by
  have _ : ∀ a, Module.Finite k (b z ⟶ b (x a)) := fun a => (finite_and_finrank_hom b z (x a)).1
  change finrank k (b z ⟶ ⨁ fun a ↦ b (x a)) = _
  rw [(homBiproductLinearEquiv k (b z) fun a ↦ b (x a)).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun a _ => (finite_and_finrank_hom b z (x a)).2, Finset.sum_boole,
    Nat.cast_id]

/-- The two one-dimensional `ℚ`-representations of `ℤˣ`: `true ↦` trivial, `false ↦` sign. -/
noncomputable def trivSignRep : Bool → Representation ℚ ℤˣ ℚ
  | true => Representation.trivial ℚ ℤˣ ℚ
  | false => Representation.ofDistribMulAction ℚ ℤˣ ℚ

/-- The trivial and sign representations of `ℤˣ` as objects of `Rep ℚ ℤˣ`. -/
noncomputable abbrev trivSign (x : Bool) : Rep ℚ ℤˣ := Rep.of (trivSignRep x)

theorem trivSign_ρ_neg_one (x : Bool) (v : ℚ) :
    (trivSign x).ρ (-1) v = if x then v else -v := by
  cases x
  · change (-1 : ℤˣ) • v = -v
    rw [Units.neg_smul, one_smul]
  · rfl

/-- A morphism `B_x ⟶ B_y` is determined by the image of `1 : ℚ`. -/
theorem hom_apply_eq (x y : Bool) (f : trivSign x ⟶ trivSign y) (v : ℚ) :
    f.hom.toLinearMap v = v * f.hom (1 : ℚ) := by
  calc f.hom.toLinearMap v = f.hom.toLinearMap (v • (1 : ℚ)) := by rw [smul_eq_mul, mul_one]
    _ = v • f.hom.toLinearMap (1 : ℚ) := LinearMap.map_smul _ _ _
    _ = v * f.hom (1 : ℚ) := rfl

/-- The trivial and sign representations of `ℤˣ` over `ℚ` are Hom-orthonormal:
`Hom(B_x, B_y) = δ_{xy} ℚ`. Catalogue: rt-con-coefficient-vector-spaces-e-z-m-objects-c-c. -/
instance isHomOrthonormal_trivSign : Soergel.IsHomOrthonormal trivSign ℚ where
  bijective_smul_id x := by
    refine ⟨fun c d hcd => ?_, fun f => ⟨f.hom (1 : ℚ), ?_⟩⟩
    · have := congrArg (fun f : trivSign x ⟶ trivSign x => f.hom (1 : ℚ)) hcd
      simpa [Rep.smul_hom] using this
    · refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
      rw [hom_apply_eq x x f v, mul_comm]
      rfl
  subsingleton_hom x y hxy := by
    refine ⟨fun f g => ?_⟩
    suffices h : ∀ f : trivSign x ⟶ trivSign y, f = 0 by rw [h f, h g]
    intro f
    have h1 := Rep.hom_comm_apply f (-1) (1 : ℚ)
    rw [trivSign_ρ_neg_one, trivSign_ρ_neg_one] at h1
    have h0 : f.hom (1 : ℚ) = 0 := by
      cases x <;> cases y <;> simp at hxy <;> simp at h1 <;> linarith
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    rw [hom_apply_eq x y f v, h0, mul_zero]
    rfl

/-- `ℤ` over itself in `ℤ`-modules: `End(ℤ) = ℤ`. -/
instance isHomOrthonormal_int : Soergel.IsHomOrthonormal (fun _ : Unit ↦ ModuleCat.of ℤ ℤ) ℤ where
  bijective_smul_id _ := by
    refine ⟨fun c d hcd => ?_, fun f => ⟨f.hom 1, ?_⟩⟩
    · have := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) hcd
      simpa only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
        id_eq, smul_eq_mul, mul_one] using this
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
        id_eq, smul_eq_mul, mul_one]
  subsingleton_hom x y hxy := absurd (Subsingleton.elim x y) hxy

/-- Characterisation: `E_z^M` is covariant, maps out of `B_z`: for `B_z = ℤ`
and `M = ℤ/2` in `ℤ`-modules it is `Hom(ℤ, ℤ/2) ≠ 0` (whereas `Hom(ℤ/2, ℤ) = 0`).
Catalogue: rt-con-coefficient-vector-spaces-e-z-m-objects-c-c. -/
theorem nontrivial_coefficientSpace_zmod :
    Nontrivial (Soergel.coefficientSpace (fun _ : Unit ↦ ModuleCat.of ℤ ℤ) ℤ ()
      (ModuleCat.of ℤ (ZMod 2))) := by
  change Nontrivial (ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2))
  refine ⟨⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 2) 1), 0, fun h => ?_⟩⟩
  have := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) => f.hom 1) h
  simp only [ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.toSpanSingleton_apply, one_smul,
    LinearMap.zero_apply] at this
  exact absurd this (by decide)

end SoergelClassical.Sanity
