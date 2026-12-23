import Canon.RepresentationTheory.Soergel.BottSamelson.Hodge
import Canon.Models.SoergelBsRankOne
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic

universe w

open Module CategoryTheory TensorProduct MvPolynomial MonoidalCategory Limits ZeroObject

namespace BottSamelsonHodgeSanity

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
  simp [evalZero]; rfl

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

/-- The grading of `twisted ψ φ` by degree. -/
noncomputable def degGrading (ψ φ : A →ₐ[ℚ] A) : ℤ → AddSubgroup (twisted ψ φ) :=
  fun i => (𝒜 i).toAddSubgroup

theorem evalZero_mul_mem {i j : ℤ} {r m : A} (hr : r ∈ 𝒜 i) (hm : m ∈ 𝒜 j) :
    evalZero r * m ∈ 𝒜 (i + j) := by
  rw [evalZero_apply]
  by_cases hi : i = 0
  · subst hi
    rw [zero_add, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hm
  · have hc : coeff 0 r = 0 := by
      by_contra hc
      exact hi (by simpa using (hr hc).symm)
    rw [hc, map_zero, zero_mul]
    exact zero_mem _

theorem isGrading_regular :
    Bimodule.IsGrading 𝒜 (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)) (degGrading _ _) where
  isInternal := DirectSum.Decomposition.isInternal 𝒜
  left_mem {i j r m} hr hm := by
    have hm' : @id A m ∈ 𝒜 j := hm
    change twistHom _ _ (r ⊗ₜ 1) * @id A m ∈ 𝒜 (i + j)
    rw [twistHom_tmul]
    simp only [AlgHom.id_apply, MulOpposite.unop_one, mul_one]
    exact SetLike.mul_mem_graded hr hm'
  right_mem {i j r m} hr hm := by
    have hm' : @id A m ∈ 𝒜 j := hm
    change twistHom _ _ (1 ⊗ₜ MulOpposite.op r) * @id A m ∈ 𝒜 (j + i)
    rw [twistHom_tmul]
    simp only [AlgHom.id_apply, MulOpposite.unop_op, one_mul]
    rw [add_comm]
    exact SetLike.mul_mem_graded hr hm'

theorem isGrading_evalZero (φ : A →ₐ[ℚ] A) (hφ : ∀ {i j : ℤ} {r m : A}, r ∈ 𝒜 i → m ∈ 𝒜 j →
    φ r * m ∈ 𝒜 (i + j)) : Bimodule.IsGrading 𝒜 (twisted evalZero φ) (degGrading _ _) where
  isInternal := DirectSum.Decomposition.isInternal 𝒜
  left_mem {i j r m} hr hm := by
    have hm' : @id A m ∈ 𝒜 j := hm
    change twistHom _ _ (r ⊗ₜ 1) * @id A m ∈ 𝒜 (i + j)
    rw [twistHom_tmul]
    simp only [MulOpposite.unop_one, map_one, mul_one]
    exact evalZero_mul_mem hr hm'
  right_mem {i j r m} hr hm := by
    have hm' : @id A m ∈ 𝒜 j := hm
    change twistHom _ _ (1 ⊗ₜ MulOpposite.op r) * @id A m ∈ 𝒜 (j + i)
    rw [twistHom_tmul]
    simp only [map_one, one_mul, MulOpposite.unop_op]
    rw [add_comm]
    exact hφ hr hm'

/-- `ℚ[x]` as a graded bimodule over itself. -/
noncomputable def regular : GradedBimodule 𝒜 :=
  ⟨twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A), degGrading _ _, isGrading_regular⟩

/-- `ℚ[x]` with left action through `x ↦ 0`, graded by degree. -/
noncomputable def evalZeroLeft : GradedBimodule 𝒜 :=
  ⟨twisted evalZero (AlgHom.id ℚ A), degGrading _ _,
    isGrading_evalZero _ fun hr hm => SetLike.mul_mem_graded hr hm⟩

/-- `ℚ[x]` with both actions through `x ↦ 0`, graded by degree. -/
noncomputable def evalZeroBoth : GradedBimodule 𝒜 :=
  ⟨twisted evalZero evalZero, degGrading _ _, isGrading_evalZero _ evalZero_mul_mem⟩

theorem finite_twisted (ψ : A →ₐ[ℚ] A) :
    Module.Finite (A ⊗[ℚ] Aᵐᵒᵖ) (twisted ψ (AlgHom.id ℚ A)) := by
  refine Module.Finite.of_surjective
    (LinearMap.toSpanSingleton (A ⊗[ℚ] Aᵐᵒᵖ) _ (show twisted ψ (AlgHom.id ℚ A) from (1 : A)))
    fun m => ⟨(1 : A) ⊗ₜ MulOpposite.op (@id A m), ?_⟩
  change twistHom ψ _ ((1 : A) ⊗ₜ MulOpposite.op (@id A m)) * (1 : A) = @id A m
  rw [twistHom_tmul]
  simp

/-- The regular graded bimodule `ℚ[x]` is an object of `ℚ[x]-gbim`.
Catalogue: rt-def-category-graded-r-bimodules. -/
theorem exists_FG_regular : ∃ M : GradedBimodule.FG 𝒜, M.obj = regular :=
  ⟨⟨regular, finite_twisted _⟩, rfl⟩

/-- Sanity (R-gbim is not R-molf^ℤ-R): `ℚ[x]` with left action through `x ↦ 0`, cyclic as a
bimodule but not finitely generated on the left, is an object of `ℚ[x]-gbim`.
Catalogue: rt-def-category-graded-r-bimodules. -/
theorem exists_FG_evalZeroLeft : ∃ M : GradedBimodule.FG 𝒜, M.obj = evalZeroLeft :=
  ⟨⟨evalZeroLeft, finite_twisted _⟩, rfl⟩

/-- Sanity (R-gbim, non-instance): `ℚ[x]` with both actions through `x ↦ 0` (so `ℚ[x]` over `ℚ`)
is a graded bimodule that is not finitely generated, hence not an object of `ℚ[x]-gbim`.
Catalogue: rt-def-category-graded-r-bimodules. -/
theorem not_exists_FG_evalZeroBoth : ¬ ∃ M : GradedBimodule.FG 𝒜, M.obj = evalZeroBoth := by
  rintro ⟨M, hM⟩
  have h0 := M.property
  rw [hM] at h0
  have h : Module.Finite (A ⊗[ℚ] Aᵐᵒᵖ) (twisted evalZero evalZero) := h0
  obtain ⟨s, hs⟩ := h.fg_top
  have key : ∀ x : A ⊗[ℚ] Aᵐᵒᵖ, ∃ c : ℚ, twistHom evalZero evalZero x = algebraMap ℚ A c := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b => exact ⟨coeff 0 a * coeff 0 b.unop, by rw [twistHom_tmul, evalZero_apply,
        evalZero_apply, map_mul]⟩
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [map_add, hc, hd, map_add]⟩
  let N : Submodule ℚ A :=
    Submodule.span ℚ ((fun m : twisted evalZero evalZero => @id A m) '' (s : Set _))
  let Q : Submodule (A ⊗[ℚ] Aᵐᵒᵖ) (twisted evalZero evalZero) :=
    { carrier := {m | @id A m ∈ N}
      add_mem' := fun ha hb => N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun x m hm => by
        change twistHom evalZero evalZero x * @id A m ∈ N
        obtain ⟨c, hc⟩ := key x
        rw [hc, ← Algebra.smul_def]
        exact N.smul_mem _ hm }
  have hQ : Q = ⊤ := by
    rw [eq_top_iff, ← hs, Submodule.span_le]
    intro m hm
    show @id A m ∈ N
    exact Submodule.subset_span ⟨m, hm, rfl⟩
  have hA : Module.Finite ℚ A := by
    refine ⟨Submodule.fg_def.mpr ⟨(fun m : twisted evalZero evalZero => @id A m) '' (s : Set _),
      s.finite_toSet.image _, eq_top_iff.mpr fun a _ => ?_⟩⟩
    have ha : (show twisted evalZero evalZero from a) ∈ Q := by rw [hQ]; exact Submodule.mem_top
    exact ha
  exact Polynomial.not_finite (R := ℚ)
    (Module.Finite.equiv (MvPolynomial.uniqueAlgEquiv (R := ℚ) Unit).toLinearEquiv)

/-- The multiplication form `⟨a, b⟩ = ab` on `evalZeroLeft`. -/
noncomputable def mulForm : evalZeroLeft.bimod →+ evalZeroLeft.bimod →+ A :=
  (AddMonoidHom.mul : A →+ A →+ A)

/-- The form `⟨a, b⟩ = abx` on `regular`, of degree one too high. -/
noncomputable def shiftForm : regular.bimod →+ regular.bimod →+ A :=
  (AddMonoidHom.mul : A →+ A →+ A).comp (AddMonoidHom.mulRight (X ()))

/-- Sanity (invariant form): on `ℚ[x]` with left action through `x ↦ 0`,
`⟨a, b⟩ = ab` is invariant (`⟨ra, b⟩ = r(0)ab = ⟨a, rb⟩`).
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem isInvariantForm_mulForm : evalZeroLeft.IsInvariantForm mulForm where
  isGradedForm := by
    intro i j b b' hb hb'
    change @id A b * @id A b' ∈ 𝒜 (i + j)
    exact SetLike.mul_mem_graded (show @id A b ∈ 𝒜 i from hb) (show @id A b' ∈ 𝒜 j from hb')
  left r b b' := by
    change twistHom _ _ (r ⊗ₜ 1) * @id A b * @id A b' =
      @id A b * (twistHom _ _ (r ⊗ₜ 1) * @id A b')
    rw [twistHom_tmul]; ring
  right r b b' := by
    change twistHom _ _ (1 ⊗ₜ MulOpposite.op r) * @id A b * @id A b' =
      @id A b * (twistHom _ _ (1 ⊗ₜ MulOpposite.op r) * @id A b')
    rw [twistHom_tmul]; ring
  right_scalar r b b' := by
    change @id A b * (twistHom evalZero (AlgHom.id ℚ A) (1 ⊗ₜ MulOpposite.op r) * @id A b') =
      @id A b * @id A b' * r
    rw [twistHom_tmul]
    simp only [map_one, one_mul, MulOpposite.unop_op, AlgHom.id_apply]
    ring

/-- Sanity (graded form, non-instance): `⟨a, b⟩ = abx` on `ℚ[x]` satisfies the action laws but is
not graded (`⟨1, 1⟩ = x` has degree `1`), so it is not an invariant form.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem not_isInvariantForm_shiftForm : ¬ regular.IsInvariantForm shiftForm := by
  intro h
  have h1 : shiftForm (show regular.bimod from (1 : A)) (show regular.bimod from (1 : A)) ∈
      𝒜 (0 + 0) :=
    h.isGradedForm (isWeightedHomogeneous_one (R := ℚ) wt) (isWeightedHomogeneous_one (R := ℚ) wt)
  have e : shiftForm (show regular.bimod from (1 : A)) (show regular.bimod from (1 : A)) =
      X () := by
    change (1 : A) * X () * 1 = X ()
    ring
  rw [e] at h1
  exact absurd (IsWeightedHomogeneous.inj_right (X_ne_zero ()) h1
    (isWeightedHomogeneous_X (R := ℚ) wt ())) (by simp [wt])

/-- Sanity (biadjoint, degenerate): the unit object is its own biadjoint, `Ω(R) = R`.
Catalogue: rt-def-biadjoint-functor-self-dual-bimodule. -/
theorem nonempty_biadjointDual_unit (C : Type*) [Category C] [MonoidalCategory C] :
    Nonempty (BiadjointDual (𝟙_ C)) :=
  let l := (Adjunction.id (C := C)).ofNatIsoLeft (leftUnitorNatIso C).symm
    |>.ofNatIsoRight (leftUnitorNatIso C).symm
  let r := (Adjunction.id (C := C)).ofNatIsoLeft (rightUnitorNatIso C).symm
    |>.ofNatIsoRight (rightUnitorNatIso C).symm
  ⟨⟨𝟙_ C, l, l, r, r⟩⟩

/-- Sanity (biadjoint, non-instance): in `Type` (cartesian), `Bool` has no biadjoint: a left
adjoint `Ω × - ⊣ Bool × -` would give `Hom(Ω × 1, 1) ≃ Hom(1, Bool × 1)`, one map against two.
Catalogue: rt-def-biadjoint-functor-self-dual-bimodule. -/
theorem isEmpty_biadjointDual_bool : IsEmpty (BiadjointDual (C := Type) Bool) := ⟨fun D => by
  let e := D.leftAdj'.homEquiv (PUnit : Type) (PUnit : Type)
  have h : e.symm (TypeCat.ofHom fun _ => ((true, PUnit.unit) : Bool × PUnit)) =
      e.symm (TypeCat.ofHom fun _ => ((false, PUnit.unit) : Bool × PUnit)) :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  have h2 := congrArg (fun g : (PUnit : Type) ⟶ (tensorLeft Bool).obj PUnit =>
    ((g PUnit.unit : Bool × PUnit)).1) (e.symm.injective h)
  exact absurd h2 (by simp)⟩

end BottSamelsonHodgeSanity

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

theorem polyAction_simple_simple_hodgeSanity (s : B) (f : 𝓡) :
    P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) f) = f := by
  have hmul : ∀ w w' : W,
      P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
    intro w w'
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ ↦ ?_
    show P.polyAction cs (w * w') (SymmetricAlgebra.ι k _ φ) =
      P.polyAction cs w (P.polyAction cs w' (SymmetricAlgebra.ι k _ φ))
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    congr 1
    refine LinearMap.ext fun v ↦ ?_
    simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, Module.End.mul_apply]
  have hone : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ ↦ ?_
    simp [polyAction, Module.End.one_eq_id, LinearMap.dualMap_id]
  rw [← AlgHom.comp_apply, ← hmul, cs.simple_mul_simple_self, hone, AlgHom.id_apply]

variable {P cs}

/-- Sanity (merge/split, barbell): `m_s ∘ m_s^a` sends `1` to `2α_s` (Libedinsky's normalisation
`m_s^a(1) = α_s ⊗ 1 + 1 ⊗ α_s`).
Catalogue: rt-def-merge-split-morphisms-between-bott-samelson-bimodules. -/
theorem MergeSplit.mult_multAdj_one {s : B} (D : P.MergeSplit cs s) :
    D.mult (D.multAdj 1) = P.bottSamelsonSingle cs [] 0
      (SymmetricAlgebra.ι k _ (P.root s) + SymmetricAlgebra.ι k _ (P.root s)) := by
  have e : P.bottSamelsonSingle cs [] 0 (SymmetricAlgebra.ι k _ (P.root s)) +
      P.bottSamelsonSingle cs [] 0 (SymmetricAlgebra.ι k _ (P.root s)) = P.bottSamelsonSingle cs []
        0 (SymmetricAlgebra.ι k _ (P.root s) + SymmetricAlgebra.ι k _ (P.root s)) := by
    simp only [bottSamelsonSingle, map_add]
    rfl
  rw [D.multAdj_one, map_add, D.mult_single, D.mult_single]
  exact e

/-- Merge/split, needle: `j_s ∘ j_s^a = 0`, as `∂_s(1) = 0`.
Catalogue: rt-def-merge-split-morphisms-between-bott-samelson-bimodules. -/
theorem MergeSplit.merge_split_one {s : B} (D : P.MergeSplit cs s) : D.merge (D.split 1) = 0 := by
  have h1 : (1 : P.BottSamelson cs [s, s]) = P.bottSamelsonSingle cs [s, s] 1 1 := by
    simp only [bottSamelsonSingle, map_one]
    rfl
  have h0 : P.bottSamelsonSingle cs [s] 0 0 = 0 := by
    simp only [bottSamelsonSingle, map_zero]
    rfl
  rw [D.split_one, h1, D.merge_single 1 0 (by simp)]
  exact h0

/-- Sanity (Demazure operator, characterisation): `∂_s f = g` whenever `α_s g = f - s(f)` and
`α_s` is a non-zero-divisor.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
theorem demazure_eq {s : B} (hreg : IsLeftRegular (SymmetricAlgebra.ι k _ (P.root s))) {f g : 𝓡}
    (hfg : SymmetricAlgebra.ι k _ (P.root s) * g = f - P.polyAction cs (cs.simple s) f) :
    P.demazure cs s f = g :=
  hreg ((Classical.epsilon_spec (p := fun g => SymmetricAlgebra.ι k _ (P.root s) * g =
    f - P.polyAction cs (cs.simple s) f) ⟨g, hfg⟩).trans hfg.symm)

/-- Sanity (twisted pairing): `{1, δ}` and `{-δ, 1}` are dual: `⟨δ, 1⟩ = 1`,
`⟨1, 1⟩ = 0` and `⟨1, δ⟩ = -1` (so `⟨1, -δ⟩ = 1`), for `∂_s δ = 1`.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
theorem twistedDemazurePairing_dual {s : B}
    (hreg : IsLeftRegular (SymmetricAlgebra.ι k _ (P.root s))) {δ : 𝓡}
    (hδ : δ - P.polyAction cs (cs.simple s) δ = SymmetricAlgebra.ι k _ (P.root s)) :
    P.twistedDemazurePairing cs s δ 1 = 1 ∧ P.twistedDemazurePairing cs s 1 1 = 0 ∧
      P.twistedDemazurePairing cs s 1 δ = -1 := by
  refine ⟨demazure_eq hreg ?_, demazure_eq hreg ?_, demazure_eq hreg ?_⟩
  · simp only [map_one, mul_one]
    exact hδ.symm
  · simp
  · rw [one_mul, polyAction_simple_simple_hodgeSanity, ← hδ]
    ring

/-- Sanity (untwisted pairing, contrast): `∂_s(1 · δ) = 1` while the twisted `⟨1, δ⟩ = -1`.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
theorem demazurePairing_one_delta {s : B}
    (hreg : IsLeftRegular (SymmetricAlgebra.ι k _ (P.root s))) {δ : 𝓡}
    (hδ : δ - P.polyAction cs (cs.simple s) δ = SymmetricAlgebra.ι k _ (P.root s)) :
    P.demazurePairing cs s 1 δ = 1 :=
  demazure_eq hreg (by simp only [one_mul, mul_one]; exact hδ.symm)

/-- Sanity (canonical element): `δ ⊗ 1 - 1 ⊗ δ` does not change when `δ` moves by `g ∈ R^s`.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
theorem canonicalElement_add_invariant (s : B) (δ g : 𝓡) (hg : g ∈ P.invariantSubalgebra cs s) :
    P.canonicalElement cs s (δ + g) = P.canonicalElement cs s δ := by
  have hg' : P.bottSamelsonSingle cs [s] 0 g = P.bottSamelsonSingle cs [s] 1 g :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨0, g, hg, rfl⟩)
  simp only [canonicalElement, bottSamelsonSingle, map_add] at hg' ⊢
  rw [hg']
  abel

/-- Sanity (canonical element): `δ ⊗ 1 - 1 ⊗ δ` lies in the kernel of `m_s : B_s → R`.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
theorem MergeSplit.mult_canonicalElement {s : B} (D : P.MergeSplit cs s) (δ : 𝓡) :
    D.mult (P.canonicalElement cs s δ) = 0 := by
  rw [canonicalElement, map_sub, D.mult_single, D.mult_single]
  exact sub_self _

/-- Sanity (`F`, barbell): the images of the start and end dots compose to `1 ↦ α_s`, matching the
barbell relation of `D` (`Δ_s`, not `α_s ⊗ 1 + 1 ⊗ α_s`).
Catalogue: rt-con-functor-f-d-bsbim. -/
theorem ToBimodules.endDot_startDot {D : P.DiagrammaticHeckeModel.{_, w} cs}
    (F : D.ToBimodules) (s : B) (δ : 𝓡)
    (hδ : δ - P.polyAction cs (cs.simple s) δ = SymmetricAlgebra.ι k _ (P.root s)) :
    ((F.iso [s]).inv ≫ F.Φ.map ((ρ_ _).hom ≫ D.gens.endDot s) ≫ (F.iso []).hom).hom
      (((F.iso []).inv ≫ F.Φ.map (D.gens.startDot s ≫ (ρ_ _).inv) ≫ (F.iso [s]).hom).hom
        (1 : P.BottSamelson cs [])) =
      P.bottSamelsonSingle cs [] 0 (SymmetricAlgebra.ι k _ (P.root s)) := by
  have e : P.bottSamelsonSingle cs [] 0 δ -
      P.bottSamelsonSingle cs [] 0 (P.polyAction cs (cs.simple s) δ) =
      P.bottSamelsonSingle cs [] 0 (SymmetricAlgebra.ι k _ (P.root s)) := by
    rw [← hδ]
    simp only [bottSamelsonSingle, map_sub]
    rfl
  rw [F.startDot_one s δ hδ]
  refine ((((F.iso [s]).inv ≫ F.Φ.map ((ρ_ _).hom ≫ D.gens.endDot s) ≫
    (F.iso []).hom).hom).map_sub _ _).trans ?_
  rw [F.endDot_single, F.endDot_single]
  exact e

/-- Sanity (`F`, needle): the images of the trivalent vertices compose to `0` on `1 ⊗ 1`.
Catalogue: rt-con-functor-f-d-bsbim. -/
theorem ToBimodules.merge_split_one {D : P.DiagrammaticHeckeModel.{_, w} cs}
    (F : D.ToBimodules) (s : B) :
    ((F.iso [s, s]).inv ≫ F.Φ.map (D.gens.obj s ◁ (ρ_ _).hom ≫ D.gens.merge s ≫ (ρ_ _).inv) ≫
      (F.iso [s]).hom).hom (((F.iso [s]).inv ≫ F.Φ.map ((ρ_ _).hom ≫ D.gens.split s ≫
        D.gens.obj s ◁ (ρ_ _).inv) ≫ (F.iso [s, s]).hom).hom (1 : P.BottSamelson cs [s])) = 0 := by
  have h1 : (1 : P.BottSamelson cs [s, s]) = P.bottSamelsonSingle cs [s, s] 1 1 := by
    simp only [bottSamelsonSingle, map_one]
    rfl
  have h0 : P.bottSamelsonSingle cs [s] 0 0 = 0 := by
    simp only [bottSamelsonSingle, map_zero]
    rfl
  rw [F.split_one, h1, F.merge_single s 1 0 (by simp)]
  exact h0

end CoxeterMatrix.Realization

namespace BottSamelsonHodgeSanity

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The multiplication form `⟨a, b⟩ = ab` on the regular bimodule `ℚ[x]`. -/
noncomputable def regularMulForm : regular.bimod →+ regular.bimod →+ A :=
  (AddMonoidHom.mul : A →+ A →+ A)

/-- The multiplication form `⟨a, b⟩ = ab` on the regular graded bimodule `R = ℚ[x]`
(degenerate: the unit bimodule, left and right actions agree; `x` in degree `1`, not the
source's `2`) is invariant.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem isInvariantForm_regularMulForm : regular.IsInvariantForm regularMulForm where
  isGradedForm := by
    intro i j b b' hb hb'
    change @id A b * @id A b' ∈ 𝒜 (i + j)
    exact SetLike.mul_mem_graded (show @id A b ∈ 𝒜 i from hb) (show @id A b' ∈ 𝒜 j from hb')
  left r b b' := by
    change twistHom _ _ (r ⊗ₜ 1) * @id A b * @id A b' =
      @id A b * (twistHom _ _ (r ⊗ₜ 1) * @id A b')
    rw [twistHom_tmul]; ring
  right r b b' := by
    change twistHom _ _ (1 ⊗ₜ MulOpposite.op r) * @id A b * @id A b' =
      @id A b * (twistHom _ _ (1 ⊗ₜ MulOpposite.op r) * @id A b')
    rw [twistHom_tmul]; ring
  right_scalar r b b' := by
    change @id A b *
        (twistHom (AlgHom.id ℚ A) (AlgHom.id ℚ A) (1 ⊗ₜ MulOpposite.op r) * @id A b') =
      @id A b * @id A b' * r
    rw [twistHom_tmul]
    simp only [AlgHom.id_apply, MulOpposite.unop_op, one_mul]
    ring

open ModuleCat.Algebra

/-- The zero category: one object, one (zero) morphism between any two objects. -/
def ZeroCat : Type := PUnit.{1}

instance : Category ZeroCat where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (X Y : ZeroCat) : Subsingleton (X ⟶ Y) := inferInstanceAs (Subsingleton PUnit.{1})

instance : MonoidalCategory ZeroCat where
  tensorObj _ _ := PUnit.unit
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorHom _ _ := PUnit.unit
  tensorUnit := PUnit.unit
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : Preadditive ZeroCat where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit.{1})
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

instance : Linear PUnit.{1} ZeroCat where
  homModule _ _ := inferInstanceAs (Module PUnit.{1} PUnit.{1})
  smul_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_smul _ _ _ _ _ _ := Subsingleton.elim _ _

instance : MonoidalPreadditive ZeroCat where
  whiskerLeft_zero := Subsingleton.elim _ _
  zero_whiskerRight := Subsingleton.elim _ _
  whiskerLeft_add _ _ := Subsingleton.elim _ _
  add_whiskerRight _ _ := Subsingleton.elim _ _

instance : MonoidalLinear PUnit.{1} ZeroCat where
  whiskerLeft_smul _ _ _ _ _ := Subsingleton.elim _ _
  smul_whiskerRight _ _ _ _ _ := Subsingleton.elim _ _

/-- The empty Coxeter system `A₀` (`W = 1`). -/
abbrev cs₀ : CoxeterSystem (CoxeterMatrix.A 0) (CoxeterMatrix.A 0).Group :=
  (CoxeterMatrix.A 0).toCoxeterSystem

/-- The realization of the empty Coxeter system on `𝔥 = 0` over the zero ring. -/
def realZero : (CoxeterMatrix.A 0).Realization PUnit.{1} PUnit.{1} where
  coroot s := s.elim0
  root s := s.elim0
  root_coroot s := s.elim0
  isLiftable s := s.elim0
  twoColorQuantum_eq_zero s := s.elim0

/-- `R = Sym(𝔥^*)` over the zero ring (the zero ring). -/
abbrev R₀ : Type := SymmetricAlgebra PUnit.{1} (Dual PUnit.{1} PUnit.{1})

local instance : Subsingleton R₀ := Module.subsingleton PUnit.{1} _

local instance : Subsingleton (R₀ ⊗[PUnit.{1}] R₀) := Module.subsingleton PUnit.{1} _

instance (w : List (Fin 0)) : Subsingleton (realZero.BottSamelson cs₀ w) :=
  Module.subsingleton (R₀ ⊗[PUnit.{1}] R₀) _

instance (w : List (Fin 0)) : Subsingleton (ModuleCat.of (R₀ ⊗[PUnit.{1}] R₀) (realZero.BottSamelson cs₀ w)) :=
  inferInstanceAs (Subsingleton (realZero.BottSamelson cs₀ w))

instance (X : ZeroCat) : Subsingleton (End X) := inferInstanceAs (Subsingleton PUnit.{1})

/-- The diagrammatic category of the empty Coxeter system over the zero ring: the zero
category, no generating objects. -/
def zeroHecke : realZero.DiagrammaticHeckeModel.{_, 0} cs₀ where
  C := ZeroCat
  gens :=
    { obj := fun s ↦ s.elim0
      box :=
        { toFun := fun _ ↦ 1
          map_one' := rfl
          map_mul' := fun _ _ ↦ Subsingleton.elim _ _
          map_zero' := Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _
          commutes' := fun _ ↦ Subsingleton.elim _ _ }
      startDot := fun s ↦ s.elim0
      endDot := fun s ↦ s.elim0
      merge := fun s ↦ s.elim0
      split := fun s ↦ s.elim0
      vertex := fun s ↦ s.elim0 }
  root_surjective s := s.elim0
  multiColour J hJ := absurd hJ (by
    have := J.card_le_univ
    simp only [Fintype.card_fin] at this
    omega)
  obj_iso _ := ⟨[], ⟨⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩⟩
  box_injective _ _ _ := Subsingleton.elim _ _
  unit s := s.elim0
  unit' s := s.elim0
  counit s := s.elim0
  counit' s := s.elim0
  assoc s := s.elim0
  coassoc s := s.elim0
  frobenius s := s.elim0
  needle s := s.elim0
  barbell s := s.elim0
  forcing s := s.elim0

/-- The zero functor from the zero category to `R ⊗ R`-modules (`R = 0`). -/
noncomputable def zeroΦ : ZeroCat ⥤ ModuleCat.{0} (R₀ ⊗[PUnit.{1}] R₀) :=
  (Functor.const _).obj (ModuleCat.of _ PUnit.{1})

theorem zeroΦ_hom_ext {X Y : ModuleCat.{0} (R₀ ⊗[PUnit.{1}] R₀)} [Subsingleton Y]
    (f g : X ⟶ Y) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- Degenerate `F : D → BSBim`: the empty Coxeter system over the zero ring, where every
`B_x` is `0`.
Catalogue: rt-con-functor-f-d-bsbim. -/
noncomputable def zeroToBimodules : zeroHecke.ToBimodules where
  Φ := zeroΦ
  additive := { map_add := zeroΦ_hom_ext (Y := ModuleCat.of _ PUnit.{1}) _ _ }
  linear := { map_smul := fun _ _ ↦ zeroΦ_hom_ext (Y := ModuleCat.of _ PUnit.{1}) _ _ }
  iso x := (LinearEquiv.ofSubsingleton PUnit.{1} (realZero.BottSamelson cs₀ x)).toModuleIso
  box _ _ := Subsingleton.elim _ _
  startDot_one s := s.elim0
  endDot_single s := s.elim0
  merge_single s := s.elim0
  split_one s := s.elim0

end BottSamelsonHodgeSanity

namespace BottSamelsonHodgeSanity

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The intersection form on the Bott–Samelson bimodule `B_s = R ⊗_{R^s} R(1)` for
`R = ℚ[x]` (`x` in degree `2`, `s x = -x`, `α_s = 2x`) is an invariant form.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, printed p. 18,
pdf p. 18, where this form on `B_s` is treated, with the description of `B_s` and its form on
printed p. 17, pdf p. 17; the definition of invariant forms is §3.3, printed p. 16, pdf p. 16.
The term: an element `(1 ⊗ 1) p + (x ⊗ 1) q` of `B_s` is the pair `(p, q)`; the right action
multiplies both entries, the left action of `x` is `(p, q) ↦ (x² q, p)`, and
the form is `⟨(p, q), (p', q')⟩ = p q' + q p'`; it agrees with `Tr(b b')` because its Gram
matrix is that of (3.4)–(3.6); `Tr` and the product are not defined in the code.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem isInvariantForm_bsForm :
    SoergelBsRankOne.bs.IsInvariantForm SoergelBsRankOne.form where
  isGradedForm := SoergelBsRankOne.form_graded
  left := SoergelBsRankOne.form_left
  right := SoergelBsRankOne.form_right
  right_scalar := SoergelBsRankOne.form_right_scalar

/-- Checks pinning the term to the source's `B_s` (that `c_id, c_s` is a right basis is not
part of the statement): `c_id = 1 ⊗ 1` has degree `-1` and
`c_s = x ⊗ 1 + 1 ⊗ x` degree `1`; the relations `x c_s = c_s x` and
`x c_id = c_id s(x) + ∂_s(x) c_s` hold; the form has `⟨c_id, c_id⟩ = 0`, `⟨c_id, c_s⟩ = 1`,
`⟨c_s, c_s⟩ = α_s = 2x`, and is symmetric. See more: Elias–Williamson, *The Hodge theory of
Soergel bimodules*, §3.4, (3.2)–(3.3), printed p. 17, pdf p. 17, where the basis, these
relations and the values of the form are given.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem bsIntersectionForm_identification :
    SoergelBsRankOne.cId ∈ SoergelBsRankOne.bs.grading (-1) ∧
    SoergelBsRankOne.cS ∈ SoergelBsRankOne.bs.grading 1 ∧
    ((X () : SoergelBsRankOne.A) ⊗ₜ[ℚ] (1 : SoergelBsRankOne.Aᵐᵒᵖ)) • SoergelBsRankOne.cS =
      ((1 : SoergelBsRankOne.A) ⊗ₜ[ℚ] MulOpposite.op (X () : SoergelBsRankOne.A)) •
        SoergelBsRankOne.cS ∧
    ((X () : SoergelBsRankOne.A) ⊗ₜ[ℚ] (1 : SoergelBsRankOne.Aᵐᵒᵖ)) • SoergelBsRankOne.cId =
      ((1 : SoergelBsRankOne.A) ⊗ₜ[ℚ] MulOpposite.op (-X () : SoergelBsRankOne.A)) •
        SoergelBsRankOne.cId + SoergelBsRankOne.cS ∧
    (SoergelBsRankOne.form SoergelBsRankOne.cId SoergelBsRankOne.cId = 0 ∧
      SoergelBsRankOne.form SoergelBsRankOne.cId SoergelBsRankOne.cS = 1 ∧
      SoergelBsRankOne.form SoergelBsRankOne.cS SoergelBsRankOne.cS = 2 * X ()) ∧
    ∀ b b', SoergelBsRankOne.form b b' = SoergelBsRankOne.form b' b :=
  ⟨SoergelBsRankOne.cId_mem, SoergelBsRankOne.cS_mem, SoergelBsRankOne.X_smul_cS,
    SoergelBsRankOne.X_smul_cId, SoergelBsRankOne.form_basis, SoergelBsRankOne.form_symm⟩

/-- A remark of the source on invariant forms, checked at the term. The source's
first assertion (invariant forms correspond to bimodule maps `B → DB`) is not checked here.
A scalar on the left does not move out of the form (that it moves across is the field `left`):
`⟨x c_id, c_id⟩ = 1` while `x ⟨c_id, c_id⟩ = 0`. See more: Elias–Williamson,
*The Hodge theory of Soergel bimodules*, §3.3, printed p. 16, pdf p. 16, in the remarks
following the definition of invariant forms.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem bsIntersectionForm_asymmetry :
    SoergelBsRankOne.form
        (((X () : SoergelBsRankOne.A) ⊗ₜ[ℚ] (1 : SoergelBsRankOne.Aᵐᵒᵖ)) •
          SoergelBsRankOne.cId) SoergelBsRankOne.cId ≠
      X () * SoergelBsRankOne.form SoergelBsRankOne.cId SoergelBsRankOne.cId := by
  rw [SoergelBsRankOne.form_X_smul_cId.1, SoergelBsRankOne.form_X_smul_cId.2]
  exact one_ne_zero

/-- On the regular bimodule `ℚ[x]` (the degenerate term) every `r` acts the same on
the left and on the right.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem regular_left_eq_right (r : A) (b : regular.bimod) :
    (r ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • b = ((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) • b := by
  change twistHom _ _ (r ⊗ₜ 1) * @id A b = twistHom _ _ (1 ⊗ₜ MulOpposite.op r) * @id A b
  rw [twistHom_tmul, twistHom_tmul]
  simp

/-- Separation from the degenerate term: on the regular bimodule `ℚ[x]` (there `x` has degree
`1`; on `B_s` degree `2`) left and right actions agree, so the
clauses `left` and `right` coincide there; on `B_s` the left and right actions of `x` differ
on `c_id`.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem bsIntersectionForm_separation :
    (∀ (r : A) (b : regular.bimod),
      (r ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • b = ((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) • b) ∧
    ((X () : SoergelBsRankOne.A) ⊗ₜ[ℚ] (1 : SoergelBsRankOne.Aᵐᵒᵖ)) • SoergelBsRankOne.cId ≠
      ((1 : SoergelBsRankOne.A) ⊗ₜ[ℚ] MulOpposite.op (X () : SoergelBsRankOne.A)) •
        SoergelBsRankOne.cId :=
  ⟨regular_left_eq_right, SoergelBsRankOne.X_smul_cId_ne⟩

/-- A failing competitor on `B_s`: the half trace `⟨(p, q), (p', q')⟩ = p q'` is not an
invariant form, as `⟨x c_id, c_id⟩ = 0` while `⟨c_id, x c_id⟩ = 1`.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem not_isInvariantForm_bsHalfForm :
    ¬ SoergelBsRankOne.bs.IsInvariantForm SoergelBsRankOne.halfForm := fun h =>
  SoergelBsRankOne.halfForm_not_left (h.left _ _ _)

/-- `c_id, c_s` is a basis of the term `B_s` as a right module: every `b` is `c_id p + c_s q`
for exactly one pair `(p, q)`. See more: Elias–Williamson, *The Hodge theory of Soergel
bimodules*, §3.4, printed p. 17, pdf p. 17, where `c_id, c_s` is given as a basis of `B_s`
as a right `R`-module.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem bsIntersectionForm_basis (b : SoergelBsRankOne.bs.bimod) :
    ∃! pq : SoergelBsRankOne.A × SoergelBsRankOne.A,
      ((1 : SoergelBsRankOne.A) ⊗ₜ[ℚ] MulOpposite.op pq.1) • SoergelBsRankOne.cId +
        ((1 : SoergelBsRankOne.A) ⊗ₜ[ℚ] MulOpposite.op pq.2) • SoergelBsRankOne.cS = b :=
  SoergelBsRankOne.basis_right b

/-- Non-degeneracy of the intersection form in the source's sense, at the term: every
right-linear `f : B_s → R` is `⟨b, -⟩` for exactly one `b` (so `b ↦ ⟨b, -⟩` is a bijection
`B_s → D B_s`), and in the basis `b ↦ (⟨b, c_id⟩, ⟨b, c_s⟩)` is a bijection `B_s → R × R`.
That `b ↦ ⟨b, -⟩` is a map of bimodules, and the correspondence of invariant forms with
bimodule maps `B → DB`, are not stated. See more: Elias–Williamson, *The Hodge theory of
Soergel bimodules*, §3.3, p. 16, where non-degeneracy of an invariant form is defined.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
theorem bsIntersectionForm_nondegenerate :
    (∀ f : SoergelBsRankOne.bs.bimod →+ SoergelBsRankOne.A,
      (∀ (r : SoergelBsRankOne.A) (b : SoergelBsRankOne.bs.bimod),
        f (((1 : SoergelBsRankOne.A) ⊗ₜ[ℚ] MulOpposite.op r) • b) = f b * r) →
      ∃! b : SoergelBsRankOne.bs.bimod, ∀ b', SoergelBsRankOne.form b b' = f b') ∧
    Function.Bijective (fun b : SoergelBsRankOne.bs.bimod =>
      (SoergelBsRankOne.form b SoergelBsRankOne.cId,
        SoergelBsRankOne.form b SoergelBsRankOne.cS)) :=
  ⟨SoergelBsRankOne.form_nondegenerate, SoergelBsRankOne.form_basis_bijective⟩

end BottSamelsonHodgeSanity

