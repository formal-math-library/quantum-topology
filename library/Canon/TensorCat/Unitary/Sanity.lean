import Canon.TensorCat.Unitary
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FurtherNotions.SignAdjoint
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.KreinSpace
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.ScaledUnitor
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.VecG.DaggerModels
import Canon.Lemmas.TensorCat.VecG.NonUnitary
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.TensorCat.Unitary.CStarTensor
import Canon.TensorCat.Witnesses.FdHilb
import Canon.TensorCat.Witnesses.SignTwist
import Canon.TensorCat.Witnesses.UnitaryRep
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Tests for daggers and unitary fusion categories

Examples: finite-dimensional Hilbert spaces with the adjoint of linear maps form a unitary
modular category; the unitary representations of a finite group on finite-dimensional
Hilbert spaces, with the adjoint, form a unitary braided fusion category; the matrix model
of graded vector spaces over `ℂ`, with the conjugate transpose, is a unitary fusion category
when the group is finite and the cocycle has values of absolute value one; the pointed
models of the toric code and of the three fermion category are unitary modular categories,
and the pointed model of super vector spaces is a unitary braided fusion category.
Non-examples: the transpose without conjugation is not a dagger; with a cocycle that has a
value of absolute value other than one the matrix model is not unitary, and neither is it with
both unitors doubled; the adjoint for the
standard inner products rescaled by `dim X + 1` is a dagger for which the matrix model is not
a unitary fusion category; the adjoint for indefinite forms is a dagger that is not positive,
so that Kreĭn spaces, whose braidings are unitary for it, are not a unitary braided fusion
category; the adjoint of Hilbert spaces with its signs twisted is not positive either, although
`f ∘ f† = 0` only for `f = 0`; the unitary representations of a non-trivial finite group and the
model of super vector spaces are not modular.
Properties: a dagger fixes identities, is conjugate-linear, is a bijection of morphism spaces
and sends isomorphisms to isomorphisms; in a unitary fusion category it commutes with
whiskering, positivity holds on both sides and the inverses of the associator and the unitors
are their daggers; in a unitary braided fusion category the inverse of the braiding is its
dagger; a unitary modular category is a unitary braided fusion category with trivial Müger
centre.
The three properties that the source lists after the definition: the spaces of morphisms are
finite-dimensional Hilbert spaces, and `f† ∘ f` is a non-negative multiple of the identity for
every morphism `f` out of a simple object, zero only for `f = 0`; a right dual is a left dual,
with the daggers of the evaluation and the coevaluation; a full monoidal subcategory that is a
fusion category is a unitary fusion category for the restricted dagger.
The definition by C*-categories: a fusion category with a dagger is a unitary fusion category
exactly when it is a C*-tensor category.
Positivity and the condition that `f ∘ f† = 0` only for `f = 0`: given the other laws, the second
implies the first when there are orthogonal direct sums, and in general after the adjoints are
multiplied by signs of source and target.
Further tests of the braided notions: in a unitary modular category a transparent simple
object is isomorphic to the unit object; the matrix model of an abelian 3-cocycle of absolute
value one on a finite abelian group is unitary modular exactly when its pairing is
non-degenerate, so with the trivial cocycle on a non-trivial group it is a unitary braided
fusion category that is not modular; the complex Fibonacci category is a unitary modular
category in which `τ` does not centralize itself.
-/

namespace TensorCat.UnitarySanity

open CategoryTheory MonoidalCategory DaggerCategory FurtherNotions

universe v u

section Dagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The dagger of an identity is the identity. -/
theorem dagger_id (X : C) : dagger (𝟙 X) = 𝟙 X :=
  DaggerCategory.dagger_id X

/-- The dagger is conjugate-linear: it sends `i • 𝟙` to `-(i • 𝟙)`. -/
theorem dagger_I_smul_id (X : C) : dagger (Complex.I • 𝟙 X) = -(Complex.I • 𝟙 X) := by
  rw [DaggerCategory.dagger_smul, DaggerCategory.dagger_id, Complex.conj_I, neg_smul]

/-- Only the zero morphism has dagger zero. -/
theorem dagger_eq_zero_iff {X Y : C} (f : X ⟶ Y) : dagger f = 0 ↔ f = 0 :=
  DaggerCategory.dagger_eq_zero_iff f

/-- The dagger is a bijection from the morphisms `X ⟶ Y` to the morphisms `Y ⟶ X`. -/
theorem dagger_bijective (X Y : C) : Function.Bijective (dagger : (X ⟶ Y) → (Y ⟶ X)) :=
  DaggerCategory.dagger_bijective X Y

/-- The dagger of an isomorphism is an isomorphism, with inverse the dagger of the inverse. -/
theorem dagger_hom_comp_dagger_inv {X Y : C} (e : X ≅ Y) :
    dagger e.hom ≫ dagger e.inv = 𝟙 Y ∧ dagger e.inv ≫ dagger e.hom = 𝟙 X :=
  ⟨DaggerCategory.dagger_hom_comp_dagger_inv e, DaggerCategory.dagger_inv_comp_dagger_hom e⟩

end Dagger

section Fusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- Positivity on the other side: `f† ∘ f = 0` only for `f = 0`. -/
theorem eq_zero_of_comp_dagger_self {X Y : C} (f : X ⟶ Y) (h : f ≫ dagger f = 0) : f = 0 :=
  IsUnitaryFusion.eq_zero_of_comp_dagger_self f h

/-- The dagger commutes with whiskering on either side. -/
theorem dagger_whisker (X : C) {Y Z : C} (f : Y ⟶ Z) :
    dagger (X ◁ f) = X ◁ dagger f ∧ dagger (f ▷ X) = dagger f ▷ X :=
  ⟨IsUnitaryFusion.dagger_whiskerLeft X f, IsUnitaryFusion.dagger_whiskerRight f X⟩

/-- The associator is unitary: composed with its dagger, on either side, it is an identity. -/
theorem associator_unitary (X Y Z : C) :
    (α_ X Y Z).hom ≫ dagger (α_ X Y Z).hom = 𝟙 _ ∧
      dagger (α_ X Y Z).hom ≫ (α_ X Y Z).hom = 𝟙 _ := by
  rw [IsUnitaryFusion.dagger_associator]
  exact ⟨(α_ X Y Z).hom_inv_id, (α_ X Y Z).inv_hom_id⟩

/-- The daggers of the inverse associator and the inverse unitors are the associator and the
unitors. -/
theorem dagger_structural_inv (X Y Z : C) :
    dagger (α_ X Y Z).inv = (α_ X Y Z).hom ∧ dagger (λ_ X).inv = (λ_ X).hom ∧
      dagger (ρ_ X).inv = (ρ_ X).hom :=
  ⟨IsUnitaryFusion.dagger_associator_inv X Y Z, IsUnitaryFusion.dagger_leftUnitor_inv X,
    IsUnitaryFusion.dagger_rightUnitor_inv X⟩

/-- The squared norm of a morphism out of a simple object: for a simple object `S` and `f : S ⟶ X`,
`f† ∘ f = r • 𝟙` for a real number `r ≥ 0`, and `r = 0` only for `f = 0`. -/
theorem exists_nonneg_comp_dagger_self {S X : C} [Simple S] (f : S ⟶ X) :
    ∃ r : ℝ, 0 ≤ r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S ∧ (r = 0 ↔ f = 0) := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have hfin : FiniteDimensional ℂ (S ⟶ S) := IsLocallyFinite.finite_hom (k := ℂ) S S
  obtain ⟨g, hg⟩ := IsUnitaryFusion.exists_comp_dagger_eq f
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ g
  have h1 : f ≫ dagger f = ((Complex.normSq c : ℝ) : ℂ) • 𝟙 S := by
    rw [hg, ← hc, DaggerCategory.dagger_smul, DaggerCategory.dagger_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, smul_smul, Complex.normSq_eq_conj_mul_self, mul_comm]
  refine ⟨Complex.normSq c, Complex.normSq_nonneg c, h1, fun h0 => ?_, fun h0 => ?_⟩
  · apply IsUnitaryFusion.eq_zero_of_comp_dagger_self f
    rw [h1, h0, Complex.ofReal_zero, zero_smul]
  · have h2 : ((Complex.normSq c : ℝ) : ℂ) • 𝟙 S = 0 := by rw [← h1, h0, Limits.zero_comp]
    exact_mod_cast (smul_eq_zero.mp h2).resolve_right (id_nonzero S)

open scoped ComplexOrder in
/-- The morphism spaces are finite-dimensional Hilbert spaces: the spaces of morphisms out of an
object `X` have inner products for which composition with `h†` is adjoint to composition with
`h`. -/
theorem exists_innerProduct (X : C) :
    (∀ Y : C, FiniteDimensional ℂ (X ⟶ Y)) ∧
      ∃ I : ∀ Y : C, InnerProductSpace.Core ℂ (X ⟶ Y),
        ∀ (Y Z : C) (h : Y ⟶ Z) (f : X ⟶ Y) (g : X ⟶ Z),
          (I Z).inner (f ≫ h) g = (I Y).inner f (g ≫ dagger h) := by
  refine ⟨fun Y => IsLocallyFinite.finite_hom (k := ℂ) X Y, ?_⟩
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine ⟨fun Y =>
    { inner := fun f g => ∑ a, daggerInner (d.v a ≫ g) (d.v a ≫ f)
      conj_inner_symm := fun f g => by
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ => conj_daggerInner _ _
      re_inner_nonneg := fun f => by
        rw [map_sum]
        exact Finset.sum_nonneg fun a _ => (Complex.nonneg_iff.mp (daggerInner_self_nonneg _)).1
      add_left := fun f g h => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by
          rw [Preadditive.comp_add, daggerInner_add_right]
      smul_left := fun f g c => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Linear.comp_smul, daggerInner_smul_right]
      definite := fun f hf => by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg
          fun a _ => daggerInner_self_nonneg (d.v a ≫ f)).1 hf
        rw [← Category.id_comp f, ← d.sum_dagger_comp, Preadditive.sum_comp]
        exact Finset.sum_eq_zero fun a ha => by
          rw [Category.assoc, (daggerInner_self_eq_zero_iff _).1 (h0 a ha), Limits.comp_zero] },
    fun Y Z h f g => Finset.sum_congr rfl fun a _ => ?_⟩
  have e := congrArg (starRingEnd ℂ) (daggerInner_comp_left (d.v a ≫ f) h (d.v a ≫ g))
  rwa [conj_daggerInner, conj_daggerInner, Category.assoc, Category.assoc] at e

/-- A sum of two squares vanishes only when both terms do: `a† ∘ a + b† ∘ b = 0` for `a : W ⟶ X`
and `b : W ⟶ Y` only if `a = 0` and `b = 0`. -/
theorem eq_zero_of_comp_dagger_add_comp_dagger {W X Y : C} (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ dagger a + b ≫ dagger b = 0) : a = 0 ∧ b = 0 := by
  have key : ∀ (S : C) [Simple S] (w : S ⟶ W), w ≫ a = 0 ∧ w ≫ b = 0 := by
    intro S _ w
    obtain ⟨r, hr, er, r0⟩ := exists_nonneg_comp_dagger_self (w ≫ a)
    obtain ⟨t, ht, et, t0⟩ := exists_nonneg_comp_dagger_self (w ≫ b)
    have e : ((r + t : ℝ) : ℂ) • 𝟙 S = 0 := by
      rw [Complex.ofReal_add, add_smul, ← er, ← et, dagger_comp, dagger_comp, Category.assoc,
        Category.assoc, ← Preadditive.comp_add, ← Category.assoc a, ← Category.assoc b,
        ← Preadditive.add_comp, h, Limits.zero_comp, Limits.comp_zero]
    have e0 : r + t = 0 := by
      exact_mod_cast (smul_eq_zero.mp e).resolve_right (id_nonzero S)
    exact ⟨r0.1 (by linarith), t0.1 (by linarith)⟩
  obtain ⟨d⟩ := nonempty_isometricDecomposition W
  constructor
  · rw [← Category.id_comp a, ← d.sum_dagger_comp, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Category.assoc, (key _ (d.v i)).1, Limits.comp_zero]
  · rw [← Category.id_comp b, ← d.sum_dagger_comp, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Category.assoc, (key _ (d.v i)).2, Limits.comp_zero]

/-- Left duals coincide with right duals: if `Y` is a right dual of `X`, with coevaluation
`η : 𝟙 ⟶ X ⊗ Y` and evaluation `ε : Y ⊗ X ⟶ 𝟙`, then `X` is a right dual of `Y`, that is `Y`
is also a left dual of `X`, with coevaluation `ε† : 𝟙 ⟶ Y ⊗ X` and evaluation
`η† : X ⊗ Y ⟶ 𝟙`. -/
theorem exists_exactPairing_symm (X Y : C) [ExactPairing X Y] :
    ∃ p : ExactPairing Y X,
      p.coevaluation' = dagger (ε_ X Y) ∧ p.evaluation' = dagger (η_ X Y) := by
  refine ⟨{ coevaluation' := dagger (ε_ X Y)
            evaluation' := dagger (η_ X Y)
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }, rfl, rfl⟩
  · have h := congrArg dagger (ExactPairing.evaluation_coevaluation X Y)
    rw [dagger_comp, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_leftUnitor, IsUnitaryFusion.dagger_rightUnitor_inv,
      Category.assoc] at h
    exact h
  · have h := congrArg dagger (ExactPairing.coevaluation_evaluation X Y)
    rw [dagger_comp, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator_inv,
      IsUnitaryFusion.dagger_rightUnitor, IsUnitaryFusion.dagger_leftUnitor_inv,
      Category.assoc] at h
    exact h

/-- A fusion subcategory of a unitary fusion category is a unitary fusion category: a full
subcategory that contains the unit object, is closed under tensor products and is a fusion
category has a dagger, the dagger of the ambient category applied to the underlying
morphisms, for which it is a unitary fusion category. -/
theorem exists_dagger_isUnitaryFusion_fullSubcategory (P : ObjectProperty C) [P.IsMonoidal]
    [IsFusion ℂ P.FullSubcategory] :
    ∃ d : DaggerCategory P.FullSubcategory,
      (∀ (X Y : P.FullSubcategory) (f : X ⟶ Y), (d.dagger f).hom = dagger f.hom) ∧
        @IsUnitaryFusion P.FullSubcategory _ _ _ _ _ d := by
  let d : DaggerCategory P.FullSubcategory :=
    { dagger := fun {X Y} =>
        { toFun := fun f => ObjectProperty.homMk (dagger f.hom)
          map_add' := fun f g => by
            ext
            exact map_add dagger f.hom g.hom
          map_smul' := fun c f => by
            ext
            exact map_smulₛₗ dagger c f.hom }
      dagger_comp := fun f g => by
        ext
        exact dagger_comp f.hom g.hom
      dagger_dagger := fun f => by
        ext
        exact dagger_dagger f.hom }
  refine ⟨d, fun X Y f => rfl,
    { eq_zero_of_dagger_comp_self := fun f h => ?_
      exists_comp_dagger_eq := fun f => ?_
      dagger_tensorHom := fun f g => ?_
      dagger_associator := fun X Y Z => ?_
      dagger_leftUnitor := fun X => ?_
      dagger_rightUnitor := fun X => ?_ }⟩
  · ext
    exact IsUnitaryFusion.eq_zero_of_dagger_comp_self f.hom (congrArg InducedCategory.Hom.hom h)
  · obtain ⟨g, hg⟩ := IsUnitaryFusion.exists_comp_dagger_eq f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩
  · ext
    exact IsUnitaryFusion.dagger_tensorHom f.hom g.hom
  · ext
    exact IsUnitaryFusion.dagger_associator X.1 Y.1 Z.1
  · ext
    exact IsUnitaryFusion.dagger_leftUnitor X.1
  · ext
    exact IsUnitaryFusion.dagger_rightUnitor X.1

end Fusion

section CStar

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- **The definition by C*-categories**: a fusion category with a dagger is a unitary fusion
category exactly when it is a C*-tensor category.  So its spaces of morphisms are complete for norms
with `‖g ∘ f‖ ≤ ‖g‖ ‖f‖` and `‖f† ∘ f‖ = ‖f‖²`. -/
theorem isUnitaryFusion_iff_isCStarTensorCategory :
    IsUnitaryFusion C ↔ IsCStarTensorCategory C := by
  constructor
  · intro h
    have : IsCStarCat C := ⟨h.eq_zero_of_dagger_comp_self, fun _ _ f => h.exists_comp_dagger_eq f⟩
    exact
      { (IsSemisimpleCStarCategory.of_isCStarCat C).toIsCStarCategory with
        monoidalPreadditive := IsMultitensor.monoidalPreadditiveB (k := ℂ)
        monoidalLinear := IsMultitensor.monoidalLinear
        dagger_tensorHom := h.dagger_tensorHom
        dagger_associator := h.dagger_associator
        dagger_leftUnitor := h.dagger_leftUnitor
        dagger_rightUnitor := h.dagger_rightUnitor }
  · intro h
    exact
      { eq_zero_of_dagger_comp_self := IsCStarCategory.eq_zero_of_dagger_comp_self C
        exists_comp_dagger_eq := fun f => h.cstarPositive f
        dagger_tensorHom := h.dagger_tensorHom
        dagger_associator := h.dagger_associator
        dagger_leftUnitor := h.dagger_leftUnitor
        dagger_rightUnitor := h.dagger_rightUnitor }

end CStar

section Positive

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [d : DaggerCategory C] [IsProperMonoidalDagger C]

/-- With orthogonal direct sums `f ∘ f† = 0` only for `f = 0` is all of positivity.  Suppose that
every two objects `X` and `Y` embed isometrically and orthogonally in one object (`i† ∘ i = 1`,
`j† ∘ j = 1`, `j† ∘ i = 0`).  A fusion category with a dagger that satisfies this law, respects the
tensor product and makes the associator and the unitors unitary is then a unitary fusion
category. -/
theorem isUnitaryFusion_of_exists_orthogonal_sum
    (hsum : ∀ X Y : C, ∃ (Z : C) (i : X ⟶ Z) (j : Y ⟶ Z),
      i ≫ dagger i = 𝟙 X ∧ j ≫ dagger j = 𝟙 Y ∧ i ≫ dagger j = 0) :
    IsUnitaryFusion C := by
  refine isUnitaryFusion_of_isPositiveDagger fun X Y f c hf hc => ?_
  have hX : 𝟙 X ≠ 0 := fun h0 => hf (by rw [← Category.id_comp f, h0, Limits.zero_comp])
  have hreal : starRingEnd ℂ c = c := by
    have h1 := congrArg dagger hc
    rw [DaggerCategory.dagger_smul, DaggerCategory.dagger_id, dagger_comp, dagger_dagger, hc] at h1
    exact (smul_left_injective ℂ hX h1).symm
  have hcr : ((c.re : ℝ) : ℂ) = c := Complex.conj_eq_iff_re.mp hreal
  refine ⟨c.re, ?_, hcr.symm⟩
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨Z, i, j, hi, hj, hij⟩ := hsum X Y
  have hji : j ≫ dagger i = 0 := by
    have h1 := congrArg dagger hij
    rwa [dagger_comp, dagger_dagger, map_zero] at h1
  have hμ : ((Real.sqrt (-c.re) : ℝ) : ℂ) * ((Real.sqrt (-c.re) : ℝ) : ℂ) = -c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_neg, hcr]
  have h0 : ((((Real.sqrt (-c.re) : ℝ) : ℂ) • i + f ≫ j) ≫
      dagger (((Real.sqrt (-c.re) : ℝ) : ℂ) • i + f ≫ j)) = 0 := by
    rw [map_add, dagger_comp, DaggerCategory.dagger_smul, Complex.conj_ofReal,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, Category.assoc,
      Category.assoc, reassoc_of% hj, hc]
    simp only [Linear.smul_comp, Linear.comp_smul, hi, hji, reassoc_of% hij, Limits.zero_comp,
      Limits.comp_zero, smul_zero, add_zero, zero_add, smul_smul, hμ]
    rw [← add_smul, neg_add_cancel, zero_smul]
  have h1 := IsProperMonoidalDagger.eq_zero_of_comp_dagger_self _ h0
  have h2 : f = 0 := by
    have h3 := congrArg (· ≫ dagger j) h1
    simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, hij, hj, smul_zero,
      zero_add, Category.comp_id, Limits.zero_comp] at h3
    exact h3
  exact hf h2

/-- Signs of the objects are all that positivity adds.  If the dagger of a fusion category satisfies
`f ∘ f† = 0` only for `f = 0`, respects the tensor product and makes the associator and the unitors
unitary, then the category is a unitary fusion category for the dagger that sends `f : X ⟶ Y` to
`t X * t Y` times `f†`, for some signs `t X = ±1` of the objects. -/
theorem exists_sign_isUnitaryFusion :
    ∃ (t : C → ℤˣ) (D : DaggerCategory C),
      (∀ (X Y : C) (f : X ⟶ Y), D.dagger f = (((t X * t Y : ℤˣ) : ℤ) : ℂ) • d.dagger f) ∧
        @IsUnitaryFusion C _ _ _ _ _ D := by
  obtain ⟨t, h1, h2, h3⟩ := exists_resign_isPositiveDagger (C := C)
  have := isProperMonoidalDagger_resign t h1 h2
  exact ⟨t, d.resign t, fun _ _ _ => rfl,
    @isUnitaryFusion_of_isPositiveDagger C _ _ _ _ _ (d.resign t) _ h3⟩

end Positive

section Braided

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]

/-- The braiding of a unitary braided fusion category is unitary, and the dagger of a double
braiding is the inverse double braiding. -/
theorem braiding_unitary [IsUnitaryBraidedFusion C] (X Y : C) :
    (β_ X Y).hom ≫ dagger (β_ X Y).hom = 𝟙 _ ∧ dagger (β_ X Y).inv = (β_ X Y).hom ∧
      dagger ((β_ X Y).hom ≫ (β_ Y X).hom) = (β_ Y X).inv ≫ (β_ X Y).inv := by
  refine ⟨?_, IsUnitaryBraidedFusion.dagger_braiding_inv X Y,
    IsUnitaryBraidedFusion.dagger_braiding_comp_braiding X Y⟩
  rw [IsUnitaryBraidedFusion.dagger_braiding]
  exact (β_ X Y).hom_inv_id

/-- A unitary modular category is a unitary braided fusion category that is non-degenerate:
its Müger centre is trivial. -/
theorem isUnitaryModular_iff :
    IsUnitaryModular C ↔ IsUnitaryBraidedFusion C ∧ HasTrivialMugerCenter C :=
  TensorCat.isUnitaryModular_iff

end Braided

section VecG

open VecG

variable {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- In the matrix model of graded vector spaces over `ℂ` the dagger is the conjugate
transpose. -/
theorem dagger_vecG {X Y : VecG ℂ ω} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    mat (dagger f) j i = star (mat f i j) :=
  rfl

/-- The transpose, without conjugation, is not a dagger on the matrix model. -/
theorem not_dagger_transpose :
    ¬ ∃ D : DaggerCategory (VecG ℂ ω),
      ∀ (X Y : VecG ℂ ω) (f : X ⟶ Y), mat (D.dagger f) = (mat f).transpose := by
  rintro ⟨D, hD⟩
  have h1 := congrArg mat (@dagger_I_smul_id _ _ _ _ D (single ℂ ω 1))
  rw [hD] at h1
  have h2 := congrFun (congrFun h1 PUnit.unit) PUnit.unit
  rw [Matrix.transpose_apply, mat_neg, Matrix.neg_apply, mat_smul, Matrix.smul_apply,
    mat_id, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination h2
  simp at h3

/-- For a finite group, the matrix model of graded vector spaces over `ℂ`, with the conjugate
transpose, is a unitary fusion category exactly when the 3-cocycle has values of absolute
value one. -/
theorem isUnitaryFusion_vecG_iff [Finite G] :
    IsUnitaryFusion (VecG ℂ ω) ↔ ∀ a b c : G, ‖(ω.1 a b c : ℂ)‖ = 1 := by
  constructor
  · intro h a b c
    exact norm_eq_one_of_adjoint_associator_hom a b c
      (h.dagger_associator (single ℂ ω a) (single ℂ ω b) (single ℂ ω c))
  · intro h
    have : IsUnitaryCocycle ω := ⟨h⟩
    infer_instance

/-- The matrix model of graded vector spaces with trivial cocycle, with the conjugate
transpose, is a unitary fusion category. -/
theorem isUnitaryFusion_vecG_one [Finite G] :
    IsUnitaryFusion (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)) :=
  inferInstance

/-- The matrix model of graded vector spaces with trivial cocycle has a dagger for which it is a
unitary fusion category. -/
theorem exists_isUnitaryFusion_vecG_one [Finite G] :
    ∃ _ : DaggerCategory (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)),
      IsUnitaryFusion (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)) :=
  ⟨inferInstance, isUnitaryFusion_vecG_one⟩

/-- The unitors must be unitary, and not only the associator: when both unitors of the matrix
model of graded vector spaces with trivial cocycle are doubled, the tensor product and the
associator still commute with the conjugate transpose and the category is still a fusion category,
but it is not a unitary fusion category. -/
theorem not_isUnitaryFusion_scaledUnitor [Finite G] :
    ¬ @IsUnitaryFusion (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)) _ _ _
      (scaledUnitor ℂ (Units.mk0 (2 : ℂ) two_ne_zero))
      (isFusion_scaledUnitor ℂ (Units.mk0 (2 : ℂ) two_ne_zero)) _ := by
  intro h
  obtain ⟨X, hX⟩ : ∃ X, X = 𝟙_ (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)) := ⟨_, rfl⟩
  have h1 := h.dagger_leftUnitor X
  change dagger ((2 : ℂ) • (λ_ X).hom) =
    ((↑(Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂ)) • (λ_ X).inv at h1
  rw [DaggerCategory.dagger_smul, IsUnitaryFusion.dagger_leftUnitor] at h1
  have h2 := congrArg (fun f => f ≫ (λ_ X).hom) h1
  simp only [Linear.smul_comp, Iso.inv_hom_id] at h2
  subst hX
  have h3 := sub_eq_zero.2 h2
  rw [← sub_smul] at h3
  have h4 := IsFusion.unit_end (k := ℂ) (C := VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ))
  have h5 : (starRingEnd ℂ (2 : ℂ) - ((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ)) = 0 :=
    h4.1 (by simpa [Algebra.algebraMap_eq_smul_one] using h3)
  norm_num [map_ofNat] at h5

/-- A dagger for which the matrix model is not a unitary fusion category: the adjoint for the
inner products obtained by rescaling the standard inner product of every object `X` by
`dim X + 1`. It sends a morphism `X ⟶ Y` to its conjugate transpose multiplied by
`(dim Y + 1) / (dim X + 1)`, and it does not commute with tensor products. -/
theorem exists_dagger_not_isUnitaryFusion [Finite G] :
    ∃ D : DaggerCategory (VecG ℂ ω),
      (∀ (X Y : VecG ℂ ω) (f : X ⟶ Y) (j : Y.ι) (i : X.ι), mat (D.dagger f) j i =
        (((Fintype.card Y.ι + 1 : ℝ) / (Fintype.card X.ι + 1) : ℝ) : ℂ) * star (mat f i j)) ∧
      ¬ @IsUnitaryFusion (VecG ℂ ω) _ _ _ _ _ D :=
  let D : DaggerCategory (VecG ℂ ω) :=
    { dagger :=
        { toFun := weightedAdjoint
          map_add' := weightedAdjoint_add
          map_smul' := weightedAdjoint_smul }
      dagger_comp := weightedAdjoint_comp
      dagger_dagger := weightedAdjoint_weightedAdjoint }
  ⟨D, fun _ _ f j i => mat_weightedAdjoint_apply f j i, fun h =>
    weightedAdjoint_tensorHom_ne
      (@IsUnitaryFusion.dagger_tensorHom _ _ _ _ _ _ D h _ _ _ _ unitDiag unitDiag)⟩

/-- Positivity is more than `f ∘ f† = 0` only for `f = 0`.  The conjugate transpose multiplied by
the signs of source and target, the sign of `X` being `-1` to the power of the exponent of `2` in
`dim X`, is a dagger on the matrix model that satisfies this law and, for a cocycle of absolute
value one, every other law of a unitary fusion category.  It does not make it one: `f† ∘ f` is
negative for the diagonal morphism from the unit object to the sum of two copies of it. -/
theorem exists_signAdjoint_not_isUnitaryFusion [Finite G] :
    ∃ D : DaggerCategory (VecG ℂ ω),
      (∀ (X Y : VecG ℂ ω) (f : X ⟶ Y) (j : Y.ι) (i : X.ι), mat (D.dagger f) j i =
        ((-1) ^ padicValNat 2 (Fintype.card X.ι) * (-1) ^ padicValNat 2 (Fintype.card Y.ι)) *
          star (mat f i j)) ∧
      ¬ @IsUnitaryFusion (VecG ℂ ω) _ _ _ _ _ D := by
  let D : DaggerCategory (VecG ℂ ω) :=
    { dagger :=
        { toFun := signAdjoint
          map_add' := signAdjoint_add
          map_smul' := signAdjoint_smul }
      dagger_comp := signAdjoint_comp
      dagger_dagger := signAdjoint_signAdjoint }
  refine ⟨D, fun _ _ f j i => mat_signAdjoint_apply f j i, fun h => ?_⟩
  obtain ⟨X, Y, f, hf⟩ := exists_comp_signAdjoint_ne ω
  obtain ⟨g, hg⟩ := h.exists_comp_dagger_eq f
  exact hf g hg

end VecG

section FdHilb

/-- The dagger of finite-dimensional Hilbert spaces: the adjoint of a linear map. -/
noncomputable instance fdHilbDagger : DaggerCategory FdHilb where
  dagger := FdHilb.adjoint
  dagger_comp := FdHilb.adjoint_comp
  dagger_dagger := FdHilb.adjoint_adjoint

/-- On finite-dimensional Hilbert spaces the dagger is the adjoint for the inner products:
`⟪f† y, x⟫ = ⟪y, f x⟫`. -/
theorem dagger_fdHilb_inner {X Y : FdHilb} (f : X ⟶ Y) (x : X) (y : Y) :
    inner ℂ (dagger f y) x = inner ℂ y (f x) :=
  FdHilb.adjoint_inner_left f x y

/-- Finite-dimensional Hilbert spaces, with the adjoint, form a unitary fusion category. -/
theorem isUnitaryFusion_fdHilb : IsUnitaryFusion FdHilb :=
  isUnitaryFusion_adjointDagger

/-- Finite-dimensional Hilbert spaces, with the adjoint and the swap of tensor factors, form
a unitary braided fusion category. -/
theorem isUnitaryBraidedFusion_fdHilb : IsUnitaryBraidedFusion FdHilb :=
  { isUnitaryFusion_fdHilb with dagger_braiding := FdHilb.adjoint_braiding_hom }

/-- Finite-dimensional Hilbert spaces, with the adjoint and the swap of tensor factors, form
a unitary modular category: every object is a direct sum of copies of the unit object. -/
theorem isUnitaryModular_fdHilb : IsUnitaryModular FdHilb :=
  { isUnitaryBraidedFusion_fdHilb with hasTrivialMugerCenter := FdHilb.hasTrivialMugerCenter }

/-- Finite-dimensional Hilbert spaces have orthogonal direct sums: the two inclusions into
the `L²` product of `X` and `Y` are isometries with orthogonal ranges, `i† ∘ i = 1`,
`j† ∘ j = 1` and `j† ∘ i = 0`. -/
theorem exists_orthogonal_sum_fdHilb (X Y : FdHilb) :
    ∃ (Z : FdHilb) (i : X ⟶ Z) (j : Y ⟶ Z),
      i ≫ dagger i = 𝟙 X ∧ j ≫ dagger j = 𝟙 Y ∧ i ≫ dagger j = 0 := by
  let e := WithLp.linearEquiv 2 ℂ (X × Y)
  let i : X →ₗ[ℂ] WithLp 2 (X × Y) := e.symm.toLinearMap ∘ₗ LinearMap.inl ℂ X Y
  let j : Y →ₗ[ℂ] WithLp 2 (X × Y) := e.symm.toLinearMap ∘ₗ LinearMap.inr ℂ X Y
  refine ⟨⟨WithLp 2 (X × Y)⟩, i, j, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ext_inner_right ℂ fun x' => ?_
    change inner ℂ (LinearMap.adjoint i (i x)) x' = inner ℂ x x'
    rw [LinearMap.adjoint_inner_left]
    simp [i, e, WithLp.coe_symm_linearEquiv]
  · refine LinearMap.ext fun y => ext_inner_right ℂ fun y' => ?_
    change inner ℂ (LinearMap.adjoint j (j y)) y' = inner ℂ y y'
    rw [LinearMap.adjoint_inner_left]
    simp [j, e, WithLp.coe_symm_linearEquiv]
  · refine LinearMap.ext fun x => ext_inner_right ℂ fun y' => ?_
    change inner ℂ (LinearMap.adjoint j (i x)) y' = inner ℂ (0 : Y) y'
    rw [LinearMap.adjoint_inner_left]
    simp [i, j, e, WithLp.coe_symm_linearEquiv]

/-- Finite-dimensional Hilbert spaces with the adjoint multiplied by the signs of source and target,
the sign of `X` being `-1` to the power of the exponent of `2` in `dim X`, are not a unitary fusion
category, although for this dagger too `f ∘ f† = 0` only for `f = 0`. -/
theorem exists_dagger_fdHilb_not_isUnitaryFusion :
    ∃ D : DaggerCategory FdHilb,
      (∀ (X Y : FdHilb) (f : X ⟶ Y) (x : X) (y : Y), inner ℂ x (D.dagger f y) =
        ((-1) ^ padicValNat 2 (Module.finrank ℂ X) *
          (-1) ^ padicValNat 2 (Module.finrank ℂ Y)) * inner ℂ (f x) y) ∧
        (∀ (X Y : FdHilb) (f : X ⟶ Y), D.dagger f ≫ f = 0 → f = 0) ∧
        ¬ @IsUnitaryFusion FdHilb _ _ _ _ _ D := by
  refine ⟨FdHilb.signTwistedDagger, fun X Y f x y => ?_, fun X Y f hf =>
    @IsProperMonoidalDagger.eq_zero_of_dagger_comp_self FdHilb _ _ _ _ FdHilb.signTwistedDagger
      isProperMonoidalDagger_signTwistedDagger X Y f hf,
    not_isUnitaryFusion_signTwistedDagger⟩
  change inner ℂ x ((FdHilb.sgn X * FdHilb.sgn Y) • FdHilb.adjoint f y) = _
  rw [inner_smul_right, FdHilb.adjoint_inner_right]
  rfl

/-- With the same sign-twisted adjoint, for which the braidings are unitary, finite-dimensional
Hilbert spaces are neither a unitary braided fusion category nor a unitary modular category,
although their Müger centre is trivial: positivity is part of these notions too. -/
theorem not_isUnitaryModular_signTwistedDagger :
    (∀ X Y : FdHilb, FdHilb.signTwistedDagger.dagger (β_ X Y).hom = (β_ X Y).inv) ∧
      HasTrivialMugerCenter FdHilb ∧
      ¬ @IsUnitaryBraidedFusion FdHilb _ _ _ _ _ _ FdHilb.signTwistedDagger ∧
      ¬ @IsUnitaryModular FdHilb _ _ _ _ _ _ FdHilb.signTwistedDagger := by
  have h1 : ¬ @IsUnitaryBraidedFusion FdHilb _ _ _ _ _ _ FdHilb.signTwistedDagger := fun h =>
    not_isUnitaryFusion_signTwistedDagger h.toIsUnitaryFusion
  refine ⟨fun X Y => ?_, FdHilb.hasTrivialMugerCenter, h1, fun h => h1 h.toIsUnitaryBraidedFusion⟩
  rw [FdHilb.signTwistedDagger_apply, FdHilb.sgn_eq_of_iso (β_ X Y), FdHilb.sgn_mul_self, one_smul,
    FdHilb.adjoint_braiding_hom]

end FdHilb

section UnitaryRep

variable {G : Type} [Group G]

/-- The dagger of unitary representations on finite-dimensional Hilbert spaces: the adjoint
of an intertwiner, which is again an intertwiner. -/
noncomputable instance unitaryRepDagger : DaggerCategory (UnitaryRep G) where
  dagger := UnitaryRep.adjoint
  dagger_comp := UnitaryRep.adjoint_comp
  dagger_dagger := UnitaryRep.adjoint_adjoint

/-- On unitary representations the dagger is the adjoint for the inner products:
`⟪f† y, x⟫ = ⟪y, f x⟫`. -/
theorem dagger_unitaryRep_inner {X Y : UnitaryRep G} (f : X ⟶ Y) (x : X.obj.V) (y : Y.obj.V) :
    inner ℂ ((dagger f).hom.hom y) x = inner ℂ y (f.hom.hom x) :=
  FdHilb.adjoint_inner_left f.hom.hom x y

variable [Finite G]

/-- The unitary representations of a finite group, with the adjoint, form a unitary fusion
category. -/
theorem isUnitaryFusion_unitaryRep : IsUnitaryFusion (UnitaryRep G) where
  eq_zero_of_dagger_comp_self := UnitaryRep.eq_zero_of_adjoint_comp_self
  exists_comp_dagger_eq := UnitaryRep.exists_comp_adjoint_eq
  dagger_tensorHom := UnitaryRep.adjoint_tensorHom
  dagger_associator := UnitaryRep.adjoint_associator_hom
  dagger_leftUnitor := UnitaryRep.adjoint_leftUnitor_hom
  dagger_rightUnitor := UnitaryRep.adjoint_rightUnitor_hom

/-- The unitary representations of a finite group, with the adjoint and the swap of tensor
factors, form a unitary braided fusion category. -/
theorem isUnitaryBraidedFusion_unitaryRep : IsUnitaryBraidedFusion (UnitaryRep G) :=
  { isUnitaryFusion_unitaryRep with dagger_braiding := UnitaryRep.adjoint_braiding_hom }

/-- The unitary representations of a non-trivial finite group are not a unitary modular
category: the braiding is symmetric, so every object is transparent, and the group acts
non-trivially on some object. -/
theorem not_isUnitaryModular_unitaryRep [Nontrivial G] : ¬ IsUnitaryModular (UnitaryRep G) :=
  fun h => UnitaryRep.not_hasTrivialMugerCenter h.hasTrivialMugerCenter

end UnitaryRep

section Models

open VecG groupCohomology

/-- The pointed model of the toric code: the group `ℤ/2 × ℤ/2` with trivial associator and
braiding scalar `-1` on a pair `(a, b)`, `(a', b')` with `a = b' = 1`, and `1` otherwise. -/
theorem toricCocycle_apply (p q r : Multiplicative (ZMod 2 × ZMod 2)) :
    (toricCocycle ℂ).1.1 p q r = 1 ∧
      (toricCocycle ℂ).1.2 p q = if p.toAdd.1 = 1 ∧ q.toAdd.2 = 1 then -1 else 1 :=
  ⟨rfl, toricCocycle_braid_eq_ite p q⟩

/-- The pointed model of super vector spaces: the group `ℤ/2` with trivial associator and
braiding scalar `-1` on the pair of non-trivial elements, and `1` otherwise. -/
theorem sVecCocycle_apply (a b c : Multiplicative (ZMod 2)) :
    (sVecCocycle ℂ).1.1 a b c = 1 ∧
      (sVecCocycle ℂ).1.2 a b = if a.toAdd = 1 ∧ b.toAdd = 1 then -1 else 1 := by
  refine ⟨rfl, ?_⟩
  rw [sVecCocycle_braid]
  have h : ∀ x y : ZMod 2, x * y = 0 ↔ ¬ (x = 1 ∧ y = 1) := by decide
  by_cases h1 : a.toAdd = 1 ∧ b.toAdd = 1
  · rw [if_pos h1, h1.1, h1.2, mul_one, zsign_one]
  · rw [if_neg h1, (h _ _).2 h1, zsign_zero]

/-- The pointed model of the toric code, with the conjugate transpose, is a unitary braided
fusion category. -/
theorem isUnitaryBraidedFusion_toric :
    IsUnitaryBraidedFusion (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) :=
  inferInstance

/-- The pointed model of the toric code is a unitary modular category. -/
theorem isUnitaryModular_toric :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) :=
  isUnitaryModular (toricCocycle_nondegenerate two_ne_zero)

/-- The pointed model of the three fermion category is a unitary modular category. -/
theorem isUnitaryModular_threeFermion :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))) :=
  isUnitaryModular (threeFermionCocycle_nondegenerate two_ne_zero)

/-- The pointed model of super vector spaces is a unitary braided fusion category. -/
theorem isUnitaryBraidedFusion_sVec :
    IsUnitaryBraidedFusion (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) :=
  inferInstance

/-- The pointed model of super vector spaces is not a unitary modular category: all its
objects are transparent. -/
theorem not_isUnitaryModular_sVec :
    ¬ IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) := fun h =>
  not_hasTrivialMugerCenter_sVec ℂ h.hasTrivialMugerCenter

/-- For the 3-cocycle on `ℤ/3` that is the coboundary of a 2-cochain with a value of absolute
value two, the matrix model is not a unitary fusion category: the unitors are unitary and the
associator is not. -/
theorem not_isUnitaryFusion_stretchedCocycle :
    (∀ X : VecG ℂ stretchedCocycle,
      dagger (λ_ X).hom = (λ_ X).inv ∧ dagger (ρ_ X).hom = (ρ_ X).inv) ∧
      ¬ IsUnitaryFusion (VecG ℂ stretchedCocycle) :=
  ⟨fun X => ⟨adjoint_leftUnitor_hom_stretchedCocycle X,
      adjoint_rightUnitor_hom_stretchedCocycle X⟩,
    fun h => adjoint_associator_hom_ne_inv_stretchedCocycle (h.dagger_associator _ _ _)⟩

end Models

section Krein

/-- The dagger of finite-dimensional Kreĭn spaces: the adjoint of a linear map for the
indefinite forms. -/
@[reducible]
noncomputable def kreinDagger : DaggerCategory KreinSpace where
  dagger := KreinSpace.kreinAdjoint
  dagger_comp := KreinSpace.kreinAdjoint_comp
  dagger_dagger := KreinSpace.kreinAdjoint_kreinAdjoint

/-- The adjoint for indefinite forms commutes with tensor products and makes the associator
and the unitors unitary, yet it is not positive: finite-dimensional Kreĭn spaces with this
dagger are not a unitary fusion category. -/
theorem not_isUnitaryFusion_kreinDagger :
    ¬ @IsUnitaryFusion KreinSpace _ _ _ _ _ kreinDagger := fun h => by
  obtain ⟨X, Y, f, hf, hne⟩ := KreinSpace.exists_kreinAdjoint_comp_self_eq_zero_and_ne_zero
  exact hne (@IsUnitaryFusion.eq_zero_of_dagger_comp_self _ _ _ _ _ _ kreinDagger h _ _ f hf)

/-- A unitary braiding is not enough: for the adjoint of the indefinite forms every braiding
of finite-dimensional Kreĭn spaces (the swap of the factors) is unitary, yet they are not a
unitary braided fusion category, since they are not a unitary fusion category. -/
theorem not_isUnitaryBraidedFusion_kreinDagger :
    (∀ X Y : KreinSpace, kreinDagger.dagger (β_ X Y).hom = (β_ X Y).inv) ∧
      ¬ @IsUnitaryBraidedFusion KreinSpace _ _ _ _ _ _ kreinDagger :=
  ⟨KreinSpace.kreinAdjoint_braiding_hom, fun h =>
    not_isUnitaryFusion_kreinDagger
      (@IsUnitaryBraidedFusion.toIsUnitaryFusion _ _ _ _ _ _ _ kreinDagger h)⟩

end Krein

section Nondegenerate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]

/-- Non-degeneracy on simple objects: in a unitary modular category a simple object whose
double braiding with every object is an identity is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_forall_braiding [IsUnitaryModular C] (X : C) [Simple X]
    (hX : ∀ Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) : Nonempty (X ≅ 𝟙_ C) :=
  have : Simple (𝟙_ C) := simple_unit ℂ
  (hasTrivialMugerCenter_iff_forall_simple ℂ).1 IsUnitaryModular.hasTrivialMugerCenter X
    inferInstance fun Y _ => hX Y

end Nondegenerate

section Pointed

open VecG groupCohomology

variable {G : Type} [CommGroup G] [Finite G] {ζ : mulAbelianCocycles₃ G ℂˣ}
  [IsUnitaryAbelianCocycle ζ]

/-- For a finite abelian group and an abelian 3-cocycle `(ω, c)` with values of absolute value
one, the matrix model of graded vector spaces is a unitary modular category exactly when the
pairing `c(g, h) c(h, g)` is non-degenerate. -/
theorem isUnitaryModular_vecG_iff :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) ↔
      ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 :=
  ⟨fun h => hasTrivialMugerCenter_iff.1 h.hasTrivialMugerCenter, isUnitaryModular⟩

/-- A unitary braiding and `f ∘ f† = 0` only for `f = 0` are not enough.  For the conjugate
transpose multiplied by the signs of source and target, which has this property, every braiding of
the matrix model is unitary; with this dagger it is not a unitary braided fusion category. -/
theorem exists_signAdjoint_not_isUnitaryBraidedFusion :
    ∃ D : DaggerCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)),
      (∀ (X Y : VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) (f : X ⟶ Y) (j : Y.ι) (i : X.ι),
        mat (D.dagger f) j i = ((-1) ^ padicValNat 2 (Fintype.card X.ι) *
          (-1) ^ padicValNat 2 (Fintype.card Y.ι)) * star (mat f i j)) ∧
      (∀ X Y : VecG ℂ (mulAbelianCocycles₃.toCocycle ζ), D.dagger (β_ X Y).hom = (β_ X Y).inv) ∧
      ¬ @IsUnitaryBraidedFusion (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) _ _ _ _ _ _ D := by
  obtain ⟨D, hD, h⟩ := exists_signAdjoint_not_isUnitaryFusion (ω := mulAbelianCocycles₃.toCocycle ζ)
  refine ⟨D, hD, fun X Y => ?_, fun h' => h h'.toIsUnitaryFusion⟩
  rw [← adjoint_braiding_hom, ← signAdjoint_eq_adjoint (Equiv.prodComm X.ι Y.ι)]
  exact mat_injective (funext fun j => funext fun i => (hD _ _ _ j i).trans
    (mat_signAdjoint_apply _ j i).symm)

/-- With the trivial abelian 3-cocycle, graded vector spaces over a non-trivial finite abelian
group are a unitary braided fusion category that is not a unitary modular category: the
braiding is symmetric. -/
theorem not_isUnitaryModular_vecG_one [Nontrivial G] :
    IsUnitaryBraidedFusion
        (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G ℂˣ))) ∧
      ¬ IsUnitaryModular
        (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G ℂˣ))) :=
  ⟨inferInstance, fun h => not_hasTrivialMugerCenter_one h.hasTrivialMugerCenter⟩

end Pointed

section Fibonacci

open FSymbol.Fibonacci

/-- The complex Fibonacci category, with the conjugate transpose, is a unitary braided fusion
category that is not symmetric: the object `τ` does not centralize itself. -/
theorem isUnitaryBraidedFusion_fib :
    @IsUnitaryBraidedFusion (Fib complexDatum) _ _ _ _ _ (Fib.isFusion complexDatum) _ ∧
      ¬ Centralize (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) :=
  ⟨Fib.isUnitaryBraidedFusion, Fib.not_centralize_tau⟩

/-- The complex Fibonacci category is a unitary modular category, and its object `τ` is not
transparent. -/
theorem isUnitaryModular_fib :
    @IsUnitaryModular (Fib complexDatum) _ _ _ _ _ (Fib.isFusion complexDatum) _ ∧
      ¬ mugerCenter (Fib complexDatum) (Fib.obj complexDatum 1) :=
  ⟨Fib.isUnitaryModular, fun h => Fib.not_centralize_tau (h _ trivial)⟩

end Fibonacci

end TensorCat.UnitarySanity
