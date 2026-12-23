import Canon.TensorCat.UnitaryEquivalence
import Canon.TensorCat.Witnesses.SignTwist
import Canon.TensorCat.Witnesses.UnitaryRepSqrt
import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.Unitary.Signed
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.Lemmas.TensorCat.UnitarySubcategory
import Canon.Lemmas.TensorCat.UnitaryEquivalenceInverse
import Canon.Lemmas.TensorCat.UnitaryTransport
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Canon.Lemmas.TensorCat.VecG.UnitaryFunctor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Tests for C*-fusion categories and unitary monoidal equivalences

C*-fusion categories.
Examples: finite-dimensional Hilbert spaces with the adjoint of linear maps, the unitary
representations of a finite group with the adjoint of intertwiners, and graded vector spaces
twisted by a 3-cocycle of absolute value one with the conjugate transpose.
Non-examples: Hilbert spaces with the adjoint twisted by a multiplicative sign of the objects,
which satisfies all the laws of `TensorCat.IsUnitaryFusion` but positivity; Hilbert spaces
with the adjoint for the inner products rescaled by `dim X + 1`, which is C*-positive and does
not respect the tensor product.
Properties: the C*-fusion categories are the unitary fusion categories, and, given the other laws,
those whose Hermitian forms on the morphisms out of the simple objects are positive definite;
isomorphic objects are unitarily isomorphic; the endomorphism algebra of every object has a C*-norm
for the dagger; the associator and the unitors are unitary; every object has a
dual with a standard solution of the conjugate equations, and the dimension that the dagger
defines in this way is the Frobenius–Perron dimension.

Unitary monoidal equivalences.
Examples: the identity functor; change of group along an isomorphism of finite groups; the
inclusion of the fusion subcategory of all objects.
Non-examples: change of group along a homomorphism that is not bijective, so not full or not
surjective on objects; the inclusion of a proper fusion subcategory; the identity functor of
`Vec_G` to the adjoint for rescaled inner products, which does not commute with the daggers, and
with structure maps twice the identity, which are not unitary; the equivalence of the Hilbert
spaces with their sign double, which reaches objects only by isomorphisms that are not unitary.
Properties: they are the linear functors with unitary structure maps whose functor is a
*-equivalence; they are tensor equivalences; they compose; into a C*-fusion category they are
the unitary tensor equivalences, and the source is then a C*-fusion category; an inverse is
again a unitary monoidal equivalence, with a monoidal unit isomorphism, and it carries the image
of an algebra back to the algebra.
-/

namespace TensorCat.UnitaryEquivalenceSanity

open CategoryTheory MonoidalCategory DaggerCategory FurtherNotions
open scoped TensorProduct NNReal

universe v₁ u₁ v₂ u₂ v₃ u₃

/-! ### C*-fusion categories -/

section CStarFusion

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- The C*-fusion categories are the unitary fusion categories. -/
theorem isCStarFusion_iff : IsCStarFusion C ↔ IsUnitaryFusion C :=
  ⟨fun h => h.toIsUnitaryFusion, fun _ => isCStarFusion C⟩

/-- A C*-fusion category is a fusion category with a C*-positive dagger that satisfies the other
laws of a unitary fusion category. -/
theorem isCStarFusion_iff_isCStarPositive :
    IsCStarFusion C ↔ IsProperMonoidalDagger C ∧ IsCStarPositive C :=
  ⟨fun h => ⟨inferInstance, h.cstarPositive⟩, fun ⟨h, h'⟩ =>
    { h with
      exists_comp_dagger_eq := fun f => h' f
      cstarPositive := h' }⟩

/-- In a C*-fusion category the Hermitian form `⟨f, f⟩ 𝟙 = f† ∘ f` on the morphisms out of a
simple object is positive definite: `f† ∘ f = r • 𝟙` with `r > 0` for every `f ≠ 0`. -/
theorem exists_pos_comp_dagger_self [IsCStarFusion C] {S X : C} [Simple S] {f : S ⟶ X}
    (hf : f ≠ 0) : ∃ r : ℝ, 0 < r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have hfin : FiniteDimensional ℂ (S ⟶ S) := IsLocallyFinite.finite_hom (k := ℂ) S S
  obtain ⟨g, hg⟩ := IsCStarFusion.cstarPositive (C := C) f
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ g
  have h1 : f ≫ dagger f = ((Complex.normSq c : ℝ) : ℂ) • 𝟙 S := by
    rw [hg, ← hc, DaggerCategory.dagger_smul, DaggerCategory.dagger_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, smul_smul, Complex.normSq_eq_conj_mul_self, mul_comm]
  refine ⟨Complex.normSq c, lt_of_le_of_ne (Complex.normSq_nonneg c) fun h0 => hf ?_, h1⟩
  apply IsUnitaryFusion.eq_zero_of_comp_dagger_self f
  rw [h1, ← h0, Complex.ofReal_zero, zero_smul]

/-- A fusion category with a dagger that satisfies the other laws is C*-fusion exactly when the
Hermitian forms on the morphisms out of the simple objects are positive definite, which is how
Hermitian fusion categories are called unitary. -/
theorem isCStarFusion_iff_positiveDefinite_forms :
    IsCStarFusion C ↔ IsProperMonoidalDagger C ∧
      ∀ (S Y : C) [Simple S] (g : S ⟶ Y), g ≠ 0 →
        ∃ r : ℝ, 0 < r ∧ g ≫ dagger g = (r : ℂ) • 𝟙 S := by
  refine ⟨fun h => ⟨inferInstance, fun S Y _ g hg => exists_pos_comp_dagger_self hg⟩, ?_⟩
  rintro ⟨hU, hforms⟩
  refine isCStarFusion_iff.2 (isUnitaryFusion_of_isPositiveDagger fun X Y f c hf hc => ?_)
  have hc0 : c ≠ 0 := fun h0 => hf (IsProperMonoidalDagger.eq_zero_of_comp_dagger_self f
    (by rw [hc, h0, zero_smul]))
  have hX : ¬ Limits.IsZero X := fun h0 => hf (h0.eq_of_src f 0)
  obtain ⟨S, hS, i, q, hiq⟩ := (IsSemisimple.isSemisimpleObject X).exists_simple_retract hX
  have hi : i ≠ 0 := fun h0 => id_nonzero S (by rw [← hiq, h0, Limits.zero_comp])
  have hif : i ≫ f ≠ 0 := fun h0 => hi (by
    have := congrArg (· ≫ dagger f) h0
    simp only [Category.assoc, hc, Linear.comp_smul, Category.comp_id, Limits.zero_comp] at this
    exact (smul_eq_zero.1 this).resolve_left hc0)
  obtain ⟨r, hr, er⟩ := hforms S X i hi
  obtain ⟨r', hr', er'⟩ := hforms S Y (i ≫ f) hif
  refine ⟨r' / r, div_pos hr' hr, ?_⟩
  have key : (i ≫ f) ≫ dagger (i ≫ f) = (c * r) • 𝟙 S := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc f, hc, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, er, smul_smul]
  rw [er'] at key
  have e : (r' : ℂ) = c * r := smul_id_injective ℂ (id_nonzero S) key
  rw [Complex.ofReal_div, e, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 hr.ne'), mul_one]

/-- In a C*-fusion category isomorphic objects are unitarily isomorphic. -/
theorem exists_unitary_iso [IsCStarFusion C] {X Y : C} (e : X ≅ Y) :
    ∃ u : X ≅ Y, dagger u.hom = u.inv :=
  exists_unitary_iso_of_isCStarPositive IsCStarFusion.cstarPositive e

/-- In a C*-fusion category the associator and the unitors are unitary, and the dagger of a
tensor product of morphisms is the tensor product of the daggers. -/
theorem structure_unitary [IsCStarFusion C] (X Y Z : C) {W : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    (α_ X Y Z).hom ≫ dagger (α_ X Y Z).hom = 𝟙 _ ∧ (λ_ X).hom ≫ dagger (λ_ X).hom = 𝟙 _ ∧
      (ρ_ X).hom ≫ dagger (ρ_ X).hom = 𝟙 _ ∧ dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g := by
  refine ⟨?_, ?_, ?_, IsUnitaryFusion.dagger_tensorHom f g⟩
  · rw [IsUnitaryFusion.dagger_associator, Iso.hom_inv_id]
  · rw [IsUnitaryFusion.dagger_leftUnitor, Iso.hom_inv_id]
  · rw [IsUnitaryFusion.dagger_rightUnitor, Iso.hom_inv_id]

/-- **Standard solutions of the conjugate equations.** Every object `a` of a C*-fusion category
has a dual `a'`, with coevaluation `η : 𝟙 ⟶ a ⊗ a'` and evaluation `ε : a' ⊗ a ⟶ 𝟙`, for which
the two traces `η ≫ (x ⊗ 𝟙) ≫ η†` and `ε† ≫ (𝟙 ⊗ x) ≫ ε` of every endomorphism `x` of `a`
agree, and `η ≫ η†` and `ε† ≫ ε` are the identity of the unit object multiplied by the
Frobenius–Perron dimension of `a`: the dimension that the dagger defines is the
Frobenius–Perron dimension. -/
theorem exists_exactPairing_standard [IsCStarFusion C] (a : C) :
    ∃ (a' : C) (p : ExactPairing a a'),
      (∀ x : a ⟶ a, p.coevaluation' ≫ x ▷ a' ≫ dagger p.coevaluation' =
        dagger p.evaluation' ≫ a' ◁ x ≫ p.evaluation') ∧
      p.coevaluation' ≫ dagger p.coevaluation' = (FPdim a : ℂ) • 𝟙 (𝟙_ C) ∧
      dagger p.evaluation' ≫ p.evaluation' = (FPdim a : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨a', p, hr, hl⟩ := exists_exactPairing_fpTrace a
  refine ⟨a', p, fun x => (hr x).trans (hl x).symm, ?_, ?_⟩
  · have h := hr (𝟙 a)
    rwa [id_whiskerRight, Category.id_comp, fpTrace_id] at h
  · have h := hl (𝟙 a)
    rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp, fpTrace_id] at h

/-- For a simple object `S`, the norm of composition with `x` on the Hilbert space of morphisms
`S ⟶ X` is a C*-seminorm on the endomorphisms of `X`, which vanishes only when composition with `x`
does. -/
theorem exists_cstarSeminorm_of_simple [IsCStarFusion C] (S X : C) [Simple S] :
    ∃ ν : (X ⟶ X) → ℝ≥0,
      (∀ x y, ν (x + y) ≤ ν x + ν y) ∧ (∀ (c : ℂ) x, ν (c • x) = ‖c‖₊ * ν x) ∧
      (∀ x y, ν (x ≫ y) ≤ ν x * ν y) ∧ (∀ x, ν (x ≫ dagger x) = ν x ^ 2) ∧
      ∀ x, ν x = 0 → ∀ u : S ⟶ X, u ≫ x = 0 := by
  let core : InnerProductSpace.Core ℂ (S ⟶ X) := homInnerCore S X
  let _ : NormedAddCommGroup (S ⟶ X) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ X) _ _ _ core
  let _ : InnerProductSpace ℂ (S ⟶ X) := InnerProductSpace.ofCore _
  have : FiniteDimensional ℂ (S ⟶ X) := IsLocallyFinite.finite_hom (k := ℂ) S X
  have : CompleteSpace (S ⟶ X) := FiniteDimensional.complete ℂ _
  let T : (X ⟶ X) → ((S ⟶ X) →L[ℂ] (S ⟶ X)) := fun x =>
    LinearMap.toContinuousLinearMap (Linear.rightComp ℂ S x)
  have hT : ∀ x u, T x u = u ≫ x := fun _ _ => rfl
  have hadd : ∀ x y, T (x + y) = T x + T y := fun x y => by
    ext u; simp [hT, Preadditive.comp_add]
  have hsmul : ∀ (c : ℂ) x, T (c • x) = c • T x := fun c x => by
    ext u; simp [hT, Linear.comp_smul]
  have hcomp : ∀ x y, T (x ≫ y) = (T y).comp (T x) := fun x y => by
    ext u; simp [hT]
  have hadj : ∀ x, T (dagger x) = ContinuousLinearMap.adjoint (T x) := fun x => by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u w => ?_
    change daggerInner w (u ≫ dagger x) = daggerInner (w ≫ x) u
    exact (daggerInner_comp_left w x u).symm
  refine ⟨fun x => ‖T x‖₊, fun x y => ?_, fun c x => ?_, fun x y => ?_, fun x => ?_,
    fun x hx u => ?_⟩
  · simpa only [hadd] using nnnorm_add_le (T x) (T y)
  · exact NNReal.eq (by
      simp only [hsmul, NNReal.coe_mul, coe_nnnorm]
      exact ContinuousLinearMap.toNormedSpace.toNormSMulClass.norm_smul c (T x))
  · simp only [hcomp]
    exact (ContinuousLinearMap.opNNNorm_comp_le _ _).trans_eq (mul_comm _ _)
  · refine NNReal.eq ?_
    simp only [coe_nnnorm, hcomp, hadj, sq]
    exact ContinuousLinearMap.norm_adjoint_comp_self (T x)
  · have h : T x = 0 := (ContinuousLinearMap.opNorm_zero_iff (T x)).1 (congrArg NNReal.toReal hx)
    rw [← hT, h]
    rfl

/-- In a C*-fusion category the endomorphisms of every object form a C*-algebra with the dagger as
involution: they carry a submultiplicative norm with `‖x† ∘ x‖ = ‖x‖²`, which is complete, the
algebra being finite-dimensional. -/
theorem exists_cstarNorm [IsCStarFusion C] (X : C) :
    FiniteDimensional ℂ (X ⟶ X) ∧ ∃ ν : (X ⟶ X) → ℝ,
      (∀ x, ν x = 0 ↔ x = 0) ∧ (∀ x y, ν (x + y) ≤ ν x + ν y) ∧
      (∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x) ∧ (∀ x y, ν (x ≫ y) ≤ ν x * ν y) ∧
      ∀ x, ν (x ≫ dagger x) = ν x ^ 2 := by
  refine ⟨IsLocallyFinite.finite_hom (k := ℂ) X X, ?_⟩
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  choose μ hadd hsmul hmul hstar hker using
    fun a : d.J => exists_cstarSeminorm_of_simple (d.cls a).out X
  let ν : (X ⟶ X) → ℝ≥0 := fun x => Finset.univ.sup fun a => μ a x
  have hle : ∀ a x, μ a x ≤ ν x := fun a x =>
    Finset.le_sup (f := fun b => μ b x) (Finset.mem_univ a)
  refine ⟨fun x => ν x, fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x y => ?_, fun c x => ?_,
    fun x y => ?_, fun x => ?_⟩
  · have h0 : ∀ a, d.v a ≫ x = 0 := fun a => hker a x
      (le_antisymm ((hle a x).trans_eq (NNReal.coe_eq_zero.1 h)) zero_le) _
    rw [← Category.id_comp x, ← d.sum_dagger_comp, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun a _ => by rw [Category.assoc, h0, Limits.comp_zero]
  · subst h
    have h0 : ν 0 = 0 := le_antisymm (Finset.sup_le fun a _ =>
      le_of_eq (by simpa using hsmul a 0 0)) zero_le
    simpa using h0
  · exact_mod_cast Finset.sup_le fun a _ =>
      (hadd a x y).trans (add_le_add (hle a x) (hle a y))
  · have h : ν (c • x) = ‖c‖₊ * ν x := by
      simp only [ν, hsmul, NNReal.mul_finset_sup]
    simpa using congrArg NNReal.toReal h
  · exact_mod_cast Finset.sup_le fun a _ =>
      (hmul a x y).trans (mul_le_mul' (hle a x) (hle a y))
  · have h : ν (x ≫ dagger x) = ν x ^ 2 := by
      simp only [ν, hstar]
      exact (Finset.apply_sup_eq_sup_comp (fun r : ℝ≥0 => r ^ 2)
        (fun r s => ((pow_left_mono 2).map_max)) (by simp)).symm
    simpa using congrArg NNReal.toReal h

end CStarFusion

/-! ### Hilbert spaces and unitary representations -/

section Examples

/-- Finite-dimensional Hilbert spaces with the adjoint of linear maps, the dagger with
`⟪f x, y⟫ = ⟪x, f† y⟫`, form a C*-fusion category. -/
theorem exists_isCStarFusion_fdHilb :
    ∃ D : DaggerCategory FdHilb,
      (∀ {X Y : FdHilb} (f : X ⟶ Y) (x : X) (y : Y),
        inner ℂ (f x) y = inner ℂ x (D.dagger f y)) ∧
        @IsCStarFusion FdHilb _ _ _ _ _ D := by
  refine ⟨FdHilb.adjointDagger, fun f x y => (FdHilb.adjoint_inner_right f x y).symm, ?_⟩
  let := FdHilb.adjointDagger
  have := isUnitaryFusion_adjointDagger
  exact isCStarFusion FdHilb

/-- The unitary representations of a finite group on finite-dimensional Hilbert spaces, with the
adjoint of intertwiners, form a C*-fusion category. -/
theorem exists_isCStarFusion_unitaryRep (G : Type) [Group G] [Finite G] :
    ∃ D : DaggerCategory (UnitaryRep G),
      (∀ {X Y : UnitaryRep G} (f : X ⟶ Y), D.dagger f = UnitaryRep.adjoint f) ∧
        @IsCStarFusion (UnitaryRep G) _ _ _ _ _ D := by
  let D : DaggerCategory (UnitaryRep G) :=
    { dagger := UnitaryRep.adjoint
      dagger_comp := UnitaryRep.adjoint_comp
      dagger_dagger := UnitaryRep.adjoint_adjoint }
  exact ⟨D, fun _ => rfl,
    { eq_zero_of_dagger_comp_self := UnitaryRep.eq_zero_of_adjoint_comp_self
      exists_comp_dagger_eq := UnitaryRep.exists_comp_adjoint_eq
      dagger_tensorHom := UnitaryRep.adjoint_tensorHom
      dagger_associator := UnitaryRep.adjoint_associator_hom
      dagger_leftUnitor := UnitaryRep.adjoint_leftUnitor_hom
      dagger_rightUnitor := UnitaryRep.adjoint_rightUnitor_hom
      cstarPositive := fun _ _ f => UnitaryRep.exists_comp_adjoint_eq f }⟩

/-- For a finite group and a 3-cocycle with values of absolute value one, graded vector spaces
with the conjugate transpose form a C*-fusion category: a scalar of the form `f† ∘ f` is a sum of
squared absolute values of the entries of `f`. -/
theorem isCStarFusion_vecG {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G ℂˣ) [VecG.IsUnitaryCocycle ω] :
    IsCStarFusion (VecG ℂ ω) :=
  isCStarFusion_iff.2 inferInstance

/-- The adjoint of finite-dimensional Hilbert spaces twisted by the signs of source and target,
the sign of `X` being `-1` to the power of the exponent of `2` in `dim X`, satisfies the other laws
and does not make Hilbert spaces a C*-fusion category: for a nonzero map `f` from a line to a plane,
`f† ∘ f` is a negative multiple of the identity. -/
theorem isProperMonoidalDagger_and_not_isCStarFusion_signTwistedDagger :
    @IsProperMonoidalDagger FdHilb _ _ _ _ FdHilb.signTwistedDagger ∧
      ¬ @IsCStarFusion FdHilb _ _ _ _ _ FdHilb.signTwistedDagger :=
  ⟨isProperMonoidalDagger_signTwistedDagger, fun h =>
    not_isUnitaryFusion_signTwistedDagger
      (@IsCStarFusion.toIsUnitaryFusion FdHilb _ _ _ _ _ FdHilb.signTwistedDagger h)⟩

/-- So positivity does not follow from the other laws. -/
theorem exists_isProperMonoidalDagger_and_not_isCStarFusion :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : IsFusion ℂ C) (_ : DaggerCategory C),
      IsProperMonoidalDagger C ∧ ¬ IsCStarFusion C :=
  ⟨FdHilb, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    FdHilb.signTwistedDagger, isProperMonoidalDagger_and_not_isCStarFusion_signTwistedDagger⟩

end Examples

/-! ### A C*-positive dagger that does not respect the tensor product -/

section Weighted

/-- The weight of a finite-dimensional Hilbert space: its dimension plus one. -/
noncomputable def weight (X : FdHilb) : ℝ :=
  Module.finrank ℂ X + 1

theorem weight_pos (X : FdHilb) : 0 < weight X := by
  unfold weight
  positivity

theorem weight_ne_zero (X : FdHilb) : weight X ≠ 0 :=
  (weight_pos X).ne'

/-- The adjoint for the inner products rescaled by the weights, `⟪x, y⟫' = weight X * ⟪x, y⟫` on
`X`: it sends `f : X ⟶ Y` to `(weight Y / weight X) • f†`. -/
@[reducible]
noncomputable def weightedDagger : DaggerCategory FdHilb where
  dagger {X Y} :=
    ((weight Y / weight X : ℝ) : ℂ) • (FdHilb.adjoint : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X))
  dagger_comp {X Y Z} f g := by
    change ((weight Z / weight X : ℝ) : ℂ) • FdHilb.adjoint (f ≫ g) =
      (((weight Z / weight Y : ℝ) : ℂ) • FdHilb.adjoint g) ≫
        (((weight Y / weight X : ℝ) : ℂ) • FdHilb.adjoint f)
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, FdHilb.adjoint_comp,
      ← Complex.ofReal_mul]
    congr 2
    field_simp [weight_ne_zero]
  dagger_dagger {X Y} f := by
    change ((weight X / weight Y : ℝ) : ℂ) •
      FdHilb.adjoint (((weight Y / weight X : ℝ) : ℂ) • FdHilb.adjoint f) = f
    rw [map_smulₛₗ, Complex.conj_ofReal, smul_smul, FdHilb.adjoint_adjoint,
      ← Complex.ofReal_mul]
    have h : weight X / weight Y * (weight Y / weight X) = 1 := by
      field_simp [weight_ne_zero]
    rw [h, Complex.ofReal_one, one_smul]

/-- The weighted adjoint of `f : X ⟶ Y` is `(weight Y / weight X) • f†`. -/
theorem weightedDagger_apply {X Y : FdHilb} (f : X ⟶ Y) :
    @dagger FdHilb _ _ _ weightedDagger X Y f =
      ((weight Y / weight X : ℝ) : ℂ) • FdHilb.adjoint f :=
  rfl

/-- The weighted adjoint is C*-positive: it is the adjoint for rescaled inner products, and
`f† ∘ f` is the square of a rescaled square root of the positive operator `f* ∘ f`. -/
theorem isCStarPositive_weightedDagger : @IsCStarPositive FdHilb _ _ _ weightedDagger := by
  intro X Y f
  obtain ⟨g, hg, h, -⟩ := FdHilb.exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute f
  have hr : 0 ≤ weight Y / weight X := (div_pos (weight_pos Y) (weight_pos X)).le
  refine ⟨((Real.sqrt (weight Y / weight X) : ℝ) : ℂ) • g, ?_⟩
  rw [weightedDagger_apply, weightedDagger_apply, div_self (weight_ne_zero X),
    Complex.ofReal_one, one_smul, map_smulₛₗ, Complex.conj_ofReal, hg, Linear.comp_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr, h]

/-- The plane `ℂ²` as a finite-dimensional Hilbert space. -/
noncomputable def plane : FdHilb :=
  ⟨EuclideanSpace ℂ (Fin 2)⟩

/-- The first coordinate of the plane, as a morphism to the unit object `ℂ`. -/
noncomputable def coord : plane ⟶ 𝟙_ FdHilb :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).toLinearMap

/-- The first axis of the plane, as a morphism from the unit object `ℂ`. -/
noncomputable def axis : 𝟙_ FdHilb ⟶ plane :=
  LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace.single 0 1)

theorem axis_comp_coord : axis ≫ coord = 𝟙 (𝟙_ FdHilb) := by
  refine LinearMap.ext_ring ?_
  change (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 * 1 = 1
  simp

theorem weight_unit : weight (𝟙_ FdHilb) = 2 := by
  change ((Module.finrank ℂ ℂ : ℕ) : ℝ) + 1 = 2
  rw [Module.finrank_self]
  norm_num

theorem weight_plane : weight plane = 3 := by
  change ((Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℕ) : ℝ) + 1 = 3
  rw [finrank_euclideanSpace_fin]
  norm_num

theorem weight_tensor (X Y : FdHilb) : weight (X ⊗ Y) = (weight X - 1) * (weight Y - 1) + 1 := by
  have h : Module.finrank ℂ (X ⊗ Y : FdHilb) = Module.finrank ℂ X * Module.finrank ℂ Y :=
    Module.finrank_tensorProduct
  unfold weight
  rw [h]
  push_cast
  ring

/-- The weighted adjoint does not satisfy the laws of a unitary fusion category: the weighted
adjoint of the tensor square of the first coordinate `ℂ² ⟶ ℂ` is `2 / 5` times the tensor square
of its adjoint, and the tensor square of its weighted adjoint is `4 / 9` times it. -/
theorem not_isUnitaryFusion_weightedDagger :
    ¬ @IsUnitaryFusion FdHilb _ _ _ _ _ weightedDagger := by
  intro hU
  have h1 := @IsUnitaryFusion.dagger_tensorHom FdHilb _ _ _ _ _ weightedDagger hU _ _ _ _
    coord coord
  rw [weightedDagger_apply, weightedDagger_apply, FdHilb.adjoint_tensorHom, weight_tensor,
    weight_tensor, weight_unit, weight_plane] at h1
  have h2 : (((2 / 3 : ℝ) : ℂ) • FdHilb.adjoint coord) ⊗ₘ
      (((2 / 3 : ℝ) : ℂ) • FdHilb.adjoint coord) =
      ((4 / 9 : ℝ) : ℂ) • (FdHilb.adjoint coord ⊗ₘ FdHilb.adjoint coord) := by
    change TensorProduct.map _ _ = _ • TensorProduct.map _ _
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul,
      ← Complex.ofReal_mul]
    norm_num
  rw [h2] at h1
  have h3 : FdHilb.adjoint coord ⊗ₘ FdHilb.adjoint coord = 0 := by
    have h4 : (((2 - 1) * (2 - 1) + 1) / ((3 - 1) * (3 - 1) + 1) : ℝ) = 2 / 5 := by norm_num
    rw [h4] at h1
    have h5 : ((((2 / 5 : ℝ) : ℂ)) - ((4 / 9 : ℝ) : ℂ)) •
        (FdHilb.adjoint coord ⊗ₘ FdHilb.adjoint coord) = 0 := by
      rw [sub_smul, h1, sub_self]
    refine (smul_eq_zero.1 h5).resolve_left ?_
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 (by norm_num)
  have h6 : coord ⊗ₘ coord = 0 := by
    rw [← FdHilb.adjoint_adjoint (coord ⊗ₘ coord), FdHilb.adjoint_tensorHom, h3, map_zero]
  have h7 : (axis ⊗ₘ axis) ≫ (coord ⊗ₘ coord) = 𝟙 (𝟙_ FdHilb ⊗ 𝟙_ FdHilb : FdHilb) := by
    rw [tensorHom_comp_tensorHom, axis_comp_coord, tensorHom_id, id_whiskerRight]
  rw [h6, Limits.comp_zero] at h7
  have h8 : (𝟙 (𝟙_ FdHilb ⊗ 𝟙_ FdHilb : FdHilb)) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
      (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := rfl
  rw [← h7] at h8
  have h9 : (TensorProduct.lid ℂ ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = 0 := by
    rw [← h8]
    exact map_zero _
  simp at h9

/-- C*-positivity of the dagger alone does not make a fusion category with a dagger a C*-fusion
category: the adjoint of Hilbert spaces for the inner products rescaled by `dim X + 1` is
C*-positive and does not respect the tensor product. -/
theorem exists_isCStarPositive_and_not_isCStarFusion :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : IsFusion ℂ C) (_ : DaggerCategory C),
      IsCStarPositive C ∧ ¬ IsCStarFusion C :=
  ⟨FdHilb, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    weightedDagger, isCStarPositive_weightedDagger, fun h =>
      not_isUnitaryFusion_weightedDagger
        (@IsCStarFusion.toIsUnitaryFusion FdHilb _ _ _ _ _ weightedDagger h)⟩

end Weighted

/-! ### Unitary monoidal equivalences -/

section Equivalence

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C]

/-- The identity functor is a unitary monoidal equivalence of a category with itself. -/
theorem isUnitaryMonoidalEquivalence_id : IsUnitaryMonoidalEquivalence (𝟭 C) :=
  ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    ⟨fun _ _ _ => rfl, fun X Y => DaggerCategory.dagger_id (X ⊗ Y),
      DaggerCategory.dagger_id (𝟙_ C)⟩,
    fun Y => ⟨Y, Iso.refl Y, DaggerCategory.dagger_id Y⟩⟩

variable {F : D ⥤ C} [F.Monoidal]

/-- A unitary monoidal equivalence is an equivalence of categories. -/
theorem isEquivalence_of_isUnitary (h : IsUnitaryMonoidalEquivalence F) : F.IsEquivalence := by
  have := h.2.1.2
  have := h.2.1.1
  have : F.EssSurj := ⟨fun Y => by
    obtain ⟨X, u, -⟩ := h.2.2.2 Y
    exact ⟨X, ⟨u⟩⟩⟩
  exact { }

/-- A unitary monoidal equivalence makes the two categories tensor equivalent. -/
theorem isTensorEquivalent_of_isUnitary (h : IsUnitaryMonoidalEquivalence F) :
    IsTensorEquivalent ℂ D C :=
  have := h.1.1
  have := h.1.2
  have := isEquivalence_of_isUnitary h
  ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, this⟩

/-- Into a C*-fusion category, the unitary monoidal equivalences are the tensor functors that
are equivalences of categories and unitary monoidal functors, since isomorphic objects are then
unitarily isomorphic. -/
theorem isUnitaryMonoidalEquivalence_iff [IsFusion ℂ C] [IsCStarFusion C] :
    IsUnitaryMonoidalEquivalence F ↔
      IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧ IsUnitaryMonoidalFunctor F := by
  constructor
  · intro h
    have := h.1.1
    have := h.1.2
    have := isEquivalence_of_isUnitary h
    exact ⟨IsTensorFunctor.of_isEquivalence F, this, h.2.2.1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.additive, h1.linear⟩, ⟨inferInstance, h1.faithful⟩, h3, fun Y =>
      ⟨F.objPreimage Y, exists_unitary_iso (F.objObjPreimageIso Y)⟩⟩

/-- A unitary monoidal equivalence into a C*-fusion category reflects the
structure: its source, a fusion category with a dagger, is a C*-fusion category. -/
theorem isCStarFusion_of_isUnitaryMonoidalEquivalence [IsFusion ℂ D] [IsFusion ℂ C]
    [IsCStarFusion C] (h : IsUnitaryMonoidalEquivalence F) : IsCStarFusion D := by
  have := h.1.1
  have := h.1.2
  have := h.2.1.2
  have := h.2.1.1
  have hU : IsUnitaryFusion D := by
    have hd := DaggerCategory.eq_transport F ‹DaggerCategory D› (fun f => h.2.2.1.1 f)
    have key := IsUnitaryFusion.transport F h.2.2.1.2.2 h.2.2.1.2.1
    rw [← hd] at key
    exact key
  exact
    { hU with
      cstarPositive := fun X Y f => by
        obtain ⟨g, hg⟩ := IsCStarFusion.cstarPositive (C := C) (F.map f)
        obtain ⟨g', rfl⟩ := F.map_surjective g
        refine ⟨g', F.map_injective ?_⟩
        rw [F.map_comp, F.map_comp, h.2.2.1.1 f, h.2.2.1.1 g']
        exact hg }

/-- A unitary monoidal equivalence is a unitary equivalence of dagger categories
in the usual sense: it has a quasi-inverse `G` that commutes with the daggers, and the unit
`𝟭 ≅ F ⋙ G` and the counit `G ⋙ F ≅ 𝟭` are unitary. -/
theorem exists_starInverse (h : IsUnitaryMonoidalEquivalence F) :
    ∃ (G : C ⥤ D) (η : 𝟭 D ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 C), IsDaggerFunctor G ∧
      (∀ X, dagger (η.hom.app X) = η.inv.app X) ∧ ∀ Y, dagger (ε.hom.app Y) = ε.inv.app Y := by
  have := h.2.1.2
  have := h.2.1.1
  have hF : IsDaggerFunctor F := h.2.2.1.1
  choose obj u hu using fun Y : C => h.2.2.2 Y
  have hu' : ∀ Y, dagger (u Y).inv = (u Y).hom := fun Y =>
    DaggerCategory.dagger_inv_of_dagger_hom (u Y) (hu Y)
  let G : C ⥤ D :=
    { obj := obj
      map := fun {Y Y'} g => F.preimage ((u Y).hom ≫ g ≫ (u Y').inv)
      map_id := fun Y => F.map_injective (by simp)
      map_comp := fun g g' => F.map_injective (by simp) }
  have hG : ∀ {Y Y' : C} (g : Y ⟶ Y'), F.map (G.map g) = (u Y).hom ≫ g ≫ (u Y').inv :=
    fun g => F.map_preimage _
  let ε : G ⋙ F ≅ 𝟭 C := NatIso.ofComponents u (fun g => by
    change F.map (G.map g) ≫ _ = _
    rw [hG]
    simp)
  let η : 𝟭 D ≅ F ⋙ G := NatIso.ofComponents (fun X => F.preimageIso (u (F.obj X)).symm)
    (fun {X X'} f => F.map_injective (by
      change F.map (f ≫ F.preimage (u (F.obj X')).inv) =
        F.map (F.preimage (u (F.obj X)).inv ≫ G.map (F.map f))
      rw [F.map_comp, F.map_comp, F.map_preimage, F.map_preimage, hG]
      simp))
  refine ⟨G, η, ε, fun Y Y' g => F.map_injective ?_, fun X => F.map_injective ?_, fun Y => hu Y⟩
  · rw [hF, hG, hG, dagger_comp, dagger_comp, hu, hu', Category.assoc]
  · change F.map (dagger (F.preimage (u (F.obj X)).inv)) = F.map (F.preimage (u (F.obj X)).hom)
    rw [hF, F.map_preimage, F.map_preimage, hu']

/-- The source's form of the notion: a unitary monoidal equivalence is the same as a linear
functor with unitary structure maps whose underlying functor is a *-equivalence, with a
quasi-inverse *-functor and unitary unit and counit. -/
theorem isUnitaryMonoidalEquivalence_iff_starEquivalence :
    IsUnitaryMonoidalEquivalence F ↔
      (F.Additive ∧ F.Linear ℂ) ∧ IsUnitaryMonoidalFunctor F ∧
        ∃ (G : C ⥤ D) (η : 𝟭 D ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 C), IsDaggerFunctor G ∧
          (∀ X, dagger (η.hom.app X) = η.inv.app X) ∧
            ∀ Y, dagger (ε.hom.app Y) = ε.inv.app Y := by
  refine ⟨fun h => ⟨h.1, h.2.2.1, exists_starInverse h⟩, ?_⟩
  rintro ⟨hl, hm, G, η, ε, -, -, hε⟩
  have := Functor.IsEquivalence.mk' (F := F) G η ε
  exact ⟨hl, ⟨inferInstance, inferInstance⟩, hm, fun Y => ⟨G.obj Y, ε.app Y, hε Y⟩⟩

/-- Unitary monoidal equivalences compose. -/
theorem isUnitaryMonoidalEquivalence_comp {E : Type u₃} [Category.{v₃} E] [Preadditive E]
    [Linear ℂ E] [MonoidalCategory E] [DaggerCategory E] {K : E ⥤ D} [K.Monoidal]
    (hK : IsUnitaryMonoidalEquivalence K) (h : IsUnitaryMonoidalEquivalence F) :
    IsUnitaryMonoidalEquivalence (K ⋙ F) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, -⟩ := id hK
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, -⟩ := id h
  have hF : IsDaggerFunctor F := h.2.2.1.1
  refine ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩, ⟨fun X Y f => ?_, fun X Y => ?_, ?_⟩, fun Y => ?_⟩
  · change F.map (K.map (dagger f)) = dagger (F.map (K.map f))
    rw [hK.2.2.1.1 f, hF]
  · rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, dagger_comp, ← hF,
      hK.2.2.1.2.1, h.2.2.1.2.1]
  · rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η, dagger_comp, ← hF,
      hK.2.2.1.2.2, h.2.2.1.2.2]
  · obtain ⟨X, v, hv⟩ := h.2.2.2 Y
    obtain ⟨W, w, hw⟩ := hK.2.2.2 X
    refine ⟨W, F.mapIso w ≪≫ v, ?_⟩
    change dagger (F.map w.hom ≫ v.hom) = v.inv ≫ F.map w.inv
    rw [dagger_comp, hv, ← hF, hw]

end Equivalence

/-! ### Fusion subcategories -/

section Subcategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- A fusion subcategory `P` of a C*-fusion category is a C*-fusion category for the dagger of
the ambient category, the inclusion is a unitary monoidal functor, and it is a unitary monoidal
equivalence exactly when `P` is the whole category. -/
theorem exists_isUnitaryMonoidalEquivalence_ι_iff (P : ObjectProperty C)
    [IsFusionSubcategory ℂ P] :
    ∃ (_ : IsFusion ℂ P.FullSubcategory) (_ : DaggerCategory P.FullSubcategory)
      (_ : IsCStarFusion P.FullSubcategory), IsUnitaryMonoidalFunctor P.ι ∧
        (IsUnitaryMonoidalEquivalence P.ι ↔ ∀ X, P X) := by
  obtain ⟨hF, d, hd, hU⟩ := IsFusionSubcategory.exists_isCStarFusion P
  have := IsFusionSubcategory.isThickMonoidal ℂ P
  refine ⟨hF, d, hd, hU, fun h X => ?_, fun h => ?_⟩
  · obtain ⟨Y, u, -⟩ := h.2.2.2 X
    exact P.prop_of_iso u Y.property
  · exact ⟨⟨(isTensorFunctor_ι P).additive, (isTensorFunctor_ι P).linear⟩,
      ⟨inferInstance, inferInstance⟩, hU,
      fun Y => ⟨⟨Y, h Y⟩, Iso.refl Y, DaggerCategory.dagger_id Y⟩⟩

end Subcategory

/-! ### Graded vector spaces -/

section VecG

open VecG groupCohomology

variable {H G : Type} [Group H] [Group G] {ωH : mulCocycles₃ H ℂˣ} {ωG : mulCocycles₃ G ℂˣ}

/-- For finite groups and a homomorphism `φ : H →* G` compatible with unitary 3-cocycles, change
of group from `Vec_H` to `Vec_G` is a unitary monoidal equivalence exactly when `φ` is
bijective. -/
theorem isUnitaryMonoidalEquivalence_pushforward_iff [Finite H] [Finite G]
    (φ : CocycleHom ωH ωG) :
    IsUnitaryMonoidalEquivalence (pushforward φ) ↔ Function.Bijective φ.toMonoidHom := by
  constructor
  · intro h
    refine ⟨Classical.byContradiction fun hφ => not_full_pushforward φ hφ h.2.1.1, fun g => ?_⟩
    obtain ⟨X, u, -⟩ := h.2.2.2 (single ℂ ωG g)
    exact deg_mem_range_of_iso_pushforward φ u PUnit.unit
  · intro hφ
    exact ⟨⟨(isTensorFunctor_pushforward φ).additive, (isTensorFunctor_pushforward φ).linear⟩,
      ⟨pushforward_full φ hφ.1, (isTensorFunctor_pushforward φ).faithful⟩,
      isUnitaryMonoidalFunctor_pushforward φ,
      fun X => exists_unitary_iso_pushforward φ X fun i => hφ.2 (X.deg i)⟩

/-- The identity functor of `Vec_G`, from the conjugate transpose to the adjoint for the inner
products rescaled by `dim X + 1`, is a tensor equivalence and not a unitary monoidal equivalence:
it does not commute with the daggers. -/
theorem not_isUnitaryMonoidalEquivalence_id_weighted (ω : mulCocycles₃ G ℂˣ) :
    ∀ d : DaggerCategory (VecG ℂ ω), d = weightedDaggerCategory ω →
      ¬ @IsUnitaryMonoidalEquivalence (VecG ℂ ω) _ _ _ _ instDaggerCategory (VecG ℂ ω) _ _ _ _
        d (𝟭 (VecG ℂ ω)) _ := by
  rintro _ rfl
  exact fun h => weightedAdjoint_unitDiag_ne (h.2.2.1.1 unitDiag).symm

/-- The identity functor of `Vec_G`, to carry the monoidal structure scaled by `t`. -/
def scaledId (ω : mulCocycles₃ G ℂˣ) (_t : ℂˣ) : VecG ℂ ω ⥤ VecG ℂ ω :=
  𝟭 (VecG ℂ ω)

/-- Multiplication by a nonzero complex number `t` on an object, as an isomorphism. -/
def smulIso (t : ℂˣ) (X : VecG ℂ ωG) : X ≅ X where
  hom := (t : ℂ) • 𝟙 X
  inv := ((t⁻¹ : ℂˣ) : ℂ) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The monoidal structure of the identity functor of `Vec_G` scaled by a nonzero complex
number `t`: the structure map `X ⊗ Y ⟶ X ⊗ Y` is `t` times the identity and the structure map
`𝟙 ⟶ 𝟙` is `t⁻¹` times the identity. -/
@[reducible]
def scaledIdMonoidal (ω : mulCocycles₃ G ℂˣ) (t : ℂˣ) : (scaledId ω t).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (smulIso t (𝟙_ (VecG ℂ ω))).symm
      μIso := fun X Y => smulIso t (X ⊗ Y)
      μIso_hom_natural_left := fun {X Y} f X' => by
        change f ▷ X' ≫ ((t : ℂ) • 𝟙 (Y ⊗ X')) = ((t : ℂ) • 𝟙 (X ⊗ X')) ≫ f ▷ X'
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun {X Y} X' f => by
        change X' ◁ f ≫ ((t : ℂ) • 𝟙 (X' ⊗ Y)) = ((t : ℂ) • 𝟙 (X' ⊗ X)) ≫ X' ◁ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      associativity := fun X Y Z => by
        change ((t : ℂ) • 𝟙 (X ⊗ Y)) ▷ Z ≫ ((t : ℂ) • 𝟙 ((X ⊗ Y) ⊗ Z)) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ ((t : ℂ) • 𝟙 (Y ⊗ Z)) ≫ ((t : ℂ) • 𝟙 (X ⊗ Y ⊗ Z))
        simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, Category.comp_id]
      left_unitality := fun X => by
        change (λ_ X).hom =
          (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ (VecG ℂ ω))) ▷ X ≫
            ((t : ℂ) • 𝟙 (𝟙_ (VecG ℂ ω) ⊗ X)) ≫ (λ_ X).hom
        rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
          Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, Category.id_comp,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      right_unitality := fun X => by
        change (ρ_ X).hom =
          X ◁ (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ (VecG ℂ ω))) ≫
            ((t : ℂ) • 𝟙 (X ⊗ 𝟙_ (VecG ℂ ω))) ≫ (ρ_ X).hom
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
          Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, Category.id_comp,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] }

attribute [local instance] scaledIdMonoidal

/-- The identity functor of `Vec_G` with the structure maps `X ⊗ Y ⟶ X ⊗ Y` equal to twice the
identity is a tensor functor, is full, commutes with the daggers, and every object is a value
of it; yet it is not a unitary monoidal equivalence: its structure maps are not unitary. -/
theorem not_isUnitaryMonoidalEquivalence_scaledId_two (ω : mulCocycles₃ G ℂˣ) :
    (∀ X Y : VecG ℂ ω, Functor.LaxMonoidal.μ (scaledId ω (Units.mk0 2 two_ne_zero)) X Y =
        (2 : ℂ) • 𝟙 (X ⊗ Y)) ∧
      IsTensorFunctor ℂ (scaledId ω (Units.mk0 2 two_ne_zero)) ∧
        (scaledId ω (Units.mk0 2 two_ne_zero)).Full ∧
          IsDaggerFunctor (scaledId ω (Units.mk0 2 two_ne_zero)) ∧
            ¬ IsUnitaryMonoidalEquivalence (scaledId ω (Units.mk0 2 two_ne_zero)) := by
  refine ⟨fun X Y => rfl, IsTensorFunctor.id ℂ _, inferInstanceAs (𝟭 (VecG ℂ ω)).Full,
    fun _ _ _ => rfl, fun h => ?_⟩
  have h1 : dagger ((((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ (VecG ℂ ω))) =
      ((Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) : ℂ) • 𝟙 (𝟙_ (VecG ℂ ω)) := h.2.2.1.2.2
  rw [DaggerCategory.dagger_smul, DaggerCategory.dagger_id] at h1
  have h2 := congrArg (fun f => mat f PUnit.unit PUnit.unit) h1
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0] at h2
  rw [mat_smul_apply, mat_smul_apply, mat_id_apply_self, map_inv₀, Complex.conj_ofNat] at h2
  norm_num at h2

end VecG

/-! ### Inverses -/

section Inverse

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {F : D ⥤ C} [F.Monoidal]

/-- Unitary monoidal equivalence is a symmetric relation: a unitary monoidal equivalence `F` of
`D` with `C`, where the dagger of `C` respects tensor products of morphisms, has an inverse `G`
with a monoidal structure that is itself a unitary monoidal equivalence, of `C` with `D`, and
the unit `𝟭 ≅ F ⋙ G` is a monoidal natural isomorphism. -/
theorem exists_isUnitaryMonoidalEquivalence_inverse
    (h : IsUnitaryMonoidalEquivalence F)
    (hC : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) :
    ∃ (G : C ⥤ D) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G ∧
      ∃ η : 𝟭 D ≅ F ⋙ G, NatTrans.IsMonoidal η.hom := by
  obtain ⟨G, hGm, hG, hη, -⟩ := h.exists_inverse hC
  exact ⟨G, hGm, hG, hη⟩

/-- Algebras are transported back: the inverse of a unitary monoidal equivalence `F` carries
the image under `F` of a monoid object `a` to a monoid object isomorphic to `a`. -/
theorem exists_isUnitaryMonoidalEquivalence_inverse_mapMon
    (h : IsUnitaryMonoidalEquivalence F)
    (hC : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) :
    ∃ (G : C ⥤ D) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G ∧
      ∀ a : Mon D, Nonempty (G.mapMon.obj (F.mapMon.obj a) ≅ a) := by
  obtain ⟨G, hGm, hG, -, ha⟩ := h.exists_inverse hC
  exact ⟨G, hGm, hG, ha⟩

/-- Two unitary monoidal equivalences out of one category: if `F` is a unitary monoidal
equivalence of `D` with `C` and `K` one of `D` with `E`, then `C` has a
unitary monoidal equivalence with `E` as well, which carries the image under `F` of a monoid
object `a` of `D` to a monoid object isomorphic to its image under `K`. -/
theorem exists_isUnitaryMonoidalEquivalence_of_inverse_comp {E : Type u₃} [Category.{v₃} E]
    [Preadditive E] [Linear ℂ E] [MonoidalCategory E] [DaggerCategory E]
    (h : IsUnitaryMonoidalEquivalence F)
    (hC : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    {K : D ⥤ E} [K.Monoidal] (hK : IsUnitaryMonoidalEquivalence K) :
    ∃ (G : C ⥤ E) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G ∧
      ∀ a : Mon D, Nonempty (G.mapMon.obj (F.mapMon.obj a) ≅ K.mapMon.obj a) :=
  h.exists_inverse_comp hC hK

end Inverse

section SignDouble

attribute [local instance] FdHilb.adjointDagger

/-- In the sign double of the Hilbert spaces, the inclusion of the Hilbert spaces with the sign
`1` is a linear unitary monoidal functor and an equivalence of categories, and is not a unitary
monoidal equivalence: the line with the sign `-1` is isomorphic, but not unitarily, to a value.
So outside C*-categories the objects must be reached by unitary isomorphisms. -/
theorem not_isUnitaryMonoidalEquivalence_incl_signed :
    (Signed.incl (C := FdHilb) fun _ => 1).IsEquivalence ∧
      IsUnitaryMonoidalFunctor (Signed.incl (C := FdHilb) fun _ => 1) ∧
        ¬ IsUnitaryMonoidalEquivalence (Signed.incl (C := FdHilb) fun _ => 1) := by
  refine ⟨inferInstance, ⟨fun X Y f => ?_, fun X Y => ?_, ?_⟩, ?_⟩
  · exact Signed.incl_map_dagger _ FdHilb.adjointDagger (fun {X Y} f => by simp) f
  · exact Signed.dagger_incl_μ (fun _ => 1) (fun _ _ _ => (one_mul 1).symm) X Y
  · exact Signed.dagger_incl_ε (fun _ => 1) rfl
  · intro h
    obtain ⟨X, u, hu⟩ := h.2.2.2 ((𝟙_ FdHilb, -1) : Signed FdHilb)
    have h0 := Signed.dagger_hom u.hom
    have h1 := (h0.symm.trans (congrArg InducedCategory.Hom.hom hu) :)
    let v : X ⟶ 𝟙_ FdHilb := u.hom.hom
    let w : 𝟙_ FdHilb ⟶ X := u.inv.hom
    have hwv : w ≫ v = 𝟙 _ :=
      show (u.inv ≫ u.hom).hom = _ by rw [u.inv_hom_id]; rfl
    have h2 : w = -dagger v := by
      change (((((1 : ℤˣ) * -1 : ℤˣ)) : ℤ) : ℂ) • dagger v = w at h1
      simpa using h1.symm
    have h3 : dagger v ≫ v = -𝟙 (𝟙_ FdHilb) := by
      rw [← hwv, h2, Preadditive.neg_comp, neg_neg]
    have h4 := congrArg (fun f : 𝟙_ FdHilb ⟶ 𝟙_ FdHilb => f (1 : ℂ)) h3
    change v (FdHilb.adjoint v (1 : ℂ)) = -(1 : ℂ) at h4
    have h5 := FdHilb.adjoint_inner_left v (FdHilb.adjoint v (1 : ℂ)) (1 : ℂ)
    rw [h4] at h5
    have h6 := inner_self_nonneg (𝕜 := ℂ) (x := FdHilb.adjoint v (1 : ℂ))
    rw [h5] at h6
    norm_num at h6

/-- An equivalence of categories that is a linear unitary monoidal functor need not be a unitary
monoidal equivalence. -/
theorem exists_isEquivalence_and_not_isUnitaryMonoidalEquivalence :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : DaggerCategory D) (C : Type 1) (_ : Category.{0} C)
      (_ : Preadditive C) (_ : Linear ℂ C) (_ : MonoidalCategory C) (_ : DaggerCategory C)
      (F : D ⥤ C) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
        IsUnitaryMonoidalFunctor F ∧ ¬ IsUnitaryMonoidalEquivalence F :=
  ⟨FdHilb, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Signed FdHilb, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Signed.incl (C := FdHilb) fun _ => 1, inferInstance, inferInstance, inferInstance,
    not_isUnitaryMonoidalEquivalence_incl_signed⟩

end SignDouble

end TensorCat.UnitaryEquivalenceSanity
