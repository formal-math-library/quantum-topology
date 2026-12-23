import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrix
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Extension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Semisimplification
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# The quotient of tilting modules as a fusion category

Tilting modules have finite direct sums, so once a finite family splits their quotient by
negligible morphisms the quotient is abelian, and it is a fusion category, the pivotal structure
turning right duals into left duals. Its dimension is the sum of the squares of the dimensions of
the family.

## Main statements

* `Canon.LusztigSpecialisation.tiltingModules_hasFiniteBiproducts`
* `Canon.LusztigSpecialisation.exists_isFusionCategory_tiltingQuotient`
* `Canon.IsSplittingFamily.sphericalDim_eq`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

/-- The dimension of a spherical category split by a finite family of pairwise orthogonal objects
is the sum of the squares of their dimensions. -/
theorem IsSplittingFamily.sphericalDim_eq {k : Type} [Field k] {Q : Type u} [Category.{v} Q]
    [Preadditive Q] [Linear k Q] [MonoidalCategory Q] [HasScalarEnd_o k (𝟙_ Q)]
    [RightRigidCategory Q] [PivotalCategory Q] [IsSpherical Q] [Finite (SimpleClass Q)]
    {ι : Type} [Fintype ι] {s : ι → Q} (h : IsSplittingFamily k s) :
    sphericalDim k Q = ∑ a, qdim k (s a) ^ 2 := by
  have hs := fun a => h.simple a
  let f : ι → SimpleClass Q := fun a => @SimpleClass.mk Q _ _ (s a) (hs a)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · by_contra hne
      have := hs a
      have := hs b
      obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 hab
      exact h.id_ne_zero a (by rw [← e.hom_inv_id, h.eq_zero a b hne e.hom, zero_comp])
    · obtain ⟨X, hX, rfl⟩ := c.mk_surjective
      obtain ⟨a, ⟨e⟩⟩ := h.exists_iso_of_simple X
      have := hs a
      exact ⟨a, SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩
  refine ((Finset.sum_congr rfl fun a _ => ?_).trans
    (hf.sum_comp fun c => qdim k c.rep ^ 2)).symm
  have := hs a
  obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 (SimpleClass.mk_rep (f a))
  rw [qdim_congr (k := k) e]

namespace LusztigSpecialisation

universe w

variable {I : Type} {D : CartanDatum I} {k : Type w} [Field k] [CharZero k] {ζ : kˣ}

/-- Two tilting modules have a direct sum. -/
theorem exists_tiltingBiproduct (A B : (tiltingModules D ζ).FullSubcategory) :
    ∃ (W : (tiltingModules D ζ).FullSubcategory) (inl : A ⟶ W) (inr : B ⟶ W) (fst : W ⟶ A)
      (snd : W ⟶ B), inl ≫ fst = 𝟙 A ∧ inr ≫ snd = 𝟙 B ∧ inl ≫ snd = 0 ∧ inr ≫ fst = 0 ∧
        fst ≫ inl + snd ≫ inr = 𝟙 W := by
  let Y : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) (A.obj × B.obj)
  let inl : A.obj ⟶ Y :=
    ⟨FGModuleCat.ofHom (LinearMap.inl k A.obj B.obj), fun a => LinearMap.ext fun x =>
      show ((a • x, (0 : B.obj)) : A.obj × B.obj) = a • (x, (0 : B.obj)) by
        rw [Prod.smul_mk, smul_zero]⟩
  let inr : B.obj ⟶ Y :=
    ⟨FGModuleCat.ofHom (LinearMap.inr k A.obj B.obj), fun a => LinearMap.ext fun x =>
      show (((0 : A.obj), a • x) : A.obj × B.obj) = a • ((0 : A.obj), x) by
        rw [Prod.smul_mk, smul_zero]⟩
  let fst : Y ⟶ A.obj :=
    ⟨FGModuleCat.ofHom (LinearMap.fst k A.obj B.obj), fun _ => LinearMap.ext fun _ => rfl⟩
  let snd : Y ⟶ B.obj :=
    ⟨FGModuleCat.ofHom (LinearMap.snd k A.obj B.obj), fun _ => LinearMap.ext fun _ => rfl⟩
  have hY : tiltingModules D ζ Y := ⟨A.property.1.prod B.property.1, A.property.2.prod B.property.2⟩
  refine ⟨⟨Y, hY⟩, ObjectProperty.homMk inl, ObjectProperty.homMk inr, ObjectProperty.homMk fst,
    ObjectProperty.homMk snd, rfl, rfl, rfl, rfl, ?_⟩
  exact ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext fun ⟨x, y⟩ => show (((x : A.obj), (0 : B.obj)) : A.obj × B.obj) +
      ((0 : A.obj), y) = (x, y) by simp)))

/-- The category of tilting modules has finite direct sums. -/
theorem tiltingModules_hasFiniteBiproducts :
    HasFiniteBiproducts (tiltingModules D ζ).FullSubcategory := by
  have : HasBinaryBiproducts (tiltingModules D ζ).FullSubcategory := ⟨fun A B => by
    obtain ⟨W, inl, inr, fst, snd, h₁, h₂, h₃, h₄, htot⟩ := exists_tiltingBiproduct A B
    let b : BinaryBicone A B :=
      { pt := W
        fst := fst
        snd := snd
        inl := inl
        inr := inr
        inl_fst := h₁
        inl_snd := h₃
        inr_fst := h₄
        inr_snd := h₂ }
    exact HasBinaryBiproduct.mk ⟨b, isBinaryBilimitOfTotal b htot⟩⟩
  have hZ : tiltingModules D ζ (FinDimModule.of k (LusztigSpecialisation D ζ) PUnit) := by
    have : ∀ S T : Submodule (LusztigSpecialisation D ζ) PUnit.{w + 1}, S = T :=
      fun _ _ => Subsingleton.elim _ _
    exact ⟨Submodule.eq_top_iff'.2 fun x => by
        rw [Subsingleton.elim (α := PUnit) x 0]; exact zero_mem _,
      ⟨0, fun _ => ⊥, rfl, this _ _, fun j => j.elim0⟩,
      ⟨0, fun _ => ⊥, rfl, this _ _, fun j => j.elim0⟩⟩
  let Z : (tiltingModules D ζ).FullSubcategory := ⟨_, hZ⟩
  have : HasZeroObject (tiltingModules D ζ).FullSubcategory :=
    ⟨⟨Z, (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (FinDimModule.hom_ext
      (FGModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _))))⟩⟩
  have : HasFiniteProducts (tiltingModules D ζ).FullSubcategory :=
    hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end LusztigSpecialisation

namespace LusztigSpecialisation

variable {I : Type} {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ : kˣ}

/-- If a finite family splits the quotient of tilting modules by negligible morphisms, the quotient
is a fusion category. -/
theorem exists_isFusionCategory_tiltingQuotient (hD : D.IsFiniteType)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)] :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    haveI := tiltingModules_isAdditiveSpherical (k := k) (ζ := ζ) hD
    ∀ {ι : Type} [Fintype ι] (J : ι → (tiltingModules D ζ).FullSubcategory),
    IsSplittingFamily k
      (fun a => (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (J a)) →
    ∃ (_ : IsNormalMonoCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : IsNormalEpiCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasFiniteProducts (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasKernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasCokernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (L : LeftRigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)),
      letI : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
      letI : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := { L with }
      IsFusionCategory k (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  have hC := tiltingModules_isAdditiveSpherical (k := k) (ζ := ζ) hD
  intro ι _ J hs
  have := tiltingModules_hasFiniteBiproducts (D := D) (ζ := ζ)
  have := NegligibleQuotient.hasFiniteBiproducts (C := (tiltingModules D ζ).FullSubcategory)
  obtain ⟨hK, hCK, hM, hE⟩ := hs.abelian_exists
  have := IsAdditiveSpherical.toIsSpherical (k := k) (C := (tiltingModules D ζ).FullSubcategory)
  let L : LeftRigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
    { leftDual := fun X => { leftDual := Xᘁ, exact := exactPairingDualSelf X } }
  refine ⟨hM, hE, inferInstance, hK, hCK, L, ?_⟩
  let : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
  let : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := { L with }
  have : IsAdditiveSpherical k (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
    NegligibleQuotient.isAdditiveSpherical
  exact hs.isFusionCategory

end LusztigSpecialisation

end Canon

end
