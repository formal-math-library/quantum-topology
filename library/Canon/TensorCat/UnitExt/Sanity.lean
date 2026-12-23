import Canon.Algebra.Homology.ExtAlgebra.Sanity
import Canon.Lemmas.TensorCat.EndPairVec
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.ShearExtension
import Canon.Lemmas.TensorCat.TrivialRep
import Canon.Lemmas.TensorCat.UnitExtCentral
import Canon.TensorCat.UnitExt
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Tests for the action of the Ext algebra of the unit object

* In degree zero the action is `f ↦ f ⊗ id_X`, conjugated by the unit isomorphism.
* It keeps degrees, sends the class of an extension to the class of that extension tensored with
  `X`, and on the unit object itself fixes it.
* For the group of order two in characteristic two there is such a class that is not zero; for
  the infinite cyclic group over `ℚ` there is one that is not its own negative, so the action on
  classes of degree one has no sign.
* On the unit object the action is the identity in every degree; its image is graded-central, so
  the Ext algebra of the unit object is graded-commutative.
* For the group of order two over `ℚ` the unit object has no class of positive degree: in
  characteristic zero it has no self-extensions.
* For the endofunctors of pairs of vector spaces it is tensoring on the right, not on the left.
-/

noncomputable section

universe w t v u

open CategoryTheory MonoidalCategory Abelian

namespace TensorCat.UnitExtSanity

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [HasExt.{w} C] (X : C)

/-- In degree zero the action is tensoring with `X`. -/
theorem unitExtAction_of_mk₀ (f : 𝟙_ C ⟶ 𝟙_ C) :
    unitExtAction k X (ExtAlgebra.of 0 (Ext.mk₀ f)) =
      ExtAlgebra.of 0 (Ext.mk₀ ((λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := (preservesFiniteLimits_and_colimits_tensorRight k X).1
  have := (preservesFiniteLimits_and_colimits_tensorRight k X).2
  exact ExtAlgebraSanity.mapTo_of_mk₀ k (tensorRight X) (λ_ X) f

/-- The action keeps the degree. -/
theorem unitExtAction_mem_degree (n : ℕ) (f : Ext (𝟙_ C) (𝟙_ C) n) :
    ∃ g : Ext X X n, unitExtAction k X (ExtAlgebra.of n f) = ExtAlgebra.of n g := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := (preservesFiniteLimits_and_colimits_tensorRight k X).1
  have := (preservesFiniteLimits_and_colimits_tensorRight k X).2
  exact ExtAlgebraSanity.mapTo_mem_degree k (tensorRight X) (λ_ X) n f

/-- On the unit object the action fixes the class of every extension of it by itself. -/
theorem unitExtAction_unit_of_extClass {E : C} (i : 𝟙_ C ⟶ E) (p : E ⟶ 𝟙_ C) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact) :
    unitExtAction k (𝟙_ C) (ExtAlgebra.of 1 hS.extClass) = ExtAlgebra.of 1 hS.extClass := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := (preservesFiniteLimits_and_colimits_tensorRight k (𝟙_ C)).1
  have := (preservesFiniteLimits_and_colimits_tensorRight k (𝟙_ C)).2
  let ψ : (ShortComplex.mk i p w).map (tensorRight (𝟙_ C)) ⟶ ShortComplex.mk i p w :=
    { τ₁ := (ρ_ _).hom
      τ₂ := (ρ_ E).hom
      τ₃ := (ρ_ _).hom
      comm₁₂ := (rightUnitor_naturality i).symm
      comm₂₃ := (rightUnitor_naturality p).symm }
  have hψ : ((hS.map_of_exact (tensorRight (𝟙_ C))).extClass).comp
        (Ext.mk₀ (ρ_ (𝟙_ C)).hom) (add_zero 1) =
      (Ext.mk₀ (ρ_ (𝟙_ C)).hom).comp hS.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact _) hS ψ
  refine (ExtAlgebraSanity.mapTo_of_extClass k (tensorRight (𝟙_ C)) (λ_ (𝟙_ C)) i p w hS).trans ?_
  rw [unitors_equal, hψ]
  refine congrArg (ExtAlgebra.of 1) ?_
  rw [show (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv by rw [← unitors_inv_equal],
    Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

/-- On every object `X` the action sends the class of an extension `1 → E → 1` to the class of
the extension `X → E ⊗ X → X` got by tensoring it with `X` on the right. -/
theorem unitExtAction_of_extClass {E : C} (i : 𝟙_ C ⟶ E) (p : E ⟶ 𝟙_ C) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact)
    (w' : ((λ_ X).inv ≫ i ▷ X) ≫ p ▷ X ≫ (λ_ X).hom = 0)
    (hS' : (ShortComplex.mk ((λ_ X).inv ≫ i ▷ X) (p ▷ X ≫ (λ_ X).hom) w').ShortExact) :
    unitExtAction k X (ExtAlgebra.of 1 hS.extClass) = ExtAlgebra.of 1 hS'.extClass := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := (preservesFiniteLimits_and_colimits_tensorRight k X).1
  have := (preservesFiniteLimits_and_colimits_tensorRight k X).2
  let ψ : (ShortComplex.mk i p w).map (tensorRight X) ⟶
      ShortComplex.mk ((λ_ X).inv ≫ i ▷ X) (p ▷ X ≫ (λ_ X).hom) w' :=
    { τ₁ := (λ_ X).hom
      τ₂ := 𝟙 _
      τ₃ := (λ_ X).hom
      comm₁₂ := ((λ_ X).hom_inv_id_assoc (i ▷ X)).trans (Category.comp_id _).symm
      comm₂₃ := Category.id_comp _ }
  have hψ : ((hS.map_of_exact (tensorRight X)).extClass).comp (Ext.mk₀ (λ_ X).hom) (add_zero 1) =
      (Ext.mk₀ (λ_ X).hom).comp hS'.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact _) hS' ψ
  refine (ExtAlgebraSanity.mapTo_of_extClass k (tensorRight X) (λ_ X) i p w hS).trans ?_
  rw [hψ, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

/-- On the unit object the action is the identity, in every degree. -/
theorem unitExtAction_unit [EnoughProjectives C] :
    unitExtAction k (𝟙_ C) = AlgHom.id k (ExtAlgebra (𝟙_ C)) :=
  TensorCat.unitExtAction_unit k

/-- The classes `φ_X a` commute with all self-extensions of `X` up to the sign of the degrees,
and so the Ext algebra of the unit object is graded-commutative. -/
theorem unitExtAction_graded_central [EnoughProjectives C] {i j : ℕ}
    (a : Ext (𝟙_ C) (𝟙_ C) i) (v : Ext X X j) (b : Ext (𝟙_ C) (𝟙_ C) j) :
    unitExtAction k X (ExtAlgebra.of i a) * ExtAlgebra.of j v =
        (-1 : k) ^ (i * j) • (ExtAlgebra.of j v * unitExtAction k X (ExtAlgebra.of i a)) ∧
      ExtAlgebra.of i a * ExtAlgebra.of j b =
        (-1 : k) ^ (i * j) • (ExtAlgebra.of j b * ExtAlgebra.of i a) :=
  ⟨TensorCat.unitExtAction_mul_of k X a v, TensorCat.unit_of_mul_of_comm k a b⟩

open EndPair in
attribute [local instance] EndPair.isMultifusion in
/-- In the category of endofunctors of pairs of vector spaces the unit object has the
endomorphism `(1, 0)`. Tensored with the exchange `σ` on the right it is multiplication by
`(0, 1)` on `σ(ℂ × ℂ)`; on the left it would be `(1, 0)`. -/
theorem unitExtAction_endPair :
    letI : Abelian EndPair.Cat := IsLocallyFinite.toAbelian ℂ EndPair.Cat
    letI : HasExt.{1} EndPair.Cat := HasExt.standard _
    ∀ f : swap ⟶ swap,
      unitExtAction ℂ swap (ExtAlgebra.of 0 (Ext.mk₀ (mulEnd (1, 0)))) =
          ExtAlgebra.of 0 (Ext.mk₀ f) →
        (show (swap.toFunctor.obj (free : Pairs) : FGModuleCat.{0} (ℂ × ℂ)) ⟶
            swap.toFunctor.obj (free : Pairs) from
          (ModuleEnd.natTrans f).app (free : Pairs)).hom.hom ((1, 1) : ℂ × ℂ) = (0, 1) := by
  let : Abelian EndPair.Cat := IsLocallyFinite.toAbelian ℂ EndPair.Cat
  let : HasExt.{1} EndPair.Cat := HasExt.standard _
  intro f hf
  rw [unitExtAction_of_mk₀] at hf
  obtain rfl := (Ext.mk₀_bijective _ _).1 (ExtAlgebraSanity.of_injective 0 hf)
  simp only [ModuleEnd.natTrans_comp]
  change ((ModuleEnd.natTrans (mulEnd (1, 0))).app (swap.toFunctor.obj free) :
    (swap.toFunctor.obj free : FGModuleCat.{0} (ℂ × ℂ)) ⟶ _).hom.hom ((1, 1) : ℂ × ℂ) = (0, 1)
  refine (app_apply (mulEnd (1, 0)) _ _).trans ?_
  rw [value_mulEnd]
  change ((0 : ℂ) * 1, (1 : ℂ) * 1) = (0, 1)
  rw [mul_one, mul_one]

/-- For the group of order two in characteristic two some class of degree one of the unit object
is not zero and acts as a nonzero class. -/
theorem exists_degree_one_ne_zero :
    letI : HasExt.{1} (FDRep (ZMod 2) (Multiplicative (ZMod 2))) := HasExt.standard _
    ∃ x : Ext (𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))) (𝟙_ _) 1,
      ExtAlgebra.of 1 x ≠ 0 ∧
        unitExtAction (ZMod 2) (𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2))))
          (ExtAlgebra.of 1 x) ≠ 0 := by
  let : HasExt.{1} (FDRep (ZMod 2) (Multiplicative (ZMod 2))) := HasExt.standard _
  let T := 𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))
  let P := swapPlane (ZMod 2)
  have hfix : ∀ g : Multiplicative (ZMod 2), P.ρ g ((1, 1) : ZMod 2 × ZMod 2) =
      ((1, 1) : ZMod 2 × ZMod 2) := fun g => by
    rcases cyclicTwo_eq_one_or g with rfl | rfl
    · exact LinearMap.congr_fun (map_one P.ρ) _
    · exact swapRep_generator (ZMod 2) (1, 1)
  let i : T ⟶ P := fdRepUnitHom P ((1, 1) : ZMod 2 × ZMod 2) hfix
  let p : P ⟶ T := swapOrbitHom T (1 : ZMod 2)
  have hp : ∀ a : ZMod 2 × ZMod 2, p.hom.hom.hom a = (a.1 + a.2 : ZMod 2) := fun a =>
    (swapOrbitHom_apply T (1 : ZMod 2) a).trans
      (congrArg₂ (· + ·) (mul_one a.1) (mul_one a.2))
  have hi : ∀ c : ZMod 2, i.hom.hom.hom c = ((c, c) : ZMod 2 × ZMod 2) := fun c => by
    show c • ((1, 1) : ZMod 2 × ZMod 2) = _
    simp
  have w : i ≫ p = 0 := Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun (c : ZMod 2) =>
    ((congrArg _ (hi c)).trans (hp _)).trans (CharTwo.add_self_eq_zero c)))
  let F := Action.forget (FGModuleCat.{0} (ZMod 2)) (Multiplicative (ZMod 2)) ⋙
    forget₂ (FGModuleCat.{0} (ZMod 2)) (ModuleCat.{0} (ZMod 2))
  have : Limits.PreservesFiniteLimits F := Limits.comp_preservesFiniteLimits _ _
  have : Limits.PreservesFiniteColimits F := Limits.comp_preservesFiniteColimits _ _
  have hS : (ShortComplex.mk i p w).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · refine ((ShortComplex.mk i p w).exact_map_iff_of_faithful F).1
        ((ShortComplex.moduleCat_exact_iff _).2 fun (a : ZMod 2 × ZMod 2) ha => ?_)
      refine ⟨(a.1 : ZMod 2), (hi a.1).trans ?_⟩
      have h := (hp a).symm.trans ha
      exact Prod.ext rfl ((CharTwo.add_eq_zero).1 h)
    · refine F.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2
        fun (a b : ZMod 2) h => ?_)
      exact congrArg Prod.fst ((hi a).symm.trans (h.trans (hi b)))
    · refine F.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 fun (c : ZMod 2) => ?_)
      exact ⟨((c, 0) : ZMod 2 × ZMod 2), (hp _).trans (add_zero c)⟩
  have hne : hS.extClass ≠ 0 := by
    intro h
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (X := T) hS
      (Ext.mk₀ (𝟙 T) : Ext.{1} T T 0) (zero_add 1) (by rw [h]; simp)
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    let z : ZMod 2 × ZMod 2 := s.hom.hom.hom (1 : ZMod 2)
    have hz : P.ρ (Multiplicative.ofAdd 1) z = z :=
      (fdRep_hom_comm_apply s (Multiplicative.ofAdd 1) (1 : ZMod 2)).symm
    have h1 : z.1 + z.2 = 1 := (hp z).symm.trans
      (LinearMap.congr_fun (congrArg (fun f : T ⟶ T => f.hom.hom.hom)
        ((Ext.mk₀_bijective _ _).1 hy)) (1 : ZMod 2))
    have h2 : z.2 = z.1 := congrArg Prod.fst ((swapRep_generator (ZMod 2) z).symm.trans hz)
    rw [h2, CharTwo.add_self_eq_zero] at h1
    exact zero_ne_one h1
  refine ⟨hS.extClass, fun h => hne (ExtAlgebraSanity.of_injective 1 (h.trans (map_zero _).symm)),
    fun h => hne ?_⟩
  rw [unitExtAction_unit_of_extClass] at h
  exact ExtAlgebraSanity.of_injective 1 (h.trans (map_zero _).symm)

/-- For the group of order two over `ℚ` the unit object is projective, by averaging, so all its
classes of positive degree vanish: `Ext^1(1, 1) = 0` in characteristic zero. -/
theorem eq_zero_of_cyclicTwo_rat :
    letI : HasExt.{1} (FDRep ℚ (Multiplicative (ZMod 2))) := HasExt.standard _
    ∀ (n : ℕ) (x : Ext (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) (𝟙_ _) (n + 1)), x = 0 := by
  let : HasExt.{1} (FDRep ℚ (Multiplicative (ZMod 2))) := HasExt.standard _
  let F := Action.forget (FGModuleCat.{0} ℚ) (Multiplicative (ZMod 2)) ⋙
    forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have : Limits.PreservesFiniteLimits F := Limits.comp_preservesFiniteLimits _ _
  have : Limits.PreservesFiniteColimits F := Limits.comp_preservesFiniteColimits _ _
  have : Projective (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) := by
    refine ⟨fun {E X} f e _ => ?_⟩
    obtain ⟨v, hv'⟩ : ∃ v : E, e.hom.hom.hom v = f.hom.hom.hom (1 : ℚ) :=
      (ModuleCat.epi_iff_surjective (F.map e)).1 inferInstance (f.hom.hom.hom (1 : ℚ))
    let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have hgg : ∀ y : E, E.ρ g (E.ρ g y) = y := fun y => by
      rw [← Module.End.mul_apply, ← map_mul, show g * g = 1 from by decide, map_one,
        Module.End.one_apply]
    let u : E := (2⁻¹ : ℚ) • (v + E.ρ g v)
    have hu : ∀ h, E.ρ h u = u := fun h => by
      rcases cyclicTwo_eq_one_or h with rfl | rfl
      · rw [map_one, Module.End.one_apply]
      · rw [map_smul, map_add, hgg, add_comm]
    refine ⟨fdRepUnitHom E u hu, Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_))⟩
    have hfix : X.ρ g (f.hom.hom.hom (1 : ℚ)) = f.hom.hom.hom (1 : ℚ) :=
      (fdRep_hom_comm_apply f g (1 : ℚ)).symm
    show e.hom.hom.hom ((fdRepUnitHom E u hu).hom.hom.hom (1 : ℚ)) = f.hom.hom.hom (1 : ℚ)
    rw [fdRepUnitHom_apply_one, map_smul, map_add, fdRep_hom_comm_apply e g v, hv', hfix,
      ← two_smul ℚ, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℚ), one_smul]
  exact fun n x => x.eq_zero_of_projective

/-- For the infinite cyclic group over `ℚ` the action on the unit object fixes the class of some
extension, which is not its own negative: the action has no sign in odd degrees. -/
theorem exists_extension_fixed :
    letI : HasExt.{1} (FDRep ℚ (Multiplicative ℤ)) := HasExt.standard _
    ∃ (E : FDRep ℚ (Multiplicative ℤ)) (i : 𝟙_ (FDRep ℚ (Multiplicative ℤ)) ⟶ E)
      (p : E ⟶ 𝟙_ (FDRep ℚ (Multiplicative ℤ))) (w : i ≫ p = 0)
      (hS : (ShortComplex.mk i p w).ShortExact),
      ExtAlgebra.of 1 hS.extClass + ExtAlgebra.of 1 hS.extClass ≠ 0 ∧
        unitExtAction ℚ (𝟙_ (FDRep ℚ (Multiplicative ℤ))) (ExtAlgebra.of 1 hS.extClass) =
          ExtAlgebra.of 1 hS.extClass := by
  let : HasExt.{1} (FDRep ℚ (Multiplicative ℤ)) := HasExt.standard _
  obtain ⟨i, p, w, hS, hne⟩ := exists_shear_extension ℚ
  refine ⟨_, i, p, w, hS, fun h => hne ?_, unitExtAction_unit_of_extClass ℚ i p w hS⟩
  rw [← two_smul ℚ, smul_eq_zero_iff_right two_ne_zero] at h
  exact ExtAlgebraSanity.of_injective 1 (h.trans (map_zero _).symm)

end TensorCat.UnitExtSanity

end
