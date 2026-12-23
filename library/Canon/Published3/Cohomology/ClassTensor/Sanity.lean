/-
Tests for the tensor product of a cohomology class and a module.
-/
import Canon.Published3.Cohomology.ClassTensor
import Canon.RingTheory.Bialgebra.ExtAlgebra.Sanity

/-!
# Tests for `Published3.classTensor`

* In degree zero a map `f : k → N` gives the map `v ↦ f 1 ⊗ v`.
* The class of an extension `N → E → k` gives the class of `N ⊗ V → E ⊗ V → V`.
* The map is compatible with products of classes and gives back the action of `Ext^•(k, k)` on the
  self-extensions of `V`.
* It kills the classes of positive degree when `V` is projective.
* A skew primitive element shows on which side `V` is tensored.
-/

noncomputable section

universe u

open CategoryTheory Abelian Bialgebra Bialgebra.ExtAlgebraSanity
open scoped ModuleCat TensorProduct

namespace Published3
namespace ClassTensorSanity

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H] (V : ModuleCat.{u} H)
  {N N' : ModuleCat.{u} H}

/-- In degree zero: the image of `f : k → N` is the map `v ↦ f 1 ⊗ v`. -/
theorem classTensor_mk₀ (f : trivialModule k H ⟶ N) :
    ∃ g : V ⟶ (tensorRightFunctor k V).obj N, classTensor V N 0 (Ext.mk₀ f) = Ext.mk₀ g ∧
      ∀ v : V, g.hom v = (show TensorCarrier k N V from
        f.hom ((trivialModuleEquiv k H).symm 1) ⊗ₜ[k] v) := by
  refine ⟨(trivialTensorIso k V).inv ≫ (tensorRightFunctor k V).map f, ?_, fun v => ?_⟩
  · show (Ext.mk₀ _).comp ((Ext.mk₀ f).mapExactFunctor _) (zero_add 0) = _
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  · show rTensorHom (k := k) f V ((trivialTensorEquiv (k := k) V).symm v) = _
    simp [trivialTensorEquiv]

/-- The map sends a product of classes to the product. -/
theorem classTensor_comp {a b c : ℕ} (x : Ext (trivialModule k H) N a) (y : Ext N N' b)
    (h : a + b = c) :
    classTensor V N' c (x.comp y h) =
      (classTensor V N a x).comp (y.mapExactFunctor (tensorRightFunctor k V)) h := by
  show (Ext.mk₀ _).comp ((x.comp y h).mapExactFunctor _) (zero_add c) =
    ((Ext.mk₀ _).comp _ (zero_add a)).comp _ _
  rw [Ext.mapExactFunctor_comp, Ext.comp_assoc]
  omega

/-- The class of an extension `0 → N → E → k → 0` is sent to the class of the extension
`0 → N ⊗ V → E ⊗ V → V → 0`. -/
theorem classTensor_extClass {E : ModuleCat.{u} H} (i : N ⟶ E) (p : E ⟶ trivialModule k H)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact)
    (w' : (tensorRightFunctor k V).map i ≫ (tensorRightFunctor k V).map p ≫
      (trivialTensorIso k V).hom = 0)
    (hS' : (ShortComplex.mk ((tensorRightFunctor k V).map i)
      ((tensorRightFunctor k V).map p ≫ (trivialTensorIso k V).hom) w').ShortExact) :
    classTensor V N 1 hS.extClass = hS'.extClass := by
  let F := tensorRightFunctor k V
  let e := trivialTensorIso k V
  let ψ : (ShortComplex.mk i p w).map F ⟶ ShortComplex.mk (F.map i) (F.map p ≫ e.hom) w' :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := e.hom }
  have hψ : (hS.map_of_exact F).extClass = (Ext.mk₀ e.hom).comp hS'.extClass (zero_add 1) :=
    (Ext.comp_mk₀_id _).symm.trans
      (ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F) hS' ψ)
  show (Ext.mk₀ e.inv).comp (hS.extClass.mapExactFunctor F) (zero_add 1) = _
  rw [Ext.mapExactFunctor_extClass, hψ, Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]

/-- For a class of `Ext^n(k, k)` the map gives the action on the self-extensions of `V`. -/
theorem extAction_eq {n : ℕ} (x : Ext (trivialModule k H) (trivialModule k H) n) :
    extAction V (ExtAlgebra.of n x) = ExtAlgebra.of n ((classTensor V (trivialModule k H) n x).comp
      (Ext.mk₀ (trivialTensorIso k V).hom) (add_zero n)) := by
  rw [extAction_of]
  exact congrArg _ (Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)).symm

/-- If `V` is projective, the classes of positive degree are sent to zero. -/
theorem classTensor_eq_zero_of_projective [Projective V] {n : ℕ}
    (x : Ext (trivialModule k H) N (n + 1)) : classTensor V N (n + 1) x = 0 :=
  Ext.eq_zero_of_projective _

section SkewPrimitive

attribute [local instance] skewBialgebra

/-- **Value.** Over `ℚ[g, x]` with `Δ x = x ⊗ 1 + g ⊗ x`, a class of degree one stays nonzero on the
line where `g` and `x` are zero; it would vanish if `V` were the left factor. -/
theorem exists_classTensor_ne_zero :
    ∃ x : Ext (trivialModule ℚ SkewCoordinate) (trivialModule ℚ SkewCoordinate) 1,
      classTensor killingChar.augmentationModule (trivialModule ℚ SkewCoordinate) 1 x ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_extAction_killingChar_ne_zero
  refine ⟨x, fun h => hx ?_⟩
  rw [extAction_eq, h, Ext.zero_comp, map_zero]

end SkewPrimitive

/-- **Value.**  For `H = ℚ` the identity of the line is sent to the isomorphism `ℚ ≅ ℚ ⊗ ℚ`. -/
theorem classTensor_id :
    classTensor (trivialModule ℚ ℚ) (trivialModule ℚ ℚ) 0 (Ext.mk₀ (𝟙 (trivialModule ℚ ℚ))) =
      Ext.mk₀ (trivialTensorIso ℚ (trivialModule ℚ ℚ)).inv := by
  show (Ext.mk₀ _).comp ((Ext.mk₀ _).mapExactFunctor _) (zero_add 0) = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, CategoryTheory.Functor.map_id, Category.comp_id]

end ClassTensorSanity
end Published3

end
