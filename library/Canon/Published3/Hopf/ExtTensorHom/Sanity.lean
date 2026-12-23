/-
Tests for extensions of tensor products and internal homs.
-/
import Canon.Published3.Hopf.ExtTensorHom

/-!
# Tests for extensions of tensor products and internal homs

* In degree zero both isomorphisms are given by the adjunction for homomorphisms.
* They are compatible with compositions of classes.
* If the trivial module is projective, then there are no extensions of positive degree.
-/

namespace Published3.ExtTensorHomSanity

universe u

open Bialgebra CategoryTheory Abelian Limits
open scoped ModuleCat

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- In degree zero the isomorphism is the adjunction for homomorphisms. -/
theorem extTensorHomEquiv_mk₀ (X M N : ModuleCat.{u} H) (φ : X ⟶ (moduleHom k M).obj N) :
    extTensorHomEquiv X M N 0 (Ext.mk₀ φ) =
      Ext.mk₀ (((tensorHomAdjunction k M).homEquiv X N).symm φ) := by
  rw [Adjunction.homEquiv_counit, ← Ext.mk₀_comp_mk₀, ← Ext.mapExactFunctor_mk₀]
  rfl

/-- The isomorphism is compatible with the composition with a class `a` of `Ext^p(X', X)`. -/
theorem extTensorHomEquiv_comp {X X' : ModuleCat.{u} H} (M N : ModuleCat.{u} H) {p n q : ℕ}
    (a : Ext X' X p) (y : Ext X ((moduleHom k M).obj N) n) (h : p + n = q) :
    extTensorHomEquiv X' M N q (a.comp y h) =
      (a.mapExactFunctor (tensorRightFunctor k M)).comp (extTensorHomEquiv X M N n y) h := by
  refine (congrArg (Ext.comp · _ (add_zero q)) (Ext.mapExactFunctor_comp _ a y h)).trans ?_
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ h

/-- The isomorphism is compatible with the composition with a class `b` of `Ext^p(N, N')`. -/
theorem extTensorHomEquiv_comp_mapExactFunctor (X M : ModuleCat.{u} H) {N N' : ModuleCat.{u} H}
    {n p q : ℕ} (y : Ext X ((moduleHom k M).obj N) n) (b : Ext N N' p) (h : n + p = q) :
    extTensorHomEquiv X M N' q (y.comp (b.mapExactFunctor (moduleHom k M)) h) =
      (extTensorHomEquiv X M N n y).comp b h := by
  have := comp_preservesFiniteLimits (moduleHom k M) (tensorRightFunctor k M)
  have := comp_preservesFiniteColimits (moduleHom k M) (tensorRightFunctor k M)
  have h1 := Ext.mapExactFunctor_natTrans (tensorHomAdjunction k M).counit b
  rw [Ext.mapExactFunctor_id] at h1
  refine (congrArg (Ext.comp · _ (add_zero q)) (Ext.mapExactFunctor_comp _ y _ h)).trans ?_
  rw [mapExactFunctor_comp_functor, Ext.comp_assoc_of_third_deg_zero]
  refine (congrArg (Ext.comp _ · h) h1).trans ?_
  exact (Ext.comp_assoc_of_second_deg_zero _ _ _ h).symm

/-- In degree zero an element `φ 1` of `Hom(M, N)` is regarded as a homomorphism. -/
theorem extHomEquiv_mk₀ (M N : ModuleCat.{u} H) (φ : trivialModule k H ⟶ (moduleHom k M).obj N)
    (g : M ⟶ N) (hg : ∀ m, moduleHomEquiv M N (φ ((trivialModuleEquiv k H).symm 1)) m = g m) :
    extHomEquiv M N 0 (Ext.mk₀ φ) = Ext.mk₀ g := by
  have h : (trivialTensorIso k M).inv ≫
      ((tensorHomAdjunction k M).homEquiv (trivialModule k H) N).symm φ = g :=
    ModuleCat.hom_ext (LinearMap.ext hg)
  rw [← h, ← Ext.mk₀_comp_mk₀, ← extTensorHomEquiv_mk₀]
  rfl

/-- The composition with a class `a` of `Ext^p(k, k)` becomes the composition with the class `a ⊗ M`
of `Ext^p(M, M)`. -/
theorem extHomEquiv_comp (M N : ModuleCat.{u} H) {p n q : ℕ}
    (a : Ext (trivialModule k H) (trivialModule k H) p)
    (y : Ext (trivialModule k H) ((moduleHom k M).obj N) n) (h : p + n = q) :
    extHomEquiv M N q (a.comp y h) =
      (ExtAlgebra.mapToComponent k (tensorRightFunctor k M) (trivialTensorIso k M) p a).comp
        (extHomEquiv M N n y) h := by
  have e {m : ℕ} (z : Ext (trivialModule k H) ((moduleHom k M).obj N) m) : extHomEquiv M N m z =
      (Ext.mk₀ (trivialTensorIso k M).inv).comp (extTensorHomEquiv _ M N m z) (zero_add m) := rfl
  rw [e, e, extTensorHomEquiv_comp, ExtAlgebra.mapToComponent_apply,
    Ext.comp_assoc _ _ _ (zero_add p) h (by lia), Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

/-- If the trivial module is projective, then there are no extensions of positive degree. -/
theorem subsingleton_ext [Projective (trivialModule k H)] (M N : ModuleCat.{u} H) (n : ℕ) :
    Subsingleton (Ext M N (n + 1)) :=
  have : Subsingleton (Ext (trivialModule k H) ((moduleHom k M).obj N) (n + 1)) :=
    subsingleton_of_forall_eq 0 fun e => e.eq_zero_of_projective
  (extHomEquiv (k := k) M N (n + 1)).symm.injective.subsingleton

end Published3.ExtTensorHomSanity
