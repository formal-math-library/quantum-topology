/-
Tests for composition of module functors as a balanced functor.
-/
import Canon.Lemmas.Published5.FreeModuleFunctor
import Canon.Published5.CocontinuousModuleFunctor.Composition

/-!
# Tests for `Canon.Published5.CocontinuousModuleFunctor.Composition`

* Composition is linear and preserves small colimits in each variable.
* The balancing is that of `compBalancedFunctor`, and the isomorphisms that carry the outer actions
  through a composite have identities as components.
* The identity functor is a unit for composition on both sides.
* For module functors into a tensor category `C` composition is the left action: the composite of
  `F` with `c ↦ c ⊙ₗ p` is `m ↦ F m ⊙ₗ p`.
* For module functors out of a tensor category `C` composition is evaluation: the composite of
  `c ↦ c ⊙ₗ n` with `G` is `c ↦ c ⊙ₗ G n`. On `Fun_C(C, C)`, which is equivalent to `C`, it is the
  tensor product.
-/

namespace Published5.CocontinuousModuleFunctor

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] {C D E E' : TensCat k}
  {M : BimodCatB C D} {N : BimodCatB C E} {P : BimodCatB C E'}

/-- Composition is linear and preserves small colimits in each variable. -/
theorem isCocontinuousBilinear_compBalanced (M : BimodCatB C D) (N : BimodCatB C E)
    (P : BimodCatB C E') : IsCocontinuousBilinear k (compBalanced M N P).1.functor :=
  isCocontinuousBilinear_compFunctor M N P

/-- As a balanced functor composition is `compBalancedFunctor`. -/
theorem compBalanced_fst (M : BimodCatB C D) (N : BimodCatB C E) (P : BimodCatB C E') :
    (compBalanced M N P).1 = compBalancedFunctor M N P :=
  rfl

/-- At `m` the isomorphisms that carry the outer actions through a composite are identities. -/
theorem natTrans_compBalanced_δₗ_δᵣ_app (d : D.carrier) (F : CocontinuousModuleFunctor M N)
    (G : CocontinuousModuleFunctor N P) (e' : E'.carrier) (m : M.carrier) :
    (natTrans (((compBalanced M N P).2.1.1 G).δₗ d F)).app m =
        𝟙 (G.functor.obj (F.functor.obj (m ⊙ᵣ d))) ∧
      (natTrans (((compBalanced M N P).2.1.2 F).δᵣ G e')).app m =
        𝟙 (G.functor.obj (F.functor.obj m) ⊙ᵣ e') :=
  ⟨natTrans_leftActionCompIso_hom_app F G d m, natTrans_compRightActionIso_hom_app F G e' m⟩

/-- Composition with the identity functor does nothing. -/
theorem nonempty_compBalanced_id_iso (F : CocontinuousModuleFunctor M N) :
    Nonempty (((compBalanced M M N).1.functor.obj (id M)).obj F ≅ F) ∧
      Nonempty (((compBalanced M N N).1.functor.obj F).obj (id N) ≅ F) :=
  ⟨⟨leftUnitor F⟩, ⟨rightUnitor F⟩⟩

/-- The composite of a module functor `F` with values in the tensor category `C` and the module
functor `c ↦ c ⊙ₗ p` sends `m` to `F m ⊙ₗ p`. -/
theorem compBalanced_obj_free_obj (F : CocontinuousModuleFunctor M (BimodCatB.regular C))
    (p : P.carrier) (m : M.carrier) :
    (((compBalanced M (BimodCatB.regular C) P).1.functor.obj F).obj (free p)).functor.obj m =
      (F.functor.obj m : C.carrier) ⊙ₗ p :=
  rfl

/-- The composite of the module functor `c ↦ c ⊙ₗ n` on a tensor category with a module functor `G`
is the module functor `c ↦ c ⊙ₗ G n`. -/
theorem nonempty_compBalanced_free_iso (n : N.carrier) (G : CocontinuousModuleFunctor N P) :
    Nonempty (((compBalanced (BimodCatB.regular C) N P).1.functor.obj (free n)).obj G ≅
      free (G.functor.obj n)) :=
  ⟨(evalUnitEquivalence P).functor.preimageIso
    (G.functor.mapIso (λₗ n) ≪≫ (λₗ (G.functor.obj n)).symm)⟩

/-- On the module endofunctors of a tensor category composition is the tensor product. -/
theorem nonempty_compBalanced_free_free_iso (x y : C.carrier) :
    Nonempty (((compBalanced (BimodCatB.regular C) (BimodCatB.regular C)
      (BimodCatB.regular C)).1.functor.obj (free x)).obj (free y) ≅ free (x ⊗ y : C.carrier)) :=
  nonempty_compBalanced_free_iso (N := BimodCatB.regular C) (P := BimodCatB.regular C) x
    (free (N := BimodCatB.regular C) y)

end Published5.CocontinuousModuleFunctor
