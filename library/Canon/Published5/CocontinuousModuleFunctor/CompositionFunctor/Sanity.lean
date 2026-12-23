/-
Tests for composition of module functors as a functor of one and of two variables.
-/
import Canon.Lemmas.Published5.FreeModuleFunctor
import Canon.Published5.CocontinuousModuleFunctor.CompositionFunctor

/-!
# Tests for `Canon.Published5.CocontinuousModuleFunctor.CompositionFunctor`

* Composition is linear and preserves small colimits in each variable.
* Composition with the identity functor does nothing.
* The left action of an object is composition with its right action: `d ⊙ₗ G` is the composite of
  `m ↦ m ⊙ᵣ d` with `G`, and `F ⊙ᵣ e` is the composite of `F` with `n ↦ n ⊙ᵣ e`.
* The isomorphisms that carry the actions through a composite have identities as components.
* Module functors out of a tensor category `C` are objects, and composition with `G` is `G`: the
  composite of `c ↦ c ⊙ₗ n` with `G` is `c ↦ c ⊙ₗ G n`.
-/

namespace Published5.CocontinuousModuleFunctor

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] {C D E E' : TensCat k}
  {M : BimodCatB C D} {N : BimodCatB C E} {P : BimodCatB C E'}

section Postcompose

/-- Composition with a fixed second factor is linear and preserves small colimits. -/
theorem isCocontinuousLinear_postcompose (M : BimodCatB C D) (G : CocontinuousModuleFunctor N P) :
    IsCocontinuousLinear k (postcompose M G).functor :=
  (isCocontinuousBilinear_compFunctor M N P).2 G

/-- Composition with the identity functor as second factor does nothing. -/
theorem nonempty_postcompose_id_iso (F : CocontinuousModuleFunctor M N) :
    Nonempty ((postcompose M (id N)).functor.obj F ≅ F) :=
  ⟨rightUnitor F⟩

/-- Composition with `n ↦ n ⊙ᵣ e` as second factor is the right action of `e`. -/
theorem postcompose_actionRight_obj (F : CocontinuousModuleFunctor M N) (e : E.carrier) :
    (postcompose M (actionRight N e)).functor.obj F = F ⊙ᵣ e :=
  rfl

/-- At `m` the isomorphism `(d ⊙ₗ F).comp G ≅ d ⊙ₗ F.comp G` is the identity of
`G (F (m ⊙ᵣ d))`. -/
theorem natTrans_postcompose_δₗ_app (d : D.carrier) (F : CocontinuousModuleFunctor M N)
    (G : CocontinuousModuleFunctor N P) (m : M.carrier) :
    (natTrans (δₗ (postcompose M G).functor d F)).app m =
      𝟙 (G.functor.obj (F.functor.obj (m ⊙ᵣ d))) :=
  natTrans_leftActionCompIso_hom_app F G d m

/-- On a tensor category the composite of `c ↦ c ⊙ₗ n` with `G` is `c ↦ c ⊙ₗ G n`. -/
theorem nonempty_postcompose_free_iso (n : N.carrier) (G : CocontinuousModuleFunctor N P) :
    Nonempty ((postcompose (BimodCatB.regular C) G).functor.obj (free n) ≅
      free (G.functor.obj n)) :=
  ⟨(evalUnitEquivalence P).functor.preimageIso
    (G.functor.mapIso (λₗ n) ≪≫ (λₗ (G.functor.obj n)).symm)⟩

end Postcompose

section Precompose

/-- Composition with a fixed first factor is linear and preserves small colimits. -/
theorem isCocontinuousLinear_precompose (P : BimodCatB C E') (F : CocontinuousModuleFunctor M N) :
    IsCocontinuousLinear k (precompose P F).functor :=
  (isCocontinuousBilinear_compFunctor M N P).1 F

/-- Composition with the identity functor as first factor does nothing. -/
theorem nonempty_precompose_id_iso (G : CocontinuousModuleFunctor N P) :
    Nonempty ((precompose P (id N)).functor.obj G ≅ G) :=
  ⟨leftUnitor G⟩

/-- Composition with `m ↦ m ⊙ᵣ d` as first factor is the left action of `d`. -/
theorem precompose_actionRight_obj (d : D.carrier) (G : CocontinuousModuleFunctor M P) :
    (precompose P (actionRight M d)).functor.obj G = d ⊙ₗ G :=
  rfl

/-- At `m` the isomorphism `F.comp (G ⊙ᵣ e') ≅ F.comp G ⊙ᵣ e'` is the identity of
`G (F m) ⊙ᵣ e'`. -/
theorem natTrans_precompose_δᵣ_app (F : CocontinuousModuleFunctor M N)
    (G : CocontinuousModuleFunctor N P) (e' : E'.carrier) (m : M.carrier) :
    (natTrans (δᵣ (precompose P F).functor G e')).app m =
      𝟙 (G.functor.obj (F.functor.obj m) ⊙ᵣ e') :=
  natTrans_compRightActionIso_hom_app F G e' m

/-- The composite of a module functor `F` with values in the tensor category `C` and the module
functor `c ↦ c ⊙ₗ p` sends `m` to `F m ⊙ₗ p`. -/
theorem precompose_obj_free_obj (F : CocontinuousModuleFunctor M (BimodCatB.regular C))
    (p : P.carrier) (m : M.carrier) :
    ((precompose P F).functor.obj (free p)).functor.obj m = (F.functor.obj m : C.carrier) ⊙ₗ p :=
  rfl

end Precompose

section Balanced

/-- Composition is linear and preserves small colimits in each variable. -/
theorem isCocontinuousBilinear_compBalancedFunctor (M : BimodCatB C D) (N : BimodCatB C E)
    (P : BimodCatB C E') : IsCocontinuousBilinear k (compBalancedFunctor M N P).functor :=
  isCocontinuousBilinear_compFunctor M N P

/-- Composition with the identity functor, as either factor, does nothing. -/
theorem nonempty_compBalancedFunctor_id_iso (F : CocontinuousModuleFunctor M N) :
    Nonempty (((compBalancedFunctor M M N).functor.obj (id M)).obj F ≅ F) ∧
      Nonempty (((compBalancedFunctor M N N).functor.obj F).obj (id N) ≅ F) :=
  ⟨⟨leftUnitor F⟩, ⟨rightUnitor F⟩⟩

/-- At `m` the balancing `(F ⊙ᵣ e).comp G ≅ F.comp (e ⊙ₗ G)` is the identity of `G (F m ⊙ᵣ e)`. -/
theorem natTrans_compBalancedFunctor_balancing_app (F : CocontinuousModuleFunctor M N)
    (e : E.carrier) (G : CocontinuousModuleFunctor N P) (m : M.carrier) :
    (natTrans ((compBalancedFunctor M N P).balancing F e G).hom).app m =
      𝟙 (G.functor.obj (F.functor.obj m ⊙ᵣ e)) :=
  natTrans_rightActionCompIso_hom_app F G e m

end Balanced

end Published5.CocontinuousModuleFunctor
