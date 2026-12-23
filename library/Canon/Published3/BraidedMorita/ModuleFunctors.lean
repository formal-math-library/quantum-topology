/-
The centered bimodule category of module functors between two centered bimodule categories
over a central algebra.
-/
import Canon.PrTensor.Centered
import Canon.Published3.ModuleCategory.CocontinuousModuleFunctor

/-!
# Centered bimodules of module functors

Let `C`, `D` and `E` be central algebras over the same pair of braided tensor categories, `M`
a centered `C`–`D`-bimodule category and `N` a centered `C`–`E`-bimodule category. The
cocontinuous `C`-module functors `φ : M ⥤ N` form the centered `D`–`E`-bimodule category
`Hom_C (M, N)`: `D` acts by `(d ⊙ₗ φ) m = φ (m ⊙ᵣ d)` and `E` by `(φ ⊙ᵣ e) m = φ m ⊙ᵣ e`.

* `Published3.ModuleFunctorPresentation M N P`: a presentation of the centered bimodule
  category `P` as `Hom_C (M, N)`, through the evaluation `(m, φ) ↦ φ m`.

For `N` the central algebra `C` itself, `P` is the left dual of `M`; for `N = M` it is the
category of `C`-module endofunctors of `M`.
-/

namespace Published3

open CategoryTheory MonoidalCategory PrTensor

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

/-- For a balanced functor `(m, φ) ↦ φ m` from `M × P` to `N` that commutes with the outer actions
and is cocontinuous and linear in each variable, the functor from `P` to the category of
cocontinuous `C`-module functors that takes `φ` to `m ↦ φ m`. -/
def CocontinuousModuleFunctor.ofBalanced {k : Type u} [Field k] {C D E : Type (u + 1)}
    [Category.{u} C] [MonoidalCategory C] [Category.{u} D] [MonoidalCategory D] [Category.{u} E]
    [MonoidalCategory E] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M]
    {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
    [MonoidalRightAction E N] [TensorCat.BimoduleCategory C E N]
    {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalLeftAction D P]
    [MonoidalRightAction E P] [TensorCat.BimoduleCategory D E P]
    (ev : TensorCat.BalancedFunctor k D M P N) (s : ev.BimoduleStructure C E)
    (h : IsCocontinuousBilinear k ev.functor) : P ⥤ CocontinuousModuleFunctor k C M N where
  obj φ := ⟨@ModuleFunctor.mk _ _ _ _ _ _ _ _ _ (ev.functor.flip.obj φ) (s.1.1 φ), h.2 φ⟩
  map f := ObjectProperty.homMk ⟨ev.functor.flip.map f, fun c m => s.2.1 c m f⟩
  map_id φ := by
    ext m
    simp
  map_comp f g := by
    ext m
    simp

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

/-- A presentation of the centered `D`–`E`-bimodule category `P` as the category
`Hom_C (M, N)` of cocontinuous `C`-module functors from `M` to `N`, where `M` is a centered
`C`–`D`-bimodule category and `N` a centered `C`–`E`-bimodule category: an equivalence of `P`
with `Hom_C (M, N)`, given by the evaluation `(m, φ) ↦ φ m` from `M × P` to `N`. The structure of
`Hom_C (M, N)` is stated by isomorphisms that are part of the evaluation:
* `φ (c ⊙ₗ m) ≅ c ⊙ₗ φ m`, the `C`-module structure of `φ`;
* `φ (m ⊙ᵣ d) ≅ (d ⊙ₗ φ) m`: `D` acts by precomposition with its right action on `M`;
* `(φ ⊙ᵣ e) m ≅ φ m ⊙ᵣ e`: `E` acts by postcomposition with its right action on `N`;
* the centered structure of `P` at `φ` is, at each `m`, the composite
  `φ (m ⊙ᵣ F_D (p)) ≅ φ (F_C (p) ⊙ₗ m) ≅ F_C (p) ⊙ₗ φ m ≅ φ m ⊙ᵣ F_E (p)` of the centered
  structure of `M`, the module structure of `φ` and the centered structure of `N`.

For `N` the regular centered bimodule of `C` this is the left dual of `M`; for `N = M` it is the
category of `C`-module endofunctors of `M`.

Convention: `Hom_C (M, N)` is determined up to equivalence, so it is given by a presentation, its evaluation functor; the acting braided tensor category is `A ⊠ Bᵇᵒᵖ`, given on the pairs `p = (a, b)`.

See more: brochier-jordan-snyder-dualizability p.52
See more: brochier-jordan-snyder-dualizability p.53
See more: brochier-jordan-snyder-dualizability p.59 -/
structure ModuleFunctorPresentation (M : CenteredBimod C D) (N : CenteredBimod C E)
    (P : CenteredBimod D E) where
  /-- The evaluation `(m, φ) ↦ φ m`, with the isomorphisms `φ (m ⊙ᵣ d) ≅ (d ⊙ₗ φ) m`. -/
  eval : TensorCat.BalancedFunctor k D.carrier M.carrier P.carrier N.carrier
  /-- The isomorphisms `φ (c ⊙ₗ m) ≅ c ⊙ₗ φ m` and `(φ ⊙ᵣ e) m ≅ φ m ⊙ᵣ e`. -/
  bimoduleStructure : eval.BimoduleStructure C.carrier E.carrier
  /-- The evaluation is cocontinuous and linear in each variable. -/
  isCocontinuousBilinear : IsCocontinuousBilinear k eval.functor
  /-- The functor that takes `φ` to the module functor `m ↦ φ m` is an equivalence. -/
  isEquivalence : (CocontinuousModuleFunctor.ofBalanced eval bimoduleStructure
    isCocontinuousBilinear).IsEquivalence
  /-- The centered structure of `P` is induced from those of `M` and `N`. -/
  centering_eq (p : A.carrier × B.bop.carrier) (m : M.carrier) (φ : P.carrier) :
    letI := bimoduleStructure.1.1
    letI := bimoduleStructure.1.2
    (eval.functor.obj m).map (P.centering p φ).hom ≫
        δᵣ (eval.functor.obj m) φ (E.functor.obj p).1 =
      (eval.balancing m (D.functor.obj p).1 φ).inv ≫
        (eval.functor.map (M.centering p m).inv).app φ ≫
          δₗ (eval.functor.flip.obj φ) (C.functor.obj p).1 m ≫
            (N.centering p ((eval.functor.obj m).obj φ)).hom

end Published3
