/-
Module categories realising a lift into the braided autoequivalences, and their pentagon defect.
-/
import Canon.Lemmas.TensorCat.Picard.BraidedUnit
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Picard.BraidedAutGroup
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The fourth obstruction of a lift into `Aut^br(C)`

Let `L` be a monoidal functor from a group `G` to the categorical group of braided
autoequivalences of a braided category `C`. The component of degree `g` of a braided `G`-crossed
extension with action `L` is an invertible module category that corresponds to `L_g`, and the
tensor product multiplies these module categories.

* `TensorCat.LiftRealisation L`: the flux sectors of `L` with identifications of their products,
  and without associativity isomorphisms.
* `TensorCat.IsFourthObstruction L x`: the associativity isomorphisms of a realisation fail the
  pentagon by a cocycle in the class `x ∈ H⁴(G, k^×)`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w v u t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G]

/-- The functor of the autoequivalence that a monoidal functor into `Aut^br(C)` names at `g`. -/
abbrev autFunctor (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) (g : G) :
    C.carrier ⥤ C.carrier :=
  (L.obj ⟨g⟩).of.obj.toFunctor

/-- The component at `b` of the tensorator `L_g L_h ⟶ L_{gh}`. -/
abbrev autTensorator (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) {g h m : G}
    (e : g * h = m) (b : C.carrier) :
    (autFunctor L g).obj ((autFunctor L h).obj b) ⟶ (autFunctor L m).obj b :=
  (Functor.Monoidal.μIso L.toFunctor ⟨g⟩ ⟨h⟩).hom.iso.hom.hom.hom.app b ≫
    eqToHom (congrArg (fun j => (autFunctor L j).obj b) e)

/-- A module category as a bimodule category through the reversed braiding of `C`, as the
components of an extension are: `m ⊗ x ≅ x ⊗ m` by the braiding of `x` with `m`. -/
abbrev SemisimpleModuleCat.revBimod (M : SemisimpleModuleCat k C) : FinBimodCat k C C :=
  @SemisimpleModuleCat.toBimod k _ C (reverseBraiding C.carrier) M

variable [IsSemisimple C.carrier]

set_option linter.checkUnivs false in
/-- **Flux sectors with identifications of their products.** Let `C_g` be flux sectors of a lift
`L : G → Aut^br(C)`: invertible module categories that correspond to the `L_g` under
`Pic(C) ≅ Aut^br(C)`. On such a module category `b` acts on the right by `b ⊙ m`, and there are
isomorphisms `θ_g : b ⊙ m ≅ L_g(b) ⊙ m` of the right action with the left one, compatible with the
actions of `C` and with tensor products of `b`. For all `g` and `h` a product `C_g ⊠_C C_h = C_{gh}`
is chosen, and it carries `θ_g` and `θ_h`, composed through the tensorator `L_g L_h ≅ L_{gh}`, to
`θ_{gh}`. The choices need not be associative: their failure is the fourth obstruction.

See more: bbcw-symmetry-fractionalization-defects p.163
See more: bbcw-symmetry-fractionalization-defects p.164
See more: egno-tensor-categories p.281
Convention: `C_g` corresponds to `L_g` by isomorphisms `b ⊙ m ≅ L_g(b) ⊙ m` of the right action, where `m·(b ⊗ b') ≅ (m·b)·b'` is the inverse braiding, with the left one; they determine it up to equivalence. Products are over the reversed braiding and the tensorator of `L`; no unit or associativity is imposed. A braided crossed extension has such products, and its double braidings with `C` are such isomorphisms, as those of `C` are for the identity. If `C` has a balancing, as modular `C` has, isomorphisms that are monoidal for the left action determine the same `C_g`. -/
structure LiftRealisation
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) where
  /-- `C` is a fusion category with trivial Müger centre, so that `Pic(C) ≅ Aut^br(C)`. -/
  isNondegenerate : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier
  /-- The sector `C_g`. -/
  module : G → SemisimpleModuleCat k C
  /-- It is invertible. -/
  isInvertible (g : G) :
    @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ (module g)
  /-- The isomorphism `θ_g` of the right action with the left one. -/
  twist (g : G) (b : C.carrier) (m : (module g).carrier) :
    b ⊙ₗ m ≅ (autFunctor L g).obj b ⊙ₗ m
  /-- It is natural. -/
  twist_naturality (g : G) {b b' : C.carrier} {m m' : (module g).carrier} (f : b ⟶ b')
      (f' : m ⟶ m') :
    (f ⊙ₗₘ f') ≫ (twist g b' m').hom = (twist g b m).hom ≫ ((autFunctor L g).map f ⊙ₗₘ f')
  /-- On `a ⊙ m` it is the isomorphism on `m` between the two braidings of `b` with `a`. -/
  twist_action (g : G) (b a : C.carrier) (m : (module g).carrier) :
    (twist g b (a ⊙ₗ m)).hom =
      (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (twist g b m).hom ≫
        (αₗ a ((autFunctor L g).obj b) m).inv ≫ (β_ a ((autFunctor L g).obj b)).hom ⊵ₗ m ≫
          (αₗ ((autFunctor L g).obj b) a m).hom
  /-- At `b ⊗ b'`, which acts on the right as `b` and then `b'`, it is made from those at both. -/
  twist_tensor (g : G) (b b' : C.carrier) (m : (module g).carrier) :
    (twist g (b ⊗ b') m).hom =
      (β_ b' b).inv ⊵ₗ m ≫ (αₗ b' b m).hom ≫ b' ⊴ₗ (twist g b m).hom ≫
        (αₗ b' ((autFunctor L g).obj b) m).inv ≫ (β_ b' ((autFunctor L g).obj b)).hom ⊵ₗ m ≫
          (αₗ ((autFunctor L g).obj b) b' m).hom ≫
            (autFunctor L g).obj b ⊴ₗ (twist g b' m).hom ≫
              (αₗ ((autFunctor L g).obj b) ((autFunctor L g).obj b') m).inv ≫
                μ (autFunctor L g) b b' ⊵ₗ m
  /-- The identification of the product of two sectors with the third. -/
  product {g h f : G} (e : g * h = f) :
    FinBimodCat.Composite (module g).revBimod (module h).revBimod (module f).revBimod
  /-- It is a product of module categories. -/
  product_isModuleComposite {g h f : G} (e : g * h = f) :
    @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ (product e)
  /-- It carries `θ_g` and `θ_h` to `θ_{gh}`. -/
  twist_product {g h f : G} (e : g * h = f) (b : C.carrier) (m : (module g).revBimod.carrier)
      (n : (module h).revBimod.carrier) :
    (twist f b (((product e).functor.functor.obj m).obj n)).hom =
      μₗ ((product e).functor.functor.flip.obj n) b m ≫
        ((product e).functor.balancing m b n).hom ≫
          ((product e).functor.functor.obj m).map (twist h b n).hom ≫
            ((product e).functor.balancing m ((autFunctor L h).obj b) n).inv ≫
              ((product e).functor.functor.map (twist g ((autFunctor L h).obj b) m).hom).app n ≫
                δₗ ((product e).functor.functor.flip.obj n)
                    ((autFunctor L g).obj ((autFunctor L h).obj b)) m ≫
                  autTensorator L e b ⊵ₗ ((product e).functor.functor.obj m).obj n

/-- The coefficients `k^×` with trivial action, in the universe of `G`.

See more: bbcw-symmetry-fractionalization-defects p.163 -/
abbrev trivialUnitsModule (k : Type w) [Field k] (G : Type (max w t)) [Group G] :
    Rep.{max w t} (ULift.{max w t} ℤ) G :=
  Rep.trivial (ULift.{max w t} ℤ) G (ULift.{t} (Additive kˣ))

/-- The class `x ∈ H⁴(G, k^×)`, trivial action, is the **fourth obstruction** of the monoidal
functor `L : G → Aut^br(C)`, `C` non-degenerate: some flux sectors of `L` with identifications
have associativity isomorphisms between the two bracketings of three products whose pentagon on
four degrees fails by a cocycle in the class `x`. It is the obstruction to consistent pentagons,
the same class for all such choices.

See more: bbcw-symmetry-fractionalization-defects p.163
See more: bbcw-symmetry-fractionalization-defects p.164
See more: egno-tensor-categories p.282
Convention: phases lie in `k^×`, for `U(1)`; outside fusion `C` with trivial Müger centre no class is an obstruction; the composite along the outer bracketings is the cocycle times that through the inner one, and the opposite order inverts the class. -/
def IsFourthObstruction {G : Type (max w t)} [Group G]
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier))
    (x : groupCohomology (trivialUnitsModule.{w, t} k G) 4) : Prop :=
  ∃ (R : LiftRealisation L)
    (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m),
      BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q'))
    (z : groupCohomology.cocycles (trivialUnitsModule.{w, t} k G) 4),
    groupCohomology.π (trivialUnitsModule.{w, t} k G) 4 z = x ∧
      ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl) (p₃ : l * n = ln)
        (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln) (p₇ : h * ln = hln)
        (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
        (b₁ : (R.module g).revBimod.carrier) (b₂ : (R.module h).revBimod.carrier)
        (b₃ : (R.module l).revBimod.carrier) (b₄ : (R.module n).revBimod.carrier),
        ((a p₄ p₃ p₈ p₉).iso (((R.product p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
            ((a p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((R.product p₃).functor.functor.obj b₃).obj b₄)).hom =
          ((Additive.toMul (groupCohomology.iCocycles (trivialUnitsModule.{w, t} k G) 4 z
              ![g, h, l, n]).down : kˣ) : k) •
            (((R.product p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
              ((a p₅ p₆ p₈ p₁₀).iso b₁ (((R.product p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
                ((R.product p₁₀).functor.functor.obj b₁).map ((a p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom)

end TensorCat

end
