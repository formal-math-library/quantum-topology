/-
The regular module over the functions on a group as an induced module.
-/
import Canon.Lemmas.Published5.MonoidalComp
import Canon.Published5.InducedModule

/-!
# The regular module is induced from the unit object

Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the category of equivariant objects. As a module over itself, `A` is induced
from the unit object of `C`.

## Main definitions

* `Published5.IsRepCentralFunctor.regularModuleIso`: the isomorphism.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

namespace IsRepCentralFunctor

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C]

open Classical in
/-- The isomorphism from the algebra `A` to the direct sum of the translates of the unit object: the
function which is `1` at `g` and `0` elsewhere goes to the summand `T_g 𝟙`. -/
def regularIso : Φ.regularAlgebra.X.obj ≅ ⨁ fun g => (T.F g).obj (𝟙_ C) where
  hom := biproduct.lift fun g => h.eval g ≫ ε (T.F g)
  inv := biproduct.desc fun g => η (T.F g) ≫ point e (Pi.single g 1)
  hom_inv_id := by
    have := Fintype.ofFinite G
    rw [lift_desc, ← h.sum_eval_point]
    simp
  inv_hom_id := biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun g' => by
    rw [biproduct.ι_desc_assoc, Category.assoc, Category.assoc, biproduct.lift_π, point_eval_assoc]
    by_cases hg : g = g'
    · subst hg
      simp
    · simp [biproduct.ι_π_ne _ hg, hg]

variable [∀ g, (T.F g).Additive]

theorem isHom_regularIso :
    Equivariant.IsHom Φ.regularAlgebra.X (inductionObj T (𝟙_ C)) h.regularIso.hom :=
  isHom_inductionObj _ fun a g => by
    have h1 := NatTrans.IsMonoidal.unit (τ := (T.γ a g).hom)
    simp only [regularIso, biproduct.lift_π]
    rw [← Category.assoc, u_eval, Category.assoc, ← h1]
    simp

/-- The regular module over the algebra `A` of functions on `G` is the module induced from the unit
object of `C`. The isomorphism takes the function which is `1` at `g` and `0` elsewhere to the
summand `T_g 𝟙`, by the isomorphism of `𝟙` with `T_g 𝟙`.

See more: dgno-braided-fusion-i p.54 -/
def regularModuleIso : Mod.regular Φ.regularAlgebra.X ≅ h.inducedModule.obj (𝟙_ C) :=
  modIsoMk (Equivariant.isoMk h.regularIso h.isHom_regularIso)
    (Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
      change ((MonObj.mul (X := Φ.regularAlgebra.X)).1 ≫ h.regularIso.hom) ≫ _ =
        (_ ◁ h.regularIso.hom ≫ h.smul _) ≫ _
      simp only [regularIso, Category.assoc, smul_π, biproduct.lift_π]
      rw [← Category.assoc, mul_eval, whiskerLeft_comp_tensorHom_assoc, biproduct.lift_π,
        ← tensorHom_comp_whiskerLeft_assoc, leftUnitor_naturality, Category.assoc]))

end IsRepCentralFunctor

end Published5

end
