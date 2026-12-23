/-
The modules over the functions on a group that are induced from a category with an action of it.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.Lemmas.Published5.RepEmbeddingHom
import Canon.Published5.Induction
import Canon.Published5.RepCentralFunctor

/-!
# Induced modules over the functions on a group

Let a finite group `G` act on a linear monoidal category `C`. The functions on `G` are an algebra
in the representations of `G`, and so become an algebra `A` of equivariant objects of `C`. The
object that `X` induces, the direct sum of the translates `T_g X`, is an `A`-module on which a
function `f` multiplies the summand `T_g X` by `f g`.

## Main definitions

* `Published5.IsRepCentralFunctor.inducedModule`: the functor from `C` to the `A`-modules.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C}

namespace IsRepCentralFunctor

variable [Finite G] {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}

variable (e) in
/-- The functions on `G` as morphisms from the unit object to the algebra `A`. -/
def point : (G → k) →ₗ[k] (𝟙_ C ⟶ Φ.regularAlgebra.X.obj) :=
  e (Rep.FinDim.regularAlgebraMon k G).X

variable (h : IsRepCentralFunctor Φ e)

include h in
/-- Morphisms out of the algebra `A` are determined on the functions. -/
theorem hom_ext {X : C} {a b : Φ.regularAlgebra.X.obj ⟶ X}
    (hab : ∀ f, point e f ≫ a = point e f ≫ b) : a = b :=
  (h.isRepEmbeddingVia.2.1 (Rep.FinDim.regularAlgebraMon k G).X X).1 (LinearMap.ext hab)

/-- The evaluation of functions at `g`: the morphism from the algebra `A` to the unit object whose
composite with a function `f` is `f g`. -/
def eval (g : G) : Φ.regularAlgebra.X.obj ⟶ 𝟙_ C :=
  (Equiv.ofBijective _ (h.isRepEmbeddingVia.2.1 (Rep.FinDim.regularAlgebraMon k G).X (𝟙_ C))).symm
    ((LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 _)).comp (LinearMap.proj g))

@[reassoc]
theorem point_eval (f : G → k) (g : G) : point e f ≫ h.eval g = f g • 𝟙 (𝟙_ C) :=
  LinearMap.congr_fun ((Equiv.ofBijective _ (h.isRepEmbeddingVia.2.1
    (Rep.FinDim.regularAlgebraMon k G).X (𝟙_ C))).apply_symm_apply
      ((LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 _)).comp (LinearMap.proj g))) f

theorem one_eval (g : G) : (MonObj.one (X := Φ.regularAlgebra.X)).1 ≫ h.eval g = 𝟙 (𝟙_ C) := by
  have h1 := h.isRepEmbeddingVia.1 _ _ (MonObj.one (X := (Rep.FinDim.regularAlgebraMon k G).X))
    (1 : k)
  rw [h.isRepEmbeddingVia.2.2.2.1] at h1
  exact (congrArg (· ≫ h.eval g) h1.symm).trans ((point_eval h _ g).trans (one_smul k _))

theorem mul_eval (g : G) : (MonObj.mul (X := Φ.regularAlgebra.X)).1 ≫ h.eval g =
    (h.eval g ⊗ₘ h.eval g) ≫ (λ_ (𝟙_ C)).hom := by
  refine hom_ext_tensor h.isRepEmbeddingVia fun x y => ?_
  have h1 := h.isRepEmbeddingVia.1 _ _ (MonObj.mul (X := (Rep.FinDim.regularAlgebraMon k G).X))
    (x ⊗ₜ[k] y)
  rw [h.isRepEmbeddingVia.2.2.2.2 _ _ x y, Category.assoc, Category.assoc, Iso.eq_inv_comp] at h1
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.eval g) h1.symm).trans ?_)
  have h2 (a b : 𝟙_ C ⟶ 𝟙_ C) : (a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ a ≫ b := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc]
  refine Eq.trans ?_ (tensorHom_comp_tensorHom_assoc (point e x) (point e y) (h.eval g)
    (h.eval g) (λ_ (𝟙_ C)).hom).symm
  rw [h2, point_eval h x, point_eval h y]
  refine (Category.assoc _ _ _).trans (congrArg _ ((point_eval h _ g).trans ?_))
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
  rfl

theorem u_eval (a g : G) : (Φ.regularAlgebra.X.u a).hom ≫ h.eval (a * g) =
    (T.F a).map (h.eval g) ≫ η (T.F a) := by
  refine (cancel_epi (Φ.regularAlgebra.X.u a).inv).1 (h.hom_ext fun x => ?_)
  have h1 : ε (T.F a) ≫ (T.F a).map (point e fun t => x (a * t)) ≫ (Φ.regularAlgebra.X.u a).hom =
      point e x :=
    (h.isRepEmbeddingVia.2.2.1 (Rep.FinDim.regularAlgebraMon k G).X a fun t => x (a * t)).trans
      (congrArg (point e) (funext fun t => congrArg x (mul_inv_cancel_left a t)))
  rw [Iso.inv_hom_id_assoc, point_eval h x]
  conv_rhs => rw [← h1]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    point_eval h, map_smul_id h.isRepEmbeddingVia, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, ε_η]

theorem sum_eval_point [Fintype G] [DecidableEq G] :
    ∑ g, h.eval g ≫ point (Φ := Φ) e (Pi.single g 1) = 𝟙 _ :=
  h.hom_ext fun f => by
    rw [Preadditive.comp_sum, Category.comp_id]
    conv_rhs => rw [pi_eq_sum_univ' f, map_sum]
    simp only [point_eval_assoc, Linear.smul_comp, Category.id_comp, map_smul]

variable [HasFiniteBiproducts C]

/-- The action of the functions on the direct sum of the translates of `X`: a function `f` acts on
the summand `T_g X` as multiplication by `f g`. -/
def smul (X : C) :
    Φ.regularAlgebra.X.obj ⊗ (⨁ fun g => (T.F g).obj X) ⟶ ⨁ fun g => (T.F g).obj X :=
  biproduct.lift fun g => (h.eval g ⊗ₘ biproduct.π (fun g => (T.F g).obj X) g) ≫ (λ_ _).hom

@[reassoc (attr := simp)]
theorem smul_π (X : C) (g : G) : h.smul X ≫ biproduct.π (fun g => (T.F g).obj X) g =
    (h.eval g ⊗ₘ biproduct.π (fun g => (T.F g).obj X) g) ≫ (λ_ _).hom :=
  biproduct.lift_π _ _

theorem whiskerRight_smul (X : C) {i : 𝟙_ C ⟶ Φ.regularAlgebra.X.obj}
    (hi : ∀ g, i ≫ h.eval g = 𝟙 _) : i ▷ _ ≫ h.smul X = (λ_ _).hom :=
  biproduct.hom_ext _ _ fun g => by
    rw [Category.assoc, smul_π, whiskerRight_comp_tensorHom_assoc, hi,
      MonoidalCategory.id_tensorHom, leftUnitor_naturality]

variable [∀ g, (T.F g).Additive]

theorem isHom_smul (X : C) : Equivariant.IsHom (Φ.regularAlgebra.X ⊗ inductionObj T X)
    (inductionObj T X) (h.smul X) :=
  isHom_inductionObj _ fun a g => by
    change (δ (T.F a) _ _ ≫ ((_ : _ ≅ _).hom ⊗ₘ (inductionShift T X a).hom)) ≫ _ = _
    rw [smul_π, smul_π, Category.assoc, tensorHom_comp_tensorHom_assoc, inductionShift_π,
      h.u_eval a g, ← tensorHom_comp_tensorHom_assoc, δ_natural_assoc,
      MonoidalCategory.tensorHom_def (η _), Category.assoc, leftUnitor_naturality,
      Functor.OplaxMonoidal.left_unitality_hom_assoc, Functor.map_comp_assoc]

/-- The functor from `C` to the modules over the algebra `A` of functions on `G` in the
equivariantization. It sends `X` to the induced object, the direct sum of the translates `T_g X`,
on which a function `f` acts as multiplication by `f g` on the summand `T_g X`; a morphism of `C`
goes to the morphism that it induces. The functor commutes with the actions of `G`
(`IsRepCentralFunctor.nonempty_translation_iso`), and it is an equivalence when `C` is idempotent
complete (`IsRepCentralFunctor.isEquivalence_inducedModule`).

See more: dgno-braided-fusion-i p.35
See more: dgno-braided-fusion-i p.36 -/
def inducedModule : C ⥤ Mod (Equivariant T) Φ.regularAlgebra.X where
  obj X :=
    { X := (induction T).obj X
      mod :=
        { smul := ⟨h.smul X, h.isHom_smul X⟩
          one_smul := Equivariant.hom_ext (h.whiskerRight_smul X h.one_eval)
          mul_smul := Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
            change ((MonObj.mul (X := Φ.regularAlgebra.X)).1 ▷ _ ≫ h.smul X) ≫ _ =
              ((α_ _ _ _).hom ≫ _ ◁ h.smul X ≫ h.smul X) ≫ _
            rw [Category.assoc, Category.assoc, Category.assoc, smul_π,
              whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, smul_π,
              mul_eval, ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
              ← associator_naturality_assoc, unitors_equal, triangle_assoc]) } }
  map f := Mod.Hom.mk' ((induction T).map f) (Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change (h.smul _ ≫ (biproduct.map fun g => (T.F g).map f)) ≫ _ =
      (_ ◁ (biproduct.map fun g => (T.F g).map f) ≫ h.smul _) ≫ _
    rw [Category.assoc, Category.assoc, biproduct.map_π, smul_π_assoc, smul_π,
      whiskerLeft_comp_tensorHom_assoc, biproduct.map_π, ← tensorHom_comp_whiskerLeft_assoc,
      leftUnitor_naturality]))
  map_id X := Mod.hom_ext _ _ ((induction T).map_id X)
  map_comp f g := Mod.hom_ext _ _ ((induction T).map_comp f g)

end IsRepCentralFunctor

end Published5

end
