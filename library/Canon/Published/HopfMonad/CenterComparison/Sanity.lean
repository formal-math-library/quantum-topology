/-
Tests for the comparison of the Drinfeld centre with the modules of the central Hopf monad.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.GroupAlgebraExample
import Canon.Published.HopfMonad.CenterComparison

/-!
# Tests for the comparison of the centre with the modules of the central Hopf monad

* The universal natural transformation is natural, and every natural family `V ⊗ Y ⟶ Y ⊗ W` factors
  through it in exactly one way.
* The two functors lie over the category and are inverse to each other.
* For the representations of the group of order two, the unit object with the generator of the group
  as half-braiding gives a module other than the trivial one.
-/

noncomputable section

namespace Published.HopfMonad.CenterComparisonSanity

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Property. The universal transformation is natural in both arguments. -/
theorem universalMap_natural [RightRigidCategory C] (Z : Centralizer C) {V V' Y Y' : C}
    (f : V ⟶ V') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ universalMap Z V' Y' = universalMap Z V Y ≫ (g ⊗ₘ Z.functor.map f) := by
  change _ = universalMap Z V Y ≫ (g ⊗ₘ Z.map f)
  rw [universalMap_eq, universalMap_eq, tensorHom_def f g, tensorHom_def' g (Z.map f),
    Category.assoc, CentralMonad.bend_natural (Z.isDinatural_leg V') g,
    reassoc_of% (Z.u_map_leg f Y)]

/-- Property. Every natural family `V ⊗ Y ⟶ Y ⊗ W` is the universal one followed by `Y ⊗ r` for
exactly one `r`. -/
theorem existsUnique_universalMap [RightRigidCategory C] (Z : Centralizer C) (V W : C)
    (ξ : ∀ Y : C, V ⊗ Y ⟶ Y ⊗ W) (hξ : ∀ {Y Y' : C} (f : Y ⟶ Y'), V ◁ f ≫ ξ Y' = ξ Y ≫ f ▷ W) :
    ∃! r : Z.functor.obj V ⟶ W, ∀ Y, universalMap Z V Y ≫ Y ◁ r = ξ Y := by
  simp only [universalMap_eq]
  exact ⟨(Z.conjCoend V).desc₀ ξ hξ, (Z.conjCoend V).u_desc₀ ξ hξ, fun r hr =>
    (Z.conjCoend V).hom_ext₀ _ _ fun Y => (hr Y).trans ((Z.conjCoend V).u_desc₀ ξ hξ Y).symm⟩

variable [RigidCategory C] {Z : Centralizer C} (s : Z.Structure)

/-- Property. Both functors lie over the category. -/
theorem comparison_forget :
    modulesToCenter s ⋙ Center.forget C = s.toMonad.forget ∧
      centerToModules s ⋙ s.toMonad.forget = Center.forget C :=
  ⟨rfl, rfl⟩

/-- The action of the half-braiding of a module is its own action. -/
theorem centerAction_moduleHalfBraiding (M : s.toMonad.Algebra) :
    Z.centerAction ⟨M.A, moduleHalfBraiding s M⟩ = M.a :=
  (Z.conjCoend M.A).hom_ext₀ _ _ fun Y =>
    (u_centerAction Z ⟨M.A, moduleHalfBraiding s M⟩ Y).trans
      (congrArg (· ≫ Y ◁ M.a) (universalMap_eq Z M.A Y))

/-- The half-braiding of the action of a half-braiding is this half-braiding. -/
theorem moduleHalfBraiding_centerToModules (M : Center C) :
    moduleHalfBraiding s ((centerToModules s).obj M) = M.2 := by
  refine CenterInduction.halfBraiding_ext fun Y => ?_
  change universalMap Z M.1 Y ≫ Y ◁ Z.centerAction M = _
  rw [universalMap_eq, u_centerAction]

/-- Morphisms between equal modules are equal if they are so in the category. -/
theorem algebraHom_heq {M M' N N' : s.toMonad.Algebra} (hM : M = M') (hN : N = N') (f : M ⟶ N)
    (g : M' ⟶ N') (h : HEq f.f g.f) : HEq f g := by
  subst hM hN
  exact heq_of_eq (Monad.Algebra.Hom.ext (eq_of_heq h))

omit [RigidCategory C] in
/-- Morphisms between equal objects of the centre are equal if they are so in the category. -/
theorem centerHom_heq {M M' N N' : Center C} (hM : M = M') (hN : N = N') (f : M ⟶ N)
    (g : M' ⟶ N') (h : HEq f.f g.f) : HEq f g := by
  subst hM hN
  exact heq_of_eq (Center.ext f g (eq_of_heq h))

/-- Property. From the modules to the centre and back is the identity. -/
theorem modulesToCenter_centerToModules :
    modulesToCenter s ⋙ centerToModules s = 𝟭 s.toMonad.Algebra := by
  have h (M : s.toMonad.Algebra) : (centerToModules s).obj ((modulesToCenter s).obj M) = M := by
    obtain ⟨X, x, ux, ax⟩ := M
    have h := centerAction_moduleHalfBraiding s ⟨X, x, ux, ax⟩
    change (⟨X, Z.centerAction ⟨X, moduleHalfBraiding s ⟨X, x, ux, ax⟩⟩, _, _⟩ :
      s.toMonad.Algebra) = ⟨X, x, ux, ax⟩
    congr
  exact Functor.hext h fun M N f => algebraHom_heq s (h M) (h N) _ _ HEq.rfl

/-- Property. From the centre to the modules and back is the identity. -/
theorem centerToModules_modulesToCenter :
    centerToModules s ⋙ modulesToCenter s = 𝟭 (Center C) := by
  have h (M : Center C) : (modulesToCenter s).obj ((centerToModules s).obj M) = M :=
    Sigma.ext rfl (heq_of_eq (moduleHalfBraiding_centerToModules s M))
  exact Functor.hext h fun M N f => centerHom_heq (h M) (h N) _ _ HEq.rfl

end General

section GroupAlgebra

open GroupAlgebraExample

attribute [local instance] rigid

/-- The generator of the group of order two is another half-braiding on the unit object than the
trivial one. -/
theorem signUnit_ne : signUnit ≠ 𝟙_ (Center R) := fun h => signIso_regular_ne <| by
  have e := congrArg (fun b : HalfBraiding (𝟙_ R) => (b.β regular).hom) (eq_of_heq (Sigma.mk.inj h).2)
  change (λ_ regular).hom ≫ (signIso regular.unmop).mop.hom ≫ (ρ_ regular).inv =
    (λ_ regular).hom ≫ (ρ_ regular).inv at e
  rw [cancel_epi, ← Category.id_comp (ρ_ regular).inv, ← Category.assoc, cancel_mono] at e
  exact (Category.comp_id _).symm.trans e

/-- Value. The unit object is a module of the central Hopf monad in different ways for the two
half-braidings. -/
theorem centerToModules_signUnit :
    (centerToModules sample.centralStructure).obj signUnit ≠
      (centerToModules sample.centralStructure).obj (𝟙_ (Center R)) := fun h => signUnit_ne <| by
  have e := centerToModules_modulesToCenter sample.centralStructure
  exact (Functor.congr_obj e signUnit).symm.trans
    ((congrArg (modulesToCenter _).obj h).trans (Functor.congr_obj e (𝟙_ (Center R))))

/-- Value. The two module structures on the unit object give different objects of the centre. -/
theorem modulesToCenter_signUnit :
    (modulesToCenter sample.centralStructure).obj
        ((centerToModules sample.centralStructure).obj signUnit) ≠
      (modulesToCenter sample.centralStructure).obj
        ((centerToModules sample.centralStructure).obj (𝟙_ (Center R))) := fun h =>
  signUnit_ne <| by
    have e := centerToModules_modulesToCenter sample.centralStructure
    exact (Functor.congr_obj e signUnit).symm.trans (h.trans (Functor.congr_obj e (𝟙_ (Center R))))

end GroupAlgebra

end Published.HopfMonad.CenterComparisonSanity

end
