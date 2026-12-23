/-
The Drinfeld centre of a rigid category as the category of modules of its central Hopf monad.
-/
import Canon.Lemmas.Links.HopfMonad.CenterAction

/-!
# The Drinfeld centre and the modules of the central Hopf monad

Let `C` be a rigid monoidal category with a centralizer `Z`, and let `s` be the structure maps of its
central Hopf monad. The modules of the monad are the objects of the Drinfeld centre of `C`.

* `Published.HopfMonad.modulesToCenter`: the functor `(M, r) ↦ (M, (Y ⊗ r) ∂_{M,Y})` from the
  modules to the centre, `∂_{M,Y} : M ⊗ Y ⟶ Y ⊗ Z(M)` being the universal natural transformation.
* `Published.HopfMonad.centerToModules`: the functor from the centre to the modules, which lets `Z`
  act on an object through its half-braiding.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory

namespace Published.HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The universal natural transformation `∂_{V,Y} = (Y ⊗ i_Y)(coev_Y ⊗ V ⊗ Y) : V ⊗ Y ⟶ Y ⊗ Z(V)`
of a centralizer with the coends `Z(V) = ∫^Y ∨Y ⊗ V ⊗ Y` and their legs `i_Y`. -/
def universalMap [RightRigidCategory C] (Z : Centralizer C) (V Y : C) :
    V ⊗ Y ⟶ Y ⊗ (Z.cowedge V).pt :=
  𝟙 _ ⊗≫ η_ Y Yᘁ ▷ (V ⊗ Y) ⊗≫ Y ◁ Z.ι V Y

/-- The universal natural transformation is the bent family of the legs. -/
theorem universalMap_eq [RightRigidCategory C] (Z : Centralizer C) (V Y : C) :
    universalMap Z V Y = CentralMonad.bend (Z.leg V) Y := by
  dsimp only [universalMap, CentralMonad.bend, Centralizer.leg, tensorLeftHomEquiv,
    Equiv.coe_fn_mk]
  monoidal

variable [RigidCategory C] {Z : Centralizer C} (s : Z.Structure)

/-- The half-braiding `σ_Y = (Y ⊗ r) ∂_{M,Y}` of a module `(M, r)` of the central Hopf monad. -/
def moduleHalfBraiding (M : s.toMonad.Algebra) : HalfBraiding M.A where
  β Y := @asIso _ _ _ _ (universalMap Z M.A Y ≫ Y ◁ M.a) (by
    obtain ⟨b, hb⟩ := exists_halfBraiding s M
    rw [universalMap_eq, ← hb]
    infer_instance)
  monoidal Y W := by
    obtain ⟨b, hb⟩ := exists_halfBraiding s M
    simpa only [asIso_hom, universalMap_eq, ← hb] using b.monoidal Y W
  naturality f := by
    obtain ⟨b, hb⟩ := exists_halfBraiding s M
    simpa only [asIso_hom, universalMap_eq, ← hb] using b.naturality f

/-- The functor from the modules of the central Hopf monad of a rigid category to its Drinfeld
centre: it sends `(M, r)` to `M` with the half-braiding `(Y ⊗ r) ∂_{M,Y}`, and a linear morphism to
itself.

See more: bruguieres-virelizier-quantum-double-hopf p.32 -/
def modulesToCenter : s.toMonad.Algebra ⥤ Center C where
  obj M := ⟨M.A, moduleHalfBraiding s M⟩
  map {M N} f := ⟨f.f, fun Y => by
    change f.f ▷ Y ≫ universalMap Z N.A Y ≫ Y ◁ N.a = (universalMap Z M.A Y ≫ Y ◁ M.a) ≫ Y ◁ f.f
    rw [universalMap_eq, universalMap_eq]
    exact (map_action_iff s f.f).1 f.h Y⟩

/-- The *comparison functor* from the Drinfeld centre of a rigid category to the modules of its
central Hopf monad: it sends `(M, σ)` to `M` with the action `r : Z(M) ⟶ M` for which
`r i_Y = (ev_Y ⊗ M)(∨Y ⊗ σ_Y)`, and a morphism to itself.

See more: shimizu-non-degeneracy-conditions p.9
See more: bruguieres-virelizier-quantum-double-hopf p.32 -/
def centerToModules : Center C ⥤ s.toMonad.Algebra :=
  s.toMonad.liftToAlgebra (Center.forget C)
    { app := Z.centerAction
      naturality := fun _ _ f => map_centerAction Z f }
    (η_centerAction s) (μ_centerAction s)

end Published.HopfMonad
