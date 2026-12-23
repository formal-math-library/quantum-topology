/-
The comparison of the Drinfeld centre with the modules of the central Hopf monad as a braided functor.
-/
import Canon.Lemmas.Links.HopfMonad.CentralQuasitriangular
import Canon.Published.HopfMonad.CenterComparison
import Canon.Published.HopfMonad.ModuleBraiding

/-!
# The centre and the modules of the central Hopf monad as braided categories

Let `C` be a rigid monoidal category with a centralizer `Z`, and let `s` be the structure maps of its
central Hopf monad.

* `Published.HopfMonad.centerToModulesBraided`: the functor from the Drinfeld centre of `C` to the
  modules of the monad is strict monoidal, and braided for the braiding of the modules that the
  canonical R-matrix gives.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory

namespace Published.HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {Z : Centralizer C} (s : Z.Structure)

attribute [local instance] isHopfMonad_toMonad Monad.Algebra.monoidalCategory

/-- The comparison morphisms of the functor from the centre to the modules: they are identities. -/
def centerToModulesCoreMonoidal : (centerToModules s).CoreMonoidal where
  εIso := Monad.Algebra.isoMk (Iso.refl (𝟙_ C)) (by
    change Z.map (𝟙 _) ≫ Z.centerAction (𝟙_ (Center C)) = s.ε ≫ 𝟙 _
    rw [Z.map_id, centerAction_unit s]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
  μIso M N := Monad.Algebra.isoMk (Iso.refl (M.1 ⊗ N.1)) (by
    change Z.map (𝟙 _) ≫ Z.centerAction (M ⊗ N) =
      (s.δ M.1 N.1 ≫ (Z.centerAction M ⊗ₘ Z.centerAction N)) ≫ 𝟙 _
    rw [Z.map_id, centerAction_tensor s]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
  μIso_hom_natural_left f N := by
    ext
    change (f.f ⊗ₘ 𝟙 N.1) ≫ 𝟙 _ = 𝟙 _ ≫ f.f ▷ N.1
    simp
  μIso_hom_natural_right M f := by
    ext
    change (𝟙 M.1 ⊗ₘ f.f) ≫ 𝟙 _ = 𝟙 _ ≫ M.1 ◁ f.f
    simp
  associativity L M N := by
    ext
    change (𝟙 _ ⊗ₘ 𝟙 N.1) ≫ 𝟙 _ ≫ (α_ L.1 M.1 N.1).hom = (α_ L.1 M.1 N.1).hom ≫ (𝟙 L.1 ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp
  left_unitality M := by
    ext
    change (λ_ M.1).hom = (𝟙 _ ⊗ₘ 𝟙 M.1) ≫ 𝟙 _ ≫ (λ_ M.1).hom
    simp
  right_unitality M := by
    ext
    change (ρ_ M.1).hom = (𝟙 M.1 ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ M.1).hom
    simp

/-- The comparison functor from the Drinfeld centre of a rigid category to the modules of its central
Hopf monad *is a strict monoidal braided functor*: its comparison morphisms are identities, and it
carries the braiding of the centre to the braiding `(s ⊗ r) R_{M,N}` of modules `(M, r)`, `(N, s)`
for the canonical R-matrix `R`.

See more: bruguieres-virelizier-quantum-double-hopf p.32 -/
@[instance_reducible]
def centerToModulesBraided :
    letI := modulesBraidedCategory (isRMatrix_rMatrix s)
    (centerToModules s).Braided :=
  letI := modulesBraidedCategory (isRMatrix_rMatrix s)
  { toMonoidal := (centerToModulesCoreMonoidal s).toMonoidal
    braided := fun M N => by
      ext
      change 𝟙 _ ≫ (M.2.β N.1).hom =
        (s.rMatrix M.1 N.1 ≫ (Z.centerAction N ⊗ₘ Z.centerAction M)) ≫ 𝟙 _
      rw [rMatrix_centerAction, Category.id_comp, Category.comp_id] }

end Published.HopfMonad
