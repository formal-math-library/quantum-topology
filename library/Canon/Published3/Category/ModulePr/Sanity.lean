/-
Tests for the presentable linear category of modules over an algebra.
-/
import Canon.Lemmas.Links3.Category.AlgebraModules
import Canon.Lemmas.Links3.Category.ModuleCatPr
import Canon.Published3.Category.ModulePr

/-!
# Tests for the presentable linear category of modules over an algebra

* The modules over a `k`-algebra `R` in the category of `k`-modules are the `R`-modules
  (`nonempty_equivalence_moduleCat`).
* The modules over the unit object are the objects (`nonempty_equivalence_unit`).
* Sums and multiples of morphisms are those of the morphisms between the objects (`add_hom`,
  `smul_hom`).
* The modules have free modules: the functor that forgets the action has a left adjoint, and
  together they tensor with the algebra (`exists_adjunction`).
-/

namespace Published3.modulePr.Sanity

open CategoryTheory MonoidalCategory MonObj

universe w v u

/-- The modules over an algebra in the category of `k`-modules. -/
theorem nonempty_equivalence_moduleCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Nonempty (modulePr (moduleCatPr k) (algebraObject k R) ≌ ModuleCat.{u} R) :=
  ⟨(moduleCatEquivMod k R).symm⟩

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A]
  [Pr.IsTensorCategory k A]

/-- The modules over the unit object are the objects of `A`. -/
theorem nonempty_equivalence_unit : Nonempty (modulePr A (𝟙_ A) ≌ A) := by
  have h (M : Mod A (𝟙_ A)) : M.mod.smul = (λ_ M.X).hom := by
    rw [← Category.id_comp M.mod.smul]
    exact (congrArg (· ≫ M.mod.smul) (id_whiskerRight (𝟙_ A) M.X)).symm.trans M.mod.one_smul
  have h' (X : A) {Y : A} (f : 𝟙_ A ⊗ X ⟶ Y) : f = 𝟙_ A ◁ 𝟙 X ≫ f := by simp
  let e : Mod A (𝟙_ A) ≌ A :=
    { functor := Mod.forget _
      inverse :=
        { obj X := ⟨X⟩
          map {X Y} f := Mod.Hom.mk' f (leftUnitor_naturality f).symm }
      unitIso := NatIso.ofComponents (fun M =>
        { hom := Mod.Hom.mk' (𝟙 M.X) ((Category.comp_id _).trans ((h M).trans (h' M.X _)))
          inv := Mod.Hom.mk' (𝟙 M.X) ((Category.comp_id _).trans ((h M).symm.trans (h' M.X _)))
          hom_inv_id := Mod.hom_ext _ _ (Category.id_comp _)
          inv_hom_id := Mod.hom_ext _ _ (Category.id_comp _) })
        fun f => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      counitIso := Iso.refl _
      functor_unitIso_comp M := Category.comp_id _ }
  exact ⟨e⟩

variable (a : A) [MonObj a]

/-- Sums of morphisms are those of `A`. -/
theorem add_hom {M N : Mod A a} (f g : (show modulePr A a from M) ⟶ (show modulePr A a from N)) :
    Mod.Hom.hom (f + g) = Mod.Hom.hom f + Mod.Hom.hom g :=
  rfl

/-- Multiples of morphisms are those of `A`. -/
theorem smul_hom {M N : Mod A a} (r : k)
    (f : (show modulePr A a from M) ⟶ (show modulePr A a from N)) :
    Mod.Hom.hom (r • f) = r • Mod.Hom.hom f :=
  rfl

/-- There are free modules `a ⊗ X`. -/
theorem exists_adjunction : ∃ (F : A ⥤ modulePr A a) (G : modulePr A a ⥤ A),
    Nonempty (F ⊣ G) ∧ F ⋙ G = tensorLeft a :=
  ⟨(tensorMonad a).free ⋙ (algebraEquivMod a).functor,
    (algebraEquivMod a).inverse ⋙ (tensorMonad a).forget,
    ⟨(tensorMonad a).adj.comp (algebraEquivMod a).toAdjunction⟩, rfl⟩

end Published3.modulePr.Sanity
