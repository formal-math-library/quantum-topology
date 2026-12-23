import Canon.Published2.LinearPresheaf.RestrictedYoneda

/-!
# Tests for the restricted Yoneda functor

* The values are the modules of morphisms, on which morphisms of both categories act by composition.
* Along the identity functor it is the Yoneda functor, and the objects that come from `C` give the
  presheaves that they represent.
* The inclusion into the Cauchy completion is dense: along it the functor is fully faithful.
* The Cauchy completion is equivalent to the category of compact projective presheaves.
-/

namespace Published2.LinearPresheaf.Sanity

open CategoryTheory Opposite

section

variable {k : Type} [CommRing k] {C : Type} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type 1} [Category.{0} D] [Preadditive D] [Linear k D] (i : C ⥤ D) [i.Additive] [i.Linear k]

/-- The values are the modules of morphisms. -/
theorem nonempty_linearEquiv (d : D) (c : C) :
    Nonempty (((restrictedYoneda k i).obj d).obj.obj (op c) ≃ₗ[k] (i.obj c ⟶ d)) :=
  ⟨LinearEquiv.refl k (i.obj c ⟶ d)⟩

/-- The morphisms of `C` act by composition. -/
theorem obj_map_apply {d : D} {c c' : C} (f : c' ⟶ c) (h : i.obj c ⟶ d) :
    (((restrictedYoneda k i).obj d).obj.map f.op).hom h = i.map f ≫ h :=
  rfl

/-- The morphisms of `D` act by composition. -/
theorem map_app_apply {d d' : D} (g : d ⟶ d') {c : C} (h : i.obj c ⟶ d) :
    (((restrictedYoneda k i).map g).hom.app (op c)).hom h = h ≫ g :=
  rfl

/-- Along the identity functor it is the Yoneda functor. -/
theorem restrictedYoneda_id : restrictedYoneda k (𝟭 C) = Linear.yonedaModule k C :=
  rfl

/-- If `i` is fully faithful, the objects of `C` give the presheaves that they represent. -/
theorem nonempty_iso_of_fullyFaithful [i.Full] [i.Faithful] (c : C) :
    Nonempty ((restrictedYoneda k i).obj (i.obj c) ≅ (Linear.yonedaModule k C).obj c) :=
  ⟨((Linear.IsLinearPresheaf k C).isoMk (NatIso.ofComponents
    (fun a => (LinearEquiv.ofBijective (i.mapLinearMap k : (a.unop ⟶ c) →ₗ[k] _)
      ⟨i.map_injective, i.map_surjective⟩).toModuleIso)
    fun g => ModuleCat.hom_ext (LinearMap.ext fun f => i.map_comp g.unop f))).symm⟩

end

variable {k : Type} [CommRing k] {C : Type} [SmallCategory C] [Preadditive C] [Linear k C]

/-- Along the inclusion into the Cauchy completion the functor is fully faithful. -/
theorem fullyFaithful_incl : (restrictedYoneda k (cauchyCompletion.incl k C)).Full ∧
    (restrictedYoneda k (cauchyCompletion.incl k C)).Faithful :=
  ⟨inferInstanceAs (cauchyCompletion.restrictedYoneda k C).Full,
    inferInstanceAs (cauchyCompletion.restrictedYoneda k C).Faithful⟩

/-- **The Cauchy completion consists of the compact projective presheaves.** -/
theorem isEquivalence_cauchyToCompactProjective : (cauchyToCompactProjective k C).IsEquivalence :=
  inferInstanceAs (cauchyCompletion.compactProjectiveFunctor k C).IsEquivalence

/-- An object of `C` goes to the presheaf that it represents. -/
theorem nonempty_iso_incl (c : C) :
    Nonempty (((cauchyToCompactProjective k C).obj ((cauchyCompletion.incl k C).obj c)).obj ≅
      (Linear.yonedaModule k C).obj c) :=
  nonempty_iso_of_fullyFaithful (cauchyCompletion.incl k C) c

end Published2.LinearPresheaf.Sanity
