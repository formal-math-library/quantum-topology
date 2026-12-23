/-
Tests for the zero bimodule category.
-/
import Canon.Lemmas.TensorCat.BimoduleFunctorIso
import Canon.Published2.ZeroBimodule
import Canon.TensorCat.TC.Vect

/-!
# Tests for `Published2.ZeroBimodule`

* The categories equivalent to the zero category are those with only zero objects.
* The zero bimodule category is a zero object: any two bimodule functors to it are isomorphic by
  exactly one isomorphism, and so are any two bimodule functors from it.
* The bimodule functors isomorphic to the zero functor are those whose values are zero objects. The
  identity of the category of vector spaces is not one of them, so that this category, as a
  bimodule category over itself, is not equivalent to the zero bimodule category.
-/

namespace Published2.ZeroBimoduleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat ZeroBimodule

universe w v u

/-- The zero category has only one object. -/
theorem zeroCategory_eq (X Y : ZeroCategory.{v, u}) : X = Y :=
  Subsingleton.elim X Y

/-- A category is equivalent to the zero category exactly when it has an object and all its objects
are zero objects. -/
theorem nonempty_equivalence_zeroCategory_iff (A : Type*) [Category* A] :
    Nonempty (A ≌ ZeroCategory.{v, u}) ↔ Nonempty A ∧ ∀ X : A, IsZero X := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.inverse.obj default⟩, fun X =>
      ⟨fun Y => ⟨(e.fullyFaithfulFunctor.homEquiv (X := X) (Y := Y)).unique⟩,
        fun Y => ⟨(e.fullyFaithfulFunctor.homEquiv (X := Y) (Y := X)).unique⟩⟩⟩
  · rintro ⟨⟨X⟩, h⟩
    let F : A ⥤ ZeroCategory.{v, u} := (Functor.const A).obj default
    have : F.Faithful := ⟨fun _ => (h _).eq_of_src _ _⟩
    have : F.Full := ⟨fun _ => ⟨(h _).to_ _, Subsingleton.elim _ _⟩⟩
    have : F.EssSurj := ⟨fun Y => ⟨X, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
    have : F.IsEquivalence := {}
    exact ⟨F.asEquivalence⟩

section

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- Between two bimodule functors all of whose values are zero objects there is exactly one
isomorphism. -/
theorem nonempty_unique_iso (f g : M ⟶ N) (hf : ∀ m : M.carrier, IsZero (f.toFunctor.obj m))
    (hg : ∀ m : M.carrier, IsZero (g.toFunctor.obj m)) : Nonempty (Unique (f ≅ g)) :=
  ⟨{ default :=
      { hom := ⟨{ app := fun m => (hf m).to_ _, naturality := fun _ _ _ => (hf _).eq_of_src _ _ },
          fun _ _ => (hf _).eq_of_src _ _, fun _ _ => (hf _).eq_of_src _ _⟩
        inv := ⟨{ app := fun m => (hg m).to_ _, naturality := fun _ _ _ => (hg _).eq_of_src _ _ },
          fun _ _ => (hg _).eq_of_src _ _, fun _ _ => (hg _).eq_of_src _ _⟩
        hom_inv_id := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun _ => (hf _).eq_of_src _ _))
        inv_hom_id := BimoduleFunctor.hom_ext
          (NatTrans.ext (funext fun _ => (hg _).eq_of_src _ _)) }
     uniq := fun _ => Iso.ext
      (BimoduleFunctor.hom_ext (NatTrans.ext (funext fun _ => (hf _).eq_of_src _ _))) }⟩

/-- The objects of the zero bimodule category are zero objects. -/
theorem isZero_zero (z : (zero C D).carrier) : IsZero z :=
  ZeroCategory.isZero z

/-- Between any two bimodule functors to the zero bimodule category there is exactly one
isomorphism. -/
theorem nonempty_unique_iso_to_zero (f g : M ⟶ zero C D) : Nonempty (Unique (f ≅ g)) :=
  nonempty_unique_iso f g (fun _ => isZero_zero _) fun _ => isZero_zero _

/-- The values of a bimodule functor from the zero bimodule category are zero objects. -/
theorem isZero_obj_of_zero (f : zero C D ⟶ M) (z : (zero C D).carrier) :
    IsZero (f.toFunctor.obj z) :=
  have := f.isRightExactLinear.1
  f.toFunctor.map_isZero (isZero_zero z)

/-- Between any two bimodule functors from the zero bimodule category there is exactly one
isomorphism. -/
theorem nonempty_unique_iso_of_zero (f g : zero C D ⟶ M) : Nonempty (Unique (f ≅ g)) :=
  nonempty_unique_iso f g (isZero_obj_of_zero f) (isZero_obj_of_zero g)

/-- The values of the zero functor are zero objects. -/
theorem isZero_zeroFunctor_obj (m : M.carrier) : IsZero ((zeroFunctor M N).toFunctor.obj m) :=
  (exists_isZero N).choose_spec

/-- A bimodule functor is isomorphic to the zero functor exactly when its values are zero
objects. -/
theorem nonempty_iso_zeroFunctor_iff (f : M ⟶ N) :
    Nonempty (f ≅ zeroFunctor M N) ↔ ∀ m : M.carrier, IsZero (f.toFunctor.obj m) := by
  refine ⟨fun ⟨e⟩ m => ?_, fun hf => ?_⟩
  · exact (isZero_zeroFunctor_obj m).of_iso ((FinBimodCat.toFunctorIso e).app m)
  · obtain ⟨h⟩ := nonempty_unique_iso f (zeroFunctor M N) hf isZero_zeroFunctor_obj
    exact ⟨h.default⟩

/-- A composite with a zero functor is isomorphic to the zero functor. -/
theorem nonempty_comp_zeroFunctor_iso {P : FinBimodCat k C D} (f : M ⟶ N) :
    Nonempty (f ≫ zeroFunctor N P ≅ zeroFunctor M P) :=
  (nonempty_iso_zeroFunctor_iff _).2 fun m => isZero_zeroFunctor_obj (f.toFunctor.obj m)

/-- A finite bimodule category is equivalent to the zero one only if its objects are zero
objects. -/
theorem isZero_of_equivalence (e : Bicategory.Equivalence M (zero C D)) (m : M.carrier) :
    IsZero m :=
  (isZero_obj_of_zero e.inv (e.hom.toFunctor.obj m)).of_iso ((FinBimodCat.toFunctorIso e.unit).app m)

end

/-- The category of vector spaces, as a bimodule category over itself, is not equivalent to the
zero bimodule category. -/
theorem isEmpty_equivalence_vect (k : Type w) [Field k] :
    IsEmpty (Bicategory.Equivalence (FinBimodCat.regular (FinTensorCat.vect k))
      (zero (FinTensorCat.vect k) (FinTensorCat.vect k))) := by
  refine ⟨fun e => ?_⟩
  have h := (IsZero.iff_id_eq_zero _).1 (isZero_of_equivalence e (𝟙_ (FGModuleCat k)))
  exact one_ne_zero
    (congrArg (fun f : 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) => f.hom.hom (1 : k)) h)

end Published2.ZeroBimoduleSanity
