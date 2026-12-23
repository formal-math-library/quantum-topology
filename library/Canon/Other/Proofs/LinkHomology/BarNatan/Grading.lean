import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Homogeneous
import Canon.Other.Proofs.LinkHomology.BarNatan.Dotted
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The grading of the category of dotted cobordisms

The degree of a cobordism, Euler characteristic less half the vertical segments and less two for
each dot, grades the morphisms of `Cob³•/l`. Adjoining formal shifts `S{m}` and keeping the
morphisms of degree zero gives the category in which the graded bracket lives.
-/

namespace Canon.BarNatan

open CategoryTheory

variable (k : Type*) [CommRing k] {n : ℕ}

namespace DottedCob

/-- The morphisms of degree `d` in `Cob³•/l`: the combinations of classes of dotted cobordisms of
degree `d`.

-/
noncomputable def homogeneous (d : ℤ) (X Y : DottedCob k n) : Submodule k (X ⟶ Y) :=
  Submodule.span k
    {x | ∃ f : Cobordism X.smoothing Y.smoothing, f.degree = d ∧ ofCobordism f = x}

variable {k}

/-- A dotted cobordism is homogeneous of its degree. -/
theorem ofCobordism_mem_homogeneous {X Y : DottedCob k n}
    (f : Cobordism X.smoothing Y.smoothing) : ofCobordism f ∈ homogeneous k f.degree X Y :=
  Submodule.subset_span ⟨f, rfl, rfl⟩

/-- The identity has degree zero. -/
theorem id_mem_homogeneous (X : DottedCob k n) : 𝟙 X ∈ homogeneous k 0 X X := by
  refine Submodule.subset_span ⟨Cobordism.id X.smoothing, ?_, rfl⟩
  have h := (Cobordism.id X.smoothing).degree_comp (Cobordism.id X.smoothing)
  rw [Cobordism.id_comp] at h
  omega

/-- Degrees add up under composition. -/
theorem comp_mem_homogeneous {X Y Z : DottedCob k n} {d e : ℤ} {x : X ⟶ Y} {y : Y ⟶ Z}
    (hx : x ∈ homogeneous k d X Y) (hy : y ∈ homogeneous k e Y Z) :
    x ≫ y ∈ homogeneous k (d + e) X Z := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [Preadditive.add_comp]; exact add_mem ha hb)
    (fun c a _ ha => by rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨f, rfl, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [Preadditive.comp_add]; exact add_mem ha hb)
    (fun c a _ ha => by rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha) hy
  rintro _ ⟨g, rfl, rfl⟩
  exact Submodule.subset_span ⟨f.comp g, f.degree_comp g, (localComp_localClass f g).symm⟩

end DottedCob

/-- An object `S{m}` of the graded category: a smoothing with a formal degree shift. The category
on them is `GradedDottedCob.category`.



-/
structure GradedDottedCob (k : Type*) [CommRing k] (n : ℕ) where
  /-- The object of `Cob³•/l` underneath. -/
  toDottedCob : DottedCob k n
  /-- The formal shift. -/
  shift : ℤ

namespace GradedDottedCob

variable {k}

/-- The graded category of dotted cobordisms: a morphism from `S{m}` to `S'{m'}` is a combination
of cobordisms of degree `m - m'`, so of degree zero with the shifts counted.



-/
noncomputable instance category (n : ℕ) : Category (GradedDottedCob k n) where
  Hom X Y := DottedCob.homogeneous k (X.shift - Y.shift) X.toDottedCob Y.toDottedCob
  id X := ⟨𝟙 X.toDottedCob, (sub_self X.shift).symm ▸ DottedCob.id_mem_homogeneous _⟩
  comp {X Y Z} x y := ⟨x.1 ≫ y.1,
    sub_add_sub_cancel X.shift Y.shift Z.shift ▸ DottedCob.comp_mem_homogeneous x.2 y.2⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

noncomputable instance (X Y : GradedDottedCob k n) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (DottedCob.homogeneous k _ X.toDottedCob Y.toDottedCob))

noncomputable instance (X Y : GradedDottedCob k n) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (DottedCob.homogeneous k _ X.toDottedCob Y.toDottedCob))

noncomputable instance : Preadditive (GradedDottedCob k n) where
  add_comp _ _ _ x x' y := Subtype.ext (Preadditive.add_comp _ _ _ x.1 x'.1 y.1)
  comp_add _ _ _ x y y' := Subtype.ext (Preadditive.comp_add _ _ _ x.1 y.1 y'.1)

noncomputable instance : Linear k (GradedDottedCob k n) where
  smul_comp _ _ _ c x y := Subtype.ext (Linear.smul_comp _ _ _ c x.1 y.1)
  comp_smul _ _ _ x c y := Subtype.ext (Linear.comp_smul _ _ _ x.1 c y.1)

variable (k n)

/-- Forgetting the shifts and the degree.

-/
noncomputable def forget : GradedDottedCob k n ⥤ DottedCob k n where
  obj X := X.toDottedCob
  map x := x.1

private theorem forget_map_add {X Y : GradedDottedCob k n} (x y : X ⟶ Y) :
    (forget k n).map (x + y) = (forget k n).map x + (forget k n).map y :=
  rfl

private theorem forget_map_smul {X Y : GradedDottedCob k n} (x : X ⟶ Y) (c : k) :
    (forget k n).map (c • x) = c • (forget k n).map x :=
  rfl

private theorem forget_map_injective {X Y : GradedDottedCob k n} :
    Function.Injective ((forget k n).map : (X ⟶ Y) → (_ ⟶ _)) :=
  fun _ _ h => Subtype.ext h

noncomputable instance : (forget k n).Additive where
  map_add := forget_map_add k n _ _

noncomputable instance : Functor.Linear k (forget k n) where
  map_smul x c := forget_map_smul k n x c

instance : (forget k n).Faithful where
  map_injective h := forget_map_injective k n h

/-- The shift `{c}` of the graded category: `S{m}` goes to `S{m + c}` and a morphism to itself.

-/
noncomputable def shiftFunctor (c : ℤ) : GradedDottedCob k n ⥤ GradedDottedCob k n where
  obj X := ⟨X.toDottedCob, X.shift + c⟩
  map {X Y} x := ⟨x.1, (add_sub_add_right_eq_sub X.shift Y.shift c).symm ▸ x.2⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

noncomputable instance (c : ℤ) : (shiftFunctor k n c).Additive where
  map_add := Subtype.ext rfl

end GradedDottedCob

end Canon.BarNatan
