import Canon.Topology.Knot.Khovanov.BarNatan.PlanarAlgebra

noncomputable section

open CategoryTheory Limits
universe v u v' u'

variable {A : Type u'} [Category.{v'} A] [Preadditive A] [HasFiniteBiproducts A]

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Property (1) of a graded category: every `Mor(O₁, O₂)` is a graded Abelian group (internal
direct sum of its degree-`d` subgroups), composition adds degrees, identities have degree `0`.
Only property (1): this is a pre-additive category with graded Hom groups in the sense of
p. 1468, not a graded category; the whole of Definition 6.1 is `GradedShiftCategory`, and
`HomGrading.upgrade` is the upgrade of p. 1468.
`BarNatanGradingSanity.HomGrading.isInternal_iff` proves the two fields equivalent to
`DirectSum.IsInternal (G.homDeg X Y)`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 6.1.
Catalogue: qt-def-graded-category. -/
structure HomGrading where
  /-- The morphisms `O₁ → O₂` of degree `d`. -/
  homDeg : ∀ X Y : C, ℤ → AddSubgroup (X ⟶ Y)
  iSupIndep_homDeg : ∀ X Y, iSupIndep (homDeg X Y)
  iSup_homDeg : ∀ X Y, ⨆ d, homDeg X Y d = ⊤
  comp_mem : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {a b : ℤ}, f ∈ homDeg X Y a →
    g ∈ homDeg Y Z b → f ≫ g ∈ homDeg X Z (a + b)
  id_mem : ∀ X, 𝟙 X ∈ homDeg X X 0

/-- The degree `d + m₂ - m₁` in `Mor(O₁{m₁}, O₂{m₂})` of a morphism of degree `d` in `Mor(O₁, O₂)`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 6.1.
Catalogue: qt-def-graded-category. -/
def HomGrading.shiftedDegree (d m₁ m₂ : ℤ) : ℤ := d + m₂ - m₁

/-- A graded category: graded Hom groups and a `ℤ`-action `O ↦ O{m}` on objects, with
`Mor(O₁{m₁}, O₂{m₂}) = Mor(O₁, O₂)` as Abelian groups, degree `d` there becoming `d + m₂ - m₁`.
The printed `=` is rendered as additive equivalences `shiftHom a b X Y` that respect composition
and identities, compose along `shift_add` (`shiftHom_add`) and, at `a = b = 0`, are the identity
transported along `shift_zero` (`shiftHom_zero`, implied by `shiftHom_add`). Not claimed: the
literal equality; the structure stays wider (with `shift k X = X` on `SingleObj ℤ[x, x⁻¹]`,
`f ↦ x^(b - a) * f` satisfies every field).
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 6.1.
Catalogue: qt-def-graded-category. -/
structure GradedShiftCategory extends HomGrading C where
  /-- The grading shift `O ↦ O{m}`. -/
  shift : ℤ → C → C
  shift_zero : ∀ X, shift 0 X = X
  shift_add : ∀ a b X, shift (a + b) X = shift a (shift b X)
  /-- `Mor(O₁, O₂) = Mor(O₁{m₁}, O₂{m₂})` as Abelian groups. -/
  shiftHom : ∀ (a b : ℤ) (X Y : C), (X ⟶ Y) ≃+ (shift a X ⟶ shift b Y)
  shiftHom_comp : ∀ (a b c : ℤ) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    shiftHom a c X Z (f ≫ g) = shiftHom a b X Y f ≫ shiftHom b c Y Z g
  shiftHom_id : ∀ (a : ℤ) (X : C), shiftHom a a X X (𝟙 X) = 𝟙 (shift a X)
  shiftHom_mem_iff : ∀ (a b : ℤ) {X Y : C} (f : X ⟶ Y) (d : ℤ),
    shiftHom a b X Y f ∈ homDeg (shift a X) (shift b Y) (HomGrading.shiftedDegree d a b) ↔
      f ∈ homDeg X Y d
  /-- `f` read in `Mor(O₁{0}, O₂{0})` is `f`, transported along `O{0} = O`. -/
  shiftHom_zero : ∀ (X Y : C) (f : X ⟶ Y),
    shiftHom 0 0 X Y f = eqToHom (shift_zero X) ≫ f ≫ eqToHom (shift_zero Y).symm
  /-- Shifting by `(a', b')` and then by `(a, b)` is shifting by `(a + a', b + b')`, transported
  along `O{a + a'} = O{a'}{a}`. -/
  shiftHom_add : ∀ (a a' b b' : ℤ) (X Y : C) (f : X ⟶ Y),
    shiftHom (a + a') (b + b') X Y f = eqToHom (shift_add a a' X) ≫
      shiftHom a b (shift a' X) (shift b' Y) (shiftHom a' b' X Y f) ≫
        eqToHom (shift_add b b' Y).symm

/-- The objects `O{m}` of the upgrade `C'`: an object `O` of `C` and a formal shift `m`, any
integer. The morphisms of `C'` are the instances below, its degrees and its shift action are
`HomGrading.upgrade`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §6, unnumbered (p. 1468, prose,
following Definition 6.1).
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
@[ext] structure FormalShift where
  /-- The object `O`. -/
  obj : C
  /-- The formal shift `m`. -/
  shift : ℤ

variable {C}

/-- `Mor_{C'}(O₁{m₁}, O₂{m₂}) = Mor_C(O₁, O₂)`, composed as in `C`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §6, unnumbered (p. 1468, prose,
following Definition 6.1).
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
instance : Category.{v} (FormalShift C) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp (obj := C) f
  comp_id f := Category.comp_id (obj := C) f
  assoc f g h := Category.assoc (obj := C) f g h

/-- The Abelian groups `Mor_{C'}(O₁{m₁}, O₂{m₂}) = Mor_C(O₁, O₂)`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §6, unnumbered (p. 1468, prose,
following Definition 6.1).
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
instance : Preadditive (FormalShift C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.obj ⟶ Y.obj))
  add_comp _ _ _ _ _ _ := Preadditive.add_comp (C := C) _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := Preadditive.comp_add (C := C) _ _ _ _ _ _

/-- The upgrade `C'` of a category with graded Hom groups to a graded category: `O{m}{k} = O{m+k}`,
and `f` of degree `d` in `Mor_C(O₁, O₂)` has degree `d + m₂ - m₁` in `Mor_{C'}(O₁{m₁}, O₂{m₂})`.
The degree rule is taken from Definition 6.1(2) (p. 1467) rather than from the prose of p. 1468.
Not modelled: the suppression of the prime; `C` and `C'` are different types, `O ↦ ⟨O, 0⟩`
being the embedding the print suppresses.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §6, unnumbered (p. 1468, prose,
following Definition 6.1).
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
def HomGrading.upgrade (G : HomGrading C) : GradedShiftCategory (FormalShift C) where
  homDeg X Y d := G.homDeg X.obj Y.obj (d - shiftedDegree 0 X.shift Y.shift)
  iSupIndep_homDeg X Y := (G.iSupIndep_homDeg X.obj Y.obj).comp fun _ _ h => by
    simpa only [sub_left_inj] using h
  iSup_homDeg X Y := (Equiv.subRight _).iSup_comp.trans (G.iSup_homDeg X.obj Y.obj)
  comp_mem hf hg := (congrArg (_ ∈ G.homDeg _ _ ·) (by simp only [shiftedDegree]; ring)).mp
    (G.comp_mem hf hg)
  id_mem X := (congrArg (_ ∈ G.homDeg _ _ ·) (by simp only [shiftedDegree]; ring)).mp (G.id_mem _)
  shift k X := ⟨X.obj, X.shift + k⟩
  shift_zero X := FormalShift.ext rfl (by simp only [add_zero])
  shift_add a b X := FormalShift.ext rfl (by simp only; ring)
  shiftHom _ _ _ _ := AddEquiv.refl _
  shiftHom_comp _ _ _ _ _ _ _ _ := rfl
  shiftHom_id _ _ := rfl
  shiftHom_mem_iff a b X Y f d :=
    iff_of_eq (congrArg (f ∈ G.homDeg X.obj Y.obj ·) (by simp only [shiftedDegree]; ring))
  shiftHom_zero X Y f := by
    have key : ∀ {P Q : FormalShift C} (h : P = Q),
        (eqToHom h : P ⟶ Q) = (eqToHom (congrArg FormalShift.obj h) : P.obj ⟶ Q.obj) := by
      rintro P _ rfl; rfl
    rw [key, key, eqToHom_refl, eqToHom_refl]
    exact ((Category.id_comp (obj := C) _).trans (Category.comp_id (obj := C) f)).symm
  shiftHom_add a a' b b' X Y f := by
    have key : ∀ {P Q : FormalShift C} (h : P = Q),
        (eqToHom h : P ⟶ Q) = (eqToHom (congrArg FormalShift.obj h) : P.obj ⟶ Q.obj) := by
      rintro P _ rfl; rfl
    rw [key, key, eqToHom_refl, eqToHom_refl]
    exact ((Category.id_comp (obj := C) _).trans (Category.comp_id (obj := C) f)).symm

/-- The degree-`d` subgroups of `Mat(C)` for `A`: a matrix has degree `d` iff all its entries do.
Wider than the print: `A` is any family; the source's case is `A = G.homDeg`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §6, unnumbered (p. 1468, prose,
following Definition 6.1).
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
def Mat_.homDeg (A : ∀ X Y : C, ℤ → AddSubgroup (X ⟶ Y)) (M N : Mat_ C) (d : ℤ) :
    AddSubgroup (M ⟶ N) where
  carrier := {f | ∀ i j, f i j ∈ A (M.X i) (N.X j) d}
  zero_mem' _ _ := zero_mem _
  add_mem' hf hg i j := add_mem (hf i j) (hg i j)
  neg_mem' hf i j := neg_mem (hf i j)

/-- The degree-`d` subgroups of `Kom(C)` (`Kom(Mat(C))`: `A = Mat_.homDeg`): `f` has degree `d`
iff every `f^r` has. The componentwise definition is our reading of the source's description of
the grading on complexes. Wider than the print: `A` is any family (meant `G.homDeg`, or
`Mat_.homDeg G.homDeg`), and the complexes may have any length. The subgroups are independent;
they span `K ⟶ L` when `K` has finite length and the differentials of `K` and `L` have degree
`0`, and need not span it for complexes of infinite length.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §6, unnumbered (p. 1468, prose,
following Definition 6.1).
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
def _root_.CochainComplex.homDeg {V : Type u'} [Category.{v'} V] [Preadditive V]
    (A : ∀ X Y : V, ℤ → AddSubgroup (X ⟶ Y)) (K L : CochainComplex V ℤ) (d : ℤ) :
    AddSubgroup (K ⟶ L) where
  carrier := {φ | ∀ r, φ.f r ∈ A (K.X r) (L.X r) d}
  zero_mem' r := by simp only [HomologicalComplex.zero_f, zero_mem]
  add_mem' hf hg r := by
    simpa only [HomologicalComplex.add_f_apply] using add_mem (hf r) (hg r)
  neg_mem' hf r := by
    simpa only [HomologicalComplex.neg_f_apply, neg_mem_iff] using neg_mem (hf r)

























































end CategoryTheory

