import Canon.TensorCat.DavydovYetter
import Canon.Lemmas.TensorCat.MergeCoherence
import Canon.Lemmas.TensorCat.ScalarPoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests of the Davydov-Yetter cohomology

* The first values of the differential in general: `d f = id ⊗ f - f ⊗ id` in degree `0`, and
  the three terms in degree `1`.
* For every monoidal functor the differential of a family of degree `0` is a cocycle of degree
  `1`, and the differential of a cochain of degree `1` is a cocycle of degree `2`: it is
  natural, and its differential is zero, as the terms cancel in pairs.  So the classes of the
  coboundaries of the degrees `1` and `2` are zero in general.
* For the functor from the discrete category of a monoid `M` to the category with one object
  and scalar endomorphisms, the complex is the complex of inhomogeneous cochains of `M`:
  `(d g)(a, b) = g b - g (a b) + g a` and
  `(d g)(a, b, c) = g (b, c) - g (a b, c) + g (a, b c) - g (a, b)`.  The cocycles of degree `1`
  are the additive functions, none of them a coboundary but zero, so that the first cohomology
  of the integers over the rationals is not zero; and the differential of a function is a
  cocycle of degree `2` whose class is zero.
* For the identity functor of the category of finite-dimensional vector spaces over a field,
  the cochains of degree `0` and of degree `1` are the scalars, a family that is not natural
  is no cochain, the zeroth cohomology is the field and the first cohomology is zero.  The
  coboundaries of degree `2` are cocycles, which they are not if differentials of families
  that are not natural count as coboundaries.
-/

namespace TensorCat.DavydovYetterCohomology.Sanity

universe w v u

open CategoryTheory MonoidalCategory TensorCat.ScalarPoint

section Conj

variable {D : Type*} [Category D] [Preadditive D]

/-- The conjugate of an endomorphism by an isomorphism is zero exactly when the endomorphism
is zero. -/
theorem conj_eq_zero_iff {A B : D} (e : A ≅ B) (g : A ⟶ A) :
    e.inv ≫ g ≫ e.hom = 0 ↔ g = 0 := by
  constructor
  · intro h
    have h2 : g = e.hom ≫ (e.inv ≫ g ≫ e.hom) ≫ e.inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    rw [h2, h, Limits.zero_comp, Limits.comp_zero]
  · rintro rfl
    rw [Limits.zero_comp, Limits.comp_zero]

end Conj

section Scalar

variable {D : Type*} [Category D] (k : Type w) [CommRing k] [Preadditive D] [Linear k D]

/-- An endomorphism whose conjugate by an isomorphism is the scalar `c` is the scalar `c`. -/
theorem eq_smul_id_of_conj {A B : D} (e : A ≅ B) (g : A ⟶ A) (c : k)
    (h : e.inv ≫ g ≫ e.hom = c • 𝟙 B) : g = c • 𝟙 A := by
  have h2 : g = e.hom ≫ (e.inv ≫ g ≫ e.hom) ≫ e.inv := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [h2, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

/-- A scalar that is zero on an object is zero on every isomorphic object. -/
theorem smul_id_eq_zero_of_iso {A B : D} (e : A ≅ B) (c : k) (h : c • 𝟙 A = 0) :
    c • 𝟙 B = 0 := by
  have h2 : c • 𝟙 B = e.inv ≫ (c • 𝟙 A) ≫ e.hom := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  rw [h2, h, Limits.zero_comp, Limits.comp_zero]

end Scalar

section General

variable {C : Type*} [Category C] [MonoidalCategory C]
  {D : Type*} [Category D] [MonoidalCategory D] (k : Type w) [CommRing k]
  [Preadditive D] [Linear k D]

omit [Category C] [MonoidalCategory C] in
/-- The first entry of the tuple `(A, X₁, …, Xₙ)` is `A`. -/
theorem consTuple_zero {n : ℕ} (A : C) (X : Fin n → C) : consTuple A X 0 = A := rfl

omit [Category C] [MonoidalCategory C] in
/-- The second entry of the tuple `(A, X₁, …, Xₙ)` is `X₁`. -/
theorem consTuple_one {n : ℕ} (A : C) (X : Fin (n + 1) → C) : consTuple A X 1 = X 0 := rfl

omit [Category C] [MonoidalCategory C] in
/-- The later entries of the tuple `(A, X₁, …, Xₙ)` are those of `X`. -/
theorem consTuple_succ {n : ℕ} (A : C) (X : Fin n → C) (i : Fin n) :
    consTuple A X i.succ = X i := rfl

/-- Merging the first two of three objects gives `(X₁ ⊗ X₂, X₃)`, and merging the last two gives
`(X₁, X₂ ⊗ X₃)`. -/
theorem mergeTuple_three (X : Fin 3 → C) :
    (mergeTuple 1 0 X 0 = X 0 ⊗ X 1 ∧ mergeTuple 1 0 X 1 = X 2) ∧
      mergeTuple 1 1 X 0 = X 0 ∧ mergeTuple 1 1 X 1 = X 1 ⊗ X 2 :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

variable (F : C ⥤ D)

omit [MonoidalCategory C] in
/-- Every family of degree `0` is a cochain: there is one tuple of no objects, and the functor
`T₀` has the identity of the unit object as its one value on morphisms. -/
theorem cochains_zero : cochains k F 0 = ⊤ := by
  refine top_unique fun f _ X Y φ => ?_
  obtain rfl : X = Y := funext fun i => i.elim0
  change f X ≫ 𝟙 _ = 𝟙 _ ≫ f X
  rw [Category.comp_id, Category.id_comp]

/-- The family of degree `n` whose value at every tuple is the scalar `c`. -/
def smulId (n : ℕ) (c : k) : Family F n := fun _ => c • 𝟙 _

omit [MonoidalCategory C] in
/-- The scalar families are cochains. -/
theorem smulId_mem_cochains (n : ℕ) (c : k) : smulId k F n c ∈ cochains k F n := fun X Y φ => by
  change (c • 𝟙 _) ≫ tensorMap F n φ = tensorMap F n φ ≫ (c • 𝟙 _)
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

variable [MonoidalPreadditive D] [MonoidalLinear k D] [F.Monoidal]

/-- In degree `0` the differential is `d f = id ⊗ f - f ⊗ id`. -/
theorem differential_zero_eq : differential k F 0 = consFace k F 0 - snocFace k F 0 := rfl

omit [MonoidalCategory C] [F.Monoidal] in
/-- The first term `id ⊗ f` at a tuple: the identity of `F X₁` tensored with `f` at the other
objects. -/
theorem consFace_apply (n : ℕ) (f : Family F n) (X : Fin (n + 1) → C) :
    consFace k F n f X = F.obj (X 0) ◁ f fun i => X i.succ := rfl

omit [MonoidalCategory C] [F.Monoidal] in
/-- The last term `f ⊗ id` in degree `0`, at an object `X`: the morphism `f ▷ F X`, carried
from `𝟙 ⊗ F X` to `F X ⊗ 𝟙` by the unit constraints. -/
theorem snocFace_zero_apply (f : Family F 0) (X : Fin 1 → C) :
    snocFace k F 0 f X = ((ρ_ (F.obj (X 0))).hom ≫ (λ_ (F.obj (X 0))).inv) ≫
      f (fun i => X i.castSucc) ▷ F.obj (X 0) ≫
        (λ_ (F.obj (X 0))).hom ≫ (ρ_ (F.obj (X 0))).inv :=
  rfl

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The first middle term of the differential, in every degree: `f` at the tuple with the first
two objects tensored together, between the associativity constraint with the tensor structure
of the functor and its inverse. -/
theorem mergeFace_zero_apply (n : ℕ) (f : Family F (n + 1)) (X : Fin (n + 1 + 1) → C) :
    mergeFace k F n 0 f X =
      (headMergeIso F X).hom ≫ f (headMergeTuple X) ≫ (headMergeIso F X).inv := by
  cases n <;> rfl

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The second middle term of the differential: `f` at the tuple with the second and the third
object tensored together, behind the first factor. -/
theorem mergeFace_one_apply (n : ℕ) (f : Family F (n + 1 + 1))
    (X : Fin (n + 1 + 1 + 1) → C) :
    mergeFace k F (n + 1) 1 f X =
      F.obj (X 0) ◁ (headMergeIso F fun j => X j.succ).hom ≫
        f (consTuple (X 0) (headMergeTuple fun j => X j.succ)) ≫
          F.obj (X 0) ◁ (headMergeIso F fun j => X j.succ).inv := by
  cases n <;> rfl

/-- In degree `1` the differential has three terms, `d f = id ⊗ f - f₁₂ + f ⊗ id`. -/
theorem differential_one_eq :
    differential k F 1 = consFace k F 1 - mergeFace k F 0 0 + snocFace k F 1 := by
  change consFace k F 1 + ∑ i : Fin (0 + 1), (-1 : k) ^ (i.val + 1) • mergeFace k F 0 i +
    (-1 : k) ^ (0 + 1 + 1) • snocFace k F 1 = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, sub_eq_add_neg]
  simp only [Fin.val_zero, zero_add, add_zero, pow_succ, pow_zero, one_mul, neg_mul_neg, mul_one,
    one_smul]
  rw [neg_one_smul k (mergeFace k F 0 0)]

/-- The class of a cocycle is zero exactly when the cocycle is a coboundary. -/
theorem mk_eq_zero_iff (n : ℕ) (z : cocycles k F n) :
    mk k F n z = 0 ↔ (z : Family F n) ∈ coboundaries k F n := by
  change Submodule.Quotient.mk z = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- In degree `0` there are no coboundaries but zero, so that a cocycle of degree `0` with the
class zero is zero. -/
theorem mk_zero_injective : Function.Injective (mk k F 0) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [mk_eq_zero_iff] at hz
  exact Subtype.ext ((Submodule.mem_bot k).1 hz)

/-- The class of the differential of a cochain is zero. -/
theorem mk_differential (n : ℕ) (f : Family F n) (hf : f ∈ cochains k F n)
    (h : differential k F n f ∈ cocycles k F (n + 1)) :
    mk k F (n + 1) ⟨differential k F n f, h⟩ = 0 :=
  (mk_eq_zero_iff k F (n + 1) _).2 ⟨f, hf, rfl⟩

/-- The family of degree `1` with the values `F X ◁ a`, for an endomorphism `a` of the unit
object: the endomorphism acts on the right of `F X`. -/
def rightFamily (a : 𝟙_ D ⟶ 𝟙_ D) : Family F 1 := fun X => F.obj (X 0) ◁ a

/-- The family of degree `1` in which the endomorphism `a` of the unit object acts on the left
of `F X`. -/
def leftFamily (a : 𝟙_ D ⟶ 𝟙_ D) : Family F 1 := fun X => leftUnitAct a (F.obj (X 0))

/-- The differential of a family of degree `0`, that is, of an endomorphism `a` of the unit
object, is the difference of the two actions of `a` on `F X`. -/
theorem differential_zero_eq_sub (f : Family F 0) :
    differential k F 0 f = rightFamily F (f Fin.elim0) - leftFamily F (f Fin.elim0) := by
  funext X
  have hf : ∀ Y : Fin 0 → C, (f Y : 𝟙_ D ⟶ 𝟙_ D) = f Fin.elim0 := fun Y => by
    obtain rfl : Y = Fin.elim0 := funext fun i => i.elim0
    rfl
  have e1 : consFace k F 0 f X = rightFamily F (f Fin.elim0) X :=
    congrArg (fun a : 𝟙_ D ⟶ 𝟙_ D => F.obj (X 0) ◁ a) (hf _)
  have e2 : snocFace k F 0 f X = leftFamily F (f Fin.elim0) X :=
    congrArg (fun a : 𝟙_ D ⟶ 𝟙_ D => leftUnitAct a (F.obj (X 0))) (hf _)
  change consFace k F 0 f X - snocFace k F 0 f X = _
  rw [e1, e2]
  rfl

/-- The differential of the differential of a family of degree `0` is zero, for every monoidal
functor: the two actions of an endomorphism of the unit object on `F X ⊗ F Y` are compatible
with those on `F X`, on `F Y` and on `F (X ⊗ Y)`. -/
theorem differential_one_differential_zero (f : Family F 0) :
    differential k F 1 (differential k F 0 f) = 0 := by
  rw [differential_zero_eq_sub, map_sub, differential_one_eq]
  funext X
  have c1 : consFace k F 1 (rightFamily F (f Fin.elim0)) X =
      mergeFace k F 0 0 (rightFamily F (f Fin.elim0)) X :=
    whiskerLeft_whiskerLeft_eq_mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (f Fin.elim0)
  have c2 : snocFace k F 1 (rightFamily F (f Fin.elim0)) X =
      consFace k F 1 (leftFamily F (f Fin.elim0)) X :=
    unitSwapIso_whiskerLeft (F.obj (X 0)) (F.obj (X 1)) (f Fin.elim0)
  have c3 : mergeFace k F 0 0 (leftFamily F (f Fin.elim0)) X =
      snocFace k F 1 (leftFamily F (f Fin.elim0)) X :=
    mergeLeftIso_leftUnitAct (Functor.Monoidal.μIso F (X 0) (X 1)) (f Fin.elim0)
  change consFace k F 1 (rightFamily F (f Fin.elim0)) X -
      mergeFace k F 0 0 (rightFamily F (f Fin.elim0)) X +
      snocFace k F 1 (rightFamily F (f Fin.elim0)) X -
    (consFace k F 1 (leftFamily F (f Fin.elim0)) X -
      mergeFace k F 0 0 (leftFamily F (f Fin.elim0)) X +
      snocFace k F 1 (leftFamily F (f Fin.elim0)) X) = 0
  rw [c1, c2, c3]
  abel

omit [MonoidalCategory C] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] [F.Monoidal] in
/-- The functor `T₁ ∘ F` sends a morphism `u` to `F u ▷ 𝟙`. -/
theorem tensorMap_one {X Y : Fin 1 → C} (φ : ∀ i, X i ⟶ Y i) :
    tensorMap F 1 φ = F.map (φ 0) ▷ 𝟙_ D :=
  tensorHom_id _ _

/-- The differential of a family of degree `0` is a cocycle of degree `1`, for every monoidal
functor: it is natural, and its differential is zero. -/
theorem differential_zero_mem_cocycles (f : Family F 0) :
    differential k F 0 f ∈ cocycles k F 1 := by
  refine ⟨fun X Y φ => ?_, differential_one_differential_zero k F f⟩
  have h1 : rightFamily F (f Fin.elim0) X ≫ F.map (φ 0) ▷ 𝟙_ D =
      F.map (φ 0) ▷ 𝟙_ D ≫ rightFamily F (f Fin.elim0) Y :=
    whisker_exchange _ _
  have h2 : leftFamily F (f Fin.elim0) X ≫ F.map (φ 0) ▷ 𝟙_ D =
      F.map (φ 0) ▷ 𝟙_ D ≫ leftFamily F (f Fin.elim0) Y :=
    leftUnitAct_naturality _ _
  rw [differential_zero_eq_sub, tensorMap_one]
  exact (Preadditive.sub_comp _ _ _).trans
    ((congrArg₂ (· - ·) h1 h2).trans (Preadditive.comp_sub _ _ _).symm)

/-- The class of the differential of a family of degree `0` is zero, for every monoidal
functor. -/
theorem mk_differential_zero (f : Family F 0) :
    mk k F 1 ⟨differential k F 0 f, differential_zero_mem_cocycles k F f⟩ = 0 :=
  mk_differential k F 0 f ((cochains_zero k F).symm ▸ Submodule.mem_top) _

/-- In degree `2` the differential has four terms, `d f = id ⊗ f - f₁₂ + f₂₃ - f ⊗ id`. -/
theorem differential_two_eq :
    differential k F 2 =
      consFace k F 2 - mergeFace k F 1 0 + mergeFace k F 1 1 - snocFace k F 2 := by
  change consFace k F 2 + ∑ i : Fin (1 + 1), (-1 : k) ^ (i.val + 1) • mergeFace k F 1 i +
    (-1 : k) ^ (1 + 1 + 1) • snocFace k F 2 = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.succ_zero_eq_one, Fin.val_one, add_zero, zero_add]
  have e1 : (-1 : k) ^ 1 = -1 := pow_one _
  have e2 : (-1 : k) ^ (1 + 1) = 1 := by norm_num
  have e3 : (-1 : k) ^ (1 + 1 + 1) = -1 := by norm_num
  rw [e1, e2, e3, one_smul, neg_one_smul k (mergeFace k F 1 0),
    neg_one_smul k (snocFace k F 2)]
  abel

/-- The value of a family of degree `1` at an object. -/
def valueOne (f : Family F 1) (A : C) : F.obj A ⊗ 𝟙_ D ⟶ F.obj A ⊗ 𝟙_ D := f fun _ => A

omit [MonoidalCategory C] [Preadditive D] [MonoidalPreadditive D] [F.Monoidal] in
/-- A family of degree `1` is given by its values at the objects. -/
theorem family_one_apply (f : Family F 1) (Z : Fin 1 → C) : f Z = valueOne F f (Z 0) := by
  obtain ⟨A, rfl⟩ : ∃ A : C, Z = fun _ => A :=
    ⟨Z 0, funext fun i => congrArg Z (Subsingleton.elim i 0)⟩
  rfl

omit [MonoidalCategory C] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Monoidal] in
/-- The values of a cochain of degree `1` are natural in the object. -/
theorem valueOne_naturality (f : Family F 1) (hf : f ∈ cochains k F 1) {A B : C} (u : A ⟶ B) :
    valueOne F f A ≫ F.map u ▷ 𝟙_ D = F.map u ▷ 𝟙_ D ≫ valueOne F f B := by
  have h := hf (X := fun _ => A) (Y := fun _ => B) fun _ => u
  rw [tensorMap_one] at h
  exact h

/-- The terms `id ⊗ (id ⊗ f)` and `(id ⊗ f)₁₂` of the differential of the differential of a
family of degree `1` are equal. -/
theorem consFace_consFace (f : Family F 1) :
    consFace k F 2 (consFace k F 1 f) = mergeFace k F 1 0 (consFace k F 1 f) := by
  funext X
  have h1 : f (fun i => X i.succ.succ) = valueOne F f (X 2) := family_one_apply F f _
  have h2 : f (fun i => headMergeTuple X i.succ) = valueOne F f (X 2) :=
    family_one_apply F f _
  have e1 : consFace k F 2 (consFace k F 1 f) X =
      F.obj (X 0) ◁ F.obj (X 1) ◁ valueOne F f (X 2) :=
    congrArg (fun z => F.obj (X 0) ◁ F.obj (X 1) ◁ z) h1
  have e2 : mergeFace k F 1 0 (consFace k F 1 f) X =
      (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).hom ≫
        F.obj (X 0 ⊗ X 1) ◁ valueOne F f (X 2) ≫
          (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).inv :=
    congrArg (fun z =>
      (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).hom ≫
        F.obj (X 0 ⊗ X 1) ◁ z ≫
          (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).inv) h2
  exact e1.trans ((whiskerLeft_whiskerLeft_eq_mergeLeftIso _ _).trans e2.symm)

/-- The terms `id ⊗ f₁₂` and `(id ⊗ f)₂₃` of the differential of the differential of a family
of degree `1` are equal. -/
theorem consFace_mergeFace (f : Family F 1) :
    consFace k F 2 (mergeFace k F 0 0 f) = mergeFace k F 1 1 (consFace k F 1 f) := by
  funext X
  have h1 : f (headMergeTuple fun i => X i.succ) = valueOne F f (X 1 ⊗ X 2) :=
    family_one_apply F f _
  have h2 : f (fun i => consTuple (X 0) (headMergeTuple fun j => X j.succ) i.succ) =
      valueOne F f (X 1 ⊗ X 2) :=
    family_one_apply F f _
  have e1 : consFace k F 2 (mergeFace k F 0 0 f) X =
      F.obj (X 0) ◁ ((mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).hom ≫
        valueOne F f (X 1 ⊗ X 2) ≫
          (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).inv) :=
    congrArg (fun z =>
      F.obj (X 0) ◁ ((mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).hom ≫ z ≫
        (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).inv)) h1
  have e2 : mergeFace k F 1 1 (consFace k F 1 f) X =
      F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).hom ≫
        F.obj (X 0) ◁ valueOne F f (X 1 ⊗ X 2) ≫
          F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).inv :=
    congrArg (fun z =>
      F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).hom ≫
        F.obj (X 0) ◁ z ≫
          F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).inv) h2
  rw [e1, e2, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]

omit [MonoidalCategory C] [F.Monoidal] in
/-- The terms `id ⊗ (f ⊗ id)` and `(id ⊗ f) ⊗ id` of the differential of the differential of a
family of degree `1` are equal. -/
theorem consFace_snocFace (f : Family F 1) :
    consFace k F 2 (snocFace k F 1 f) = snocFace k F 2 (consFace k F 1 f) := by
  funext X
  have h1 : f (fun i => X i.castSucc.succ) = valueOne F f (X 1) := family_one_apply F f _
  have h2 : f (fun i => X i.succ.castSucc) = valueOne F f (X 1) := family_one_apply F f _
  have e1 : consFace k F 2 (snocFace k F 1 f) X =
      F.obj (X 0) ◁ ((unitSwapIso (F.obj (X 1)) (F.obj (X 2))).hom ≫
        valueOne F f (X 1) ▷ F.obj (X 2) ≫ (unitSwapIso (F.obj (X 1)) (F.obj (X 2))).inv) :=
    congrArg (fun z =>
      F.obj (X 0) ◁ ((unitSwapIso (F.obj (X 1)) (F.obj (X 2))).hom ≫ z ▷ F.obj (X 2) ≫
        (unitSwapIso (F.obj (X 1)) (F.obj (X 2))).inv)) h1
  have e2 : snocFace k F 2 (consFace k F 1 f) X =
      (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).hom ≫
        (F.obj (X 0) ◁ valueOne F f (X 1)) ▷ F.obj (X 2) ≫
          (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).inv :=
    congrArg (fun z =>
      (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).hom ≫
        (F.obj (X 0) ◁ z) ▷ F.obj (X 2) ≫
          (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).inv) h2
  exact e1.trans ((whiskerLeft_unitSwapIso _ _ _ _).trans e2.symm)

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The terms `(f₁₂)₁₂` and `(f₁₂)₂₃` of the differential of the differential of a cochain `f`
of degree `1` are equal: the first is `f` at `(X ⊗ Y) ⊗ Z` and the second is `f` at
`X ⊗ (Y ⊗ Z)`, and they agree as `f` is natural and the tensor structure of the functor is
compatible with the associativity constraints. -/
theorem mergeFace_mergeFace (f : Family F 1) (hf : f ∈ cochains k F 1) :
    mergeFace k F 1 0 (mergeFace k F 0 0 f) = mergeFace k F 1 1 (mergeFace k F 0 0 f) := by
  funext X
  have h1 : f (headMergeTuple (headMergeTuple X)) = valueOne F f ((X 0 ⊗ X 1) ⊗ X 2) :=
    family_one_apply F f _
  have h2 : f (headMergeTuple (consTuple (X 0) (headMergeTuple fun j => X j.succ))) =
      valueOne F f (X 0 ⊗ (X 1 ⊗ X 2)) :=
    family_one_apply F f _
  have e1 : mergeFace k F 1 0 (mergeFace k F 0 0 f) X =
      (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).hom ≫
        ((mergeLeftIso (Functor.Monoidal.μIso F (X 0 ⊗ X 1) (X 2)) (𝟙_ D)).hom ≫
          valueOne F f ((X 0 ⊗ X 1) ⊗ X 2) ≫
            (mergeLeftIso (Functor.Monoidal.μIso F (X 0 ⊗ X 1) (X 2)) (𝟙_ D)).inv) ≫
          (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).inv :=
    congrArg (fun z =>
      (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).hom ≫
        ((mergeLeftIso (Functor.Monoidal.μIso F (X 0 ⊗ X 1) (X 2)) (𝟙_ D)).hom ≫ z ≫
            (mergeLeftIso (Functor.Monoidal.μIso F (X 0 ⊗ X 1) (X 2)) (𝟙_ D)).inv) ≫
          (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).inv) h1
  have e2 : mergeFace k F 1 1 (mergeFace k F 0 0 f) X =
      F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).hom ≫
        ((mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1 ⊗ X 2)) (𝟙_ D)).hom ≫
          valueOne F f (X 0 ⊗ (X 1 ⊗ X 2)) ≫
            (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1 ⊗ X 2)) (𝟙_ D)).inv) ≫
          F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).inv :=
    congrArg (fun z =>
      F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).hom ≫
        ((mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1 ⊗ X 2)) (𝟙_ D)).hom ≫ z ≫
            (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1 ⊗ X 2)) (𝟙_ D)).inv) ≫
          F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).inv) h2
  exact e1.trans ((mergeLeftIso_mergeLeftIso _ _ _ _ (F.mapIso (α_ (X 0) (X 1) (X 2)))
    (Functor.LaxMonoidal.associativity F (X 0) (X 1) (X 2)) _ _
    (valueOne_naturality k F f hf (α_ (X 0) (X 1) (X 2)).hom)).trans e2.symm)

/-- The terms `(f ⊗ id)₁₂` and `f₁₂ ⊗ id` of the differential of the differential of a family
of degree `1` are equal. -/
theorem mergeFace_snocFace (f : Family F 1) :
    mergeFace k F 1 0 (snocFace k F 1 f) = snocFace k F 2 (mergeFace k F 0 0 f) := by
  funext X
  have h1 : f (fun i => headMergeTuple X i.castSucc) = valueOne F f (X 0 ⊗ X 1) :=
    family_one_apply F f _
  have h2 : f (headMergeTuple fun i => X i.castSucc) = valueOne F f (X 0 ⊗ X 1) :=
    family_one_apply F f _
  have e1 : mergeFace k F 1 0 (snocFace k F 1 f) X =
      (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).hom ≫
        ((unitSwapIso (F.obj (X 0 ⊗ X 1)) (F.obj (X 2))).hom ≫
          valueOne F f (X 0 ⊗ X 1) ▷ F.obj (X 2) ≫
            (unitSwapIso (F.obj (X 0 ⊗ X 1)) (F.obj (X 2))).inv) ≫
          (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).inv :=
    congrArg (fun z =>
      (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).hom ≫
        ((unitSwapIso (F.obj (X 0 ⊗ X 1)) (F.obj (X 2))).hom ≫ z ▷ F.obj (X 2) ≫
            (unitSwapIso (F.obj (X 0 ⊗ X 1)) (F.obj (X 2))).inv) ≫
          (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (F.obj (X 2) ⊗ 𝟙_ D)).inv) h1
  have e2 : snocFace k F 2 (mergeFace k F 0 0 f) X =
      (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).hom ≫
        ((mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (𝟙_ D)).hom ≫
          valueOne F f (X 0 ⊗ X 1) ≫
            (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (𝟙_ D)).inv) ▷ F.obj (X 2) ≫
          (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).inv :=
    congrArg (fun z =>
      (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).hom ≫
        ((mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (𝟙_ D)).hom ≫ z ≫
            (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (𝟙_ D)).inv) ▷ F.obj (X 2) ≫
          (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).inv) h2
  exact e1.trans ((mergeLeftIso_unitSwapIso _ _ _).trans e2.symm)

/-- The terms `(f ⊗ id)₂₃` and `(f ⊗ id) ⊗ id` of the differential of the differential of a
family of degree `1` are equal. -/
theorem mergeFace_one_snocFace (f : Family F 1) :
    mergeFace k F 1 1 (snocFace k F 1 f) = snocFace k F 2 (snocFace k F 1 f) := by
  funext X
  have h1 : f (fun i => consTuple (X 0) (headMergeTuple fun j => X j.succ) i.castSucc) =
      valueOne F f (X 0) :=
    family_one_apply F f _
  have h2 : f (fun i => X i.castSucc.castSucc) = valueOne F f (X 0) := family_one_apply F f _
  have e1 : mergeFace k F 1 1 (snocFace k F 1 f) X =
      F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).hom ≫
        ((unitSwapIso (F.obj (X 0)) (F.obj (X 1 ⊗ X 2))).hom ≫
          valueOne F f (X 0) ▷ F.obj (X 1 ⊗ X 2) ≫
            (unitSwapIso (F.obj (X 0)) (F.obj (X 1 ⊗ X 2))).inv) ≫
          F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).inv :=
    congrArg (fun z =>
      F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).hom ≫
        ((unitSwapIso (F.obj (X 0)) (F.obj (X 1 ⊗ X 2))).hom ≫ z ▷ F.obj (X 1 ⊗ X 2) ≫
            (unitSwapIso (F.obj (X 0)) (F.obj (X 1 ⊗ X 2))).inv) ≫
          F.obj (X 0) ◁ (mergeLeftIso (Functor.Monoidal.μIso F (X 1) (X 2)) (𝟙_ D)).inv) h1
  have e2 : snocFace k F 2 (snocFace k F 1 f) X =
      (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).hom ≫
        ((unitSwapIso (F.obj (X 0)) (F.obj (X 1))).hom ≫ valueOne F f (X 0) ▷ F.obj (X 1) ≫
            (unitSwapIso (F.obj (X 0)) (F.obj (X 1))).inv) ▷ F.obj (X 2) ≫
          (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).inv :=
    congrArg (fun z =>
      (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).hom ≫
        ((unitSwapIso (F.obj (X 0)) (F.obj (X 1))).hom ≫ z ▷ F.obj (X 1) ≫
            (unitSwapIso (F.obj (X 0)) (F.obj (X 1))).inv) ▷ F.obj (X 2) ≫
          (unitSwapIso₂ (F.obj (X 0)) (F.obj (X 1)) (F.obj (X 2))).inv) h2
  exact e1.trans ((whiskerLeft_mergeLeftIso_unitSwapIso _ _ _).trans e2.symm)

/-- The differential of the differential of a cochain of degree `1` is zero, for every
monoidal functor: the twelve terms cancel in pairs. -/
theorem differential_two_differential_one (f : Family F 1) (hf : f ∈ cochains k F 1) :
    differential k F 2 (differential k F 1 f) = 0 := by
  rw [differential_two_eq, differential_one_eq]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add]
  rw [consFace_consFace, consFace_mergeFace, consFace_snocFace, mergeFace_mergeFace k F f hf,
    mergeFace_snocFace, mergeFace_one_snocFace]
  abel

/-- The differential of a cochain of degree `1` is a cochain of degree `2`, for every monoidal
functor: each of its three terms is natural. -/
theorem differential_one_mem_cochains (f : Family F 1) (hf : f ∈ cochains k F 1) :
    differential k F 1 f ∈ cochains k F 2 := by
  intro X Y φ
  have c : consFace k F 1 f X ≫ tensorMap F 2 φ = tensorMap F 2 φ ≫ consFace k F 1 f Y :=
    whiskerLeft_comp_tensorHom_comm (F.map (φ 0)) (tensorMap F 1 fun i => φ i.succ) _ _
      (hf fun i => φ i.succ)
  have m : mergeFace k F 0 0 f X ≫ tensorMap F 2 φ =
      tensorMap F 2 φ ≫ mergeFace k F 0 0 f Y := by
    have h1 : f (headMergeTuple X) = valueOne F f (X 0 ⊗ X 1) := family_one_apply F f _
    have h2 : f (headMergeTuple Y) = valueOne F f (Y 0 ⊗ Y 1) := family_one_apply F f _
    have e1 : mergeFace k F 0 0 f X =
        (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (𝟙_ D)).hom ≫
          valueOne F f (X 0 ⊗ X 1) ≫
            (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (𝟙_ D)).inv :=
      congrArg (fun z => (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (𝟙_ D)).hom ≫ z ≫
        (mergeLeftIso (Functor.Monoidal.μIso F (X 0) (X 1)) (𝟙_ D)).inv) h1
    have e2 : mergeFace k F 0 0 f Y =
        (mergeLeftIso (Functor.Monoidal.μIso F (Y 0) (Y 1)) (𝟙_ D)).hom ≫
          valueOne F f (Y 0 ⊗ Y 1) ≫
            (mergeLeftIso (Functor.Monoidal.μIso F (Y 0) (Y 1)) (𝟙_ D)).inv :=
      congrArg (fun z => (mergeLeftIso (Functor.Monoidal.μIso F (Y 0) (Y 1)) (𝟙_ D)).hom ≫ z ≫
        (mergeLeftIso (Functor.Monoidal.μIso F (Y 0) (Y 1)) (𝟙_ D)).inv) h2
    rw [e1, e2]
    exact mergeLeftIso_comm _ _ (F.map (φ 0)) (F.map (φ 1)) (F.map (φ 0 ⊗ₘ φ 1))
      (Functor.LaxMonoidal.μ_natural F (φ 0) (φ 1)) _ _
      (valueOne_naturality k F f hf (φ 0 ⊗ₘ φ 1))
  have s : snocFace k F 1 f X ≫ tensorMap F 2 φ = tensorMap F 2 φ ≫ snocFace k F 1 f Y := by
    have h1 : f (fun i => X i.castSucc) = valueOne F f (X 0) := family_one_apply F f _
    have h2 : f (fun i => Y i.castSucc) = valueOne F f (Y 0) := family_one_apply F f _
    have e1 : snocFace k F 1 f X =
        (unitSwapIso (F.obj (X 0)) (F.obj (X 1))).hom ≫ valueOne F f (X 0) ▷ F.obj (X 1) ≫
          (unitSwapIso (F.obj (X 0)) (F.obj (X 1))).inv :=
      congrArg (fun z => (unitSwapIso (F.obj (X 0)) (F.obj (X 1))).hom ≫ z ▷ F.obj (X 1) ≫
        (unitSwapIso (F.obj (X 0)) (F.obj (X 1))).inv) h1
    have e2 : snocFace k F 1 f Y =
        (unitSwapIso (F.obj (Y 0)) (F.obj (Y 1))).hom ≫ valueOne F f (Y 0) ▷ F.obj (Y 1) ≫
          (unitSwapIso (F.obj (Y 0)) (F.obj (Y 1))).inv :=
      congrArg (fun z => (unitSwapIso (F.obj (Y 0)) (F.obj (Y 1))).hom ≫ z ▷ F.obj (Y 1) ≫
        (unitSwapIso (F.obj (Y 0)) (F.obj (Y 1))).inv) h2
    rw [e1, e2]
    exact unitSwapIso_comm (F.map (φ 0)) (F.map (φ 1)) _ _
      (valueOne_naturality k F f hf (φ 0))
  have key : (consFace k F 1 f X - mergeFace k F 0 0 f X + snocFace k F 1 f X) ≫
      tensorMap F 2 φ =
      tensorMap F 2 φ ≫ (consFace k F 1 f Y - mergeFace k F 0 0 f Y + snocFace k F 1 f Y) := by
    rw [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_sub,
      c, m, s]
  rw [differential_one_eq]
  exact key

/-- The differential of a cochain of degree `1` is a cocycle of degree `2`, for every monoidal
functor. -/
theorem differential_one_mem_cocycles (f : Family F 1) (hf : f ∈ cochains k F 1) :
    differential k F 1 f ∈ cocycles k F 2 :=
  ⟨differential_one_mem_cochains k F f hf, differential_two_differential_one k F f hf⟩

/-- The class of the differential of a cochain of degree `1` is zero, for every monoidal
functor. -/
theorem mk_differential_one (f : Family F 1) (hf : f ∈ cochains k F 1) :
    mk k F 2 ⟨differential k F 1 f, differential_one_mem_cocycles k F f hf⟩ = 0 :=
  mk_differential k F 1 f hf _

/-- The coboundaries of degree `1` are cocycles, for every monoidal functor. -/
theorem coboundaries_one_le_cocycles : coboundaries k F 1 ≤ cocycles k F 1 := by
  rintro _ ⟨f, -, rfl⟩
  exact differential_zero_mem_cocycles k F f

/-- The coboundaries of degree `2` are cocycles, for every monoidal functor. -/
theorem coboundaries_two_le_cocycles : coboundaries k F 2 ≤ cocycles k F 2 := by
  rintro _ ⟨f, hf, rfl⟩
  exact differential_one_mem_cocycles k F f hf

/-- Where the three values of a family of degree `1` that enter the differential at a pair of
objects are one scalar `c`, the differential is `c` as well: `id ⊗ c - c + c ⊗ id = c`. -/
theorem differential_one_apply_of_smul_id (f : Family F 1) (X : Fin 2 → C) (c : k)
    (h₁ : f (fun i => X i.succ) = c • 𝟙 _) (h₂ : f (headMergeTuple X) = c • 𝟙 _)
    (h₃ : f (fun i => X i.castSucc) = c • 𝟙 _) :
    differential k F 1 f X = c • 𝟙 _ := by
  have e₁ : consFace k F 1 f X = c • 𝟙 _ := by
    rw [consFace_apply, h₁, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
    rfl
  have e₂ : mergeFace k F 0 0 f X = c • 𝟙 _ := by
    rw [mergeFace_zero_apply, h₂, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Iso.hom_inv_id]
  have e₃ : snocFace k F 1 f X = c • 𝟙 _ := by
    change (snocIso F 1 X).hom ≫ (f fun i => X i.castSucc) ▷ F.obj (X (Fin.last 1)) ≫
      (snocIso F 1 X).inv = _
    rw [h₃, MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  rw [differential_one_eq]
  change consFace k F 1 f X - mergeFace k F 0 0 f X + snocFace k F 1 f X = _
  rw [e₁, e₂, e₃, sub_self, zero_add]

/-- The differential of a scalar family of degree `0` is zero: `id ⊗ c - c ⊗ id = 0`. -/
theorem differential_zero_smulId (c : k) : differential k F 0 (smulId k F 0 c) = 0 := by
  funext X
  change consFace k F 0 (smulId k F 0 c) X - snocFace k F 0 (smulId k F 0 c) X = 0
  have e₁ : consFace k F 0 (smulId k F 0 c) X = c • 𝟙 _ := by
    change F.obj (X 0) ◁ (c • 𝟙 _) = _
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
    rfl
  have e₂ : snocFace k F 0 (smulId k F 0 c) X = c • 𝟙 _ := by
    change (snocIso F 0 X).hom ≫ (c • 𝟙 _) ▷ F.obj (X (Fin.last 0)) ≫ (snocIso F 0 X).inv = _
    rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  rw [e₁, e₂, sub_self]

/-- The differential of the scalar family `c` of degree `1` is the scalar family `c` of degree
`2`: `id ⊗ c - c + c ⊗ id = c`. -/
theorem differential_one_smulId (c : k) :
    differential k F 1 (smulId k F 1 c) = smulId k F 2 c :=
  funext fun X => differential_one_apply_of_smul_id k F _ X c rfl rfl rfl

/-- The scalar families of degree `0` are cocycles. -/
theorem smulId_mem_cocycles_zero (c : k) : smulId k F 0 c ∈ cocycles k F 0 :=
  ⟨smulId_mem_cochains k F 0 c, differential_zero_smulId k F c⟩

end General

section Monoid

variable (k : Type w) [CommRing k] (M : Type u)

/-- The family of the functor `TensorCat.ScalarPoint.unitFunctor k M` given by a function of `n`
elements of `M`: its value at a tuple of objects is the scalar that the function takes on the
tuple of their elements. -/
def ofFun (n : ℕ) (g : (Fin n → M) → k) : Family (unitFunctor k M) n :=
  fun X => scalar.symm (g fun i => (X i).as)

/-- The scalar of the family of a function. -/
theorem scalar_ofFun (n : ℕ) (g : (Fin n → M) → k) (X : Fin n → Discrete M) :
    scalar (ofFun k M n g X) = g fun i => (X i).as := rfl

/-- Every family of the functor `TensorCat.ScalarPoint.unitFunctor k M` is the family of a
function. -/
theorem ofFun_scalar (n : ℕ) (f : Family (unitFunctor k M) n) :
    ofFun k M n (fun m => scalar (f fun i => ⟨m i⟩)) = f := rfl

/-- The functor `Tₙ ∘ F ^ n` of `TensorCat.ScalarPoint.unitFunctor k M` sends every tuple of
morphisms to the scalar one. -/
theorem scalar_tensorMap (n : ℕ) {X Y : Fin n → Discrete M} (φ : ∀ i, X i ⟶ Y i) :
    scalar (tensorMap (unitFunctor k M) n φ) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change scalar ((unitFunctor k M).map (φ 0) ⊗ₘ tensorMap (unitFunctor k M) n fun i => φ i.succ)
      = 1
    rw [scalar_tensorHom, ih, scalar_unitFunctor_map, mul_one]

/-- Every family of the functor `TensorCat.ScalarPoint.unitFunctor k M` is a cochain: a discrete
category has no morphisms but identities. -/
theorem cochains_unitFunctor (n : ℕ) : cochains k (unitFunctor k M) n = ⊤ := by
  refine top_unique fun f _ X Y φ => ?_
  obtain rfl : X = Y := funext fun i => Discrete.ext (Discrete.eq_of_hom (φ i))
  refine hom_ext ?_
  rw [scalar_comp, scalar_comp, scalar_tensorMap, mul_one, one_mul]

variable [Monoid M]

/-- The element of a tensor product of two objects of the discrete category of a monoid is the
product of their elements. -/
theorem as_tensor (X Y : Discrete M) : (X ⊗ Y).as = X.as * Y.as := rfl

/-- In degree `0` the differential of the functor `TensorCat.ScalarPoint.unitFunctor k M` is
zero: `id ⊗ f` and `f ⊗ id` are the same scalar. -/
theorem differential_zero_unitFunctor : differential k (unitFunctor k M) 0 = 0 := by
  refine LinearMap.ext fun f => funext fun X => hom_ext ?_
  have h : (fun i : Fin 0 => X i.succ) = fun i => X i.castSucc := funext fun i => i.elim0
  simp only [differential, consFace, snocFace, snocIso, LinearMap.sub_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.sub_apply, scalar_sub, scalar_comp, scalar_whiskerLeft,
    scalar_whiskerRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_leftUnitor_hom,
    scalar_leftUnitor_inv, mul_one, one_mul]
  rw [h, sub_self]
  rfl

/-- In degree `1` the differential of the functor `TensorCat.ScalarPoint.unitFunctor k M` is that
of the inhomogeneous cochains of the monoid: `(d g)(a, b) = g b - g (a b) + g a`. -/
theorem differential_one_ofFun (g : M → k) (X : Fin 2 → Discrete M) :
    scalar (differential k (unitFunctor k M) 1 (ofFun k M 1 fun m => g (m 0)) X) =
      g (X 1).as - g ((X 0).as * (X 1).as) + g (X 0).as := by
  simp only [differential, consFace, snocFace, snocIso, mergeFace_zero_apply, headMergeIso,
    headMergeTuple, consTuple_zero, as_tensor, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    scalar_add, scalar_smul, scalar_comp, scalar_whiskerLeft,
    scalar_whiskerRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    scalar_associator_hom, scalar_associator_inv,
    scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_leftUnitor_hom,
    scalar_leftUnitor_inv, scalar_unitFunctor_μIso_hom, scalar_unitFunctor_μIso_inv,
    mul_one, one_mul, scalar_ofFun, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    Fin.succ_zero_eq_one, Fin.castSucc_zero, add_zero, pow_succ, pow_zero, neg_one_mul,
    mul_neg, neg_neg, sub_eq_add_neg]

/-- In degree `2` the differential of the functor `TensorCat.ScalarPoint.unitFunctor k M` is that
of the inhomogeneous cochains of the monoid:
`(d g)(a, b, c) = g (b, c) - g (a b, c) + g (a, b c) - g (a, b)`. -/
theorem differential_two_ofFun (g : M → M → k) (X : Fin 3 → Discrete M) :
    scalar (differential k (unitFunctor k M) 2 (ofFun k M 2 fun m => g (m 0) (m 1)) X) =
      g (X 1).as (X 2).as - g ((X 0).as * (X 1).as) (X 2).as +
        g (X 0).as ((X 1).as * (X 2).as) - g (X 0).as (X 1).as := by
  simp only [differential, consFace, snocFace, snocIso, mergeFace_zero_apply,
    mergeFace_one_apply, headMergeIso, consTuple_one, headMergeTuple, consTuple_zero,
    consTuple_succ, as_tensor, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    scalar_add, scalar_smul, scalar_comp, scalar_whiskerLeft,
    scalar_whiskerRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    scalar_associator_hom, scalar_associator_inv,
    scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_leftUnitor_hom,
    scalar_leftUnitor_inv, scalar_unitFunctor_μIso_hom, scalar_unitFunctor_μIso_inv,
    mul_one, one_mul, scalar_ofFun, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one, add_zero,
    Fin.val_succ, pow_succ, pow_zero, neg_one_mul, mul_neg, neg_neg, sub_eq_add_neg]
  simp only [add_assoc]

/-- The cocycles of degree `1` of the functor `TensorCat.ScalarPoint.unitFunctor k M` are the
functions `g` with `g (a b) = g a + g b`. -/
theorem ofFun_mem_cocycles_one_iff (g : M → k) :
    ofFun k M 1 (fun m => g (m 0)) ∈ cocycles k (unitFunctor k M) 1 ↔
      ∀ a b, g (a * b) = g a + g b := by
  constructor
  · rintro ⟨-, h⟩ a b
    have h2 := differential_one_ofFun k M g ![⟨a⟩, ⟨b⟩]
    rw [h] at h2
    have h3 : (0 : k) = g b - g (a * b) + g a := h2
    linear_combination h3
  · intro h
    refine ⟨(cochains_unitFunctor k M 1).symm ▸ Submodule.mem_top, funext fun X => hom_ext ?_⟩
    rw [differential_one_ofFun, h]
    change _ = (0 : k)
    ring

/-- A cocycle of degree `1` of the functor `TensorCat.ScalarPoint.unitFunctor k M` has the class
zero only if it is zero: the first cohomology is the module of the additive functions. -/
theorem mk_ofFun_one_eq_zero_iff (g : M → k)
    (h : ofFun k M 1 (fun m => g (m 0)) ∈ cocycles k (unitFunctor k M) 1) :
    mk k (unitFunctor k M) 1 ⟨_, h⟩ = 0 ↔ g = 0 := by
  rw [mk_eq_zero_iff]
  constructor
  · rintro ⟨f, -, hf⟩
    rw [differential_zero_unitFunctor] at hf
    funext a
    exact (congrArg (fun F' => scalar (F' fun _ => ⟨a⟩)) hf).symm
  · rintro rfl
    exact zero_mem _

/-- The integer of an element of the additive group of the integers, written
multiplicatively, as a rational number. -/
def intValue (a : Multiplicative ℤ) : ℚ := (Multiplicative.toAdd a : ℤ)

/-- The integer of a product is the sum of the integers. -/
theorem intValue_mul (a b : Multiplicative ℤ) : intValue (a * b) = intValue a + intValue b :=
  Int.cast_add _ _

/-- The integer of the generator is one. -/
theorem intValue_ofAdd_one : intValue (Multiplicative.ofAdd 1) = 1 := Int.cast_one

/-- The first cohomology of the integers over the rationals is not zero: the function that
sends an integer to itself is a cocycle and no coboundary. -/
theorem nontrivial_one_integers :
    Nontrivial (DavydovYetterCohomology ℚ (unitFunctor ℚ (Multiplicative ℤ)) 1) := by
  have h : ofFun ℚ (Multiplicative ℤ) 1 (fun m => intValue (m 0)) ∈
      cocycles ℚ (unitFunctor ℚ (Multiplicative ℤ)) 1 :=
    (ofFun_mem_cocycles_one_iff ℚ (Multiplicative ℤ) intValue).2 intValue_mul
  refine ⟨⟨mk ℚ _ 1 ⟨_, h⟩, 0, fun h0 => ?_⟩⟩
  have h1 := congrFun ((mk_ofFun_one_eq_zero_iff ℚ (Multiplicative ℤ) intValue h).1 h0)
    (Multiplicative.ofAdd 1)
  rw [intValue_ofAdd_one] at h1
  exact one_ne_zero h1

/-- The square function on the integers is not a cocycle: it is not additive. -/
theorem square_not_mem_cocycles :
    ofFun ℚ (Multiplicative ℤ) 1 (fun m => intValue (m 0) ^ 2) ∉
      cocycles ℚ (unitFunctor ℚ (Multiplicative ℤ)) 1 := fun h => by
  have h1 := (ofFun_mem_cocycles_one_iff ℚ (Multiplicative ℤ) (fun a => intValue a ^ 2)).1 h
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  rw [intValue_mul, intValue_ofAdd_one] at h1
  norm_num at h1

/-- The differential of a function of one element is the function
`(a, b) ↦ g b - g (a b) + g a` of two elements. -/
theorem differential_ofFun_one (g : M → k) :
    differential k (unitFunctor k M) 1 (ofFun k M 1 fun m => g (m 0)) =
      ofFun k M 2 fun m => g (m 1) - g (m 0 * m 1) + g (m 0) :=
  funext fun X => hom_ext (differential_one_ofFun k M g X)

/-- The differential of the differential of a function of one element is zero. -/
theorem differential_differential_ofFun_one (g : M → k) :
    differential k (unitFunctor k M) 2
      (differential k (unitFunctor k M) 1 (ofFun k M 1 fun m => g (m 0))) = 0 := by
  rw [differential_ofFun_one]
  refine funext fun X => hom_ext ?_
  rw [differential_two_ofFun k M (fun a b => g b - g (a * b) + g a) X, mul_assoc]
  change _ = (0 : k)
  ring

/-- The differential of a function of one element is a cocycle of degree `2` with the class
zero, although the differential itself need not be zero. -/
theorem mk_differential_ofFun_one (g : M → k) :
    ∃ h : differential k (unitFunctor k M) 1 (ofFun k M 1 fun m => g (m 0)) ∈
      cocycles k (unitFunctor k M) 2, mk k (unitFunctor k M) 2 ⟨_, h⟩ = 0 := by
  have h : differential k (unitFunctor k M) 1 (ofFun k M 1 fun m => g (m 0)) ∈
      cocycles k (unitFunctor k M) 2 :=
    ⟨(cochains_unitFunctor k M 2).symm ▸ Submodule.mem_top,
      differential_differential_ofFun_one k M g⟩
  exact ⟨h, mk_differential k _ 1 _ ((cochains_unitFunctor k M 1).symm ▸ Submodule.mem_top) h⟩

end Monoid

section Vec

variable (k : Type u) [Field k]

/-- Every endomorphism of the unit object of the category of finite-dimensional vector spaces
is a scalar. -/
theorem exists_smul_id_unit (g : 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k)) :
    ∃ c : k, g = c • 𝟙 _ := by
  refine ⟨(g.hom.hom : k →ₗ[k] k) 1, FGModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  change (g.hom.hom : k →ₗ[k] k) 1 = ((g.hom.hom : k →ₗ[k] k) 1) • (1 : k)
  rw [smul_eq_mul, mul_one]

/-- The morphism from the unit object of the category of finite-dimensional vector spaces to
the space `V` that sends `1` to the vector `v`. -/
noncomputable def pointHom (V : FGModuleCat k) (v : V) : 𝟙_ (FGModuleCat k) ⟶ V :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))

/-- The morphism that sends `1` to `v`, tensored with the identity of the unit object, sends
`1 ⊗ r` to `v ⊗ r`. -/
theorem pointHom_tensor (V : FGModuleCat k) (v : V) (r : k) :
    (pointHom k V v ⊗ₘ 𝟙 (𝟙_ (FGModuleCat k))).hom.hom ((1 : k) ⊗ₜ[k] r) = v ⊗ₜ[k] r := by
  change (LinearMap.toSpanSingleton k V v) (1 : k) ⊗ₜ[k] r = v ⊗ₜ[k] r
  rw [LinearMap.toSpanSingleton_apply, one_smul]

/-- Two endomorphisms of `V ⊗ 𝟙` in the category of finite-dimensional vector spaces that agree
on the pure tensors are equal. -/
theorem hom_ext_tensor_unit {V : FGModuleCat k}
    {g h : V ⊗ 𝟙_ (FGModuleCat k) ⟶ V ⊗ 𝟙_ (FGModuleCat k)}
    (H : ∀ (v : V) (r : k), g.hom.hom (v ⊗ₜ[k] r) = h.hom.hom (v ⊗ₜ[k] r)) : g = h :=
  FGModuleCat.hom_ext (TensorProduct.ext' H)

/-- A cochain of degree `1` of the identity functor of the category of finite-dimensional vector
spaces is a scalar family: a natural endomorphism of the identity functor is decided by its
value at the unit object, where it is a scalar. -/
theorem exists_eq_smulId_of_mem_cochains_one (f : Family (𝟭 (FGModuleCat k)) 1)
    (hf : f ∈ cochains k (𝟭 (FGModuleCat k)) 1) :
    ∃ c : k, f = smulId k (𝟭 (FGModuleCat k)) 1 c := by
  obtain ⟨c, hc⟩ := exists_smul_id_unit k
    ((λ_ (𝟙_ (FGModuleCat k))).inv ≫ (f (fun _ => 𝟙_ (FGModuleCat k)) :
      𝟙_ (FGModuleCat k) ⊗ 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) ⊗ 𝟙_ (FGModuleCat k)) ≫
        (λ_ _).hom)
  have hU : f (fun _ => 𝟙_ (FGModuleCat k)) = c • 𝟙 _ :=
    eq_smul_id_of_conj k (λ_ (𝟙_ (FGModuleCat k))) _ c hc
  refine ⟨c, funext fun X => ?_⟩
  obtain ⟨V, rfl⟩ : ∃ V : FGModuleCat k, X = fun _ => V :=
    ⟨X 0, funext fun i => congrArg X (Subsingleton.elim i 0)⟩
  refine hom_ext_tensor_unit k fun v r => ?_
  have h := hf (X := fun _ => 𝟙_ (FGModuleCat k)) (Y := fun _ => V) fun _ => pointHom k V v
  rw [hU, Linear.smul_comp, Category.id_comp] at h
  have h3 := congrArg (fun g => g.hom.hom ((1 : k) ⊗ₜ[k] r)) h
  change c • (pointHom k V v ⊗ₘ 𝟙 (𝟙_ (FGModuleCat k))).hom.hom ((1 : k) ⊗ₜ[k] r) =
    (f fun _ => V).hom.hom
      ((pointHom k V v ⊗ₘ 𝟙 (𝟙_ (FGModuleCat k))).hom.hom ((1 : k) ⊗ₜ[k] r)) at h3
  rw [pointHom_tensor] at h3
  exact h3.symm

/-- The scalar multiples of the identity of the unit object of the category of
finite-dimensional vector spaces are distinct for distinct scalars. -/
theorem smul_id_unit_injective :
    Function.Injective fun c : k => c • 𝟙 (𝟙_ (FGModuleCat k)) := fun c c' h => by
  have h1 := congrArg (fun g : 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) =>
    (g.hom.hom : k →ₗ[k] k) 1) h
  change c • (1 : k) = c' • (1 : k) at h1
  rwa [smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1

/-- The zeroth cohomology of the category of finite-dimensional vector spaces is the ground
field: the scalars are cocycles of degree `0`, their classes are distinct, and there is no
other class. -/
theorem bijective_mk_smulId_zero :
    Function.Bijective fun c : k => mk k (𝟭 (FGModuleCat k)) 0
      ⟨smulId k (𝟭 (FGModuleCat k)) 0 c, smulId_mem_cocycles_zero k _ c⟩ := by
  constructor
  · intro c c' h
    have h1 := congrArg Subtype.val (mk_zero_injective k (𝟭 (FGModuleCat k)) h)
    exact smul_id_unit_injective k (congrFun h1 Fin.elim0)
  · intro x
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨c, hc⟩ := exists_smul_id_unit k ((z : Family (𝟭 (FGModuleCat k)) 0) Fin.elim0)
    refine ⟨c, congrArg (mk k (𝟭 (FGModuleCat k)) 0) (Subtype.ext (funext fun X => ?_))⟩
    obtain rfl : X = Fin.elim0 := Subsingleton.elim _ _
    exact hc.symm

/-- The category of finite-dimensional vector spaces has no cocycle of degree `1` but zero: a
cochain of degree `1` is a scalar `c`, and its differential is the scalar `c` again. -/
theorem cocycles_one_vec : cocycles k (𝟭 (FGModuleCat k)) 1 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  obtain ⟨c, rfl⟩ := exists_eq_smulId_of_mem_cochains_one k f hf.1
  have h := congrFun hf.2 fun _ => 𝟙_ (FGModuleCat k)
  rw [differential_one_smulId] at h
  have hc : c = 0 := smul_id_unit_injective k (a₂ := 0) <| by
    change c • 𝟙 (𝟙_ (FGModuleCat k)) = (0 : k) • 𝟙 (𝟙_ (FGModuleCat k))
    rw [zero_smul]
    exact smul_id_eq_zero_of_iso k
      (whiskerLeftIso (𝟙_ (FGModuleCat k)) (λ_ (𝟙_ (FGModuleCat k))) ≪≫ λ_ _) c h
  rw [hc]
  exact funext fun X => zero_smul k _

/-- The first cohomology of the category of finite-dimensional vector spaces is zero. -/
theorem subsingleton_one_vec :
    Subsingleton (DavydovYetterCohomology k (𝟭 (FGModuleCat k)) 1) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨z', rfl⟩ := Submodule.mkQ_surjective _ y
  have h : ∀ w : cocycles k (𝟭 (FGModuleCat k)) 1, w = 0 := fun w =>
    Subtype.ext ((Submodule.mem_bot k).1 (cocycles_one_vec k ▸ w.2))
  rw [h z, h z']

/-- The family of degree `1` that is the identity at the spaces of dimension one and zero at
all others. -/
noncomputable def dimOneFamily : Family (𝟭 (FGModuleCat k)) 1 :=
  fun X => if Module.finrank k (X 0) = 1 then 𝟙 _ else 0

/-- A family that is not natural is no cochain: the family that is the identity at the spaces
of dimension one and zero at all others does not commute with the map from the unit object to
the plane that sends `1` to `(1, 0)`. -/
theorem dimOneFamily_notMem_cochains :
    dimOneFamily k ∉ cochains k (𝟭 (FGModuleCat k)) 1 := fun hf => by
  have h := hf (X := fun _ => 𝟙_ (FGModuleCat k)) (Y := fun _ => FGModuleCat.of k (k × k))
    fun _ => pointHom k (FGModuleCat.of k (k × k)) (1, 0)
  have h1 : dimOneFamily k (fun _ => 𝟙_ (FGModuleCat k)) = 𝟙 _ :=
    if_pos (Module.finrank_self k)
  have h2 : dimOneFamily k (fun _ => FGModuleCat.of k (k × k)) = 0 :=
    if_neg (by
      change Module.finrank k (k × k) ≠ 1
      rw [Module.finrank_prod, Module.finrank_self]
      exact by decide)
  rw [h1, h2, Category.id_comp, Limits.comp_zero] at h
  have h3 := congrArg (fun g => g.hom.hom ((1 : k) ⊗ₜ[k] (1 : k))) h
  change (pointHom k (FGModuleCat.of k (k × k)) (1, 0) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat k))).hom.hom
    ((1 : k) ⊗ₜ[k] (1 : k)) = 0 at h3
  rw [pointHom_tensor] at h3
  have h4 := congrArg (fun t => (TensorProduct.rid k (k × k) t).1) h3
  change (1 : k) • (1 : k) = 0 at h4
  rw [smul_eq_mul, mul_one] at h4
  exact one_ne_zero h4

/-- The coboundaries of degree `2` of the category of finite-dimensional vector spaces are
cocycles: they are the differentials of the cochains, and not of the families that are not
natural, such as the family that is the identity at the spaces of dimension one and zero at
all others, whose differential is not natural. -/
theorem coboundaries_two_le_cocycles_vec :
    coboundaries k (𝟭 (FGModuleCat k)) 2 ≤ cocycles k (𝟭 (FGModuleCat k)) 2 :=
  coboundaries_two_le_cocycles k _

end Vec

end TensorCat.DavydovYetterCohomology.Sanity
