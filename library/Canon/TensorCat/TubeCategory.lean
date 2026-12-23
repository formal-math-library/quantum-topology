import Canon.Lemmas.Autonomous.ListTensor
import Canon.TensorCat.Basic
import Canon.TensorCat.Pivotal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The tube category of a fusion category

For a spherical fusion category `C`, the objects of `TensorCat.TubeCat k C` are the finite
families of coloured points on a circle, and its morphisms are combinations of cut nets. A cut
net is a morphism `X ⊗ V ⟶ W ⊗ X` of `C`, where `V` and `W` are the tensor products of the
colours of the two families and `X` is any object. The space of morphisms is the direct sum over
`X` of the spaces `X ⊗ V ⟶ W ⊗ X` modulo the slides, which move a morphism `φ : X ⟶ Y` from one
side to the other: the coend of `X, Y ↦ (X ⊗ V ⟶ W ⊗ Y)`. The cut nets form a category for every
linear monoidal category, `TensorCat.CutNetCat k C`.

These are the string nets on the annulus, cut along a radius through the base point of the circle:
`X` is the product of the colours of the strands that cross the radius, the rest of the net lies in
a rectangle and has a value `X ⊗ V ⟶ W ⊗ X` there, and a piece `φ` of the net may cross the radius.
The coloured graphs on the annulus modulo the local relations of discs form a category, and cutting
them is an equivalence from it to this one, `FurtherTheorems.AnnularNets.exists_equivalence_tubeCat`.

* `TensorCat.Tube.slide`, `TensorCat.Tube.Hom`, `TensorCat.Tube.mk`: the slides, the space of
  combinations of cut nets modulo the slides, and the class of a cut net.
* `TensorCat.Tube.comp`, `TensorCat.Tube.id`: the composition, which stacks cut nets, and the
  identity, with the laws of a category (`id_comp`, `comp_id`, `assoc`).
* `TensorCat.CutNetCat`, `TensorCat.CutNetCat.obj`, `TensorCat.CutNetCat.linearStructure`: the
  category of cut nets of a linear monoidal category, a list of colours as an object, its
  additive and its linear structure.
* `TensorCat.TubeCat`: the tube category of a spherical fusion category.
* `TensorCat.TubeCat.obj`: a list of colours as an object.
-/

universe w v u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory DirectSum

section

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace Tube

open scoped Classical in
/-- The slides: the span, in the direct sum over all objects `X` of the spaces of morphisms
`X ⊗ V ⟶ W ⊗ X`, of the differences of `φ ▷ V ≫ f` in the summand of `X` and `f ≫ W ◁ φ` in
the summand of `Y`, for all morphisms `φ : X ⟶ Y` and `f : Y ⊗ V ⟶ W ⊗ X`. -/
def slide (V W : C) : Submodule k (⨁ X : C, (X ⊗ V ⟶ W ⊗ X)) :=
  Submodule.span k {x | ∃ (X Y : C) (φ : X ⟶ Y) (f : Y ⊗ V ⟶ W ⊗ X),
    x = lof k C (fun X => (X ⊗ V ⟶ W ⊗ X)) X (φ ▷ V ≫ f) -
      lof k C (fun X => (X ⊗ V ⟶ W ⊗ X)) Y (f ≫ W ◁ φ)}

/-- The space of the combinations of cut nets from `V` to `W`: the direct sum over all objects
`X` of the spaces of morphisms `X ⊗ V ⟶ W ⊗ X`, modulo the slides. -/
abbrev Hom (V W : C) : Type (max u v) :=
  (⨁ X : C, (X ⊗ V ⟶ W ⊗ X)) ⧸ slide k V W

open scoped Classical in
/-- The class of a cut net `f : X ⊗ V ⟶ W ⊗ X`, taken in the summand of `X`, as a linear map. -/
def mk {V W : C} (X : C) : (X ⊗ V ⟶ W ⊗ X) →ₗ[k] Hom k V W :=
  (slide k V W).mkQ ∘ₗ lof k C (fun X => (X ⊗ V ⟶ W ⊗ X)) X

/-- Two cut nets stacked: `f : X ⊗ U ⟶ V ⊗ X` on the factors `X` and `U` of `(Y ⊗ X) ⊗ U`,
followed by `g : Y ⊗ V ⟶ W ⊗ Y` on the factors `Y` and `V`. The map is linear in `f` and in
`g`. -/
def stack {U V W : C} (X Y : C) :
    (X ⊗ U ⟶ V ⊗ X) →ₗ[k] (Y ⊗ V ⟶ W ⊗ Y) →ₗ[k] ((Y ⊗ X) ⊗ U ⟶ W ⊗ (Y ⊗ X)) :=
  LinearMap.mk₂ k
    (fun f g => (α_ Y X U).hom ≫ Y ◁ f ≫ (α_ Y V X).inv ≫ g ▷ X ≫ (α_ W Y X).hom)
    (by intro f f' g; simp [MonoidalPreadditive.whiskerLeft_add])
    (by intro c f g; simp [MonoidalLinear.whiskerLeft_smul])
    (by intro f g g'; simp [MonoidalPreadditive.add_whiskerRight])
    (by intro c f g; simp [MonoidalLinear.smul_whiskerRight])

open scoped Classical in
/-- Stacking on formal sums of cut nets: the bilinear map that sends `f` in the summand of
`X` and `g` in the summand of `Y` to `stack k X Y f g` in the summand of `Y ⊗ X`. -/
def comp₀ (U V W : C) :
    (⨁ X : C, (X ⊗ U ⟶ V ⊗ X)) →ₗ[k] (⨁ Y : C, (Y ⊗ V ⟶ W ⊗ Y)) →ₗ[k]
      (⨁ Z : C, (Z ⊗ U ⟶ W ⊗ Z)) :=
  toModule k C _ fun X => LinearMap.flip <| toModule k C _ fun Y => LinearMap.flip <|
    (stack k (U := U) (V := V) (W := W) X Y).compr₂ (lof k C (fun Z => (Z ⊗ U ⟶ W ⊗ Z)) (Y ⊗ X))

open scoped Classical in
theorem comp₀_lof_lof {U V W : C} (X Y : C) (f : X ⊗ U ⟶ V ⊗ X) (g : Y ⊗ V ⟶ W ⊗ Y) :
    comp₀ k U V W (lof k C (fun X => (X ⊗ U ⟶ V ⊗ X)) X f)
        (lof k C (fun Y => (Y ⊗ V ⟶ W ⊗ Y)) Y g) =
      lof k C (fun Z => (Z ⊗ U ⟶ W ⊗ Z)) (Y ⊗ X)
        ((α_ Y X U).hom ≫ Y ◁ f ≫ (α_ Y V X).inv ≫ g ▷ X ≫ (α_ W Y X).hom) := by
  simp [comp₀, stack, toModule_lof]

open scoped Classical in
/-- Stacking a slide before any formal sum gives a combination of slides. -/
theorem comp₀_mem_left {U V W : C} {x : ⨁ X : C, (X ⊗ U ⟶ V ⊗ X)} (hx : x ∈ slide k U V)
    (y : ⨁ Y : C, (Y ⊗ V ⟶ W ⊗ Y)) : comp₀ k U V W x y ∈ slide k U W := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, X', φ, f, rfl⟩ := hx
    induction y using DirectSum.induction_on with
    | zero => simp
    | of Y g =>
      rw [← lof_eq_of k, map_sub, LinearMap.sub_apply, comp₀_lof_lof, comp₀_lof_lof]
      refine Submodule.subset_span ⟨_, _, Y ◁ φ,
        (α_ Y X' U).hom ≫ Y ◁ f ≫ (α_ Y V X).inv ≫ g ▷ X ≫ (α_ W Y X).hom, ?_⟩
      congr 2
      · simp
      · simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        congr 2
        rw [← associator_naturality_right, ← whisker_exchange_assoc,
          associator_inv_naturality_right_assoc]
    | add y y' hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
  | zero => simp
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx

open scoped Classical in
/-- Stacking a slide after any formal sum gives a combination of slides. -/
theorem comp₀_mem_right {U V W : C} (x : ⨁ X : C, (X ⊗ U ⟶ V ⊗ X))
    {y : ⨁ Y : C, (Y ⊗ V ⟶ W ⊗ Y)} (hy : y ∈ slide k V W) : comp₀ k U V W x y ∈ slide k U W := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨Y, Y', φ, g, rfl⟩ := hy
    induction x using DirectSum.induction_on with
    | zero => simp
    | of X f =>
      rw [← lof_eq_of k, map_sub, comp₀_lof_lof, comp₀_lof_lof]
      refine Submodule.subset_span ⟨_, _, φ ▷ X,
        (α_ Y' X U).hom ≫ Y' ◁ f ≫ (α_ Y' V X).inv ≫ g ▷ X ≫ (α_ W Y X).hom, ?_⟩
      congr 2
      · simp only [Category.assoc, comp_whiskerRight]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc]
      · simp
    | add x x' hx hx' => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hx'
  | zero => simp
  | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

open scoped Classical in
/-- The composition, first from `U` to `V`, then from `V` to `W`: the bilinear map that stacking
of formal sums induces on the quotients by the slides. -/
def comp (U V W : C) : Hom k U V →ₗ[k] Hom k V W →ₗ[k] Hom k U W :=
  (slide k U V).liftQ
    (LinearMap.flip <| (slide k V W).liftQ
      (LinearMap.flip ((comp₀ k U V W).compr₂ (slide k U W).mkQ)) (by
        intro y hy
        rw [LinearMap.mem_ker]
        refine LinearMap.ext fun x => ?_
        exact (Submodule.Quotient.mk_eq_zero _).2 (comp₀_mem_right k x hy))) (by
    intro x hx
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun g => ?_
    induction g using Submodule.Quotient.induction_on with
    | H y => exact (Submodule.Quotient.mk_eq_zero _).2 (comp₀_mem_left k hx y))

/-- The identity of `V`: the class of the unitors `𝟙_ C ⊗ V ⟶ V ⊗ 𝟙_ C` in the summand of the
unit object. -/
def id (V : C) : Hom k V V :=
  mk k (𝟙_ C) ((λ_ V).hom ≫ (ρ_ V).inv)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism `φ` slides from one side of a cut net to the other. -/
theorem mk_slide {V W : C} {X Y : C} (φ : X ⟶ Y) (f : Y ⊗ V ⟶ W ⊗ X) :
    mk k X (φ ▷ V ≫ f) = mk k Y (f ≫ W ◁ φ) := by
  classical
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨X, Y, φ, f, ?_⟩)
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The object `X` of a cut net may be replaced by an isomorphic one. -/
theorem mk_conj {V W : C} {X Y : C} (e : X ≅ Y) (f : X ⊗ V ⟶ W ⊗ X) :
    mk k Y (e.inv ▷ V ≫ f ≫ W ◁ e.hom) = mk k X f := by
  rw [mk_slide, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Every element of the space is a sum of classes of cut nets. -/
theorem Hom.induction_on {V W : C} {p : Hom k V W → Prop} (a : Hom k V W) (zero : p 0)
    (mk : ∀ X f, p (mk k X f)) (add : ∀ a b, p a → p b → p (a + b)) : p a := by
  classical
  induction a using Submodule.Quotient.induction_on with
  | H x =>
    induction x using DirectSum.induction_on with
    | zero => exact zero
    | of X f => exact mk X f
    | add x y hx hy => exact add _ _ hx hy

/-- The composite of the classes of two cut nets is the class of the stacked one. -/
theorem comp_mk_mk {U V W : C} (X Y : C) (f : X ⊗ U ⟶ V ⊗ X) (g : Y ⊗ V ⟶ W ⊗ Y) :
    comp k U V W (mk k X f) (mk k Y g) =
      mk k (Y ⊗ X) ((α_ Y X U).hom ≫ Y ◁ f ≫ (α_ Y V X).inv ≫ g ▷ X ≫ (α_ W Y X).hom) := by
  classical
  change (slide k U W).mkQ (comp₀ k U V W (lof k C (fun X => (X ⊗ U ⟶ V ⊗ X)) X f)
    (lof k C (fun Y => (Y ⊗ V ⟶ W ⊗ Y)) Y g)) = _
  rw [comp₀_lof_lof]
  rfl

theorem id_comp {V W : C} (g : Hom k V W) : comp k V V W (id k V) g = g := by
  induction g using Hom.induction_on with
  | zero => simp
  | mk Y g =>
    rw [id, comp_mk_mk, ← mk_conj k (ρ_ Y) _]
    congr 1
    monoidal
  | add a b ha hb => rw [map_add, ha, hb]

theorem comp_id {U V : C} (f : Hom k U V) : comp k U V V f (id k V) = f := by
  induction f using Hom.induction_on with
  | zero => simp
  | mk X f =>
    rw [id, comp_mk_mk, ← mk_conj k (λ_ X) _]
    congr 1
    monoidal
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb]

theorem assoc {U V W T : C} (f : Hom k U V) (g : Hom k V W) (h : Hom k W T) :
    comp k U W T (comp k U V W f g) h = comp k U V T f (comp k V W T g h) := by
  induction f using Hom.induction_on with
  | zero => simp
  | mk X f =>
    induction g using Hom.induction_on with
    | zero => simp
    | mk Y g =>
      induction h using Hom.induction_on with
      | zero => simp
      | mk Z h =>
        rw [comp_mk_mk, comp_mk_mk, comp_mk_mk, comp_mk_mk, ← mk_conj k (α_ Z Y X) _]
        congr 1
        monoidal
      | add a b ha hb => simp only [map_add, ha, hb]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

end Tube

variable (C) in
/-- The category of cut nets with colours in a linear monoidal category `C` over `k`. An object is
a finite family of points on the circle coloured by objects of `C`, given as the list of its
colours. A morphism from `L` to `L'` is an element of the direct sum over all objects `X` of `C` of
the spaces of morphisms `X ⊗ V ⟶ W ⊗ X`, where `V` and `W` are the tensor products of the lists
`L` and `L'`, modulo the span of the differences of `φ ▷ V ≫ f` in the summand of `X` and
`f ≫ W ◁ φ` in the summand of `Y`, for `φ : X ⟶ Y` and `f : Y ⊗ V ⟶ W ⊗ X`. The composite of the
classes of `f : X ⊗ U ⟶ V ⊗ X` and `g : Y ⊗ V ⟶ W ⊗ Y` is the class, in the summand of `Y ⊗ X`, of
`f` on the factors `X`, `U` followed by `g` on the factors `Y`, `V`; the identity is the class of
the unitors in the summand of the unit object. -/
def CutNetCat : Cat.{max u v, u} :=
  @Cat.of (List C)
    { Hom := fun L L' =>
        Tube.Hom k (Autonomous.listObj (fun X : C => X) L) (Autonomous.listObj (fun X : C => X) L')
      id := fun _ => Tube.id k _
      comp := fun f g => Tube.comp k _ _ _ f g
      id_comp := Tube.id_comp k
      comp_id := Tube.comp_id k
      assoc := Tube.assoc k }

/-- The list `L` of colours as an object of the category of cut nets. -/
def CutNetCat.obj (L : List C) : CutNetCat k C :=
  L

/-- The additive structure and the `k`-linear structure of the category of cut nets: the sums and
the scalar multiples of their classes, in each of which stacking is linear. -/
@[reducible]
def CutNetCat.linearStructure : (_ : Preadditive (CutNetCat k C)) × Linear k (CutNetCat k C) :=
  letI additive : Preadditive (CutNetCat k C) :=
    { homGroup := fun _ _ => inferInstanceAs (AddCommGroup (Tube.Hom k _ _))
      add_comp := fun _ _ _ _ _ _ => LinearMap.map_add₂ (Tube.comp k _ _ _) _ _ _
      comp_add := fun _ _ _ _ _ _ => map_add (Tube.comp k _ _ _ _) _ _ }
  ⟨additive,
    { homModule := fun _ _ => inferInstanceAs (Module k (Tube.Hom k _ _))
      smul_comp := fun _ _ _ _ _ _ => LinearMap.map_smul₂ (Tube.comp k _ _ _) _ _ _
      comp_smul := fun _ _ _ _ _ _ => map_smul (Tube.comp k _ _ _ _) _ _ }⟩

instance : Preadditive (CutNetCat k C) :=
  (CutNetCat.linearStructure k).1

instance : Linear k (CutNetCat k C) :=
  (CutNetCat.linearStructure k).2

end

/-- The tube category of a spherical fusion category `C` over an algebraically closed field `k`
of characteristic zero: the category `TensorCat.CutNetCat k C` of cut nets with colours in `C`.
An object is a finite family of points on the circle coloured by objects of `C`, given as the
list of its colours. A morphism from `L` to `L'` is a combination of morphisms
`X ⊗ V ⟶ W ⊗ X` of `C`, where `V` and `W` are the tensor products of the two lists and `X` is any
object, modulo the slides of morphisms `X ⟶ Y` from one side to the other. These are the string
nets on the annulus, cut along a radius. Composition stacks cut nets.

See more: kirillov-string-net-turaev-viro p.18
Convention: this is the source's C′, the families of points of the standard circle off its base point p₀, listed by their colours counterclockwise from p₀; a net on the annulus is cut along the radius at p₀: X is the strands across it, f the net in the rectangle left, modulo slides across the radius. -/
def TubeCat (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] :
    Cat.{max u v, u} :=
  CutNetCat k C

section

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The list `L` of colours as an object of the tube category. -/
def TubeCat.obj (L : List C) : TubeCat k C :=
  CutNetCat.obj k L

instance : Preadditive (TubeCat k C) :=
  (CutNetCat.linearStructure k).1

instance : Linear k (TubeCat k C) :=
  (CutNetCat.linearStructure k).2

end

end TensorCat
