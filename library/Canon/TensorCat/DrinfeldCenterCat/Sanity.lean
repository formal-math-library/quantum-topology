/-
Tests for the Drinfeld centre as a linear monoidal category.
-/
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.FurtherTheory.DrinfeldCenterExamples
import Canon.Lemmas.FurtherTheory.DrinfeldCenterModules
import Canon.Lemmas.FusionFieldTheory.Separable.CentralSection
import Canon.Lemmas.TensorCat.Shimizu.CentreExact
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.DrinfeldCenterCat
import Canon.TensorCat.TC.Vect

/-!
# Tests for the bundled Drinfeld centre

* Sums, scalar multiples and tensor products of morphisms lie over those of the underlying
  morphisms, the tensor unit lies over the tensor unit, and the forgetful functor is linear and
  faithful; a bilinear linear structure is the inherited one as soon as it is on the unit.
* The objects are the objects of `C` with a half-braiding, the morphisms are the morphisms of `C`
  that commute with the half-braidings (Müger, (3.5)), the half-braiding of a tensor product and of
  the unit are those of (3.6) and Definition 3.4; the unit property (3.3), the formula (3.9), and
  the half-braidings of direct sums and retracts in Lemmas 3.6 and 3.7.
* The braiding at `X`, `Y` is the half-braiding of `X` at `Y`.
* The centre of an abelian category with exact tensor product, in particular of an abelian rigid
  category, is abelian with exact forgetful functor.
* In a rigid category the dual of an object carries the half-braiding (3.10), with the evaluation
  and coevaluation of `C`, and it is the only half-braiding for which they are morphisms.
* The centre of the modules over a commutative algebra is the category of modules itself: every
  half-braiding is the flip. The centre of finite-dimensional vector spaces is that category, so
  it has one invertible object up to isomorphism.
* The unit has only scalar endomorphisms when that of `C` has, and is then simple if it was; the
  centre has finite direct sums and split idempotents when `C` has (Müger, Lemmas 3.5 to 3.7);
  in a pivotal category every object of the centre has a two-sided dual lying over the dual,
  with the pivot under the double dual (Proposition 3.9), and the centre is spherical with the
  dimensions of the underlying objects when `C` is.
* The toric code: for the category of spaces graded by the group with two elements the bundled
  centre has exactly four simple objects up to isomorphism, multiplying as the group of pairs, a
  monodromy `-1`, and so is not symmetric.
-/

noncomputable section

namespace TensorCat.DrinfeldCenterCatSanity

open CategoryTheory MonoidalCategory DrinfeldCenter

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The forgetful functor is linear. -/
theorem forget_map_add_smul {X Y : linearMonoidalCat k C} (r : k) (f g : X ⟶ Y) :
    (DrinfeldCenter.forget C).map (r • f + g) =
      r • (DrinfeldCenter.forget C).map f + (DrinfeldCenter.forget C).map g :=
  (forget_map_add _ _).trans (congrArg (· + _) (forget_map_smul k r f))

/-- The forgetful functor is faithful. -/
theorem forget_map_eq_iff {X Y : linearMonoidalCat k C} (f g : X ⟶ Y) :
    (DrinfeldCenter.forget C).map f = (DrinfeldCenter.forget C).map g ↔ f = g :=
  ⟨DrinfeldCenter.hom_ext, fun h => h ▸ rfl⟩

/-- The forgetful functor keeps tensor products of objects and the unit. -/
theorem forget_obj_tensor_unit (X Y : linearMonoidalCat k C) :
    (DrinfeldCenter.forget C).obj (X ⊗ Y) =
        (DrinfeldCenter.forget C).obj X ⊗ (DrinfeldCenter.forget C).obj Y ∧
      (DrinfeldCenter.forget C).obj (𝟙_ (linearMonoidalCat k C)) = 𝟙_ C :=
  ⟨rfl, rfl⟩

/-- The forgetful functor keeps tensor products of morphisms. -/
theorem forget_map_tensorHom {X X' Y Y' : linearMonoidalCat k C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (DrinfeldCenter.forget C).map
        (MonoidalCategoryStruct.tensorHom (C := linearMonoidalCat k C) f g) =
      (DrinfeldCenter.forget C).map f ⊗ₘ (DrinfeldCenter.forget C).map g :=
  rfl

/-- The tensor product of two endomorphisms keeps the order of its factors. -/
theorem forget_map_tensorHom_endo {X : linearMonoidalCat k C} (f g : X ⟶ X) :
    ((DrinfeldCenter.forget C).map (MonoidalCategoryStruct.tensorHom
        (C := linearMonoidalCat k C) f g) :
        (DrinfeldCenter.forget C).obj X ⊗ (DrinfeldCenter.forget C).obj X ⟶
          (DrinfeldCenter.forget C).obj X ⊗ (DrinfeldCenter.forget C).obj X) =
      (DrinfeldCenter.forget C).map f ⊗ₘ (DrinfeldCenter.forget C).map g :=
  rfl

/-- The braiding lies over the half-braiding of its first argument. -/
theorem forget_map_braiding (X Y : linearMonoidalCat k C) :
    (DrinfeldCenter.forget C).map (β_ X Y).hom =
      (halfBraiding X ((DrinfeldCenter.forget C).obj Y)).hom :=
  rfl

/-- The additive and linear structures of the bundle are the inherited ones, the only pair for
which sums and scalar multiples lie over those of `C`. -/
theorem linear_eq_inherited (P : Preadditive (DrinfeldCenter C))
    (L : @Linear k _ (DrinfeldCenter C) _ P) (h : @IsInherited k _ C _ _ _ _ P L) :
    P = (linearMonoidalCat k C).preadditive ∧ HEq L (linearMonoidalCat k C).linear := by
  obtain rfl : P = instPreadditive := IsInherited.preadditive_eq h
  exact ⟨rfl, heq_of_eq (IsInherited.linear_eq h)⟩

/-- A bilinear monoidal category has its scalars from the endomorphisms of the unit: a linear
structure on the centre with bilinear tensor product is that of the bundle as soon as the multiples
of the identity of the unit lie over those of `C`. -/
theorem linear_eq_of_unit (L : Linear k (DrinfeldCenter C))
    (hL : @MonoidalLinear k _ (DrinfeldCenter C) _ _ L _ _)
    (h : ∀ r : k, (DrinfeldCenter.forget C).map
        ((L.homModule _ _).toSMul.smul r (𝟙 (𝟙_ (DrinfeldCenter C)))) = r • 𝟙 (𝟙_ C)) :
    L = (linearMonoidalCat k C).linear := by
  have hu : ∀ r : k, (L.homModule _ _).toSMul.smul r (𝟙 (𝟙_ (DrinfeldCenter C))) =
      ((instLinear k).homModule _ _).toSMul.smul r (𝟙 (𝟙_ (DrinfeldCenter C))) :=
    fun r => DrinfeldCenter.hom_ext (h r)
  have key : ∀ (M : Linear k (DrinfeldCenter C)),
      @MonoidalLinear k _ (DrinfeldCenter C) _ _ M _ _ → ∀ {X Y : DrinfeldCenter C} (r : k)
        (f : X ⟶ Y), (M.homModule X Y).toSMul.smul r f =
          (λ_ X).inv ≫ (M.homModule _ _).toSMul.smul r (𝟙 (𝟙_ (DrinfeldCenter C))) ▷ X ≫
            (λ_ X).hom ≫ f := by
    intro M hM X Y r f
    let := M
    have := hM
    change r • f = (λ_ X).inv ≫ (r • 𝟙 (𝟙_ (DrinfeldCenter C))) ▷ X ≫ (λ_ X).hom ≫ f
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Iso.inv_hom_id_assoc]
  refine IsInherited.linear_eq (L := L) ⟨fun f g => forget_map_add f g, fun {X Y} r f => ?_⟩
  change (DrinfeldCenter.forget C).map ((L.homModule X Y).toSMul.smul r f) = _
  rw [key L hL r f, hu, ← key (instLinear k) inferInstance r f]
  exact forget_map_smul k r f

/-- The unit of the centre has only scalar endomorphisms when that of `C` has. -/
theorem unit_end_scalar (h : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ r : k, f = r • 𝟙 (𝟙_ C))
    (f : 𝟙_ (linearMonoidalCat k C) ⟶ 𝟙_ (linearMonoidalCat k C)) :
    ∃ r : k, f = r • 𝟙 (𝟙_ (linearMonoidalCat k C)) := by
  obtain ⟨r, hr⟩ := h ((DrinfeldCenter.forget C).map f)
  exact ⟨r, DrinfeldCenter.hom_ext hr⟩

/-- The unit of the centre is simple when that of `C` is. -/
theorem unit_simple [Simple (𝟙_ C)] {Y : linearMonoidalCat k C}
    (f : Y ⟶ 𝟙_ (linearMonoidalCat k C)) [Mono ((DrinfeldCenter.forget C).map f)] :
    IsIso f ↔ f ≠ 0 := by
  let Y' : DrinfeldCenter C := Y
  let f' : Y' ⟶ 𝟙_ (DrinfeldCenter C) := f
  let g : (DrinfeldCenter.forget C).obj Y' ⟶ 𝟙_ C := (DrinfeldCenter.forget C).map f'
  have : Mono g := inferInstanceAs (Mono ((DrinfeldCenter.forget C).map f))
  constructor
  · intro hf h
    have hf' : IsIso f' := hf
    have hg : IsIso g := inferInstanceAs (IsIso ((DrinfeldCenter.forget C).map f'))
    exact (Simple.mono_isIso_iff_nonzero g).1 hg
      (by change (DrinfeldCenter.forget C).map f' = 0; rw [show f' = 0 from h]; rfl)
  · intro hf
    have hg : IsIso ((DrinfeldCenter.forget C).map f') :=
      (Simple.mono_isIso_iff_nonzero g).2 fun h => hf (DrinfeldCenter.hom_ext h)
    exact (isIso_of_reflects_iso f' (DrinfeldCenter.forget C) : IsIso f')

/-- Lemma 3.5: in a rigid category with kernels the unit of the centre is simple when that of `C`
is, for every monomorphism of the centre. -/
theorem unit_simple_of_mono [RigidCategory C] [Limits.HasKernels C] [Simple (𝟙_ C)]
    {Y : linearMonoidalCat k C} (f : Y ⟶ 𝟙_ (linearMonoidalCat k C)) [Mono f] :
    IsIso f ↔ f ≠ 0 :=
  have : Mono ((DrinfeldCenter.forget C).map f) :=
    @FusionFieldTheory.Separable.mono_forget_map C _ _ _ _ _ _ Y _ f ‹Mono f›
  unit_simple k f

/-- Every half-braiding of an object gives an object of the centre over it, with that
half-braiding. -/
theorem forget_surjective_on_pairs (X : C) (b : HalfBraiding X) :
    ∃ Z : linearMonoidalCat k C, (DrinfeldCenter.forget C).obj Z = X ∧
      ∀ U : C, HEq (halfBraiding Z U) (b.β U) :=
  ⟨DrinfeldCenter.mk X b, rfl, fun _ => HEq.rfl⟩

/-- A morphism comes from the centre exactly when it commutes with the half-braidings. -/
theorem forget_range_eq_commuting {X Y : linearMonoidalCat k C}
    (t : (DrinfeldCenter.forget C).obj X ⟶ (DrinfeldCenter.forget C).obj Y) :
    (∃ f : X ⟶ Y, (DrinfeldCenter.forget C).map f = t) ↔
      ∀ U : C, t ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ t :=
  ⟨fun ⟨f, hf⟩ U => hf ▸ halfBraiding_comm f U, fun h => ⟨DrinfeldCenter.homMk t h, rfl⟩⟩

/-- The half-braiding of a tensor product is the composite of the two half-braidings, and that
of the unit is the one of the unitors. -/
theorem halfBraiding_tensor_unit (X Y : linearMonoidalCat k C) (U : C) :
    (halfBraiding (X ⊗ Y) U).hom =
        (α_ _ _ _).hom ≫ (DrinfeldCenter.forget C).obj X ◁ (halfBraiding Y U).hom ≫
          (α_ _ _ _).inv ≫ (halfBraiding X U).hom ▷ (DrinfeldCenter.forget C).obj Y ≫
            (α_ _ _ _).hom ∧
      (halfBraiding (𝟙_ (linearMonoidalCat k C)) U).hom = (λ_ U).hom ≫ (ρ_ U).inv :=
  ⟨rfl, rfl⟩

/-- Proposition 3.9: the dual of an object of the centre of a rigid category lies over the dual,
its half-braiding is the composite (3.10) of the coevaluation, the inverse half-braiding and the
evaluation, the coevaluation and the evaluation are those of `C`, and this is the only
half-braiding on the dual with which the coevaluation is a morphism of the centre. -/
theorem dual_halfBraiding [RigidCategory C] (X : linearMonoidalCat k C) :
    let A : C := (DrinfeldCenter.forget C).obj X
    ∃ b : HalfBraiding (Aᘁ : C),
      (∀ U : C, (b.β U).hom =
        (ρ_ ((Aᘁ : C) ⊗ U)).inv ≫ ((Aᘁ : C) ⊗ U) ◁ η_ A (Aᘁ : C) ≫
          (α_ (Aᘁ : C) U (A ⊗ (Aᘁ : C))).hom ≫ (Aᘁ : C) ◁ (α_ U A (Aᘁ : C)).inv ≫
            (Aᘁ : C) ◁ (halfBraiding X U).inv ▷ (Aᘁ : C) ≫
              (Aᘁ : C) ◁ (α_ A U (Aᘁ : C)).hom ≫ (α_ (Aᘁ : C) A (U ⊗ (Aᘁ : C))).inv ≫
                ε_ A (Aᘁ : C) ▷ (U ⊗ (Aᘁ : C)) ≫ (λ_ (U ⊗ (Aᘁ : C))).hom) ∧
      (∃ p : ExactPairing (C := linearMonoidalCat k C) X (DrinfeldCenter.mk (Aᘁ : C) b),
        (DrinfeldCenter.forget C).map p.coevaluation' = η_ A (Aᘁ : C) ∧
          (DrinfeldCenter.forget C).map p.evaluation' = ε_ A (Aᘁ : C)) ∧
      ∀ b' : HalfBraiding (Aᘁ : C),
        (∃ c : 𝟙_ (linearMonoidalCat k C) ⟶
            MonoidalCategoryStruct.tensorObj (C := linearMonoidalCat k C) X
              (DrinfeldCenter.mk (Aᘁ : C) b'),
          (DrinfeldCenter.forget C).map c = η_ A (Aᘁ : C)) →
        ∀ U : C, b'.β U = b.β U := by
  intro A
  let X' : DrinfeldCenter C := X
  let Y : DrinfeldCenter C := X'ᘁ
  let p : ExactPairing X' Y := inferInstance
  let b : HalfBraiding (Aᘁ : C) := (show Center C from Y).2
  refine ⟨b, fun U => ExactPairing.rotate_eq_comp A (Aᘁ : C) (halfBraiding X U).inv,
    ⟨p, rfl, rfl⟩, ?_⟩
  rintro b' ⟨c, hc⟩ U
  refine Iso.ext (?_ : _ = ExactPairing.rotate A (Aᘁ : C) (halfBraiding X U).inv)
  refine ExactPairing.eq_rotate _ _ _ _ ?_
  have h := halfBraiding_comm c U
  rw [hc] at h
  have h₁ : η_ A (Aᘁ : C) ▷ U ≫ (α_ A (Aᘁ : C) U).hom ≫ A ◁ (b'.β U).hom ≫
      (α_ A U (Aᘁ : C)).inv ≫ (halfBraiding X U).hom ▷ (Aᘁ : C) ≫ (α_ U A (Aᘁ : C)).hom =
        ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ A (Aᘁ : C) := h
  have h₂ := congrArg (fun t => (λ_ U).inv ≫ t ≫ (α_ U A (Aᘁ : C)).inv ≫
    (halfBraiding X U).inv ▷ (Aᘁ : C) ≫ (α_ A U (Aᘁ : C)).hom) h₁
  simpa [← comp_whiskerRight_assoc] using h₂

/-- The unit property (3.3): at the unit the half-braiding of every object is the canonical
isomorphism. -/
theorem halfBraiding_at_unit (X : linearMonoidalCat k C) :
    (halfBraiding X (𝟙_ C)).hom =
      (ρ_ ((DrinfeldCenter.forget C).obj X)).hom ≫ (λ_ ((DrinfeldCenter.forget C).obj X)).inv :=
  HalfBraiding.β_tensorUnit_hom_eq (show Center C from X).2

/-- Lemma 3.8: at an object `U` with a dual `U'` the half-braiding is determined by its inverse at
`U'` through the formula (3.9). -/
theorem halfBraiding_eq_bent_inverse (Y : linearMonoidalCat k C) (U U' : C) [ExactPairing U U'] :
    let A : C := (DrinfeldCenter.forget C).obj Y
    (halfBraiding Y U).hom =
      (λ_ (A ⊗ U)).inv ≫ η_ U U' ▷ (A ⊗ U) ≫ (α_ (U ⊗ U') A U).inv ≫ (α_ U U' A).hom ▷ U ≫
        (U ◁ (halfBraiding Y U').inv) ▷ U ≫ (α_ U A U').inv ▷ U ≫ (α_ (U ⊗ A) U' U).hom ≫
          (U ⊗ A) ◁ ε_ U U' ≫ (ρ_ (U ⊗ A)).hom :=
  HalfBraiding.β_hom_eq_rotateLeft (show Center C from Y).2 U U'

/-- Lemma 3.6: a direct sum in `C` of the underlying objects is a direct sum in the centre, with
the summed half-braiding. -/
theorem directSum_halfBraiding {J : Type} [Fintype J] (F : J → linearMonoidalCat k C)
    (b : Limits.Bicone fun j => (DrinfeldCenter.forget C).obj (F j))
    (hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt) :
    ∃ (h : HalfBraiding b.pt) (i : ∀ j, F j ⟶ (DrinfeldCenter.mk b.pt h : linearMonoidalCat k C))
        (p : ∀ j, (DrinfeldCenter.mk b.pt h : linearMonoidalCat k C) ⟶ F j),
      (∀ U : C, (h.β U).hom =
        ∑ j, b.π j ▷ U ≫ (halfBraiding (F j) U).hom ≫ U ◁ b.ι j) ∧
      ∀ j, (DrinfeldCenter.forget C).map (i j) = b.ι j ∧
        (DrinfeldCenter.forget C).map (p j) = b.π j :=
  ⟨CenterBiproduct.halfBraidingPt F b hb, CenterBiproduct.ι F b hb, CenterBiproduct.π F b hb,
    fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Lemma 3.7: a retract in `C` cut out by an idempotent of the centre is a retract in the centre,
with the conjugated half-braiding. -/
theorem retract_halfBraiding (Y : linearMonoidalCat k C) (e : Y ⟶ Y) {U : C}
    (v : U ⟶ (DrinfeldCenter.forget C).obj Y) (w : (DrinfeldCenter.forget C).obj Y ⟶ U)
    (hvw : v ≫ w = 𝟙 U) (hwv : w ≫ v = (DrinfeldCenter.forget C).map e) :
    ∃ (h : HalfBraiding U) (i : (DrinfeldCenter.mk U h : linearMonoidalCat k C) ⟶ Y)
        (p : Y ⟶ (DrinfeldCenter.mk U h : linearMonoidalCat k C)),
      (∀ X : C, (h.β X).hom = v ▷ X ≫ (halfBraiding Y X).hom ≫ X ◁ w) ∧ p ≫ i = e := by
  have hcomm : ∀ X : C, (w ≫ v) ▷ X ≫ (halfBraiding Y X).hom =
      (halfBraiding Y X).hom ≫ X ◁ (w ≫ v) := fun X => by
    rw [hwv]
    exact halfBraiding_comm e X
  exact ⟨CenterRetract.halfBraidingPt Y v w hvw hcomm, CenterRetract.incl Y v w hvw hcomm,
    CenterRetract.proj Y v w hvw hcomm, fun _ => rfl, DrinfeldCenter.hom_ext hwv⟩

/-- The centre has finite biproducts when `C` has. -/
theorem hasFiniteBiproducts [Limits.HasFiniteBiproducts C] :
    Limits.HasFiniteBiproducts (linearMonoidalCat k C) :=
  CenterBiproduct.hasFiniteBiproducts

/-- The centre is idempotent complete when `C` is. -/
theorem isIdempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete (linearMonoidalCat k C) :=
  CenterRetract.isIdempotentComplete

/-- An object of the centre of a pivotal category has a dual over the dual, and is isomorphic
to its double dual over the pivotal structure. -/
theorem pivotal [RigidCategory C] [PivotalCategoryB C] (X : linearMonoidalCat k C) :
    ∃ (Y Z : linearMonoidalCat k C) (_ : ExactPairing X Y) (_ : ExactPairing Y X) (e : X ≅ Z),
      (DrinfeldCenter.forget C).obj Y = ((DrinfeldCenter.forget C).obj X)ᘁ ∧
        HEq ((DrinfeldCenter.forget C).map e.hom)
          (PivotalCategoryB.pivotalIso ((DrinfeldCenter.forget C).obj X)).hom := by
  let X' : DrinfeldCenter C := X
  let Y : DrinfeldCenter C := X'ᘁ
  let Z : DrinfeldCenter C := Yᘁ
  let p : X' ≅ Z := PivotalCategoryB.pivotalIso X'
  exact ⟨Y, Z, (show ExactPairing X' Y from inferInstance),
    @exactPairingCongrRight _ _ _ Y X' Z inferInstance p, p, rfl,
    HEq.rfl⟩

/-- Proposition 3.9: the two-sided dual of an object of the centre of a pivotal category has the
evaluations and coevaluations of `C` on both sides. -/
theorem pivotal_evaluations [RigidCategory C] [PivotalCategoryB C] (X : linearMonoidalCat k C) :
    let A : C := (DrinfeldCenter.forget C).obj X
    let π : A ≅ ((Aᘁ : C)ᘁ : C) := PivotalCategoryB.pivotalIso A
    ∃ (b : HalfBraiding (Aᘁ : C))
      (p : ExactPairing (C := linearMonoidalCat k C) X (DrinfeldCenter.mk (Aᘁ : C) b))
      (q : ExactPairing (C := linearMonoidalCat k C) (DrinfeldCenter.mk (Aᘁ : C) b) X),
      (DrinfeldCenter.forget C).map p.coevaluation' = η_ A (Aᘁ : C) ∧
        (DrinfeldCenter.forget C).map p.evaluation' = ε_ A (Aᘁ : C) ∧
        (DrinfeldCenter.forget C).map q.coevaluation' =
          η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁ π.inv ∧
        (DrinfeldCenter.forget C).map q.evaluation' =
          π.hom ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
  intro A π
  let X' : DrinfeldCenter C := X
  let Y : DrinfeldCenter C := X'ᘁ
  let Z : DrinfeldCenter C := Yᘁ
  let p : X' ≅ Z := PivotalCategoryB.pivotalIso X'
  exact ⟨(show Center C from Y).2, (show ExactPairing X' Y from inferInstance),
    @exactPairingCongrRight _ _ _ Y X' Z inferInstance p, rfl, rfl, rfl, rfl⟩

/-- The centre of a spherical category is spherical, with the dimensions of the underlying
objects. -/
theorem spherical [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] :
    ∃ (_ : RigidCategory (linearMonoidalCat k C))
      (_ : PivotalCategoryB (linearMonoidalCat k C)),
      IsSpherical (linearMonoidalCat k C) ∧
        ∀ X : linearMonoidalCat k C, (DrinfeldCenter.forget C).map (PivotalCategoryB.dim X) =
          PivotalCategoryB.dim ((DrinfeldCenter.forget C).obj X) :=
  ⟨inferInstanceAs (RigidCategory (DrinfeldCenter C)),
    inferInstanceAs (PivotalCategoryB (DrinfeldCenter C)),
    inferInstanceAs (IsSpherical (DrinfeldCenter C)), fun X => forget_map_dim X⟩

/-- The category of spaces graded by the group with two elements. -/
abbrev Toric (k : Type w) [Field k] : Type 1 :=
  VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)

/-- The centre of the toric code category is a fusion category. -/
theorem toric_isFusion (k : Type) [Field k] [CharZero k] :
    IsFusion k (linearMonoidalCat k (Toric k)) :=
  VecG.isFusion_drinfeldCenter (G := Multiplicative (ZMod 2)) (by simp)

/-- The centre of the toric code category has four non-isomorphic simple objects. -/
theorem toric_four_simples (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 → linearMonoidalCat k (Toric k),
      (∀ t, Simple (X t)) ∧ ∀ s t, Nonempty (X s ≅ X t) → s = t := by
  obtain ⟨X, hs, hu, -⟩ := VecG.exists_toric_simples_drinfeldCenter k h2
  exact ⟨X, hs, fun s t h => (hu (X s) (hs s)).unique ⟨Iso.refl _⟩ h⟩

/-- The centre of the toric code category has four simple objects, which multiply as the group
`ℤ/2 × ℤ/2`, and every simple object is one of them. -/
theorem toric_simples_complete (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 → linearMonoidalCat k (Toric k),
      (∀ t, Simple (X t)) ∧ (∀ Y : linearMonoidalCat k (Toric k), Simple Y →
        ∃! t, Nonempty (Y ≅ X t)) ∧ ∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t) := by
  obtain ⟨X, hs, hu, hm, -⟩ := VecG.exists_toric_simples_drinfeldCenter k h2
  exact ⟨X, hs, hu, hm⟩

/-- Two simple objects of the centre of the toric code category have monodromy `-1`. -/
theorem toric_monodromy (h2 : (2 : k) ≠ 0) :
    ∃ X Y : linearMonoidalCat k (Toric k),
      (β_ X Y).hom ≫ (β_ Y X).hom = (-1 : k) • 𝟙 (X ⊗ Y) := by
  obtain ⟨X, -, -, -, -, -, h⟩ := VecG.exists_toric_simples_drinfeldCenter k h2
  exact ⟨X (1, 0), X (0, 1), h⟩

/-- The centre of the toric code category is not symmetric. -/
theorem toric_not_symmetric (h2 : (2 : k) ≠ 0) :
    ¬ ∀ X Y : linearMonoidalCat k (Toric k), (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  intro H
  obtain ⟨X, hs, hu, hm, -, -, h⟩ := VecG.exists_toric_simples_drinfeldCenter k h2
  have e := (H (X (1, 0)) (X (0, 1))).symm.trans h
  obtain ⟨i⟩ := hm (1, 0) (0, 1)
  have := hs ((1, 0) + (0, 1))
  have : Simple (X (1, 0) ⊗ X (0, 1)) := Simple.of_iso i.symm
  have e' : (2 : k) • 𝟙 (X (1, 0) ⊗ X (0, 1)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [show 𝟙 (X (1, 0) ⊗ X (0, 1)) = (-1 : k) • 𝟙 (X (1, 0) ⊗ X (0, 1)) from e]
    rw [neg_one_smul, neg_add_cancel]
  exact id_nonzero _ ((smul_eq_zero.1 e').resolve_left h2)

/-- The centre of an abelian category with exact tensor product is abelian with the inherited
addition, and kernels and cokernels are those of `C`
(Müger's remark after Lemma 3.5). -/
theorem abelian (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ U : C, Limits.PreservesFiniteLimits (tensorLeft U)]
    [∀ U : C, Limits.PreservesFiniteLimits (tensorRight U)]
    [∀ U : C, Limits.PreservesFiniteColimits (tensorLeft U)]
    [∀ U : C, Limits.PreservesFiniteColimits (tensorRight U)] :
    (∃ a : Abelian (linearMonoidalCat k C),
        a.toPreadditive = (linearMonoidalCat k C).preadditive) ∧
      Limits.PreservesFiniteLimits (C := linearMonoidalCat k C) (DrinfeldCenter.forget C) ∧
        Limits.PreservesFiniteColimits (C := linearMonoidalCat k C) (DrinfeldCenter.forget C) :=
  FurtherTheory.exists_abelian_drinfeldCenter C

/-- The centre of a rigid abelian category is abelian, compatibly with its addition, and the
forgetful functor is exact. -/
theorem abelian_of_rigid (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
    (∃ a : Abelian (linearMonoidalCat k C),
        a.toPreadditive = (linearMonoidalCat k C).preadditive) ∧
      Limits.PreservesFiniteLimits (C := linearMonoidalCat k C) (DrinfeldCenter.forget C) ∧
        Limits.PreservesFiniteColimits (C := linearMonoidalCat k C) (DrinfeldCenter.forget C) :=
  DrinfeldCenter.exists_abelian_and_exact_forget C

section Modules

attribute [local instance] FurtherTheory.monoidalLinear_moduleCat

/-- The centre of `R`-mod, `R` a commutative algebra over `k`, is `R`-mod: every half-braiding is
the flip `x ⊗ u ↦ u ⊗ x`, and the functor equipping a module with it is an equivalence. -/
theorem moduleCat_centre (R : Type u) [CommRing R] [Algebra k R] :
    (∀ (X : linearMonoidalCat k (ModuleCat.{u} R)) (U : ModuleCat.{u} R)
        (x : (DrinfeldCenter.forget (ModuleCat.{u} R)).obj X) (y : U),
        (halfBraiding X U).hom.hom (x ⊗ₜ[R] y) = y ⊗ₜ[R] x) ∧
      ∃ (F : ModuleCat.{u} R ⥤ linearMonoidalCat k (ModuleCat.{u} R)) (_ : F.Braided),
        F.IsEquivalence ∧ F.Additive ∧ F.Linear k := by
  exact ⟨fun X U x y => FurtherTheory.halfBraiding_moduleCat_tmul (Sigma.snd X) U x y,
    DrinfeldCenter.ofBraided (ModuleCat.{u} R), DrinfeldCenter.ofBraidedBraided _,
    FurtherTheory.ofBraided_moduleCat_isEquivalence,
    ⟨fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl⟩, ⟨fun _ _ => DrinfeldCenter.hom_ext rfl⟩⟩

end Modules

/-- The centre of finite-dimensional vector spaces is that category. -/
theorem vec_centre (k : Type w) [Field k] :
    ∃ (F : FGModuleCat.{w} k ⥤ linearMonoidalCat k (FGModuleCat.{w} k)) (_ : F.Braided),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear k :=
  ⟨DrinfeldCenter.ofBraided (FGModuleCat.{w} k), DrinfeldCenter.ofBraidedBraided _,
    isEquivalence_ofBraided (unitDetects_fgModuleCat k),
    ⟨fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl⟩, ⟨fun _ _ => DrinfeldCenter.hom_ext rfl⟩⟩

/-- A line has one half-braiding, so the centre of vector spaces has one invertible object up to
isomorphism. -/
theorem vec_invertible_unique (k : Type w) [Field k]
    (X : linearMonoidalCat k (FGModuleCat.{w} k))
    (hX : ∃ Y, Nonempty (X ⊗ Y ≅ 𝟙_ (linearMonoidalCat k (FGModuleCat.{w} k)))) :
    Nonempty (X ≅ 𝟙_ (linearMonoidalCat k (FGModuleCat.{w} k))) := by
  obtain ⟨Y, ⟨e⟩⟩ := hX
  let G := DrinfeldCenter.forget (FGModuleCat.{w} k)
  let X' : DrinfeldCenter (FGModuleCat.{w} k) := X
  let Y' : DrinfeldCenter (FGModuleCat.{w} k) := Y
  have e' : X' ⊗ Y' ≅ 𝟙_ (DrinfeldCenter (FGModuleCat.{w} k)) := e
  obtain ⟨A, hA⟩ : ∃ A, A = G.obj X' := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = G.obj Y' := ⟨_, rfl⟩
  have g : A ⊗ B ≅ 𝟙_ (FGModuleCat.{w} k) := by subst hA; subst hB; exact G.mapIso e'
  have d : (TensorProduct k A B) ≃ₗ[k] k := FGModuleCat.isoToLinearEquiv g
  have : Module.Finite k A := A.property
  have : Module.Finite k B := B.property
  have hd : Module.finrank k A = 1 := by
    have := d.finrank_eq
    rw [Module.finrank_tensorProduct, Module.finrank_self] at this
    exact Nat.eq_one_of_mul_eq_one_right this
  have v₀ : A ≅ 𝟙_ (FGModuleCat.{w} k) :=
    (LinearEquiv.ofFinrankEq A k (hd.trans (Module.finrank_self k).symm)).toFGModuleCatIso
  let v : G.obj X' ≅ 𝟙_ (FGModuleCat.{w} k) := eqToIso hA.symm ≪≫ v₀
  have comm : ∀ U, v.hom ▷ U ≫ (halfBraiding (𝟙_ (DrinfeldCenter (FGModuleCat.{w} k))) U).hom =
      (halfBraiding X' U).hom ≫ U ◁ v.hom := fun U => by
    have h₁ : (halfBraiding X' U).hom = (β_ (G.obj X') U).hom :=
      halfBraiding_hom_eq_braiding (unitDetects_fgModuleCat k) (show Center _ from X').2 U
    have h₂ : (halfBraiding (𝟙_ (DrinfeldCenter (FGModuleCat.{w} k))) U).hom =
        (β_ (𝟙_ (FGModuleCat.{w} k)) U).hom :=
      halfBraiding_hom_eq_braiding (unitDetects_fgModuleCat k)
        (show Center _ from 𝟙_ (DrinfeldCenter (FGModuleCat.{w} k))).2 U
    rw [h₁, h₂]
    exact BraidedCategory.braiding_naturality_left v.hom U
  let f : X' ⟶ 𝟙_ (DrinfeldCenter (FGModuleCat.{w} k)) := DrinfeldCenter.homMk v.hom comm
  have : IsIso (G.map f) := inferInstanceAs (IsIso v.hom)
  have : IsIso f := isIso_of_reflects_iso f G
  exact ⟨@asIso _ _ _ _ f this⟩

end TensorCat.DrinfeldCenterCatSanity

end
