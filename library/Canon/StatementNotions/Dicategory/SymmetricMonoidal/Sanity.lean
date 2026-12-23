/-
Tests for the monoidal homotopy category of a dicategory object.
-/
import Canon.StatementNotions.Dicategory.HoCat.Sanity
import Canon.StatementNotions.Dicategory.SymmetricMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tests for the monoidal homotopy category of a dicategory object

The tensor product of the classes of two 1-morphisms is the class of every 1-morphism isomorphic to
the tensor product of the 1-cells, so it depends on no choice, and likewise for the class that an
isomorphism of 0-cells gives. For conformal nets the tensor product of objects is that of nets.
Weights up to a congruence multiply, and so do the elements of the monoid, in their order. An
element has a dual exactly when it has an inverse up to degree.
-/

noncomputable section

namespace StatementNotions.HoCatMonoidalSanity

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory HoCat
  HoCatSanity

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

/-! ### Tensor products of classes -/

section General

universe u v

variable {C : Dicategory smc.{u, v}} {a a' b b' : C.C₀.carrier}

/-- **The tensor product of two classes is the class of every 1-morphism isomorphic to the tensor
product of the 1-cells**, over the comparisons of tensor products of sources and of targets. -/
theorem tensorHom_oneClass (D : HomBicategory C a a') (E : HomBicategory C b b')
    (F : HomBicategory C (a ⊗ b) (a' ⊗ b'))
    (h : HasSquare C (Smc.tensorator C.s₀ D.1 E.1).hom (Smc.tensorator C.t₀ D.1 E.1).hom F.1
      (D.1 ⊗ E.1)) :
    oneClass D ⊗ₘ oneClass E = oneClass F := by
  obtain ⟨D, rfl, rfl⟩ := D
  obtain ⟨E, rfl, rfl⟩ := E
  exact oneClass_eq_of_hasSquare (((hasSquare_tensorOne _ _).trans
    (IsomorphicOver.symm (φ := Smc.tensorator ..) (ψ := Smc.tensorator ..) h)).congr
      (isEqUpTo_of_eq (Iso.hom_inv_id _)) (isEqUpTo_of_eq (Iso.hom_inv_id _)))

/-- **An isomorphism of 0-cells gives the class of every 1-morphism isomorphic to the identity of
its source**, over an identity and the isomorphism. -/
theorem map_companionFunctor {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
    {a b : C.C₀.carrier} (φ : a ≅ b) (F : HomBicategory C a b)
    (h : HasSquare C (𝟙 a) φ.hom (C.idCell₁ a) F.1) :
    (companionFunctor C).map φ.hom = oneClass F :=
  oneClass_eq_of_hasSquare (((IsomorphicOver.symm (φ := Iso.refl a)
    (hasSquare_companionOne φ.hom)).trans h).congr (isEqUpTo_of_eq (Category.comp_id _))
      (isEqUpTo_of_eq φ.inv_hom_id))

/-- **The associator and the unitors are those of the 0-cells.** -/
theorem constraints_eq (X Y Z : HoCat C) :
    α_ X Y Z = (companionFunctor C).mapIso (α_ X.cell Y.cell Z.cell) ∧
      λ_ X = (companionFunctor C).mapIso (λ_ X.cell) ∧
        ρ_ X = (companionFunctor C).mapIso (ρ_ X.cell) :=
  ⟨rfl, rfl, rfl⟩

end General

/-! ### Conformal nets -/

section Nets

open ConformalNets

/-- The tensor product of objects of equal symmetric monoidal categories. -/
theorem heq_tensorObj {X Y : smc.{1, 0}.Obj} (h : X = Y) {a b : X.carrier} {A B : Y.carrier}
    (ha : HEq a A) (hb : HEq b B) : HEq (a ⊗ b) (A ⊗ B) := by
  cases h; cases ha; cases hb
  rfl

/-- **The tensor product of nets is their spatial tensor product.** -/
theorem tensorObj_net {T : SpatialTensor} {C : Dicategory smc.{1, 0}}
    (h : HasNetTensorCells T C.toCells) {A B : FiniteNet} {a b : C.C₀.carrier} (ha : HEq a A)
    (hb : HEq b B) :
    HEq ((⟨a⟩ : HoCat C) ⊗ ⟨b⟩).cell (T.monoidalNet.tensorObj A B) :=
  heq_tensorObj (Y := T.netObj) h.eq.1.1 ha hb

end Nets

/-! ### Weights up to a congruence -/

section Graded

open Graded

variable {N Q M : Type} [Monoid N] [CommMonoid Q] [CommMonoid M] {d : N →* Q} {r : Con M}
  {a a' b b' c : N}

variable (d r) in
/-- **The tensor product of two elements is their product**, in this order. -/
theorem tensorObj_el (a b : N) : el d r a ⊗ el d r b = el d r (a * b) := rfl

/-- **The unit is the element `1`.** -/
theorem tensorUnit_eq : 𝟙_ (HoCat (Graded.dicategory d r)) = el d r 1 := rfl

/-- **The weights of a tensor product multiply.** -/
theorem tensorHom_arrow (h : d a = d a') (h' : d b = d b') (m n : M) :
    oneClass (arrow r h m) ⊗ₘ oneClass (arrow r h' n) =
      oneClass (arrow r (by rw [map_mul, map_mul, h, h'] : d (a * b) = d (a' * b')) (m * n)) :=
  tensorHom_oneClass _ _ _ ⟨Iso.refl _, DegreeCategory.isEqUpTo d rfl rfl,
    DegreeCategory.isEqUpTo d rfl rfl⟩

/-- **The associator has the weight `1`.** -/
theorem associator_el (a b c : N) : (α_ (el d r a) (el d r b) (el d r c)).hom =
    oneClass (arrow r (congrArg d (mul_assoc a b c)) 1) :=
  map_companionFunctor (MonoidalCategory.associator _ _ _) _ ⟨DegreeCategory.iso rfl,
    DegreeCategory.isEqUpTo d rfl rfl, DegreeCategory.isEqUpTo d rfl rfl⟩

/-- The class of the weight `1`. -/
def one (h : d a = d b) : el d r a ⟶ el d r b := oneClass (arrow r h 1)

/-- A morphism has the weight `1`. -/
def HasWeightOne {X Y : HoCat (Graded.dicategory d r)} (f : X ⟶ Y) : Prop :=
  ∃ h : d (DegreeCategory.val X.cell) = d (DegreeCategory.val Y.cell), f = one h

namespace HasWeightOne

variable {X Y Z : HoCat (Graded.dicategory d r)} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Weights multiply. -/
theorem comp (hf : HasWeightOne f) (hg : HasWeightOne g) : HasWeightOne (f ≫ g) := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  exact ⟨h.trans h', (oneClass_arrow_comp h h' 1 1).1.trans (by rw [one_mul]; rfl)⟩

/-- A product with an object on the left keeps the weight. -/
theorem whiskerLeft (hf : HasWeightOne f) (Z : HoCat (Graded.dicategory d r)) :
    HasWeightOne (Z ◁ f) := by
  obtain ⟨h, rfl⟩ := hf
  exact ⟨_, (id_tensorHom Z _).symm.trans
    ((tensorHom_arrow rfl h 1 1).trans (by rw [one_mul]; rfl))⟩

/-- A product with an object on the right keeps the weight. -/
theorem whiskerRight (hf : HasWeightOne f) (Z : HoCat (Graded.dicategory d r)) :
    HasWeightOne (f ▷ Z) := by
  obtain ⟨h, rfl⟩ := hf
  exact ⟨_, (tensorHom_id _ Z).symm.trans
    ((tensorHom_arrow h rfl 1 1).trans (by rw [one_mul]; rfl))⟩

/-- The inverse of the weight `1` is `1`. -/
theorem inv {i : X ≅ Y} (hi : HasWeightOne i.hom) : HasWeightOne i.inv := by
  obtain ⟨h, hi⟩ := hi
  refine ⟨h.symm, Iso.inv_ext ?_⟩
  rw [hi]
  exact (oneClass_arrow_comp h h.symm 1 1).1.trans (by rw [one_mul]; rfl)

end HasWeightOne

/-- Associators have the weight `1`. -/
theorem hasWeightOne_associator (X Y Z : HoCat (Graded.dicategory d r)) :
    HasWeightOne (α_ X Y Z).hom :=
  ⟨_, associator_el _ _ _⟩

/-- Left unitors have the weight `1`. -/
theorem hasWeightOne_leftUnitor (X : HoCat (Graded.dicategory d r)) : HasWeightOne (λ_ X).hom :=
  ⟨congrArg d (one_mul _), map_companionFunctor (MonoidalCategory.leftUnitor _) _
    ⟨DegreeCategory.iso rfl, DegreeCategory.isEqUpTo d rfl rfl, DegreeCategory.isEqUpTo d rfl rfl⟩⟩

/-- Right unitors have the weight `1`. -/
theorem hasWeightOne_rightUnitor (X : HoCat (Graded.dicategory d r)) : HasWeightOne (ρ_ X).hom :=
  ⟨congrArg d (mul_one _), map_companionFunctor (MonoidalCategory.rightUnitor _) _
    ⟨DegreeCategory.iso rfl, DegreeCategory.isEqUpTo d rfl rfl, DegreeCategory.isEqUpTo d rfl rfl⟩⟩

/-- There is at most one morphism of the weight `1` between two objects. -/
theorem eq_of_hasWeightOne {X Y : HoCat (Graded.dicategory d r)} {f g : X ⟶ Y}
    (hf : HasWeightOne f) (hg : HasWeightOne g) : f = g := by
  obtain ⟨_, rfl⟩ := hf
  obtain ⟨_, rfl⟩ := hg
  rfl

/-- Two elements whose product has the degree `1` are dual. -/
@[instance_reducible]
def exactPairing (h : d (a * b) = 1) : ExactPairing (el d r a) (el d r b) :=
  have h' : d (b * a) = 1 := by rw [map_mul, mul_comm, ← map_mul, h]
  have η : HasWeightOne (X := 𝟙_ _) (Y := el d r a ⊗ el d r b) (one ((map_one d).trans h.symm)) :=
    ⟨_, rfl⟩
  have ε : HasWeightOne (X := el d r b ⊗ el d r a) (Y := 𝟙_ _) (one (h'.trans (map_one d).symm)) :=
    ⟨_, rfl⟩
  { coevaluation' := _
    evaluation' := _
    coevaluation_evaluation' := eq_of_hasWeightOne
      ((η.whiskerLeft _).comp ((hasWeightOne_associator _ _ _).inv.comp (ε.whiskerRight _)))
      ((hasWeightOne_rightUnitor _).comp (hasWeightOne_leftUnitor _).inv)
    evaluation_coevaluation' := eq_of_hasWeightOne
      ((η.whiskerRight _).comp ((hasWeightOne_associator _ _ _).comp (ε.whiskerLeft _)))
      ((hasWeightOne_leftUnitor _).comp (hasWeightOne_rightUnitor _).inv) }

/-- **An element has a dual when it has an inverse up to degree.** -/
theorem nonempty_hasRightDual_iff :
    Nonempty (HasRightDual (el d r a)) ↔ ∃ b, d (a * b) = 1 := by
  constructor
  · rintro ⟨⟨Y, hY⟩⟩
    obtain ⟨h, -⟩ := exists_oneClass_eq (a := 1) (b := a * DegreeCategory.val Y.cell)
      (ExactPairing.coevaluation (el d r a) Y)
    exact ⟨_, h.symm.trans (map_one d)⟩
  · rintro ⟨b, h⟩
    exact ⟨{ rightDual := _, exact := exactPairing h }⟩

end Graded

end StatementNotions.HoCatMonoidalSanity

end
