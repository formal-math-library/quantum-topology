import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitFixedEnds
import Canon.Lemmas.StandardForms.AnySize.OnObjectsLevels
import Canon.StandardForms.AnySize.Noncompact

/-!
# Adjunctions on a family of objects have fixed ends

In the full sub-(∞,2)-category on a family of objects the objects are the labels and have no loops.
So the ends of 1-morphisms and 2-morphisms cannot move there, and the adjunctions by which
`StandardForms.AnySize.IsRightAdjointArrow` and `IsCounitArrow` are defined are given by a unit and a
counit that satisfy the two triangle identities.

## Main results

* `StandardForms.AnySize.isPinned_onObjects`: nothing can move.
* `StandardForms.AnySize.isAdjunctionCellOf_onObjects_iff`, `isAdjointPair_onObjects_iff`: the
  adjunctions.
* `StandardForms.AnySize.isAdjunctionOn_iff`, `CobordismProgram.isAdjunctionOn_iff`: those of which the
  counits are taken in the noncompact cobordism hypothesis.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace StandardForms.AnySize

variable (X : NUpleSimplicialSpace.{w} 2) {ι : Type w} (x : ι → X.Obj)

/-- The labels of the objects. -/
def onObjectsMark : (onObjects X x) _⦋0⦌ ⟶ discreteSpace ι where
  app b := onObjectsLabel X x b.unop ≫
    vertexPower.π (op ⦋0⦌) ((SimplicialObject.const (Type w)).obj ι) (0 : Fin 1)
  naturality b b' θ := by
    let ψ : (op ⦋0⦌, oneEntryIndex.op.obj b) ⟶ (op ⦋0⦌, oneEntryIndex.op.obj b') :=
      (𝟙 _, oneEntryIndex.op.map θ)
    let V := Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X))
    let L := Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))
    have h : ((onObjects X x) _⦋0⦌).map θ ≫ onObjectsLabel X x b'.unop =
        onObjectsLabel X x b.unop :=
      (hoPullback.map_snd _ _ _ (V.naturality ψ).symm (L.naturality ψ).symm).trans
        (Category.comp_id _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.comp_id _).symm)

variable {X}

/-- The full sub-(∞,2)-category on a family has the labels as its objects. -/
theorem isMarked_onObjects (hX : IsNUpleSegal X) : IsMarked (onObjectsMark X x) where
  row := isSegalSpace_onObjects_obj x hX
  column b := (isSegalSpace_onObjects_flip_obj x hX b).of_iso
    (NatIso.ofComponents fun _ => Iso.refl _)
  mark b := by
    have : IsIso (vertexPower.π (op ⦋0⦌) ((SimplicialObject.const (Type w)).obj ι) (0 : Fin 1)) :=
      ⟨vertexPower.lift (op ⦋0⦌) fun _ => 𝟙 _, vertexPower.hom_ext fun v => by
        obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rw [Category.assoc, vertexPower.lift_π, Category.comp_id, Category.id_comp],
        vertexPower.lift_π _ _⟩
    exact (isWeakEquivalence_onObjects_labels X x b.unop).comp (isWeakEquivalence_of_isIso _)

/-- Nothing can move in the full sub-(∞,2)-category on a family of objects. -/
theorem isPinned_onObjects (hX : IsNUpleSegal X) : IsPinned (onObjects X x) :=
  (isMarked_onObjects x hX).isPinned

/-- **The adjunctions on a family of objects have fixed ends**: a 4-simplex presents one with unit
`η₀` and counit `ε₀` exactly when these satisfy the two triangle identities. -/
theorem isAdjunctionCellOf_onObjects_iff (hX : IsNUpleSegal X) {ω : levelPoint (onObjects X x) 4}
    {η₀ ε₀ : HoArrow ((onObjects X x) _⦋1⦌)} :
    let hW := isPinned_onObjects x hX
    IsTwoDualizableObject.IsAdjunctionCellOf (onObjects X x) ω η₀ ε₀ ↔
      ∃ (a : hW.Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
        (b : hW.Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3)) (_ : IsIso a) (_ : IsIso b)
        (η : hW.Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
        (ε : hW.Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)),
        hW.IsTriangleData a b η ε ∧ HoPoint.arrow η = η₀ ∧ HoPoint.arrow ε = ε₀ :=
  (isPinned_onObjects x hX).isAdjunctionCellOf_iff

open CobordismLow.DimensionTwo.DualPart in
/-- **Right adjoints on a family of objects.** Two 1-morphisms between labelled objects form an adjoint
pair exactly when they are adjoint in the homotopy 2-category. -/
theorem isAdjointPair_onObjects_iff (hX : IsNUpleSegal X)
    {a b : MarkedBicat (isMarked_onObjects x hX)} (f : a ⟶ b) (g : b ⟶ a) :
    AdmitsAdjoints.IsAdjointPair (onObjects X x) f.edge g.edge ↔
      Nonempty (Bicategory.Adjunction f g) :=
  (isMarked_onObjects x hX).isAdjointPair_iff f g

/-- The full sub-(∞,2)-category on two objects is the one on a family with two members. -/
theorem twoObjects_eq_onObjects (X : NUpleSimplicialSpace.{0} 2) (x : Fin 2 → X.Obj) :
    CobordismProgram.twoObjects X x = onObjects X x :=
  rfl

open CobordismLow.DimensionTwo.DualPart in
/-- **The adjunctions of the noncompact cobordism hypothesis**, for targets of any size: a 4-simplex
presents one with unit `η₀` and counit `ε₀` exactly when these are the unit and the counit of an
adjunction `f ⊣ g` of the homotopy 2-category, in the sense of Mathlib, read on its edges. -/
theorem isAdjunctionOn_iff (hX : IsNUpleSegal X) {a : ULift.{w} (Fin 2) → X.Obj}
    {ω : levelPoint (onObjects X a) 4} {η₀ ε₀ : HoArrow ((onObjects X a) _⦋1⦌)} :
    let h := isMarked_onObjects a hX
    IsAdjunctionOn X a ω η₀ ε₀ ↔
      ∃ (i j : MarkedBicat h) (f : i ⟶ j) (g : j ⟶ i) (adj : Bicategory.Adjunction f g)
        (B₀ : (⟨edgeOf _ ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point g)
        (A₁ : (⟨edgeOf _ ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point f)
        (B₂ : (⟨edgeOf _ ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point g)
        (_ : (⟨edgeOf _ ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point f),
        HoPoint.arrow (unitOn A₁ B₂ adj.unit) = η₀ ∧
          HoPoint.arrow (counitOn B₀ A₁ adj.counit) = ε₀ :=
  (isMarked_onObjects a hX).isAdjunctionCellOf_iff_exists_adjunction

end StandardForms.AnySize

open CobordismLow.DimensionTwo.DualPart in
/-- **The adjunctions of the noncompact cobordism hypothesis**: a 4-simplex presents one with unit
`η₀` and counit `ε₀` exactly when these are the unit and the counit of an adjunction `f ⊣ g` of the
homotopy 2-category, in the sense of Mathlib, read on its edges. -/
theorem CobordismProgram.isAdjunctionOn_iff {X : NUpleSimplicialSpace.{0} 2}
    (hX : IsNUpleSegal X) {a : Fin 2 → X.Obj} {ω : levelPoint (twoObjects X a) 4}
    {η₀ ε₀ : HoArrow ((twoObjects X a) _⦋1⦌)} :
    IsAdjunctionOn X a ω η₀ ε₀ ↔
      ∃ (i j : MarkedBicat (StandardForms.AnySize.isMarked_onObjects a hX)) (f : i ⟶ j) (g : j ⟶ i)
        (adj : Bicategory.Adjunction f g)
        (B₀ : (⟨edgeOf (StandardForms.AnySize.onObjects X a) ω 0 1⟩ :
          HoPoint ((StandardForms.AnySize.isMarked_onObjects a hX).isPinned.segal 1)) ≅ MarkedArr.point g)
        (A₁ : (⟨edgeOf (StandardForms.AnySize.onObjects X a) ω 1 2⟩ :
          HoPoint ((StandardForms.AnySize.isMarked_onObjects a hX).isPinned.segal 1)) ≅ MarkedArr.point f)
        (B₂ : (⟨edgeOf (StandardForms.AnySize.onObjects X a) ω 2 3⟩ :
          HoPoint ((StandardForms.AnySize.isMarked_onObjects a hX).isPinned.segal 1)) ≅ MarkedArr.point g)
        (_ : (⟨edgeOf (StandardForms.AnySize.onObjects X a) ω 3 4⟩ :
          HoPoint ((StandardForms.AnySize.isMarked_onObjects a hX).isPinned.segal 1)) ≅ MarkedArr.point f),
        HoPoint.arrow (unitOn A₁ B₂ adj.unit) = η₀ ∧
          HoPoint.arrow (counitOn B₀ A₁ adj.counit) = ε₀ :=
  (StandardForms.AnySize.isMarked_onObjects a hX).isAdjunctionCellOf_iff_exists_adjunction
