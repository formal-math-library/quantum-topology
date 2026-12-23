/-
Tests for the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.DefectAdjunctions
import Canon.Lemmas.StatementNotions.Dicategory.Graded
import Canon.Lemmas.StatementNotions.Dicategory.Ordered
import Canon.Lemmas.StatementNotions.Dicategory.OrderedCells
import Canon.StatementNotions.Dicategory.HomBicategory.Sanity
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the homotopy 2-category of a dicategory object

Its 1-morphisms are the 1-cells and its 2-morphisms the isomorphism classes of 2-cells. Its
associator is the class of every 2-cell that the horizontal associator gives. For conformal nets,
fusion composes defects up to isomorphism, and the evaluation and the coevaluation of a finite net
are adjoint on both sides. A braided monoidal category gives the isomorphism classes of its objects
under the tensor product, as the endomorphisms of an identity. In an ordered monoid two elements are
adjoint when their products are comparable with `1`.
-/

noncomputable section

namespace StatementNotions.HomotopyTwoCategorySanity

open CategoryTheory Bicategory FieldTheoryResults HomBicategory HomotopyOneCategory

/-! ### 1-cells and classes of 2-cells -/

section General

universe u v

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : C.C₀.carrier}
  {D E : HomBicategory C a b}

/-- A 1-cell as a 1-morphism. -/
abbrev one (D : HomBicategory C a b) : (⟨a⟩ : HomotopyTwoCategory C) ⟶ ⟨b⟩ := ⟨D⟩

/-- The class of a 2-cell. -/
abbrev two (h : D ⟶ E) : one D ⟶ one E := homMk h

/-- **Two 2-cells have one class when they are isomorphic.** -/
theorem two_eq_iff {h k : D ⟶ E} : two h = two k ↔ Nonempty (h ≅ k) := homMk_eq_iff

/-- **1-morphisms are isomorphic when the 1-cells are equivalent.** -/
theorem nonempty_iso_iff : Nonempty (one D ≅ one E) ↔ Equivalent _ D E :=
  nonempty_iso_iff_equivalent

/-- **The associator is the class of every 2-cell that the horizontal associator gives**, so it
depends on no choice. -/
theorem associator_eq_two {d : C.C₀.carrier} (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) (h : hcomp (hcomp D F) G ⟶ hcomp D (hcomp F G))
    (hh : CellClasses.IsCompanion C.toOperations
      (C.hassoc D.1 F.1 G.1 (composable D F) (composable F G)).hom h.1) :
    (α_ (one D) (one F) (one G)).hom = two h :=
  homMk_eq_of_sameClass ((isCompanion_assocOne D F G rfl rfl rfl _ _).sameClass hh
    (isEqUpTo_refl _))

end General

/-! ### Braided monoidal categories -/

section Braided

open HomBicategorySanity MonoidalCategory

variable {M : Type} [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

variable (M) in
/-- The only object. -/
abbrev pt : HomotopyTwoCategory (Dicategory.Sanity.braidedDicategory M) := ⟨point M⟩

/-- The class of an object of `M`. -/
def cls (x : M) : 𝟙 (pt M) ⟶ 𝟙 (pt M) := two (ofObj x)

/-- **The endomorphisms of the identity are the isomorphism classes of objects.** -/
theorem cls_surjective : Function.Surjective (cls (M := M)) :=
  Quotient.ind fun h => ⟨h.1, rfl⟩

/-- **Two objects have one class when they are isomorphic.** -/
theorem cls_eq_iff (x y : M) : cls x = cls y ↔ Nonempty (x ≅ y) :=
  two_eq_iff.trans
    ⟨fun ⟨i⟩ => ⟨⟨i.hom.1, i.inv.1, congrArg Subtype.val i.hom_inv_id,
      congrArg Subtype.val i.inv_hom_id⟩⟩,
    fun ⟨i⟩ => ⟨⟨ofHom i.hom, ofHom i.inv, Subtype.ext i.hom_inv_id, Subtype.ext i.inv_hom_id⟩⟩⟩

/-- **Both compositions are the tensor product.** -/
theorem cls_comp (x y : M) : cls x ≫ cls y = cls (x ⊗ y) ∧
    (cls x ▷ 𝟙 (pt M) ≫ 𝟙 (pt M) ◁ cls y : 𝟙 (pt M) ≫ 𝟙 (pt M) ⟶ 𝟙 (pt M) ≫ 𝟙 (pt M)) =
      cls (x ⊗ y) :=
  ⟨rfl, rfl⟩

end Braided

/-! ### Ordered monoids -/

section Ordered

open Ordered

variable {M : Type} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

variable (M) in
/-- The only object. -/
abbrev base : HomotopyTwoCategory (Ordered.dicategory M) := ⟨(⟨⟨⟩⟩ : Discrete PUnit)⟩

/-- An element as a 1-morphism. -/
abbrev el (m : M) : base M ⟶ base M := one (ofElement _ _ m)

/-- **1-morphisms are elements, and they compose by multiplication.** -/
theorem el_comp (m n : M) : el m ≫ el n = el (m * n) ∧ 𝟙 (base M) = el 1 := ⟨rfl, rfl⟩

/-- **There are 2-morphisms from smaller to larger elements only.** -/
theorem nonempty_hom_iff (m n : M) : Nonempty (el m ⟶ el n) ↔ m ≤ n :=
  ⟨fun ⟨h⟩ => (Quotient.exists_rep h).elim fun h _ => le_of_hom h, fun h => ⟨two (homOfLE h)⟩⟩

/-- **These are the 2-morphisms of the bicategory itself**, in the same direction. -/
theorem nonempty_hom₂_str_iff (m n : M) :
    Nonempty (@Quiver.Hom _ ((HomotopyTwoCategory (Ordered.dicategory M)).str.homCategory (base M)
      (base M)).toQuiver (el m) (el n)) ↔ m ≤ n :=
  nonempty_hom_iff m n

/-- **There is at most one 2-morphism between two 1-morphisms.** -/
theorem subsingleton_hom {X Y : HomotopyTwoCategory (Ordered.dicategory M)} (f g : X ⟶ Y) :
    Subsingleton (f ⟶ g) :=
  ⟨Quotient.ind fun _ => Quotient.ind fun _ => Quotient.sound ⟨isoOfHom _ _⟩⟩

/-- **Two elements are adjoint when their products are comparable with `1`.** -/
theorem nonempty_adjunction_iff (m n : M) :
    Nonempty (Bicategory.Adjunction (el m) (el n)) ↔ 1 ≤ m * n ∧ n * m ≤ 1 := by
  constructor
  · rintro ⟨η, ε, -, -⟩
    exact ⟨(nonempty_hom_iff 1 (m * n)).1 ⟨η⟩, (nonempty_hom_iff (n * m) 1).1 ⟨ε⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨{ unit := two (homOfLE h)
             counit := two (homOfLE h')
             left_triangle := (subsingleton_hom _ _).elim _ _
             right_triangle := (subsingleton_hom _ _).elim _ _ }⟩

end Ordered

/-! ### Weighted arrows -/

section Weighted

open HomBicategorySanity

/-- **There are 1-morphisms from a point to a larger one only.** -/
theorem nonempty_one_iff (a b : Bool) :
    Nonempty ((⟨(⟨a⟩ : Discrete Bool)⟩ : HomotopyTwoCategory Weighted.dicategory) ⟶
      ⟨(⟨b⟩ : Discrete Bool)⟩) ↔ a ≤ b :=
  ⟨fun ⟨f⟩ => (nonempty_iff a b).1 ⟨f.as⟩, fun h => ((nonempty_iff a b).2 h).map one⟩

/-- **These are the 1-morphisms of the bicategory itself**, in the same direction. -/
theorem nonempty_hom_str_iff (a b : Bool) :
    Nonempty (@Quiver.Hom _ (HomotopyTwoCategory Weighted.dicategory).str.toQuiver
      ⟨(⟨a⟩ : Discrete Bool)⟩ ⟨(⟨b⟩ : Discrete Bool)⟩) ↔ a ≤ b :=
  nonempty_one_iff a b

/-- **Different labels give different 2-morphisms, and labels add.** -/
theorem labelled_comp {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (l l' : ℕ) :
    two (labelled h l) ≫ two (labelled h' l') = two (labelled (h.trans h') (l + l')) ∧
      (two (labelled h l) = two (labelled h l') ↔ l = l') :=
  ⟨rfl, two_eq_iff.trans ⟨fun ⟨i⟩ => (nonempty_labelled_iff h l l').1 ⟨i.hom⟩, fun e =>
    e ▸ ⟨Iso.refl _⟩⟩⟩

end Weighted

/-! ### An ordered monoid of 2-cells -/

/-- **There are as many 2-morphisms as 2-cells**, although 3-cells join the comparable ones. -/
theorem natCard_two_eq (A : Type) [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    (X : HomotopyTwoCategory (OrderedCells.dicategory A)) : Nat.card (𝟙 X ⟶ 𝟙 X) = Nat.card A :=
  Nat.card_congr
    { toFun := Quotient.lift (fun h => OrderedCells.Element.val h.1) fun _ _ ⟨i⟩ =>
        le_antisymm i.hom.1.down i.inv.1.down
      invFun := fun x => two ⟨(⟨x⟩ : OrderedCells.Element A), rfl, rfl⟩
      left_inv := Quotient.ind fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Elements with a degree -/

/-- **There are as many objects as 0-cells**, although those of the same degree are isomorphic. -/
theorem natCard_eq {N Q M : Type} [Monoid N] [CommMonoid Q] [CommMonoid M] (d : N →* Q)
    (r : Con M) : Nat.card (HomotopyTwoCategory (Graded.dicategory d r)) = Nat.card N :=
  Nat.card_congr ⟨fun X => DegreeCategory.val X.cell, fun n => ⟨(⟨n⟩ : DegreeCategory d)⟩,
    fun _ => rfl, fun _ => rfl⟩

/-! ### Conformal nets -/

section Nets

open ConformalNets ConformalNet VonNeumannAlgebra StatementNotions.ConformalNets

variable {O : FieldTheoryResults.ConformalNets.Operations} {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
  (h : IsNetsDicategory O C.toTransformations)

/-- The 1-morphism of a defect. -/
abbrev defect {A B : FiniteNet} (D : Defect A B) :
    (defectReading h).obj A ⟶ (defectReading h).obj B :=
  (defectReading h).one D

/-- **Fusion composes defects, up to isomorphism.** -/
theorem nonempty_comp_iso {A B B' : FiniteNet} {D : Defect A B} {E : Defect B B'} {F : Defect A B'}
    (φ : BicolouredNet.Fusion D.net E.net F.net) :
    Nonempty (defect h D ≫ defect h E ≅ defect h F) :=
  ⟨(defectReading h).comp φ⟩

/-- **The evaluation and the coevaluation of a finite net are adjoint on both sides.** -/
theorem exists_adjunctions (N : FiniteNet) :
    ∃ (T : FiniteNet) (τ : Net.TensorProduct N.net N.net.reverse T.net)
      (r : Defect T FiniteNet.trivial) (s : Defect FiniteNet.trivial T),
      (Net.IsEvaluation τ r.net ∧ Net.IsCoevaluation τ.swap s.net) ∧
        Nonempty (Bicategory.Adjunction (defect h r) (defect h s)) ∧
          Nonempty (Bicategory.Adjunction (defect h s) (defect h r)) := by
  obtain ⟨T, τ, r, s, F₁, G, φF, φG, η, ε, η', ε', hrs, ⟨hη, hε, hη', hε'⟩, h₁, h₂, h₃, h₄⟩ :=
    exists_adjunctionBundles N fun T _ ⟨σ⟩ =>
      isFinite_tensorProduct σ N.isConformal N.isFinite N.isConformal.reverse N.isFinite.reverse
  obtain ⟨adj, -⟩ := (defectReading h).exists_adjunction_of_separableTriangles h₃ h₄
  obtain ⟨adj', -⟩ := (defectReading h).exists_adjunction_of_separableTriangles h₁ h₂
  exact ⟨T, τ, r, s, hrs, ⟨adj⟩, ⟨adj'⟩⟩

end Nets

end StatementNotions.HomotopyTwoCategorySanity

end
