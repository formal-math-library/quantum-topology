/-
Tests for the homotopy category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Graded
import Canon.Lemmas.StatementNotions.Dicategory.Squares
import Canon.StatementNotions.Dicategory.HoCat
import Canon.StatementNotions.Dicategory.HomBicategory.Sanity
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.Congruence.Hom

/-!
# Tests for the homotopy category of a dicategory object

The homotopy category is that of the homotopy 2-category, and its isomorphisms are the equivalences
of 0-cells. For conformal nets its morphisms are the classes of defects, which compose by fusion.
Isomorphic 0-cells stay different objects, and weights up to a congruence have the classes of the
congruence as the endomorphisms of a 0-cell.
Among weighted arrows there are morphisms from the first 0-cell to the second only, and weights
joined by a 2-morphism in one direction stay different.
-/

noncomputable section

namespace StatementNotions.HoCatSanity

open CategoryTheory Bicategory FieldTheoryResults HomBicategory HoCat

/-! ### The homotopy 2-category -/

section General

universe u v

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K)

/-- The functor to the homotopy category of the homotopy 2-category. -/
def toHomotopyOneCategory : HoCat C ⥤ HomotopyOneCategory (HomotopyTwoCategory C) where
  obj X := ⟨⟨X.cell⟩⟩
  map := Quot.lift (fun D => HomotopyOneCategory.homMk (B := HomotopyTwoCategory C) ⟨D⟩)
    fun _ _ h =>
      HomotopyOneCategory.homMk_eq_iff.2 (HomotopyOneCategory.nonempty_iso_iff_equivalent.2 h)
  map_id _ := rfl
  map_comp := Quot.ind fun _ => Quot.ind fun _ => rfl

/-- **The homotopy category is that of the homotopy 2-category.** -/
theorem toHomotopyOneCategory_bijective : Function.Bijective (toHomotopyOneCategory C).obj ∧
    ∀ X Y : HoCat C, Function.Bijective ((toHomotopyOneCategory C).map (X := X) (Y := Y)) := by
  refine ⟨⟨fun _ _ h => ?_, fun X => ⟨⟨X.as.cell⟩, rfl⟩⟩, fun X Y => ⟨?_, ?_⟩⟩
  · exact congrArg (fun X => (⟨X.as.cell⟩ : HoCat C)) h
  · exact Quot.ind fun D => Quot.ind fun E h =>
      oneClass_eq_iff.2 (HomotopyOneCategory.homMk_eq_iff.1 h)
  · exact Quot.ind fun D => ⟨oneClass D.as, rfl⟩

variable {C}

/-- **Two 1-morphisms have one class when they are equivalent.** -/
theorem oneClass_eq_iff_equivalent {a b : C.C₀.carrier} {D E : HomBicategory C a b} :
    oneClass D = oneClass E ↔ Equivalent _ D E :=
  oneClass_eq_iff.trans HomotopyOneCategory.nonempty_iso_iff_equivalent

/-- **Objects are isomorphic when 1-morphisms are inverse to each other up to equivalence.** -/
theorem nonempty_iso_iff {a b : C.C₀.carrier} : Nonempty ((⟨a⟩ : HoCat C) ≅ ⟨b⟩) ↔
    ∃ (D : HomBicategory C a b) (E : HomBicategory C b a),
      Equivalent _ (hcomp D E) (idOne C a) ∧ Equivalent _ (hcomp E D) (idOne C b) := by
  constructor
  · rintro ⟨⟨D⟩, ⟨E⟩, h, h'⟩
    exact ⟨D, E, oneClass_eq_iff_equivalent.1 h, oneClass_eq_iff_equivalent.1 h'⟩
  · rintro ⟨D, E, h, h'⟩
    exact ⟨oneClass D, oneClass E, Quot.sound h, Quot.sound h'⟩

end General

/-! ### Conformal nets -/

section Nets

open ConformalNets

variable {K : ConcreteTwoCategory.{1, 0}} {A B B' : FiniteNet}

/-- Among nets, composites of 1-cells are fusions of defects. -/
theorem heq_compH {O : ConformalNets.Operations} {C : Dicategory.Operations K}
    (h : HasNetOperations O C) {D : Defect A B} {E : Defect B B'} {x y : C.C₁.carrier}
    (hx : HEq x (⟨A, B, D⟩ : DefectObj)) (hy : HEq y (⟨B, B', E⟩ : DefectObj))
    (e : C.tgt₀ x = C.src₀ y) : HEq (C.compH x y e) (⟨A, B', O.comp D E⟩ : DefectObj) := by
  obtain ⟨⟨⟨⟨h₀, h₁, h₂⟩, hs₀, ht₀, hs₁, ht₁⟩⟩, -, ⟨F, hF, h⟩, -, -, -, -, -, -⟩ := h
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨s₀, _⟩, ⟨t₀, _⟩, ⟨s₁, _⟩, ⟨t₁, _⟩, _, _, _, _, _, _⟩, _, _, _,
    ⟨m, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := C
  cases h₀; cases h₁; cases h₂; cases hs₀; cases ht₀; cases hs₁; cases ht₁; cases hx; cases hy
  cases hF
  obtain ⟨_, h, -⟩ := h.map_eq (𝟙 (⟨A, B, D⟩ : DefectObj)) (NetIso.id B'.net)
    (DefectIsoOver.id E.net)
  exact heq_of_eq h

variable {C : Dicategory K} {a b c : C.C₀.carrier}

/-- **Morphisms between nets are classes of defects.** -/
theorem exists_defect (h : HasNetMorphisms C.toCells) (ha : HEq a A) (hb : HEq b B)
    (f : (⟨a⟩ : HoCat C) ⟶ ⟨b⟩) : ∃ (D : Defect A B) (x : HomBicategory C a b),
      HEq x.1 (⟨A, B, D⟩ : DefectObj) ∧ oneClass x = f := by
  obtain ⟨x⟩ := f
  obtain ⟨e, he⟩ := h.oneCell A B a b ha hb
  exact ⟨e x, x, he x, rfl⟩

/-- **Classes of defects compose by fusion.** -/
theorem exists_comp {O : ConformalNets.Operations} (h : HasNetOperations O C.toOperations)
    {D : Defect A B} {E : Defect B B'} (x : HomBicategory C a b) (y : HomBicategory C b c)
    (hx : HEq x.1 (⟨A, B, D⟩ : DefectObj)) (hy : HEq y.1 (⟨B, B', E⟩ : DefectObj)) :
    ∃ z : HomBicategory C a c, HEq z.1 (⟨A, B', O.comp D E⟩ : DefectObj) ∧
      oneClass x ≫ oneClass y = oneClass z :=
  ⟨hcomp x y, heq_compH h hx hy _, rfl⟩

end Nets

/-! ### Weights up to a congruence -/

section Graded

open Graded

variable {N Q M : Type} [Monoid N] [CommMonoid Q] [CommMonoid M] {d : N →* Q} {r : Con M}
  {a b c : N}

variable (d r) in
/-- An element of the monoid as an object. -/
abbrev el (a : N) : HoCat (Graded.dicategory d r) := ⟨(⟨a⟩ : DegreeCategory d)⟩

variable (r) in
/-- A weight as a 1-morphism between elements of the same degree. -/
def arrow (h : d a = d b) (m : M) :
    HomBicategory (Graded.dicategory d r) (el d r a).cell (el d r b).cell :=
  ⟨(⟨⟨a, b, m, h⟩⟩ : DegreeCategory (arrowDegree d (M := M))), rfl, rfl⟩

variable (d r) in
/-- **There are as many objects as elements**, although those of the same degree are isomorphic. -/
theorem natCard_eq : Nat.card (HoCat (Graded.dicategory d r)) = Nat.card N :=
  Nat.card_congr ⟨fun X => DegreeCategory.val X.cell, el d r, fun _ => rfl, fun _ => rfl⟩

/-- **Morphisms join elements of the same degree only, and each is a weight.** -/
theorem exists_oneClass_eq (f : el d r a ⟶ el d r b) :
    ∃ (h : d a = d b) (m : M), oneClass (arrow r h m) = f := by
  obtain ⟨⟨⟨⟨_, _, m, h⟩⟩, ha, hb⟩⟩ := f
  obtain rfl := congrArg DegreeCategory.val ha
  obtain rfl := congrArg DegreeCategory.val hb
  exact ⟨h, m, rfl⟩

/-- **Weights give one morphism when they are congruent.** -/
theorem oneClass_arrow_eq_iff (h : d a = d b) (m n : M) :
    oneClass (arrow r h m) = oneClass (arrow r h n) ↔ r m n := by
  rw [oneClass_eq_iff_equivalent]
  constructor
  · rintro ⟨⟨⟨k⟩, hs, ht⟩, -⟩
    obtain rfl : k.top.weight = m := congrArg (fun D => Arrow.weight (DegreeCategory.val D)) hs
    obtain rfl : k.weight = n := congrArg (fun D => Arrow.weight (DegreeCategory.val D)) ht
    exact k.rel
  · intro w
    let cell {m n : M} (w : r m n) : arrow r h m ⟶ arrow r h n :=
      ⟨(⟨⟨⟨a, b, m, h⟩, n, w⟩⟩ : DegreeCategory (cellDegree d r)), rfl, rfl⟩
    exact ⟨cell w, cell (r.symm w), ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

/-- **Weights multiply, and an identity has the weight `1`.** -/
theorem oneClass_arrow_comp (h : d a = d b) (h' : d b = d c) (m n : M) :
    oneClass (arrow r h m) ≫ oneClass (arrow r h' n) = oneClass (arrow r (h.trans h') (m * n)) ∧
      𝟙 (el d r a) = oneClass (arrow r rfl 1) :=
  ⟨rfl, rfl⟩

variable (d r a) in
/-- The class of a weight as an endomorphism. -/
def endHom : r.Quotient →* End (el d r a) :=
  r.lift { toFun := fun m => oneClass (arrow r rfl m)
           map_one' := rfl
           map_mul' := fun m n => congrArg (fun k => oneClass (arrow r rfl k)) (mul_comm m n) }
    fun _ _ w => (oneClass_arrow_eq_iff rfl _ _).2 w

/-- **The endomorphisms of an object are the classes of the congruence.** -/
theorem endHom_bijective : Function.Bijective (endHom d r a) := by
  refine ⟨?_, fun f => ?_⟩
  · rintro ⟨m⟩ ⟨n⟩ h
    exact Quotient.sound ((oneClass_arrow_eq_iff rfl m n).1 h)
  · obtain ⟨_, m, rfl⟩ := exists_oneClass_eq f
    exact ⟨m, rfl⟩

end Graded

/-! ### Weighted arrows -/

section Weighted

open HomBicategorySanity

/-- **There are morphisms from a point to a larger one only.** -/
theorem nonempty_hom_iff (a b : Bool) :
    Nonempty ((⟨pt a⟩ : HoCat Weighted.dicategory) ⟶ ⟨pt b⟩) ↔ a ≤ b :=
  ⟨fun ⟨f⟩ => (HomBicategorySanity.nonempty_iff a b).1 (Quot.exists_rep f).nonempty, fun h =>
    ((HomBicategorySanity.nonempty_iff a b).2 h).map oneClass⟩

/-- **Different weights give different morphisms, although a 2-morphism joins them.** -/
theorem oneClass_weight_injective : Function.Injective fun n => oneClass (weight n) := by
  intro n m h
  obtain ⟨f, g, -⟩ := oneClass_eq_iff_equivalent.1 h
  exact ((HomBicategorySanity.nonempty_hom_iff n m).1 ⟨f⟩).antisymm
    ((HomBicategorySanity.nonempty_hom_iff m n).1 ⟨g⟩)

end Weighted

end StatementNotions.HoCatSanity

end
