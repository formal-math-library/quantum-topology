import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Laws of commutative products from their symmetry

For a commutative product on an object of a symmetric monoidal category associativity says that
the threefold product does not change when the first two factors are exchanged, and the Frobenius
equations say that one mixed composite is the product followed by the coproduct.

## Main definitions

* `Canon.exchangeFirst S`: the exchange of the first two of three factors.

## Main results

* `Canon.mul_assoc_of_exchangeFirst`, `Canon.comul_assoc_of_exchangeFirst`;
* `Canon.exchangeFirst_fix_of_cycle`: a cyclic exchange fixing the product suffices;
* `Canon.frobenius_of_exchangeFirst`.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {S : C}

variable (S) in
/-- The exchange of the first two of three copies of `S`, bracketed to the right. -/
def exchangeFirst : S ⊗ (S ⊗ S) ⟶ S ⊗ (S ⊗ S) :=
  (α_ S S S).inv ≫ (β_ S S).hom ▷ S ≫ (α_ S S S).hom

/-- Exchanging twice is nothing. -/
@[reassoc]
theorem exchangeFirst_exchangeFirst : exchangeFirst S ≫ exchangeFirst S = 𝟙 _ := by
  simp [exchangeFirst, ← comp_whiskerRight_assoc]

/-- The exchange of two factors, done twice, is nothing. -/
@[reassoc]
theorem whiskerLeft_braiding_braiding :
    S ◁ (β_ S S).hom ≫ S ◁ (β_ S S).hom = 𝟙 (S ⊗ (S ⊗ S)) := by
  simp [← MonoidalCategory.whiskerLeft_comp]

/-- The exchange of the first two factors, done twice, is nothing. -/
@[reassoc]
theorem whiskerRight_braiding_braiding :
    (β_ S S).hom ▷ S ≫ (β_ S S).hom ▷ S = 𝟙 ((S ⊗ S) ⊗ S) := by
  simp [← comp_whiskerRight]

variable {m : S ⊗ S ⟶ S} {d : S ⟶ S ⊗ S}

/-- A commutative product whose threefold product is fixed by exchanging the first two factors is
associative. -/
theorem mul_assoc_of_exchangeFirst (hm : (β_ S S).hom ≫ m = m)
    (h : exchangeFirst S ≫ S ◁ m ≫ m = S ◁ m ≫ m) :
    m ▷ S ≫ m = (α_ S S S).hom ≫ S ◁ m ≫ m := by
  calc m ▷ S ≫ m = m ▷ S ≫ (β_ S S).hom ≫ m := by rw [hm]
    _ = (β_ (S ⊗ S) S).hom ≫ S ◁ m ≫ m := by simp
    _ = (α_ S S S).hom ≫ S ◁ (β_ S S).hom ≫ exchangeFirst S ≫ S ◁ m ≫ m := by
      simp [exchangeFirst, BraidedCategory.braiding_tensor_left_hom]
    _ = (α_ S S S).hom ≫ S ◁ m ≫ m := by
      rw [h, ← MonoidalCategory.whiskerLeft_comp_assoc, hm]

/-- A cocommutative coproduct whose threefold coproduct is fixed by exchanging the first two
factors is coassociative. -/
theorem comul_assoc_of_exchangeFirst (hd : d ≫ (β_ S S).hom = d)
    (h : d ≫ S ◁ d ≫ exchangeFirst S = d ≫ S ◁ d) :
    d ≫ d ▷ S ≫ (α_ S S S).hom = d ≫ S ◁ d := by
  have e : d ≫ d ▷ S = d ≫ S ◁ d ≫ (β_ S (S ⊗ S)).hom := by
    rw [BraidedCategory.braiding_naturality_right, reassoc_of% hd]
  calc d ≫ d ▷ S ≫ (α_ S S S).hom = d ≫ S ◁ d ≫ exchangeFirst S ≫ S ◁ (β_ S S).hom := by
        rw [reassoc_of% e]
        simp [exchangeFirst, BraidedCategory.braiding_tensor_right_hom]
    _ = d ≫ S ◁ d := by
      rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp, hd]

/-- A morphism out of three factors fixed by exchanging the last two and by either cyclic exchange
is fixed by exchanging the first two. -/
theorem exchangeFirst_fix_of_cycle {Y : C} {T : S ⊗ (S ⊗ S) ⟶ Y} (hs : S ◁ (β_ S S).hom ≫ T = T)
    (h : exchangeFirst S ≫ S ◁ (β_ S S).hom ≫ T = T ∨
      S ◁ (β_ S S).hom ≫ exchangeFirst S ≫ T = T) :
    exchangeFirst S ≫ T = T := by
  rcases h with h | h
  · rwa [hs] at h
  · calc exchangeFirst S ≫ T
        = S ◁ (β_ S S).hom ≫ S ◁ (β_ S S).hom ≫ exchangeFirst S ≫ T := by
          rw [whiskerLeft_braiding_braiding_assoc]
      _ = T := by rw [h, hs]

/-- The same for a morphism into three factors. -/
theorem fix_exchangeFirst_of_cycle {X : C} {T : X ⟶ S ⊗ (S ⊗ S)} (hs : T ≫ S ◁ (β_ S S).hom = T)
    (h : T ≫ S ◁ (β_ S S).hom ≫ exchangeFirst S = T ∨
      T ≫ exchangeFirst S ≫ S ◁ (β_ S S).hom = T) :
    T ≫ exchangeFirst S = T := by
  rcases h with h | h
  · rwa [reassoc_of% hs] at h
  · calc T ≫ exchangeFirst S
        = (T ≫ exchangeFirst S ≫ S ◁ (β_ S S).hom) ≫ S ◁ (β_ S S).hom := by
          simp only [Category.assoc, whiskerLeft_braiding_braiding, Category.comp_id]
      _ = T := by rw [h, hs]

/-- If one mixed composite of a commutative product and a cocommutative coproduct is the product
followed by the coproduct, both Frobenius equations hold. -/
theorem frobenius_of_exchangeFirst (hm : (β_ S S).hom ≫ m = m) (hd : d ≫ (β_ S S).hom = d)
    (h : S ◁ d ≫ exchangeFirst S ≫ S ◁ m = m ≫ d) :
    S ◁ d ≫ (α_ S S S).inv ≫ m ▷ S = m ≫ d ∧ d ▷ S ≫ (α_ S S S).hom ≫ S ◁ m = m ≫ d := by
  constructor
  · calc S ◁ d ≫ (α_ S S S).inv ≫ m ▷ S
          = (S ◁ d ≫ exchangeFirst S ≫ S ◁ m) ≫ (β_ S S).hom := by
            conv_lhs => rw [← hd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
            simp [exchangeFirst, BraidedCategory.braiding_tensor_right_hom,
              whiskerRight_braiding_braiding_assoc]
      _ = m ≫ d := by rw [h, Category.assoc, hd]
  · calc d ▷ S ≫ (α_ S S S).hom ≫ S ◁ m
          = (β_ S S).hom ≫ S ◁ d ≫ exchangeFirst S ≫ S ◁ m := by
            conv_lhs => rw [← hm, MonoidalCategory.whiskerLeft_comp]
            rw [← BraidedCategory.braiding_naturality_left_assoc (f := d) (Z := S)]
            simp [exchangeFirst, BraidedCategory.braiding_tensor_left_hom,
              whiskerRight_braiding_braiding_assoc]
      _ = m ≫ d := by rw [h, reassoc_of% hm]

end Canon
