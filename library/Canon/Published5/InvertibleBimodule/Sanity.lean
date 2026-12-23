/-
Tests for invertible bimodule categories.
-/
import Canon.Lemmas.Checks.TensorCat.DefectBimodules
import Canon.Lemmas.Published5.OneSidedInverse
import Canon.Published5.InvertibleBimodule
import Canon.TensorCat.Picard.BrauerPicard.Sanity

/-!
# Tests for invertible bimodule categories

* Over one tensor category these are the objects of the Brauer–Picard group: the category itself is
  invertible, two copies of the vector spaces and the zero category are not, and over the lines of
  `ℤ/3` there is another invertible bimodule category than the regular one.
* The inverse is invertible.
* Only the zero object of either tensor category acts as zero.
* An inverse on one side is not enough: the vector spaces, on which the pairs of vector spaces act
  through the first entry, have one and are not invertible. This holds for both sides.
* Two fusion categories with braided equivalent Drinfeld centres have an invertible bimodule
  category.
-/

noncomputable section

namespace Published5.InvertibleBimoduleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.CommModules

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section General

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

/-- Over one tensor category the invertible bimodule categories are those of the Brauer–Picard
group. -/
theorem isInvertibleBimodule_iff (M : FinBimodCat k C C) :
    IsInvertibleBimodule M ↔ M.IsInvertible :=
  Iff.rfl

/-- The tensor category itself is invertible. -/
theorem isInvertibleBimodule_regular (C : FinTensorCat.{w, v, u} k) :
    IsInvertibleBimodule (regular C) :=
  isInvertible_regular C

/-- The inverse is invertible. -/
theorem exists_inverse {M : FinBimodCat k C D} (hM : IsInvertibleBimodule M) :
    ∃ N : FinBimodCat k D C, IsInvertibleBimodule N ∧ Nonempty (Composite M N (regular C)) ∧
      Nonempty (Composite N M (regular D)) :=
  let ⟨N, c, c'⟩ := hM
  ⟨N, ⟨M, c', c⟩, c, c'⟩

end General

/-- The zero bimodule category over the vector spaces is not invertible. -/
theorem not_isInvertibleBimodule_zero (k : Type w) [Field k] :
    ¬ IsInvertibleBimodule (zero (FinTensorCat.vect k) (FinTensorCat.vect k)) :=
  BrauerPicardSanity.not_isInvertible_zero k

/-- Two copies of the vector spaces are not invertible over the vector spaces. -/
theorem not_isInvertibleBimodule_two : ¬ IsInvertibleBimodule (commBimod ℂ ℂ ℂ (ℂ × ℂ)) :=
  BrauerPicardSanity.not_isInvertible_two

/-- Over the lines of `ℤ/3` there is an invertible bimodule category that is not equivalent to the
regular one. -/
theorem exists_isInvertibleBimodule_not_regular :
    ∃ M : FinBimodCat ℂ InversionExample.lines InversionExample.lines,
      IsInvertibleBimodule M ∧ ¬ M.IsEquivalent (regular InversionExample.lines) :=
  BrauerPicardSanity.exists_isInvertible_not_regular

section Faithful

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}

/-- Only the zero object acts as zero from the left on an invertible bimodule category. -/
theorem isZero_of_actionLeft (hM : IsInvertibleBimodule M) (c : C.carrier)
    (h : ∀ m : M.carrier, IsZero (c ⊙ₗ m)) : IsZero c :=
  let ⟨_, ⟨cP⟩, _⟩ := hM
  OneSidedInverse.isZero_of_actionLeft cP h

/-- Only the zero object acts as zero from the right on an invertible bimodule category. -/
theorem isZero_of_actionRight (hM : IsInvertibleBimodule M) (d : D.carrier)
    (h : ∀ m : M.carrier, IsZero (m ⊙ᵣ d)) : IsZero d :=
  let ⟨_, _, ⟨cQ⟩⟩ := hM
  OneSidedInverse.isZero_of_actionRight cQ h

end Faithful

/-- The vector spaces with the right action of the pairs of vector spaces through the first entry
have an inverse on one side, but they are not invertible. -/
theorem not_isInvertibleBimodule_right (k : Type) [Field k] :
    (∃ N : FinBimodCat k (commAlg k (k × k)) (commAlg k k),
      Nonempty (Composite (commBimod k k (k × k) (ProdFst k)) N (regular (commAlg k k)))) ∧
    ¬ IsInvertibleBimodule (commBimod k k (k × k) (ProdFst k)) :=
  ⟨⟨_, OneSidedInverse.nonempty_composite_prodFst k⟩, fun h =>
    OneSidedInverse.not_isZero_secondLine k (isZero_of_actionRight h
      (OneSidedInverse.secondLine k) (OneSidedInverse.isZero_actObj_secondLine k))⟩

/-- The vector spaces with the left action of the pairs of vector spaces through the first entry
have an inverse on the other side, but they are not invertible. -/
theorem not_isInvertibleBimodule_left (k : Type) [Field k] :
    (∃ N : FinBimodCat k (commAlg k k) (commAlg k (k × k)),
      Nonempty (Composite N (commBimod k (k × k) k (ProdFst k)) (regular (commAlg k k)))) ∧
    ¬ IsInvertibleBimodule (commBimod k (k × k) k (ProdFst k)) :=
  ⟨⟨_, OneSidedInverse.nonempty_composite_prodFst k⟩, fun h =>
    OneSidedInverse.not_isZero_secondLine k (isZero_of_actionLeft h
      (OneSidedInverse.secondLine k) (OneSidedInverse.isZero_actObj_secondLine k))⟩

/-- If the Drinfeld centres of two fusion categories are braided equivalent, there is an invertible
bimodule category over them. -/
theorem exists_isInvertibleBimodule {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : FinTensorCat.{w, v, v} k} [IsFusion k C.carrier] [IsFusion k D.carrier]
    (α : DrinfeldCenter D.carrier ⥤ DrinfeldCenter C.carrier) [α.Braided] [α.Additive] [α.Linear k]
    [α.IsEquivalence] : ∃ M : FinBimodCat k C D, IsInvertibleBimodule M :=
  let ⟨M, N, c, c', _⟩ := Checks.DefectBimodules.exists_invertible_turning α
  ⟨M, N, c, c'⟩

end Published5.InvertibleBimoduleSanity

end
