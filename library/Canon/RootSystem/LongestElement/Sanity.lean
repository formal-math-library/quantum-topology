/-
Tests for the longest element of the Weyl group of a Cartan datum.
-/
import Canon.RootSystem.LongestElement
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.AffineA1
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.RootSystem.WordRootOrder
import Canon.RootSystem.Basic

/-!
# Tests for the longest element of the Weyl group

For every Cartan datum: the longest element is unique, its reduced words are the longest reduced
words, no reduced word is longer than they are, their length is the number of positive roots, the
longest element is an involution and sends the simple roots to combinations of simple roots with
coefficients `≤ 0`; on a finite index set it exists exactly in finite type.

Values: in type `A₁` it is the reflection, of length `1`, and not the identity; in type `A₂` it is
`s_0 s_1 s_0 = s_1 s_0 s_1`, of length `3`, which exchanges `α_0` and `-α_1`; in type `B₂` it is
`-1`, of length `4`; the affine type `A₁⁽¹⁾` has none.
-/

namespace QuantumGroup

namespace CartanDatum

namespace LongestElementSanity

open Finsupp RankTwo

section General

variable {I : Type*} (C : CartanDatum I)

/-- The element spelled by a longest reduced word is the longest element. -/
theorem isLongestElement_wordProd {w : List I} (hw : C.IsLongestWord w) :
    C.IsLongestElement (C.wordProd w) :=
  ⟨w, hw, rfl⟩

/-- There is at most one longest element. -/
theorem eq_of_isLongestElement {x y : (I →₀ ℤ) →+ (I →₀ ℤ)} (hx : C.IsLongestElement x)
    (hy : C.IsLongestElement y) : x = y := by
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨w', hw', rfl⟩ := hy
  exact IsLongestWord.wordProd_eq C hw hw'

/-- The reduced words that spell the longest element are the longest reduced words. -/
theorem isLongestWord_iff_of_isLongestElement {x : (I →₀ ℤ) →+ (I →₀ ℤ)}
    (hx : C.IsLongestElement x) (w : List I) :
    C.IsLongestWord w ↔ C.IsReducedWord w ∧ C.wordProd w = x := by
  obtain ⟨w₀, hw₀, rfl⟩ := hx
  refine ⟨fun hw => ⟨hw.1, IsLongestWord.wordProd_eq C hw hw₀⟩, fun ⟨hw, hprod⟩ => ⟨hw, ?_⟩⟩
  exact fun w' hw' => (hw₀.2 w' hw').trans (hw₀.1 w hprod)

/-- The longest element has the greatest length: a reduced word that spells it has at least as
many letters as any reduced word, that is, as the length of any element of the Weyl group. -/
theorem length_le_of_isLongestElement {x : (I →₀ ℤ) →+ (I →₀ ℤ)} (hx : C.IsLongestElement x)
    {w w' : List I} (hw : C.IsReducedWord w) (hwx : C.wordProd w = x)
    (hw' : C.IsReducedWord w') : w'.length ≤ w.length :=
  ((isLongestWord_iff_of_isLongestElement C hx w).2 ⟨hw, hwx⟩).2 w' hw'

/-- An element of the Weyl group of the same length as the longest element is the longest
element. -/
theorem eq_of_length_eq {x : (I →₀ ℤ) →+ (I →₀ ℤ)} (hx : C.IsLongestElement x)
    {w w' : List I} (hw : C.IsReducedWord w) (hwx : C.wordProd w = x)
    (hw' : C.IsReducedWord w') (hlen : w'.length = w.length) : C.wordProd w' = x := by
  have h := (isLongestWord_iff_of_isLongestElement C hx w).2 ⟨hw, hwx⟩
  exact eq_of_isLongestElement C ⟨w', ⟨hw', fun u hu => hlen ▸ h.2 u hu⟩, rfl⟩ hx

/-- The length of the longest element is the number of positive roots, a positive root being
the image of a simple root under an element of the Weyl group that is a combination of simple
roots with coefficients `≥ 0`. -/
theorem length_eq_ncard_positive_roots {x : (I →₀ ℤ) →+ (I →₀ ℤ)} (hx : C.IsLongestElement x)
    {w : List I} (hw : C.IsReducedWord w) (hwx : C.wordProd w = x) :
    w.length =
      Set.ncard {β | 0 ≤ β ∧ ∃ (u : List I) (i : I), C.wordProd u (single i 1) = β} := by
  have h := (isLongestWord_iff_of_isLongestElement C hx w).2 ⟨hw, hwx⟩
  rw [← IsLongestWord.range_wordRoot C h,
    Set.ncard_range_of_injective (IsReducedWord.wordRoot_injective C h.1),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The longest element is an involution. -/
theorem apply_apply_of_isLongestElement {x : (I →₀ ℤ) →+ (I →₀ ℤ)} (hx : C.IsLongestElement x)
    (μ : I →₀ ℤ) : x (x μ) = μ := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact IsLongestWord.wordProd_wordProd C hw μ

/-- The longest element sends every simple root to a combination of simple roots with
coefficients `≤ 0`. -/
theorem apply_single_nonpos_of_isLongestElement {x : (I →₀ ℤ) →+ (I →₀ ℤ)}
    (hx : C.IsLongestElement x) (j : I) : x (single j 1) ≤ 0 := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact IsLongestWord.wordProd_single_nonpos C hw j

/-- On a finite index set the Weyl group has a longest element exactly when the Cartan datum is
of finite type, the case of the semisimple Lie algebras. -/
theorem exists_isLongestElement_iff_isFiniteType [Fintype I] :
    (∃ x, C.IsLongestElement x) ↔ C.IsFiniteType := by
  rw [← C.exists_isLongestWord_iff]
  exact ⟨fun ⟨_, w, hw, _⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨_, w, hw, rfl⟩⟩

end General

/-! ### Type `A₁` -/

/-- In type `A₁` (the Lie algebra `sl₂`, of dimension `3` and rank `1`) the longest element is
the reflection `s_0`, of length `1 = (3 - 1) / 2`. -/
theorem typeA1_isLongestElement :
    (typeA 1).IsLongestElement ((typeA 1).rootLatticeReflection 0) :=
  ⟨[0], isLongestWord_typeA_one, by rw [wordProd_cons, wordProd_nil]; rfl⟩

/-- In type `A₁` the identity is not the longest element. -/
theorem typeA1_not_isLongestElement_id :
    ¬ (typeA 1).IsLongestElement (AddMonoidHom.id (Fin 1 →₀ ℤ)) := by
  intro h
  have h1 := eq_of_isLongestElement _ typeA1_isLongestElement h
  have h2 := DFunLike.congr_fun h1 (single 0 1)
  rw [rootLatticeReflection_single_self, AddMonoidHom.id_apply] at h2
  have h3 := DFunLike.congr_fun h2 0
  simp at h3

/-! ### Type `A₂` -/

/-- In type `A₂` (the Lie algebra `sl₃`, of dimension `8` and rank `2`) the longest element is
`s_0 s_1 s_0 = s_1 s_0 s_1`. -/
theorem typeA2_isLongestElement :
    (typeA 2).IsLongestElement ((typeA 2).wordProd [0, 1, 0]) ∧
      (typeA 2).wordProd [0, 1, 0] = (typeA 2).wordProd [1, 0, 1] :=
  ⟨isLongestElement_wordProd _ isLongestWord_typeA_two,
    IsLongestWord.wordProd_eq _ isLongestWord_typeA_two isLongestWord_typeA_two'⟩

/-- In type `A₂` every reduced word of the longest element has `3 = (8 - 2) / 2` letters. -/
theorem typeA2_length_eq {w : List (Fin 2)} (hw : (typeA 2).IsReducedWord w)
    (hwx : (typeA 2).wordProd w = (typeA 2).wordProd [0, 1, 0]) : w.length = 3 :=
  le_antisymm (isLongestWord_typeA_two.2 w hw)
    (length_le_of_isLongestElement _ typeA2_isLongestElement.1 hw hwx isLongestWord_typeA_two.1)

/-- In type `A₂` the longest element sends `α_0` to `-α_1` and `α_1` to `-α_0`: it is not `-1`. -/
theorem typeA2_isLongestElement_apply {x : (Fin 2 →₀ ℤ) →+ (Fin 2 →₀ ℤ)}
    (hx : (typeA 2).IsLongestElement x) :
    x (single 0 1) = single 1 (-1) ∧ x (single 1 1) = single 0 (-1) := by
  rw [eq_of_isLongestElement _ hx typeA2_isLongestElement.1]
  constructor
  · have h := wordProd_single_zero (typeA 2) [0, 1, 0]
    have e : evalWord (typeA 2) [0, 1, 0] (1, 0) = (0, -1) := by decide
    rw [e] at h
    simpa using h
  · have h := wordProd_single_one (typeA 2) [0, 1, 0]
    have e : evalWord (typeA 2) [0, 1, 0] (0, 1) = (-1, 0) := by decide
    rw [e] at h
    simpa using h

/-- In type `A₂` the element `s_0 s_1`, of length `2`, is not the longest element. -/
theorem typeA2_not_isLongestElement :
    ¬ (typeA 2).IsLongestElement ((typeA 2).wordProd [0, 1]) := by
  intro h
  have h1 := (typeA2_isLongestElement_apply h).1
  have h2 := wordProd_single_zero (typeA 2) [0, 1]
  have e : evalWord (typeA 2) [0, 1] (1, 0) = (0, 1) := by decide
  rw [e, h1] at h2
  have h3 := DFunLike.congr_fun h2 1
  simp at h3

/-! ### Type `B₂` -/

/-- In type `B₂` (the Lie algebra `so₅`, of dimension `10` and rank `2`) the longest element is
`s_0 s_1 s_0 s_1`, of length `4 = (10 - 2) / 2`, and it is `-1`. -/
theorem typeB2_isLongestElement :
    typeB2.IsLongestElement (typeB2.wordProd [0, 1, 0, 1]) ∧
      ∀ μ : Fin 2 →₀ ℤ, typeB2.wordProd [0, 1, 0, 1] μ = -μ := by
  refine ⟨isLongestElement_wordProd _ isLongestWord_typeB2, fun μ => ?_⟩
  have h := wordProd_eval typeB2 [0, 1, 0, 1] (μ 0, μ 1)
  have c01 : typeB2.cartan 0 1 = -2 := by decide
  have c10 : typeB2.cartan 1 0 = -1 := by decide
  have e : evalWord typeB2 [0, 1, 0, 1] (μ 0, μ 1) = (-μ 0, -μ 1) := by
    simp only [evalWord, List.foldr_cons, List.foldr_nil, c01, c10, if_true,
      show ¬ ((1 : Fin 2) = 0) by decide, if_false, Prod.mk.injEq]
    constructor <;> ring
  have hμ : μ = single 0 (μ 0) + single 1 (μ 1) := by
    ext i
    fin_cases i <;> simp
  rw [e] at h
  rw [hμ, h]
  ext i
  fin_cases i <;> simp

/-! ### The affine type `A₁⁽¹⁾` -/

/-- The Weyl group of the affine type `A₁⁽¹⁾` is infinite and has no longest element. -/
theorem affineA1_not_isLongestElement (x : (Fin 2 →₀ ℤ) →+ (Fin 2 →₀ ℤ)) :
    ¬ affineA1.IsLongestElement x :=
  fun ⟨w, hw, _⟩ => not_exists_isLongestWord_affineA1 ⟨w, hw⟩

end LongestElementSanity

end CartanDatum

end QuantumGroup
