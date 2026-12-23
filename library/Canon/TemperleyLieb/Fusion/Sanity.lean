import Canon.TemperleyLieb.Fusion
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.Lemmas.TemperleyLieb.FusionFunctor
import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra
import Canon.Lemmas.TemperleyLieb.Monoidal
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the semisimple quotient of the idempotent completion

The relation of negligible difference on the idempotent completion of the Temperley–Lieb
category: its restriction to the Temperley–Lieb category, the harmlessness of testing on
underlying morphisms, the form of the source, equivalence, composition, the quotient functor, an
example and a non-example; the objects of the Jones–Wenzl idempotents
on zero, one, two and three strands, independence of the choice, loop values at which the
idempotent exists although Wenzl's recursion breaks down, and cases of the default value; the
comparison with
the idempotent completion of the quotient of the Temperley–Lieb category, which sends the
objects `jwKaroubi` to the classes of the Jones–Wenzl elements; the tensor product of objects: objects of the
Temperley–Lieb category, unit, associativity with one strand, the side of each factor, the
monoidal structure of the Temperley–Lieb category, compatibility with the relation, the object
`f_1 ⊗ f_1`, the product of the traces of the idempotents and its value on `f_2 ⊗ f_1`; the
quotient at the loop value `1` (level one).
-/

namespace TemperleyLiebB.FusionSanity

open CategoryTheory

universe u

/-! ### The relation of negligible difference -/

section Relation

variable {k : Type u} [CommRing k] {δ : k}

/-- On morphisms of the Temperley–Lieb category, seen in its idempotent completion, the relation
is the relation `negligibleRel` of the Temperley–Lieb category. -/
theorem karoubiNegligibleRel_toKaroubi_iff {a b : TLCat k δ} (x y : a ⟶ b) :
    karoubiNegligibleRel k δ ((Idempotents.toKaroubi (TLCat k δ)).map x)
        ((Idempotents.toKaroubi (TLCat k δ)).map y) ↔ negligibleRel k δ x y :=
  Iff.rfl

/-- The convention of the definition is harmless: two morphisms `f`, `g` from `P` to `P'` are
related exactly when the trace of `h ≫ (f - g)` vanishes for every morphism `h` from `P'` to
`P` of the idempotent completion; testing against all morphisms of the underlying objects gives
nothing more. -/
theorem karoubiNegligibleRel_iff_forall_markovTrace {P P' : Idempotents.Karoubi (TLCat k δ)}
    (f g : P ⟶ P') :
    karoubiNegligibleRel k δ f g ↔
      ∀ h : P' ⟶ P, markovTrace k δ P'.X (h.f ≫ (f.f - g.f)) = 0 := by
  constructor
  · intro hfg h
    exact hfg h.f
  · intro H y
    have key : ∀ (m n : ℕ) (p : TLCat.obj k δ m ⟶ TLCat.obj k δ m)
        (p' : TLCat.obj k δ n ⟶ TLCat.obj k δ n) (d : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
        (y : TLCat.obj k δ n ⟶ TLCat.obj k δ m), p ≫ d = d → d ≫ p' = d →
        markovTrace k δ n ((p' ≫ y ≫ p) ≫ d) = markovTrace k δ n (y ≫ d) := by
      intro m n p p' d y h1 h2
      rw [Category.assoc, Category.assoc, h1, markovTrace_comp_comm, Category.assoc, h2]
    have h1 : P.p ≫ (f.f - g.f) = f.f - g.f := by
      rw [Preadditive.comp_sub, Idempotents.Karoubi.p_comp, Idempotents.Karoubi.p_comp]
    have h2 : (f.f - g.f) ≫ P'.p = f.f - g.f := by
      rw [Preadditive.sub_comp, Idempotents.Karoubi.comp_p, Idempotents.Karoubi.comp_p]
    have h3 := H ⟨P'.p ≫ y ≫ P.p, by
      rw [Category.assoc, Category.assoc, P.idem, ← Category.assoc, ← Category.assoc, P'.idem,
        Category.assoc]⟩
    exact (key P.X P'.X P.p P'.p _ y h1 h2).symm.trans h3

/-- The relation in the form of the source: two morphisms `f`, `g` from `P` to `P'` are related
exactly when, for every morphism `h` from `P'` to `P` of the idempotent completion, the
composites `f ≫ h` and `g ≫ h` have the same trace. -/
theorem karoubiNegligibleRel_iff_forall_markovTrace_eq {P P' : Idempotents.Karoubi (TLCat k δ)}
    (f g : P ⟶ P') :
    karoubiNegligibleRel k δ f g ↔
      ∀ h : P' ⟶ P, markovTrace k δ P.X ((f ≫ h).f) = markovTrace k δ P.X ((g ≫ h).f) := by
  have key : ∀ (m n : ℕ) (x y : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
      (h : TLCat.obj k δ n ⟶ TLCat.obj k δ m),
      markovTrace k δ n (h ≫ (x - y)) = 0 ↔
        markovTrace k δ m (x ≫ h) = markovTrace k δ m (y ≫ h) := by
    intro m n x y h
    have e0 : h ≫ (x - y) = h ≫ x - h ≫ y := Preadditive.comp_sub _ _ _
    have e1 : markovTrace k δ n (h ≫ (x - y)) =
        markovTrace k δ n (h ≫ x) - markovTrace k δ n (h ≫ y) :=
      (congrArg (markovTrace k δ n) e0).trans
        (map_sub (markovTrace k δ n) (h ≫ x : TL k δ n) (h ≫ y : TL k δ n))
    rw [e1, sub_eq_zero, markovTrace_comp_comm h x, markovTrace_comp_comm h y]
  rw [karoubiNegligibleRel_iff_forall_markovTrace]
  exact forall_congr' fun h => key P.X P'.X f.f g.f h.f

/-- The relation is an equivalence relation on the morphisms between two objects. -/
theorem karoubiNegligibleRel_equivalence (P Q : Idempotents.Karoubi (TLCat k δ)) :
    Equivalence fun f g : P ⟶ Q => karoubiNegligibleRel k δ f g :=
  (karoubiNegligibleRel.congruence k δ).equivalence

/-- The relation is compatible with composition: composites of related morphisms are
related. -/
theorem karoubiNegligibleRel_comp {P Q R : Idempotents.Karoubi (TLCat k δ)} {f f' : P ⟶ Q}
    {g g' : Q ⟶ R} (hf : karoubiNegligibleRel k δ f f') (hg : karoubiNegligibleRel k δ g g') :
    karoubiNegligibleRel k δ (f ≫ g) (f' ≫ g') :=
  (karoubiNegligibleRel_equivalence P R).trans
    ((karoubiNegligibleRel.congruence k δ).comp_right g hf)
    ((karoubiNegligibleRel.congruence k δ).comp_left f' hg)

/-- The quotient functor identifies two morphisms exactly when they are related. -/
theorem quotient_functor_map_eq_iff {P Q : Idempotents.Karoubi (TLCat k δ)} (f g : P ⟶ Q) :
    (Quotient.functor (karoubiNegligibleRel k δ)).map f =
        (Quotient.functor (karoubiNegligibleRel k δ)).map g ↔ karoubiNegligibleRel k δ f g :=
  CategoryTheory.Quotient.functor_map_eq_iff _ _ _

end Relation

/-! ### The objects of the Jones–Wenzl elements -/

section JW

variable {k : Type u} [CommRing k] {δ : k}

/-- The underlying object of `jwKaroubi k δ a` is the object `a`, for every loop value. -/
theorem jwKaroubi_X (a : ℕ) : (jwKaroubi k δ a).X = TLCat.obj k δ a := by
  unfold jwKaroubi
  split_ifs with h
  · rfl
  · rfl

/-- When the Chebyshev values `Δ 0, …, Δ (a - 1)` are units, the idempotent of `jwKaroubi k δ a`
is the Jones–Wenzl element, which is then the Jones–Wenzl idempotent of the Temperley–Lieb
algebra on `a` strands. -/
theorem jwKaroubi_eq_of_isUnit {a : ℕ}
    (hΔ : ∀ j : ℕ, j < a → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    jwKaroubi k δ a = ⟨TLCat.obj k δ a, jonesWenzl k δ a, jonesWenzl_mul_self hΔ⟩ ∧
      IsJonesWenzlIdempotent (jonesWenzl k δ a) :=
  ⟨jwKaroubi_of_isUnit hΔ, isJonesWenzlIdempotent_jonesWenzl hΔ⟩

/-- The choice in the definition is harmless: every Jones–Wenzl idempotent of the algebra on
`a` strands is the idempotent of the object. -/
theorem jwKaroubi_p_unique {a : ℕ} {f : TL k δ a} (hf : IsJonesWenzlIdempotent f) :
    jwKaroubi k δ a = ⟨TLCat.obj k δ a, f, hf.1⟩ :=
  jwKaroubi_of_isJonesWenzlIdempotent hf

/-- The default is taken only where nothing of the kind exists: if some element is a Jones–Wenzl
idempotent, the idempotent of the object is annihilated by every generator and differs from the
unit by an element of the ideal they span. -/
theorem jwKaroubi_annihilated {a : ℕ} (h : ∃ f : TL k δ a, IsJonesWenzlIdempotent f) :
    ∃ (g : TL k δ a) (hg : g * g = g), jwKaroubi k δ a = ⟨TLCat.obj k δ a, g, hg⟩ ∧
      TL.eps k δ a g = 1 ∧
      ∀ i hi, TL.gen k δ i hi * g = 0 ∧ g * TL.gen k δ i hi = 0 := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.1, jwKaroubi_of_isJonesWenzlIdempotent hf,
    ((isInternalClasp_iff_isJonesWenzlIdempotent f).2 hf).1, hf.2.2⟩

/-- On no strand the object is the object `0` of the Temperley–Lieb category. -/
theorem jwKaroubi_zero_eq :
    jwKaroubi k δ 0 = (Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 0) :=
  jwKaroubi_zero

/-- On one strand the object is the object `1` of the Temperley–Lieb category. -/
theorem jwKaroubi_one_eq :
    jwKaroubi k δ 1 = (Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1) :=
  jwKaroubi_one

/-- On two strands, when the loop value is a unit, the object is the object `2` with the
idempotent `1 - δ⁻¹ e`. -/
theorem jwKaroubi_two (hδ : IsUnit δ) :
    ∃ h, jwKaroubi k δ 2 = ⟨TLCat.obj k δ 2,
      ((1 - Ring.inverse δ • TL.gen k δ 0 (Nat.lt_succ_self 1) : TL k δ 2) :
        TLCat.obj k δ 2 ⟶ TLCat.obj k δ 2), h⟩ := by
  have hΔ : ∀ j : ℕ, j < 2 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ) := by
    intro j hj
    interval_cases j
    · simp
    · simpa using hδ
  have h2 : jonesWenzl k δ 2 = 1 - Ring.inverse δ • TL.gen k δ 0 (Nat.lt_succ_self 1) := by
    have h : jonesWenzl k δ 2 = TL.addStrand k δ 1 1 -
        ((Polynomial.Chebyshev.S k (0 : ℕ)).eval δ *
            Ring.inverse ((Polynomial.Chebyshev.S k ((0 : ℕ) + 1)).eval δ)) •
          (TL.addStrand k δ 1 1 * TL.gen k δ 0 (Nat.lt_succ_self 1) * TL.addStrand k δ 1 1) :=
      rfl
    rw [h, TL.addStrand_one]
    simp
  have hi := jonesWenzl_mul_self (k := k) (δ := δ) hΔ
  have key : ∀ (x : TL k δ 2) (hx : x * x = x) (y : TL k δ 2), x = y →
      ∃ h, (⟨TLCat.obj k δ 2, x, hx⟩ : Idempotents.Karoubi (TLCat k δ)) =
        ⟨TLCat.obj k δ 2, y, h⟩ := by
    rintro x hx y rfl
    exact ⟨hx, rfl⟩
  rw [jwKaroubi_of_isUnit hΔ]
  exact key _ hi _ h2

/-- Over the integers modulo `9` at the loop value `3` the Jones–Wenzl element on three strands
is `1 + 3 e₁`: the Chebyshev value `Δ 1 = 3` is not a unit, so the element on two strands is the
unit, and `Δ 2 = 8` is a unit with inverse `8`. -/
theorem jonesWenzl_three_zmod :
    jonesWenzl (ZMod 9) 3 3 =
      1 + (3 : ZMod 9) • TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2) := by
  have hu : ¬ IsUnit (3 : ZMod 9) := by
    rintro ⟨u, hu⟩
    have h1 : (3 : ZMod 9) * (u⁻¹ : (ZMod 9)ˣ) = 1 := by rw [← hu, Units.mul_inv]
    have key : ∀ y : ZMod 9, (3 : ZMod 9) * y ≠ 1 := by decide
    exact key _ h1
  have hinv : Ring.inverse (8 : ZMod 9) = 8 := by
    have h8 : IsUnit (8 : ZMod 9) := ⟨⟨8, 8, by decide, by decide⟩, rfl⟩
    have h1 := Ring.mul_inverse_cancel (8 : ZMod 9) h8
    have h2 : (8 : ZMod 9) * 8 = 1 := by decide
    calc Ring.inverse (8 : ZMod 9) = 8 * 8 * Ring.inverse (8 : ZMod 9) := by rw [h2, one_mul]
      _ = 8 * (8 * Ring.inverse (8 : ZMod 9)) := mul_assoc _ _ _
      _ = 8 := by rw [h1, mul_one]
  have h2 : jonesWenzl (ZMod 9) 3 2 = 1 := by
    have h : jonesWenzl (ZMod 9) 3 2 = TL.addStrand (ZMod 9) 3 1 1 -
        ((Polynomial.Chebyshev.S (ZMod 9) (0 : ℕ)).eval 3 *
            Ring.inverse ((Polynomial.Chebyshev.S (ZMod 9) ((0 : ℕ) + 1)).eval 3)) •
          (TL.addStrand (ZMod 9) 3 1 1 * TL.gen (ZMod 9) 3 0 (Nat.lt_succ_self 1) *
            TL.addStrand (ZMod 9) 3 1 1) := rfl
    rw [h, TL.addStrand_one]
    simp [Ring.inverse_non_unit _ hu]
  have h : jonesWenzl (ZMod 9) 3 3 =
      TL.addStrand (ZMod 9) 3 2 (jonesWenzl (ZMod 9) 3 2) -
        ((Polynomial.Chebyshev.S (ZMod 9) (1 : ℕ)).eval 3 *
            Ring.inverse ((Polynomial.Chebyshev.S (ZMod 9) ((1 : ℕ) + 1)).eval 3)) •
          (TL.addStrand (ZMod 9) 3 2 (jonesWenzl (ZMod 9) 3 2) *
            TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2) *
            TL.addStrand (ZMod 9) 3 2 (jonesWenzl (ZMod 9) 3 2)) := rfl
  have hS1 : (Polynomial.Chebyshev.S (ZMod 9) ((1 : ℕ) : ℤ)).eval 3 = 3 := by simp
  have hS2 : (Polynomial.Chebyshev.S (ZMod 9) (((1 : ℕ) : ℤ) + 1)).eval 3 = 8 := by
    have e : (((1 : ℕ) : ℤ) + 1) = 2 := rfl
    rw [e, Polynomial.Chebyshev.S_two]
    simp
    decide
  rw [h, h2, TL.addStrand_one, hS1, hS2, hinv, one_mul, mul_one, sub_eq_add_neg, ← neg_smul]
  have h3 : (-(3 * 8) : ZMod 9) = 3 := by decide
  rw [h3]

/-- On three strands the Jones–Wenzl idempotent exists as soon as the quantum integer
`[3] = δ ^ 2 - 1` is invertible, whether or not the loop value is: with `c = 1 / (δ ^ 2 - 1)`
it is `1 - δ c (e₀ + e₁) + c (e₀ e₁ + e₁ e₀)`. -/
theorem isJonesWenzlIdempotent_three {c : k} (hc : (δ ^ 2 - 1) * c = 1) :
    IsJonesWenzlIdempotent (1 -
      (δ * c) • (TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) +
        TL.gen k δ 1 (Nat.lt_succ_self 2)) +
      c • (TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) * TL.gen k δ 1 (Nat.lt_succ_self 2) +
        TL.gen k δ 1 (Nat.lt_succ_self 2) *
          TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) : TL k δ 3) := by
  have haa := TL.gen_mul_self (k := k) (δ := δ) 0
    (Nat.lt_succ_of_lt (Nat.lt_succ_self 1) : 0 + 1 < 3)
  have hbb := TL.gen_mul_self (k := k) (δ := δ) 1 (Nat.lt_succ_self 2)
  have haba := TL.gen_mul_gen_mul_gen (k := k) (δ := δ) 0 1
    (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.lt_succ_self 2) (Or.inl rfl)
  have hbab := TL.gen_mul_gen_mul_gen (k := k) (δ := δ) 1 0
    (Nat.lt_succ_self 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Or.inr rfl)
  have key : ∀ a b : TL k δ 3, a * a = δ • a → a * b * a = a →
      a * (1 - (δ * c) • (a + b) + c • (a * b + b * a)) = 0 ∧
        (1 - (δ * c) • (a + b) + c • (a * b + b * a)) * a = 0 := by
    intro a b haa haba
    have ha' : a * (b * a) = a := by rw [← mul_assoc, haba]
    have hzero : (1 - δ * c * δ + c) = 0 := by linear_combination (-1 : k) * hc
    constructor
    · rw [mul_add, mul_sub, mul_one, mul_smul_comm, mul_smul_comm, mul_add, mul_add, haa,
        ← mul_assoc a a b, haa, smul_mul_assoc, ha']
      linear_combination (norm := module) hzero • (1 : k) • a
    · rw [add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, add_mul, add_mul, haa,
        haba, mul_assoc b a a, haa, mul_smul_comm]
      linear_combination (norm := module) hzero • (1 : k) • a
  revert haa hbb haba hbab
  have hmem0 : TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) ∈
      TwoSidedIdeal.span {x : TL k δ 3 | ∃ i hi, x = TL.gen k δ i hi} :=
    TwoSidedIdeal.subset_span ⟨0, _, rfl⟩
  have hmem1 : TL.gen k δ 1 (Nat.lt_succ_self 2) ∈
      TwoSidedIdeal.span {x : TL k δ 3 | ∃ i hi, x = TL.gen k δ i hi} :=
    TwoSidedIdeal.subset_span ⟨1, _, rfl⟩
  have hgens : ∀ i (hi : i + 1 < 3),
      TL.gen k δ i hi = TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) ∨
        TL.gen k δ i hi = TL.gen k δ 1 (Nat.lt_succ_self 2) := by
    intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  revert hmem0 hmem1 hgens
  generalize TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) = a
  generalize TL.gen k δ 1 (Nat.lt_succ_self 2) = b
  intro hmem0 hmem1 hgens haa hbb haba hbab
  obtain ⟨hal, har⟩ := key a b haa haba
  obtain ⟨hbl, hbr⟩ := key b a hbb hbab
  rw [add_comm b a, add_comm (b * a) (a * b)] at hbl hbr
  refine ⟨?_, ?_, ?_⟩
  · generalize hf : 1 - (δ * c) • (a + b) + c • (a * b + b * a) = f at hal har hbl hbr ⊢
    conv_lhs => arg 2; rw [← hf]
    rw [mul_add, mul_sub, mul_one, mul_smul_comm, mul_smul_comm, mul_add, mul_add,
      ← mul_assoc, ← mul_assoc, har, hbr, zero_mul, zero_mul, add_zero, smul_zero, smul_zero,
      sub_zero, add_zero]
  · have hsm : ∀ (r : k) (x : TL k δ 3),
        x ∈ TwoSidedIdeal.span {x : TL k δ 3 | ∃ i hi, x = TL.gen k δ i hi} →
        r • x ∈ TwoSidedIdeal.span {x : TL k δ 3 | ∃ i hi, x = TL.gen k δ i hi} := by
      intro r x hx
      rw [← one_mul x, ← smul_mul_assoc]
      exact TwoSidedIdeal.mul_mem_left _ _ _ hx
    have e : 1 - (δ * c) • (a + b) + c • (a * b + b * a) - 1 =
        c • (a * b + b * a) - (δ * c) • (a + b) := by abel
    rw [e]
    exact TwoSidedIdeal.sub_mem _
      (hsm _ _ (TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_right _ _ _ hmem0)
        (TwoSidedIdeal.mul_mem_right _ _ _ hmem1)))
      (hsm _ _ (TwoSidedIdeal.add_mem _ hmem0 hmem1))
  · intro i hi
    rcases hgens i hi with h | h <;> rw [h]
    exacts [⟨hal, har⟩, ⟨hbl, hbr⟩]

/-- On three strands, with `δ ^ 2 - 1` invertible, the object carries the element
`1 - δ c (e₀ + e₁) + c (e₀ e₁ + e₁ e₀)`; the loop value is allowed to be a non-unit. -/
theorem jwKaroubi_three {c : k} (hc : (δ ^ 2 - 1) * c = 1) :
    jwKaroubi k δ 3 = ⟨TLCat.obj k δ 3, _, (isJonesWenzlIdempotent_three hc).1⟩ :=
  jwKaroubi_of_isJonesWenzlIdempotent (isJonesWenzlIdempotent_three hc)

/-- At loop value `0` the idempotent on three strands is `1 - (e₀ e₁ + e₁ e₀)`, although the
denominator `[2] = 0` of Wenzl's recursion vanishes one step earlier. -/
theorem jwKaroubi_three_zero :
    ∃ h, jwKaroubi k (0 : k) 3 = ⟨TLCat.obj k (0 : k) 3,
      ((1 - (TL.gen k 0 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) *
            TL.gen k 0 1 (Nat.lt_succ_self 2) +
          TL.gen k 0 1 (Nat.lt_succ_self 2) *
            TL.gen k 0 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) : TL k (0 : k) 3) :
        TLCat.obj k (0 : k) 3 ⟶ TLCat.obj k (0 : k) 3), h⟩ := by
  have hc : ((0 : k) ^ 2 - 1) * (-1) = 1 := by ring
  have key : ∀ (x : TL k (0 : k) 3) (hx : x * x = x) (y : TL k (0 : k) 3), x = y →
      ∃ h, (⟨TLCat.obj k 0 3, x, hx⟩ : Idempotents.Karoubi (TLCat k (0 : k))) =
        ⟨TLCat.obj k 0 3, y, h⟩ := by
    rintro x hx y rfl
    exact ⟨hx, rfl⟩
  rw [jwKaroubi_three hc]
  refine key _ (isJonesWenzlIdempotent_three hc).1 _ ?_
  rw [zero_mul, zero_smul, sub_zero, neg_one_smul, ← sub_eq_add_neg]

/-- At loop value `0` over a nontrivial ring there is no Jones–Wenzl idempotent on two strands:
an element with coefficient `1` at the identity takes the generator to itself. -/
theorem not_exists_isJonesWenzlIdempotent_two_zero [Nontrivial k] :
    ¬ ∃ f : TL k (0 : k) 2, IsJonesWenzlIdempotent f := by
  rintro ⟨f, hf⟩
  have h1 : TL.eps k 0 2 f = 1 := ((isInternalClasp_iff_isJonesWenzlIdempotent f).2 hf).1
  have h2 := TL.gen_mul_eq_smul_gen f
  rw [(hf.2.2 0 (Nat.lt_succ_self 1)).1, h1, zero_mul, add_zero, one_smul] at h2
  exact TL.gen_ne_zero (k := k) (δ := 0) 0 (Nat.lt_succ_self 1) h2.symm

/-- The default value: where there is no Jones–Wenzl idempotent the object is the object of the
Temperley–Lieb category with its identity. This happens on two strands at loop value `0`. -/
theorem jwKaroubi_default :
    (∀ a : ℕ, (¬ ∃ f : TL k δ a, IsJonesWenzlIdempotent f) →
        jwKaroubi k δ a = (Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ a)) ∧
      (Nontrivial k → jwKaroubi k (0 : k) 2 =
        (Idempotents.toKaroubi (TLCat k (0 : k))).obj (TLCat.obj k (0 : k) 2)) :=
  ⟨fun _ h => dif_neg h, fun _ => dif_neg not_exists_isJonesWenzlIdempotent_two_zero⟩

/-- Over the integers modulo `9` at loop value `3` the element of Wenzl's recursion on three
strands is not idempotent. -/
theorem jonesWenzl_three_zmod_not_idem :
    jonesWenzl (ZMod 9) 3 3 * jonesWenzl (ZMod 9) 3 3 ≠ jonesWenzl (ZMod 9) 3 3 := by
  rw [jonesWenzl_three_zmod]
  intro h
  have hgg := TL.gen_mul_self (k := ZMod 9) (δ := 3) 1 (Nat.lt_succ_self 2)
  have h1 : (1 + (3 : ZMod 9) • TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2)) *
      (1 + (3 : ZMod 9) • TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2)) =
      1 + (6 : ZMod 9) • TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2) := by
    rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, hgg, smul_smul, add_assoc,
      ← add_smul, ← add_smul]
    have h6 : (3 + (3 + 3 * 3 * 3) : ZMod 9) = 6 := by decide
    rw [h6]
  rw [h1] at h
  have h2 : (0 : ZMod 9) • (1 : TL (ZMod 9) 3 3) +
      (3 : ZMod 9) • TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2) = 0 := by
    have h3 := congrArg (fun z : TL (ZMod 9) 3 3 => z - (1 + (3 : ZMod 9) •
      TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2))) h
    simp only [sub_self, add_sub_add_left_eq_sub, ← sub_smul] at h3
    have h63 : (6 - 3 : ZMod 9) = 3 := by decide
    rw [h63] at h3
    rw [zero_smul, zero_add]
    exact h3
  have h4 := (TL.smul_one_add_smul_gen_eq_zero 1 (Nat.lt_succ_self 2) h2).2
  revert h4
  decide

/-- There the object is nevertheless given by a Jones–Wenzl idempotent, since `[3] = 8` is a
unit: it is `1 - 6 (e₀ + e₁) + 8 (e₀ e₁ + e₁ e₀)`. -/
theorem jwKaroubi_three_zmod :
    ∃ h, jwKaroubi (ZMod 9) 3 3 = ⟨TLCat.obj (ZMod 9) 3 3,
      ((1 - (6 : ZMod 9) • (TL.gen (ZMod 9) 3 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) +
          TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2)) +
        (8 : ZMod 9) • (TL.gen (ZMod 9) 3 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) *
            TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2) +
          TL.gen (ZMod 9) 3 1 (Nat.lt_succ_self 2) *
            TL.gen (ZMod 9) 3 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) : TL (ZMod 9) 3 3) :
        TLCat.obj (ZMod 9) 3 3 ⟶ TLCat.obj (ZMod 9) 3 3), h⟩ := by
  have hc : ((3 : ZMod 9) ^ 2 - 1) * 8 = 1 := by decide
  have h6 : (3 : ZMod 9) * 8 = 6 := by decide
  have key : ∀ (x : TL (ZMod 9) 3 3) (hx : x * x = x) (y : TL (ZMod 9) 3 3), x = y →
      ∃ h, (⟨TLCat.obj (ZMod 9) 3 3, x, hx⟩ : Idempotents.Karoubi (TLCat (ZMod 9) 3)) =
        ⟨TLCat.obj (ZMod 9) 3 3, y, h⟩ := by
    rintro x hx y rfl
    exact ⟨hx, rfl⟩
  rw [jwKaroubi_three hc]
  exact key _ (isJonesWenzlIdempotent_three hc).1 _ (by rw [h6])

end JW

/-! ### The two orders of forming the quotient -/

section Comparison

variable {k : Type u} [CommRing k] {δ : k}

/-- The functor from the idempotent completion of the Temperley–Lieb category to the idempotent
completion of its quotient by the negligible morphisms, induced by the quotient functor. -/
noncomputable def toKaroubiQuotient :
    Idempotents.Karoubi (TLCat k δ) ⥤ Idempotents.Karoubi (Quotient (negligibleRel k δ)) :=
  (Idempotents.functorExtension₂ _ _).obj (Quotient.functor (negligibleRel k δ))

/-- When the denominators of Wenzl's recursion on `j` strands are units, the object
`jwKaroubi k δ j` of the idempotent completion is sent to the object `j` of the quotient
with the class of the element of Wenzl's recursion. -/
theorem toKaroubiQuotient_obj_jwKaroubi (j : ℕ)
    (hΔ : ∀ l : ℕ, l < j → IsUnit ((Polynomial.Chebyshev.S k l).eval δ)) :
    (toKaroubiQuotient (k := k) (δ := δ)).obj (jwKaroubi k δ j) =
      ⟨⟨TLCat.obj k δ j⟩, (Quotient.functor (negligibleRel k δ)).map
        (jonesWenzl k δ j : TLCat.obj k δ j ⟶ TLCat.obj k δ j),
        (Functor.map_comp _ _ _).symm.trans
          (congrArg (fun e : TLCat.obj k δ j ⟶ TLCat.obj k δ j =>
            (Quotient.functor (negligibleRel k δ)).map e) (jonesWenzl_mul_self hΔ))⟩ :=
  functorExtension₂_obj_jwKaroubi_of_isUnit hΔ

/-- The comparison of the two orders of forming the semisimple quotient: from the idempotent
completion divided by its negligible morphisms to the idempotent completion of the
Temperley–Lieb category divided by its negligible morphisms. -/
noncomputable def quotientComparison :
    Quotient (karoubiNegligibleRel k δ) ⥤ Idempotents.Karoubi (Quotient (negligibleRel k δ)) :=
  CategoryTheory.Quotient.lift (karoubiNegligibleRel k δ) toKaroubiQuotient (by
    intro P P' f g h
    have h1 : (Quotient.functor (negligibleRel k δ)).map f.f =
        (Quotient.functor (negligibleRel k δ)).map g.f := CategoryTheory.Quotient.sound _ h
    exact Idempotents.Karoubi.Hom.ext h1)

/-- The comparison functor sends the class of the object `jwKaroubi k δ j` to the object `j` of
the quotient with the class of the element of Wenzl's recursion. -/
theorem quotientComparison_obj_jwKaroubi (j : ℕ)
    (hΔ : ∀ l : ℕ, l < j → IsUnit ((Polynomial.Chebyshev.S k l).eval δ)) :
    (quotientComparison (k := k) (δ := δ)).obj
      ((Quotient.functor (karoubiNegligibleRel k δ)).obj (jwKaroubi k δ j)) =
      ⟨⟨TLCat.obj k δ j⟩, (Quotient.functor (negligibleRel k δ)).map
        (jonesWenzl k δ j : TLCat.obj k δ j ⟶ TLCat.obj k δ j),
        (Functor.map_comp _ _ _).symm.trans
          (congrArg (fun e : TLCat.obj k δ j ⟶ TLCat.obj k δ j =>
            (Quotient.functor (negligibleRel k δ)).map e) (jonesWenzl_mul_self hΔ))⟩ :=
  toKaroubiQuotient_obj_jwKaroubi j hΔ

/-- The comparison functor is faithful. -/
instance quotientComparison_faithful : (quotientComparison (k := k) (δ := δ)).Faithful where
  map_injective := by
    rintro ⟨P⟩ ⟨P'⟩ f g h
    obtain ⟨f, rfl⟩ := (Quotient.functor (karoubiNegligibleRel k δ)).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor (karoubiNegligibleRel k δ)).map_surjective g
    have h1 : (Quotient.functor (negligibleRel k δ)).map f.f =
        (Quotient.functor (negligibleRel k δ)).map g.f := congrArg Idempotents.Karoubi.Hom.f h
    have h2 : negligibleRel k δ f.f g.f := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h1
    exact CategoryTheory.Quotient.sound _ h2

/-- The comparison functor is full. -/
instance quotientComparison_full : (quotientComparison (k := k) (δ := δ)).Full where
  map_surjective := by
    rintro ⟨P⟩ ⟨P'⟩ φ
    obtain ⟨x, hx⟩ := (Quotient.functor (negligibleRel k δ)).map_surjective φ.f
    refine ⟨(Quotient.functor (karoubiNegligibleRel k δ)).map ⟨P.p ≫ x ≫ P'.p, ?_⟩, ?_⟩
    · rw [Category.assoc, Category.assoc, P'.idem, ← Category.assoc, ← Category.assoc, P.idem,
        Category.assoc]
    · refine Idempotents.Karoubi.Hom.ext ?_
      have h1 : (Quotient.functor (negligibleRel k δ)).map (P.p ≫ x ≫ P'.p) = φ.f := by
        rw [Functor.map_comp, Functor.map_comp, hx]
        exact φ.comm
      exact h1

end Comparison

/-! ### The tensor product of objects -/

section Tensor

variable {k : Type u} [CommRing k] {δ : k}

/-- The tensor product of the objects `a` and `b` of the Temperley–Lieb category is the object
`a + b`. -/
theorem karoubiTensor_toKaroubi (a b : ℕ) :
    karoubiTensor ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ a))
        ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ b)) =
      (Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ (a + b)) := by
  have h : (karoubiTensor ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ a))
      ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ b))).p =
      ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ (a + b))).p :=
    tensorHom_id_id (k := k) (δ := δ) a b
  exact Idempotents.Karoubi.ext rfl
    ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

/-- The object `0` is a right unit of the tensor product. -/
theorem karoubiTensor_unit (P : Idempotents.Karoubi (TLCat k δ)) :
    karoubiTensor P ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 0)) = P :=
  karoubiTensor_zero P

/-- The tensor product is associative when the last object is one strand. -/
theorem karoubiTensor_assoc_strand (R P : Idempotents.Karoubi (TLCat k δ)) :
    karoubiTensor (karoubiTensor R P)
        ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)) =
      karoubiTensor R
        (karoubiTensor P ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1))) :=
  karoubiTensor_karoubiTensor_strand R P

/-- The first factor is on the left: the tensor product of the object `(2, 1 - e)` with one
strand is the object `3` with the idempotent `1 - e₀`, where `e₀` joins the first two of the
three points. -/
theorem karoubiTensor_one_sub_gen_strand (x : TL k δ 2) (hx : x * x = x)
    (h : x = 1 - TL.gen k δ 0 (Nat.lt_succ_self 1)) :
    (karoubiTensor (⟨TLCat.obj k δ 2, x, hx⟩ : Idempotents.Karoubi (TLCat k δ))
      ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1))).p =
      ((1 - TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) : TL k δ 3) :
        TLCat.obj k δ 3 ⟶ TLCat.obj k δ 3) := by
  have h1 : TL.addStrand k δ 2 x = 1 - TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) := by
    rw [h, map_sub, TL.addStrand_one, TL.addStrand_gen]
  exact h1

/-- The relation is compatible with the tensor product on the right. -/
theorem karoubiNegligibleRel_tensor_right (R : Idempotents.Karoubi (TLCat k δ))
    {P P' : Idempotents.Karoubi (TLCat k δ)} (f g : P ⟶ P')
    (h : karoubiNegligibleRel k δ f g) :
    karoubiNegligibleRel k δ ((karoubiTensorRight R).map f) ((karoubiTensorRight R).map g) :=
  isNegligible_tensorHom_sub_left (m := P.X) (n := P'.X) (m' := R.X) (n' := R.X) h R.p

/-- The relation is compatible with the tensor product on the left. -/
theorem karoubiNegligibleRel_tensor_left (R : Idempotents.Karoubi (TLCat k δ))
    {P P' : Idempotents.Karoubi (TLCat k δ)} (f g : P ⟶ P')
    (h : karoubiNegligibleRel k δ f g) :
    karoubiNegligibleRel k δ ((karoubiTensorLeft R).map f) ((karoubiTensorLeft R).map g) :=
  isNegligible_tensorHom_sub_right (m := P.X) (n := P'.X) (m' := R.X) (n' := R.X) h R.p

open MonoidalCategory in
/-- The tensor product of objects is the one that the monoidal structure of the Temperley–Lieb
category gives on its idempotent completion: `(X, p) ⊗ (Y, q) = (X ⊗ Y, p ⊗ q)`. -/
theorem karoubiTensor_eq_monoidal (P Q : Idempotents.Karoubi (TLCat k δ)) :
    (karoubiTensor P Q).X = P.X ⊗ Q.X ∧ (karoubiTensor P Q).p = P.p ⊗ₘ Q.p :=
  ⟨rfl, rfl⟩

/-- The tensor product of the objects of the Jones–Wenzl elements on one strand is the object
`2` of the Temperley–Lieb category: `f_1 ⊗ f_1` is two strands with the identity. -/
theorem karoubiTensor_jwKaroubi_one_one :
    karoubiTensor (jwKaroubi k δ 1) (jwKaroubi k δ 1) =
      (Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 2) := by
  rw [jwKaroubi_one_eq]
  exact karoubiTensor_toKaroubi 1 1

/-- The Markov trace of the idempotent of a tensor product is the product of the traces of the
idempotents of the two factors: the dimension of objects is multiplicative. -/
theorem markovTrace_karoubiTensor (P Q : Idempotents.Karoubi (TLCat k δ)) :
    markovTrace k δ (@HAdd.hAdd ℕ ℕ ℕ _ P.X Q.X) (karoubiTensor P Q).p =
      markovTrace k δ P.X P.p * markovTrace k δ Q.X Q.p :=
  markovTrace_tensorHom (m := P.X) (n := Q.X) P.p Q.p

/-- A value: when the loop value `δ` is a unit, the idempotent of `f_2 ⊗ f_1` has Markov trace
`(δ ^ 2 - 1) * δ`, the product of the dimensions `δ ^ 2 - 1` of `f_2` and `δ` of `f_1`. -/
theorem markovTrace_karoubiTensor_jwKaroubi_two_one (hδ : IsUnit δ) :
    markovTrace k δ (@HAdd.hAdd ℕ ℕ ℕ _ (jwKaroubi k δ 2).X (jwKaroubi k δ 1).X)
        (karoubiTensor (jwKaroubi k δ 2) (jwKaroubi k δ 1)).p = (δ ^ 2 - 1) * δ := by
  rw [markovTrace_karoubiTensor]
  obtain ⟨h, h2⟩ := jwKaroubi_two (k := k) (δ := δ) hδ
  rw [h2, jwKaroubi_one_eq]
  have hg : markovTrace k δ 2 (TL.gen k δ 0 (Nat.lt_succ_self 1)) = δ := by
    have hc : (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).closureLoops = 1 := by decide
    have hs :=
      markovTrace_single (δ := δ) (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)) (1 : k)
    rw [hc, pow_one, one_mul] at hs
    rw [TL.gen_eq, TL.basis_apply]
    exact hs
  have e1 : markovTrace k δ 2 (1 - Ring.inverse δ • TL.gen k δ 0 (Nat.lt_succ_self 1)) =
      δ ^ 2 - 1 := by
    rw [map_sub, map_smul, markovTrace_one, hg, smul_eq_mul, Ring.inverse_mul_cancel _ hδ]
  have e2 : markovTrace k δ 1 (1 : TL k δ 1) = δ := by
    rw [markovTrace_one, pow_one]
  exact congrArg₂ (· * ·) e1 e2

end Tensor

/-! ### The loop value `1`: level one -/

section Level

open CategoryTheory.Semisimple

variable {K : Type u} [Field K]

/-- The Chebyshev value `Δ 2` vanishes at the loop value `1`. -/
theorem eval_S_two_one : (Polynomial.Chebyshev.S K ((2 : ℕ) : ℤ)).eval (1 : K) = 0 := by
  have e : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [e, Polynomial.Chebyshev.S_two]
  simp

/-- The Chebyshev values `Δ 0` and `Δ 1` do not vanish at the loop value `1`. -/
theorem eval_S_one_ne_zero (l : ℕ) (hl : l < 2) :
    (Polynomial.Chebyshev.S K (l : ℤ)).eval (1 : K) ≠ 0 := by
  interval_cases l <;> simp

/-- An example: at the loop value `1` the Jones–Wenzl element `1 - e` on two strands is related
to zero, so the object it gives is a zero object of the quotient. -/
theorem karoubiNegligibleRel_one_sub_gen :
    karoubiNegligibleRel K (1 : K)
      ((Idempotents.toKaroubi (TLCat K (1 : K))).map
        ((1 - TL.gen K 1 0 (Nat.lt_succ_self 1) : TL K (1 : K) 2) :
          TLCat.obj K (1 : K) 2 ⟶ TLCat.obj K (1 : K) 2)) 0 := by
  have h := isNegligible_jonesWenzl (K := K) (δ := (1 : K)) 2 eval_S_one_ne_zero eval_S_two_one
    ((1 - TL.gen K 1 0 (Nat.lt_succ_self 1) : TL K (1 : K) 2) :
          TLCat.obj K (1 : K) 2 ⟶ TLCat.obj K (1 : K) 2) (by
      have h2 : jonesWenzl K (1 : K) 2 =
          1 - Ring.inverse (1 : K) • TL.gen K 1 0 (Nat.lt_succ_self 1) := by
        have h : jonesWenzl K (1 : K) 2 = TL.addStrand K 1 1 1 -
            ((Polynomial.Chebyshev.S K (0 : ℕ)).eval (1 : K) *
                Ring.inverse ((Polynomial.Chebyshev.S K ((0 : ℕ) + 1)).eval (1 : K))) •
              (TL.addStrand K 1 1 1 * TL.gen K 1 0 (Nat.lt_succ_self 1) *
                TL.addStrand K 1 1 1) := rfl
        rw [h, TL.addStrand_one]
        simp
      rw [h2, Ring.inverse_one, one_smul])
  have key : ∀ x : TLCat.obj K (1 : K) 2 ⟶ TLCat.obj K (1 : K) 2, IsNegligible K 1 x →
      IsNegligible K 1 (x - 0) := fun x hx => by rwa [sub_zero]
  exact key _ h

/-- Something that fails: when the loop value is not zero, the identity of the object `1` is not
related to zero. -/
theorem not_karoubiNegligibleRel_id_strand {δ : K} (hδ : δ ≠ 0) :
    ¬ karoubiNegligibleRel K δ
      (𝟙 ((Idempotents.toKaroubi (TLCat K δ)).obj (TLCat.obj K δ 1))) 0 := by
  intro h
  have h1 : IsNegligible K δ (𝟙 (TLCat.obj K δ 1) - 0) := h
  rw [sub_zero] at h1
  have h2 : markovTrace K δ 1 (𝟙 (TLCat.obj K δ 1) ≫ 𝟙 (TLCat.obj K δ 1)) = 0 :=
    h1 (𝟙 (TLCat.obj K δ 1))
  have h3 : markovTrace K δ 1 (𝟙 (TLCat.obj K δ 1)) = δ ^ 1 := markovTrace_one 1
  rw [pow_one] at h3
  exact hδ (h3.symm.trans ((congrArg (markovTrace K δ 1) (Category.comp_id _).symm).trans h2))

/-- At the loop value `1` (level one) the object of the Jones–Wenzl element on two strands is a
zero object of the quotient. -/
theorem isZero_jwKaroubi_two_one :
    Limits.IsZero ((Quotient.functor (karoubiNegligibleRel K (1 : K))).obj
      (jwKaroubi K (1 : K) 2)) :=
  isZero_functor_obj_jwKaroubi K (1 : K) 2 eval_S_one_ne_zero eval_S_two_one

/-- At the loop value `1` the object of one strand is not a zero object of the quotient. -/
theorem not_isZero_jwKaroubi_one_one :
    ¬ Limits.IsZero ((Quotient.functor (karoubiNegligibleRel K (1 : K))).obj
      (jwKaroubi K (1 : K) 1)) := by
  intro h
  obtain ⟨-, -, h0, -⟩ := karoubiQuotient_schur K (1 : K) 2 eval_S_one_ne_zero eval_S_two_one
  exact h0 ⟨1, Nat.lt_succ_self 1⟩ ((Limits.IsZero.iff_id_eq_zero _).mp h)

/-- At the loop value `1` the quotient is semisimple; the classes of the objects of the
Jones–Wenzl elements on zero strands and on one strand are simple, and every simple object is
isomorphic to one of them. -/
theorem isSemisimple_quotient_one :
    TensorCat.IsSemisimple (Quotient (karoubiNegligibleRel K (1 : K))) ∧
      (∀ i : Fin 2, Simple ((Quotient.functor (karoubiNegligibleRel K (1 : K))).obj
        (jwKaroubi K (1 : K) i))) ∧
      ∀ Y : Quotient (karoubiNegligibleRel K (1 : K)), Simple Y → ∃ i : Fin 2,
        Nonempty (Y ≅ (Quotient.functor (karoubiNegligibleRel K (1 : K))).obj
          (jwKaroubi K (1 : K) i)) := by
  obtain ⟨h1, h2, -, h4⟩ :=
    semisimple_karoubiQuotient K (1 : K) 2 eval_S_one_ne_zero eval_S_two_one
  exact ⟨h1, h2, h4⟩

/-- The fusion rule of level one: at the loop value `1`, the space of morphisms from the unit
object `f_0` to `f_1 ⊗ f_1` has dimension one, and there is no nonzero morphism from `f_1` to
`f_1 ⊗ f_1`. -/
theorem finrank_hom_level_one :
    Module.finrank K
        ((Quotient.functor (karoubiNegligibleRel K (1 : K))).obj (jwKaroubi K (1 : K) 0) ⟶
          (Quotient.functor (karoubiNegligibleRel K (1 : K))).obj
            (karoubiTensor (jwKaroubi K (1 : K) 1) (jwKaroubi K (1 : K) 1))) = 1 ∧
      Module.finrank K
        ((Quotient.functor (karoubiNegligibleRel K (1 : K))).obj (jwKaroubi K (1 : K) 1) ⟶
          (Quotient.functor (karoubiNegligibleRel K (1 : K))).obj
            (karoubiTensor (jwKaroubi K (1 : K) 1) (jwKaroubi K (1 : K) 1))) = 0 := by
  obtain ⟨o, hs, h0, hdec⟩ :=
    karoubiQuotient_schur K (1 : K) 2 eval_S_one_ne_zero eval_S_two_one
  have hz := isZero_functor_obj_jwKaroubi K (1 : K) 2 eval_S_one_ne_zero eval_S_two_one
  have h := (fusion_rules_of_schur (K := K) (δ := (1 : K)) 1 le_rfl eval_S_one_ne_zero o hs h0
    hdec hz 1 1 le_rfl le_rfl).2
  refine ⟨(h 0 (Nat.zero_le 1)).trans (if_pos ?_), (h 1 le_rfl).trans (if_neg ?_)⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    decide
  · rintro ⟨-, -, h3⟩
    revert h3
    decide

end Level

end TemperleyLiebB.FusionSanity
