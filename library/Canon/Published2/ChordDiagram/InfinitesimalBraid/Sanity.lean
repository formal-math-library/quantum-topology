import Canon.Published2.ChordDiagram.InfinitesimalBraid
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Support

/-!
# Tests for the infinitesimal pure braid relations

* `isInfinitesimalBraidFamily_iff`: the relations are the ones of the algebra of horizontal chord
  diagrams, so that this algebra maps to every algebra with such a family.
* `isInfinitesimalBraidFamily_swap`: the transpositions satisfy them.
* `isInfinitesimalBraidFamily_iff_of_comm`: in a commutative ring only the symmetry is a condition.
* `commute_sum`: the sum over all pairs of strands commutes with the family.
* `lift_eq_lift_iff`: the two definitions agree.
* `infinitesimalBraidRel_two`: with two strands there is no relation.
-/

namespace Published2.InfinitesimalBraidSanity

open ChordDiagram Equiv

variable {n : ℕ}

/-- The two definitions agree: a family indexed by the chords satisfies the relations exactly when
it takes related polynomials to the same value. -/
theorem lift_eq_lift_iff (k : Type*) [CommRing k] {A : Type*} [Semiring A] [Algebra k A]
    (f : Chord n → A) {t : Fin n → Fin n → A} (ht : ∀ i j (h : i ≠ j), t i j = f (Chord.mk i j h)) :
    IsInfinitesimalBraidFamily t ↔
      ∀ a b, infinitesimalBraidRel k n a b → FreeAlgebra.lift k f a = FreeAlgebra.lift k f b := by
  constructor
  · rintro h a b (⟨i, j, l, hij, hil, hjl, rfl, rfl⟩ |
      ⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, rfl, rfl⟩)
    · simpa [ht, hij, hil, hjl] using (h.commute_add hij hil hjl).eq
    · simpa [ht, hij, hlm] using (h.commute hij hlm h1 h2 h3 h4).eq
  · refine fun h => ⟨fun {i j} hij => ?_, fun {i j l} hij hil hjl => ?_,
      fun {i j l m} hij hlm h1 h2 h3 h4 => ?_⟩
    · rw [ht i j hij, ht j i hij.symm]
      exact congrArg f (Subtype.ext Sym2.eq_swap)
    · simpa [commute_iff_eq, ht, hij, hil, hjl] using
        h _ _ (Or.inl ⟨i, j, l, hij, hil, hjl, rfl, rfl⟩)
    · simpa [commute_iff_eq, ht, hij, hlm] using
        h _ _ (Or.inr ⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, rfl, rfl⟩)

/-- A family in an algebra satisfies the relations exactly when it comes from the chords of the
algebra of horizontal chord diagrams. -/
theorem isInfinitesimalBraidFamily_iff (k : Type*) [CommRing k] {A : Type*} [Semiring A]
    [Algebra k A] (t : Fin n → Fin n → A) :
    IsInfinitesimalBraidFamily t ↔ ∃ φ : HorizontalAlgebra k n →ₐ[k] A,
      ∀ i j (h : i ≠ j), φ (HorizontalAlgebra.chord k i j h) = t i j := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ : ∃ f : Chord n → A, ∀ i j (h : i ≠ j), t i j = f (Chord.mk i j h) := by
      refine ⟨fun c => t (Quot.out c.1).1 (Quot.out c.1).2, fun i j hij => ?_⟩
      have e : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := Quot.out_eq _
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (congrArg₂ t h1 h2).symm
      · exact (h.symm hij).trans (congrArg₂ t h1 h2).symm
    refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, fun {a b} hab =>
      (lift_eq_lift_iff k f hf).1 h a b hab⟩, fun i j hij => ?_⟩
    rw [hf i j hij]
    exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply f _)
  · rintro ⟨φ, hφ⟩
    refine (lift_eq_lift_iff k (fun c => φ (HorizontalAlgebra.ι k c))
      fun i j h => (hφ i j h).symm).2 fun a b hab => ?_
    have e : FreeAlgebra.lift k (fun c => φ (HorizontalAlgebra.ι k c)) =
        φ.comp (RingQuot.mkAlgHom k (HorizontalAlgebra.Rel k n)) :=
      FreeAlgebra.hom_ext (funext fun c => FreeAlgebra.lift_ι_apply _ c)
    rw [e]
    exact congrArg φ (RingQuot.mkAlgHom_rel k hab)

/-- The transpositions satisfy the infinitesimal pure braid relations in the group algebra of the
symmetric group. -/
theorem isInfinitesimalBraidFamily_swap (ι : Type*) [DecidableEq ι] (k : Type*) [Semiring k] :
    IsInfinitesimalBraidFamily fun i j : ι => MonoidAlgebra.of k (Perm ι) (swap i j) where
  symm _ := by rw [swap_comm]
  commute_add {i j l} hij hil hjl := by
    rw [commute_iff_eq, mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      mul_swap_eq_swap_mul, mul_swap_eq_swap_mul _ j l, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne hil.symm hjl.symm, add_comm]
  commute {i j l m} hij hlm hil him hjl hjm := by
    rw [commute_iff_eq, ← map_mul, ← map_mul, mul_swap_eq_swap_mul,
      swap_apply_of_ne_of_ne hil.symm hjl.symm, swap_apply_of_ne_of_ne him.symm hjm.symm]

/-- In a commutative ring only the symmetry is a condition. -/
theorem isInfinitesimalBraidFamily_iff_of_comm {ι A : Type*} [CommSemiring A] (t : ι → ι → A) :
    IsInfinitesimalBraidFamily t ↔ ∀ i j, i ≠ j → t i j = t j i :=
  ⟨fun h _ _ hij => h.symm hij, fun h => ⟨h _ _, fun _ _ _ => Commute.all _ _,
    fun _ _ _ _ _ _ => Commute.all _ _⟩⟩

/-- The sum over all pairs of strands commutes with every element of the family. -/
theorem commute_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] [Semiring A] {t : ι → ι → A}
    (h : IsInfinitesimalBraidFamily t) (h0 : ∀ i, t i i = 0) {k l : ι} (hkl : k ≠ l) :
    Commute (t k l) (∑ i, ∑ j, t i j) := by
  have hF : ∀ j, Commute (t k l) (t k j + t l j) := fun j => by
    rcases eq_or_ne k j with rfl | hkj
    · rw [h0, zero_add, h.symm hkl]
    rcases eq_or_ne l j with rfl | hlj
    · rw [h0, add_zero]
    exact h.commute_add hkl hkj hlj
  have hsum : ∀ f : ι → A, ∑ i, f i = f k + f l + ∑ i ∈ (Finset.univ.erase k).erase l, f i :=
    fun f => by
      rw [add_assoc, Finset.add_sum_erase _ _ (by simp [hkl.symm]),
        Finset.add_sum_erase _ _ (by simp)]
  rw [hsum, ← Finset.sum_add_distrib]
  refine (Commute.sum_right _ _ _ fun j _ => hF j).add_right
    (Commute.sum_right _ _ _ fun i hi => ?_)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
  rw [hsum, h.symm hi.1, h.symm hi.2]
  refine (hF i).add_right (Commute.sum_right _ _ _ fun j hj => ?_)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
  rcases eq_or_ne i j with rfl | hij
  · rw [h0]
    exact Commute.zero_right _
  · exact h.commute hkl hij hi.2.symm hj.2.symm hi.1.symm hj.1.symm

/-- With two strands there is no relation. -/
theorem infinitesimalBraidRel_two (k : Type*) [CommRing k] (a b : FreeAlgebra k (Chord 2)) :
    ¬ infinitesimalBraidRel k 2 a b := by
  rintro (⟨i, j, l, hij, hil, hjl, -⟩ | ⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, -⟩) <;> omega

end Published2.InfinitesimalBraidSanity
