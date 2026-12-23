/-
Tests for the parts of a Khovanov–Lauda–Rouquier algebra with given sequences at both ends.
-/
import Canon.Published3.KLR.SequencePart
import Canon.KLR.StandardProjective
import Canon.Lemmas.KLR.Examples

/-!
# Tests: the diagrams between two sequences

* The elements of `1_j R(ν) 1_i` of degree `d` are those of degree `d` that the two idempotents fix.
* Idempotents, dots and crossings lie where their strands say.
* Products of composable parts lie in the right part, and other products vanish.
* Every homogeneous element is in one way a sum of elements of the parts.
* The projective module `P_i` consists of the parts with `i` at the bottom.
* For two strands of different colours, an idempotent lies in one part only.
-/

namespace Published3.KLR.sequencePart.Sanity

open KLRAlgebra

universe u v

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

theorem mem_iff (j i : Seq ν) (d : ℤ) (x : KLRAlgebra Q ν) :
    x ∈ sequencePart c Q j i d ↔ x ∈ grading c Q ν d ∧ idem Q j * x * idem Q i = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := mul_mem_grading c Q ν (mul_mem_grading c Q ν (idem_mem_grading c Q ν j) hy)
      (idem_mem_grading c Q ν i)
    rw [zero_add, add_zero] at h
    refine ⟨h, ?_⟩
    show idem Q j * (idem Q j * y * idem Q i) * idem Q i = idem Q j * y * idem Q i
    rw [mul_assoc, mul_assoc (idem Q j * y), idem_mul_idem, ← mul_assoc, ← mul_assoc,
      idem_mul_idem]
  · exact fun ⟨hx, h⟩ => ⟨x, hx, h⟩

theorem idem_mem (i : Seq ν) : idem Q i ∈ sequencePart c Q i i 0 :=
  (mem_iff c Q i i 0 _).2 ⟨idem_mem_grading c Q ν i, by rw [idem_mul_idem, idem_mul_idem]⟩

theorem dot_mem (a : Fin (Multiset.card ν)) (i : Seq ν) :
    dot Q a i ∈ sequencePart c Q i i (c (i a) (i a)) :=
  (mem_iff c Q i i _ _).2 ⟨dot_mem_grading c Q ν a i, idem_mul_dot_mul_idem Q a i⟩

theorem cross_mem (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    cross Q a i ∈ sequencePart c Q (i.swap a) i (-c (i (lo a)) (i (hi a))) :=
  (mem_iff c Q _ i _ _).2 ⟨cross_mem_grading c Q ν a i, idem_mul_cross_mul_idem Q a i⟩

/-- Composition of diagrams. -/
theorem mul_mem {l j i : Seq ν} {d e : ℤ} {x y : KLRAlgebra Q ν} (hx : x ∈ sequencePart c Q l j d)
    (hy : y ∈ sequencePart c Q j i e) : x * y ∈ sequencePart c Q l i (d + e) := by
  rw [mem_iff] at hx hy ⊢
  refine ⟨mul_mem_grading c Q ν hx.1 hy.1, ?_⟩
  have h₁ : idem Q l * x = x := by
    rw [← hx.2, ← mul_assoc, ← mul_assoc, idem_mul_idem]
  have h₂ : y * idem Q i = y := by
    rw [← hy.2, mul_assoc, idem_mul_idem]
  rw [← mul_assoc, h₁, mul_assoc, h₂]

/-- Diagrams whose sequences do not match compose to zero. -/
theorem mul_eq_zero {l j j' i : Seq ν} (h : j ≠ j') {d e : ℤ} {x y : KLRAlgebra Q ν}
    (hx : x ∈ sequencePart c Q l j d) (hy : y ∈ sequencePart c Q j' i e) : x * y = 0 := by
  rw [mem_iff] at hx hy
  rw [← hx.2, ← hy.2, mul_assoc, ← mul_assoc (idem Q j), ← mul_assoc (idem Q j),
    idem_mul_idem_of_ne Q h, zero_mul, zero_mul, mul_zero]

/-- The ring is the direct sum of its parts. -/
theorem existsUnique_sum [Fintype (Seq ν)] {d : ℤ} {x : KLRAlgebra Q ν}
    (hx : x ∈ grading c Q ν d) : ∃! y : Seq ν → Seq ν → KLRAlgebra Q ν,
      (∀ j i, y j i ∈ sequencePart c Q j i d) ∧ ∑ j, ∑ i, y j i = x := by
  refine ⟨fun j i => idem Q j * x * idem Q i, ⟨fun j i => ⟨x, hx, rfl⟩, ?_⟩, ?_⟩
  · simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_idem, one_mul, mul_one]
  · rintro y ⟨hy, rfl⟩
    funext j i
    simp only [mem_iff] at hy
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_eq_single i, (hy j i).2]
    · intro i' _ h
      rw [← (hy j i').2, mul_assoc, mul_assoc _ (idem Q i'), idem_mul_idem_of_ne Q h, mul_zero,
        mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro j' _ h
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [← (hy j' i').2, ← mul_assoc, ← mul_assoc, idem_mul_idem_of_ne Q h.symm, zero_mul,
        zero_mul, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The elements of the projective module `P_i` of degree `d` with `j` at the top. -/
theorem mem_iff_stdProjective [Fact (IsHomogeneous c Q)] (j i : Seq ν) (d : ℤ)
    (x : KLRAlgebra Q ν) : x ∈ sequencePart c Q j i d ↔
      ∃ y : stdProjective c Q i, y ∈ (stdProjective c Q i).deg d ∧ idem Q j • y = y ∧ y.1 = x := by
  rw [mem_iff]
  constructor
  · rintro ⟨hd, hx⟩
    have h₁ : x * idem Q i = x := by rw [← hx, mul_assoc, idem_mul_idem]
    exact ⟨⟨x, h₁⟩, hd, Subtype.ext (by
      show idem Q j * x = x
      rw [← hx, ← mul_assoc, ← mul_assoc, idem_mul_idem]), rfl⟩
  · rintro ⟨⟨y, hy⟩, hd, hj, rfl⟩
    refine ⟨hd, ?_⟩
    have h₁ : y * idem Q i = y := hy
    have h₂ : idem Q j * y = y := congrArg Subtype.val hj
    rw [h₂, h₁]

/-- For two strands of different colours the idempotent of a sequence lies in no other part. -/
theorem idem_notMem (j i : Seq (({0} : Multiset (Fin 2)) + {1})) (h : j ≠ i) (d : ℤ) :
    idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i ∉
      sequencePart (graphForm (⊥ : SimpleGraph (Fin 2))) (graphDatum (k := ℚ) ⊥) j i d := by
  rw [mem_iff]
  rintro ⟨-, hx⟩
  rw [idem_mul_idem_of_ne _ h, zero_mul] at hx
  exact idem_ne_zero_of_nodup (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2)))
    (by decide : (({0} : Multiset (Fin 2)) + {1}).Nodup)
    (fun a b hab => by simp [graphDatum, hab]) i hx.symm

end Published3.KLR.sequencePart.Sanity
