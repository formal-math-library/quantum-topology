/-
Tests for the symmetric products of the projective line.
-/
import Canon.Lemmas.HeegaardFloer.DivisorLift
import Canon.Published3.LinearAlgebra.SymProjectiveLine

/-!
# The symmetric products of the projective line, tested

The image of a tuple may be computed from any vectors on its lines; for one and two points it is
written out.  The roots of the polynomial are the finite points of the tuple, and its values at
`0, …, d` are the library's vector of the tuple.
-/

namespace Published3.SymProjectiveLineSanity

open Polynomial HeegaardFloer LinearFormProduct
open scoped LinearAlgebra.Projectivization

variable {k : Type*} [Field k] [IsAlgClosed k] {d : ℕ}

/-- Any vectors on the lines may be taken: the tuple of the points `[a i : b i]` goes to the class
of the product of the polynomials `a i + b i X`. -/
theorem symProjectiveLineEquiv_tuple (v : Fin d → {v : k × k // v ≠ 0}) :
    ∃ (q : degreeLT k (d + 1)) (hq : q ≠ 0), (q : k[X]) = ∏ i, (C (v i).1.1 + C (v i).1.2 * X) ∧
      symProjectiveLineEquiv k d (tuple v) = .mk k q hq :=
  toForm_tuple v

/-- One point: `[a : b]` goes to the class of `a + b X`. -/
theorem symProjectiveLineEquiv_one (v : {v : k × k // v ≠ 0}) :
    ∃ (q : degreeLT k 2) (hq : q ≠ 0), (q : k[X]) = C v.1.1 + C v.1.2 * X ∧
      symProjectiveLineEquiv k 1 (tuple fun _ => v) = .mk k q hq := by
  obtain ⟨q, hq, h, h'⟩ := symProjectiveLineEquiv_tuple fun _ : Fin 1 => v
  exact ⟨q, hq, by simpa using h, h'⟩

/-- Two points: the coordinates of the tuple of `[a : b]` and `[c : e]` are `ac`, `ae + bc` and
`be`. -/
theorem symProjectiveLineEquiv_two (v w : {v : k × k // v ≠ 0}) :
    ∃ (q : degreeLT k 3) (hq : q ≠ 0), (q : k[X]) = C (v.1.1 * w.1.1) +
        C (v.1.1 * w.1.2 + v.1.2 * w.1.1) * X + C (v.1.2 * w.1.2) * X ^ 2 ∧
      symProjectiveLineEquiv k 2 (tuple ![v, w]) = .mk k q hq := by
  obtain ⟨q, hq, h, h'⟩ := symProjectiveLineEquiv_tuple ![v, w]
  refine ⟨q, hq, h.trans ?_, h'⟩
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, C_mul, C_add]
  ring

/-- The roots of the polynomial are the numbers `r` with `[-r : 1]` in the tuple. -/
theorem isRoot_iff {s : Sym (ℙ k (k × k)) d} {q : degreeLT k (d + 1)} {hq : q ≠ 0}
    (h : symProjectiveLineEquiv k d s = .mk k q hq) (r : k) :
    (q : k[X]).IsRoot r ↔ Projectivization.mk' k (finiteVector r) ∈ s := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).1 h
  have ha' : (a : k) • (q : k[X]) = LinearFormProduct.prod s.1 := congrArg Subtype.val ha
  obtain ⟨m, hm⟩ := exists_eq s.1
  have hq' : (q : k[X]) ≠ 0 := fun h => hq (Subtype.ext h)
  rw [← ha', smul_eq_C_mul, roots_C_mul _ a.ne_zero] at hm
  rw [← mem_roots hq', ← Sym.mem_coe, show (s : Multiset (ℙ k (k × k))) = s.1 from rfl, hm,
    Multiset.mem_add, Multiset.mem_map]
  constructor
  · exact fun hr => Or.inl ⟨r, hr, rfl⟩
  · rintro (⟨r', hr', h'⟩ | h')
    · obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).1 h'
      have h1 : b = 1 := by simpa [finiteVector] using congrArg Prod.snd hb
      have h2 : r = r' := by simpa [finiteVector, h1] using congrArg Prod.fst hb
      exact h2 ▸ hr'
    · obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).1
        (Multiset.eq_of_mem_replicate h')
      simpa [infiniteVector, finiteVector] using congrArg Prod.snd hb

/-- The library's vector of a tuple of vectors consists of the values of the polynomial at
`0, …, d`. -/
theorem symProjectiveLineEquiv_eq_tupleVec {d : ℕ} (v : Fin d → {v : ℂ × ℂ // v ≠ 0}) :
    ∃ (q : degreeLT ℂ (d + 1)) (hq : q ≠ 0), symProjectiveLineEquiv ℂ d (tuple v) = .mk ℂ q hq ∧
      ∀ i : Fin (d + 1), (q : ℂ[X]).eval ((i : ℕ) : ℂ) =
        DivisorLift.tupleVec (fun i => (v i).1) i := by
  obtain ⟨q, hq, h, h'⟩ := symProjectiveLineEquiv_tuple v
  refine ⟨q, hq, h', fun i => ?_⟩
  rw [h, eval_prod, DivisorLift.tupleVec]
  exact Finset.prod_congr rfl fun j _ => by
    rw [eval_add, eval_C, eval_mul, eval_C, eval_X, mul_comm]

end Published3.SymProjectiveLineSanity
