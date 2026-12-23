import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Contraction of products of counits along a graph

For a commutative algebra with a counit `ε` and finite families `a`, `b` with
`∑ i, ε (x * a i) • b i = x`, an edge joining two different vertices merges their values and a loop
multiplies by the handle element `∑ i, a i * b i`. Hence the contraction along all edges of a
finite graph is a product over the parts of the graph, each contributing the power of the handle
element given by its first Betti number.

## Main results

* `exists_sum_prod_counit_eq`: the contraction along all edges.
-/

open Finset

namespace Canon.TQFT.StateSum

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A] {ε : A →ₗ[k] k}
  {I : Type*} [Fintype I] {a b : I → A}

/-- An edge between two values multiplies them. -/
theorem sum_counit_mul_counit (hab : ∀ x, ∑ i, ε (x * a i) • b i = x) (x y : A) :
    ∑ i, ε (x * a i) * ε (y * b i) = ε (x * y) := by
  conv_rhs => rw [mul_comm, ← hab x, mul_sum, map_sum]
  simp [smul_eq_mul]

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The retraction of the vertices onto those different from `q`, sending `q` to `p`. -/
def mergeVertex {p q : K} (hpq : p ≠ q) (x : K) : {x : K // x ≠ q} :=
  if h : x = q then ⟨p, hpq⟩ else ⟨x, h⟩

omit [Fintype K] in
/-- The merged vertex goes to the one it is merged with. -/
theorem mergeVertex_self {p q : K} (hpq : p ≠ q) : mergeVertex hpq q = ⟨p, hpq⟩ :=
  dif_pos rfl

omit [Fintype K] in
/-- The other vertices stay. -/
theorem mergeVertex_of_ne {p q x : K} (hpq : p ≠ q) (h : x ≠ q) : mergeVertex hpq x = ⟨x, h⟩ :=
  dif_neg h

/-- The fibre product of a merge. -/
theorem prod_mergeVertex {p q : K} (hpq : p ≠ q) (w : K → A) (y : {x : K // x ≠ q}) :
    ∏ x with mergeVertex hpq x = y, w x = (if y.1 = p then w q else 1) * w y := by
  rw [prod_filter, Fintype.prod_eq_mul_prod_subtype_ne _ q, mergeVertex_self]
  congr 1
  · simp [Subtype.ext_iff, eq_comm]
  · rw [Fintype.prod_eq_single y fun x hx ↦ ?_]
    · rw [mergeVertex_of_ne hpq y.2, if_pos rfl]
    · rw [mergeVertex_of_ne hpq x.2, if_neg hx]

/-- An edge between two different vertices merges them. -/
theorem sum_prod_counit_merge (hab : ∀ x, ∑ i, ε (x * a i) • b i = x) {p q : K} (hpq : p ≠ q)
    (w : K → A) :
    ∑ i, ∏ x, ε (w x * (if p = x then a i else 1) * if q = x then b i else 1) =
      ∏ y : {x : K // x ≠ q}, ε (∏ x with mergeVertex hpq x = y, w x) := by
  simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (fun x ↦ ε (w x * _ * _)) q,
    if_neg hpq, if_pos, mul_one, prod_mergeVertex]
  have hne (y : {x : K // x ≠ q}) : q ≠ y.1 := y.2.symm
  simp_rw [if_neg (hne _), mul_one]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ (⟨p, hpq⟩ : {x : K // x ≠ q})]
  simp_rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun y : {x : K // x ≠ q} ↦ ε (w y * if p = y.1 then a _ else 1)) ⟨p, hpq⟩]
  have hp (z : {y : {x : K // x ≠ q} // y ≠ ⟨p, hpq⟩}) : z.1.1 ≠ p :=
    fun h ↦ z.2 (Subtype.ext h)
  simp_rw [if_pos, if_neg (hp _), if_neg (hp _).symm, mul_one, one_mul, ← mul_assoc]
  rw [← sum_mul, mul_comm (w q), ← sum_counit_mul_counit hab (w p) (w q)]
  simp_rw [mul_comm (ε (w q * _))]

/-- A loop at a vertex multiplies it by the handle element. -/
theorem sum_prod_counit_loop (p : K) (w : K → A) :
    ∑ i, ∏ x, ε (w x * (if p = x then a i else 1) * if p = x then b i else 1) =
      ∏ x, ε (w x * if p = x then ∑ i, a i * b i else 1) := by
  simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (fun x ↦ ε (w x * _ * _)) p,
    Fintype.prod_eq_mul_prod_subtype_ne (fun x ↦ ε (w x * if p = x then _ else 1)) p]
  have hne (y : {x : K // x ≠ p}) : p ≠ y.1 := y.2.symm
  simp_rw [if_pos, if_neg (hne _), mul_one, ← sum_mul, mul_sum, map_sum, mul_assoc]

section

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The contraction along edges numbered by `Fin m`. -/
private theorem exists_sum_prod_counit_eq_fin (hab : ∀ x, ∑ i, ε (x * a i) • b i = x) {m : ℕ}
    {α β : Fin m → K} {π : K → Q} (hs : Function.Surjective π) (he : ∀ s, π (α s) = π (β s))
    (hP : ∀ P : K → Prop, (∀ s, P (α s) ↔ P (β s)) → ∀ ⦃x y⦄, π x = π y → P x → P y)
    (v : K → A) :
    ∃ n : Q → ℕ, (∀ q, n q + #{x | π x = q} = #{s | π (α s) = q} + 1) ∧
      ∑ j : Fin m → I, ∏ x, ε (v x * (∏ s with α s = x, a (j s)) *
          ∏ s with β s = x, b (j s)) =
        ∏ q, ε ((∑ i, a i * b i) ^ n q * ∏ x with π x = q, v x) := by
  induction m generalizing K with
  | zero =>
    have hinj : Function.Injective π := fun x y h ↦
      (hP (· = x) (fun s ↦ s.elim0) h rfl).symm
    refine ⟨0, fun q ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hs q
      simp [hinj.eq_iff, filter_eq']
    · refine (Eq.trans ?_ (Function.Bijective.prod_comp ⟨hinj, hs⟩ _)).trans rfl
      simp [hinj.eq_iff, filter_eq']
  | succ m ih =>
    classical
    have hsplit (j : Fin (m + 1) → I) (c : I → A) (γ : Fin (m + 1) → K) (x : K) :
        ∏ s with γ s = x, c (j s) =
          (if γ 0 = x then c (j 0) else 1) * ∏ s with γ (Fin.succ s) = x, c (j s.succ) := by
      rw [prod_filter, Fin.prod_univ_succ, prod_filter]
    by_cases hpq : α 0 = β 0
    · obtain ⟨n, hn, h⟩ := ih (α := α ∘ Fin.succ) (β := β ∘ Fin.succ) hs (fun s ↦ he _)
        (fun P hP' ↦ hP P fun s ↦ Fin.cases (by rw [hpq]) hP' s)
        (fun x ↦ v x * if α 0 = x then ∑ i, a i * b i else 1)
      refine ⟨fun q ↦ n q + if π (α 0) = q then 1 else 0, fun q ↦ ?_, ?_⟩
      · have := hn q
        simp only [Function.comp_apply, card_filter, Fin.sum_univ_succ] at this ⊢
        omega
      · rw [← (Fin.consEquiv fun _ ↦ I).sum_comp, Fintype.sum_prod_type, sum_comm]
        refine (sum_congr rfl fun j _ ↦ ?_).trans (h.trans (prod_congr rfl fun q _ ↦ ?_))
        · simp_rw [Fin.consEquiv_apply, hsplit, ← hpq, Fin.cons_zero, Fin.cons_succ]
          refine Eq.trans ?_ ((sum_prod_counit_loop (ε := ε) (a := a) (b := b) (α 0)
            (fun x ↦ v x *
            (∏ s with α (Fin.succ s) = x, a (j s)) *
              ∏ s with β (Fin.succ s) = x, b (j s))).trans ?_)
          · exact sum_congr rfl fun i _ ↦ prod_congr rfl fun x _ ↦ by congr 1; ac_rfl
          · exact prod_congr rfl fun x _ ↦ by simp only [Function.comp_apply]; congr 1; ac_rfl
        · congr 1
          rw [prod_mul_distrib, prod_ite_eq, pow_add, pow_ite, pow_one, pow_zero]
          simp only [mem_filter, mem_univ, true_and]
          ring
    · set φ := mergeVertex hpq
      have hφ (x : K) : π (φ x).1 = π x := by
        rcases eq_or_ne x (β 0) with rfl | hx
        · rw [show φ (β 0) = _ from mergeVertex_self hpq, he]
        · rw [show φ x = _ from mergeVertex_of_ne hpq hx]
      obtain ⟨n, hn, h⟩ := ih (α := φ ∘ α ∘ Fin.succ) (β := φ ∘ β ∘ Fin.succ)
        (π := fun y : {x : K // x ≠ β 0} ↦ π y.1) (fun q ↦
          ⟨φ (hs q).choose, (hφ _).trans (hs q).choose_spec⟩) (fun s ↦ by
              simp only [Function.comp_apply, hφ, he])
        (fun P hP' y z hyz hy ↦ by
          have := hP (P ∘ φ) (Fin.cases (by
            rw [Function.comp_apply, Function.comp_apply, show φ (β 0) = _
                from mergeVertex_self hpq,
              show φ (α 0) = _ from mergeVertex_of_ne hpq hpq]) hP') hyz
          simp only [Function.comp_apply, show φ y.1 = y from mergeVertex_of_ne hpq y.2,
            show φ z.1 = z from mergeVertex_of_ne hpq z.2] at this
          exact this hy)
        (fun y ↦ ∏ x with φ x = y, v x)
      refine ⟨n, fun q ↦ ?_, ?_⟩
      · have := hn q
        simp only [Function.comp_apply, hφ, card_filter, Fin.sum_univ_succ,
          Fintype.sum_eq_add_sum_subtype_ne _ (β 0), he] at this ⊢
        omega
      · rw [← (Fin.consEquiv fun _ ↦ I).sum_comp, Fintype.sum_prod_type, sum_comm]
        refine (sum_congr rfl fun j _ ↦ ?_).trans (h.trans (prod_congr rfl fun q _ ↦ ?_))
        · simp_rw [Fin.consEquiv_apply, hsplit, Fin.cons_zero, Fin.cons_succ]
          refine Eq.trans ?_ ((sum_prod_counit_merge hab hpq (fun x ↦ v x *
            (∏ s with α (Fin.succ s) = x, a (j s)) *
              ∏ s with β (Fin.succ s) = x, b (j s))).trans ?_)
          · exact sum_congr rfl fun i _ ↦ prod_congr rfl fun x _ ↦ by congr 1; ac_rfl
          · refine prod_congr rfl fun y _ ↦ ?_
            simp only [prod_mul_distrib, prod_fiberwise_eq_prod_filter, mem_filter, mem_univ,
              true_and, Function.comp_apply]
            rfl
        · rw [prod_fiberwise_eq_prod_filter]
          simp [hφ]

/-- The contraction along all edges of a finite graph with ends `α`, `β`: one counit for each part
`q`, of the product of the values in it times the handle element to the power of the number of
edges less the number of vertices plus one. -/
theorem exists_sum_prod_counit_eq (hab : ∀ x, ∑ i, ε (x * a i) • b i = x) {σ : Type*} [Fintype σ]
    [DecidableEq σ] {α β : σ → K} {π : K → Q} (hs : Function.Surjective π)
    (he : ∀ s, π (α s) = π (β s))
    (hP : ∀ P : K → Prop, (∀ s, P (α s) ↔ P (β s)) → ∀ ⦃x y⦄, π x = π y → P x → P y)
    (v : K → A) :
    ∃ n : Q → ℕ, (∀ q, n q + #{x | π x = q} = #{s | π (α s) = q} + 1) ∧
      ∑ j : σ → I, ∏ x, ε (v x * (∏ s with α s = x, a (j s)) * ∏ s with β s = x, b (j s)) =
        ∏ q, ε ((∑ i, a i * b i) ^ n q * ∏ x with π x = q, v x) := by
  set e := Fintype.equivFin σ
  obtain ⟨n, hn, h⟩ := exists_sum_prod_counit_eq_fin hab (α := α ∘ e.symm) (β := β ∘ e.symm) hs
    (fun s ↦ he _) (fun P hP' ↦ hP P fun s ↦ by simpa using hP' (e s)) v
  refine ⟨n, fun q ↦ ?_, ?_⟩
  · rw [hn, card_filter, card_filter, ← e.sum_comp]
    simp
  · rw [← h, ← (e.arrowCongr (Equiv.refl I)).sum_comp]
    refine sum_congr rfl fun j _ ↦ prod_congr rfl fun x _ ↦ ?_
    simp only [prod_filter, ← e.prod_comp, Function.comp_apply, Equiv.symm_apply_apply,
      Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq]

end

end Canon.TQFT.StateSum
