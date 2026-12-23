import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Laurent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TopDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Separating the degrees of the factors of a product

In a quantum torus the degree of a product for a function additive on exponents is the sum of
those of its factors. So a bound on the degree of a product by the sum of lower bounds for the
factors bounds each factor. When this holds for every positive weighting of several such functions,
it holds for each function.

## Main results

* `Canon.QuantumSeed.mem_span_le_of_prod_mem`
* `Canon.QuantumSeed.mem_span_forall_le`
-/

namespace Canon.QuantumSeed

open Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S : QuantumSeed v F ex} {f : (ι → ℤ) →+ ℤ}

/-- A product of factors not below given degrees is not below their sum. -/
theorem mul_notMem_span_lt {x y : F} {a b : ℤ} (hx : x ∈ S.laurentTorus)
    (hy : y ∈ S.laurentTorus) (hxa : x ∉ span k (S.M '' {α | f α < a}))
    (hyb : y ∉ span k (S.M '' {α | f α < b})) :
    x * y ∉ span k (S.M '' {α | f α < a + b}) := fun hxy => by
  have hle : span k (S.M '' {α | f α < a + b}) ≤ span k (S.M '' {α | f α ≤ (a - 1) + b}) :=
    span_image_mono fun α (h : f α < a + b) => (by omega : f α ≤ (a - 1) + b)
  have := mem_span_le_of_mul_mem hx hy hyb (hle hxy)
  exact hxa (span_image_mono (fun α (h : f α ≤ a - 1) => (by omega : f α < a)) this)

/-- **Factors of a bounded product.** If a product lies in degrees at most the sum of degrees
below which none of its factors lies, each factor lies in degrees at most its own. -/
theorem mem_span_le_of_prod_mem : ∀ {l : List (F × ℤ)},
    (∀ p ∈ l, p.1 ∈ S.laurentTorus ∧ p.1 ∉ span k (S.M '' {α | f α < p.2})) →
    (l.map Prod.fst).prod ∈ span k (S.M '' {α | f α ≤ (l.map Prod.snd).sum}) →
    ∀ p ∈ l, p.1 ∈ span k (S.M '' {α | f α ≤ p.2})
  | [], _, _ => by simp
  | p :: l, h, hp => by
    obtain ⟨hpt, hpn⟩ := h p List.mem_cons_self
    have hl := fun q hq => h q (List.mem_cons_of_mem p hq)
    have aux : ∀ l : List (F × ℤ),
        (∀ q ∈ l, q.1 ∈ S.laurentTorus ∧ q.1 ∉ span k (S.M '' {α | f α < q.2})) →
        (l.map Prod.fst).prod ∈ S.laurentTorus ∧
          (l.map Prod.fst).prod ∉ span k (S.M '' {α | f α < (l.map Prod.snd).sum}) := fun l h => by
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.sum_nil, ← S.M_zero]
        refine ⟨S.M_mem_laurentTorus 0, notMem_span_lt (c := 1) (β := 0) ?_ (by simp) (by simp)⟩
        have : Nontrivial k := RingHom.domain_nontrivial (algebraMap k F)
        exact one_ne_zero
      | cons q l ih =>
        obtain ⟨hqt, hqn⟩ := h q List.mem_cons_self
        obtain ⟨ht, hn⟩ := ih fun r hr => h r (List.mem_cons_of_mem q hr)
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        refine ⟨?_, mul_notMem_span_lt hqt ht hqn hn⟩
        have := mul_mem_span_image (S := S) (s := Set.univ) (t := Set.univ) (u := Set.univ)
          (fun _ _ _ _ => trivial) (by rw [Set.image_univ]; exact hqt)
          (by rw [Set.image_univ]; exact ht)
        rw [Set.image_univ] at this
        exact this
    obtain ⟨ht, hn⟩ := aux l hl
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hp
    have h₁ := mem_span_le_of_mul_mem hpt ht hn hp
    have h₂ := mem_span_le_of_mul_mem_left hpt ht hpn hp
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [h₁, mem_span_le_of_prod_mem hl h₂ q hq]

/-- An element in the span of each of a family of sets of exponents lies in that of their
intersection. -/
theorem mem_span_iInter {J : Type*} [Nonempty J] {T : J → Set (ι → ℤ)} {x : F}
    (h : ∀ j, x ∈ span k (S.M '' T j)) : x ∈ span k (S.M '' ⋂ j, T j) := by
  obtain ⟨d, -, hd⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination k).1 (h (Classical.arbitrary J))
  refine (Finsupp.mem_span_image_iff_linearCombination k).2
    ⟨d, (Finsupp.mem_supported k d).2 fun α hα => Set.mem_iInter.2 fun j => ?_, hd⟩
  obtain ⟨e, he, hex⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 (h j)
  exact (Finsupp.mem_supported k e).1 he (S.linearIndependent_M (hex.trans hd.symm) ▸ hα)

variable {J : Type*} [Fintype J] (φ : J → (ι → ℤ) →+ ℤ)

/-- **Separation.** A bound for every positive weighting is a bound for each function. -/
theorem mem_span_forall_le {x : F} {h : ι → ℤ}
    (hw : ∀ w : J → ℕ, (∀ j, 1 ≤ w j) →
      x ∈ span k (S.M '' {α | ∑ j, (w j : ℤ) * φ j α ≤ ∑ j, (w j : ℤ) * φ j h})) :
    x ∈ span k (S.M '' {α | ∀ j, φ j α ≤ φ j h}) := by
  classical
  have : Nonempty {w : J → ℕ // ∀ j, 1 ≤ w j} := ⟨⟨1, fun _ => le_rfl⟩⟩
  refine span_image_mono ?_
    (mem_span_iInter (J := {w : J → ℕ // ∀ j, 1 ≤ w j}) fun w => hw w.1 w.2)
  intro α hα j
  by_contra hlt
  set b := ∑ i ∈ Finset.univ.erase j, (φ i α - φ i h) with hb
  have key := Set.mem_iInter.1 hα ⟨Function.update 1 j (b.natAbs + 1), fun i => by
    rcases eq_or_ne i j with rfl | hi <;> simp [*]⟩
  rw [Set.mem_ofPred_eq, ← sub_nonpos, ← Finset.sum_sub_distrib] at key
  simp only [← mul_sub] at key
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Pi.one_apply, Nat.cast_one, one_mul],
    ← hb] at key
  push_cast at key
  nlinarith [neg_abs_le b, mul_le_mul_of_nonneg_left
    (show (1 : ℤ) ≤ φ j α - φ j h by omega) (abs_nonneg b)]

end Canon.QuantumSeed
