import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TopStratum

/-!
# The top degree of a product in a quantum torus

For a function `f` additive on exponents, the part of greatest `f`-degree of a product is the
product of those of the factors, which is not zero as there are no zero divisors. So a bound on
the degree of a product bounds each factor by the degrees reached by the others.

## Main results

* `Canon.QuantumSeed.exists_top`
* `Canon.QuantumSeed.mem_span_le_of_mul_mem`
* `Canon.QuantumSeed.mem_span_le_of_mul_mem_left`
-/

namespace Canon.QuantumSeed

open Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S : QuantumSeed v F ex} {f : (ι → ℤ) →+ ℤ}

/-- A non-zero element of the torus has a non-zero part of greatest degree. -/
theorem exists_top {x : F} (hx : x ∈ S.laurentTorus) (h0 : x ≠ 0) :
    ∃ (a : ℤ) (x₀ : F), x₀ ≠ 0 ∧ x₀ ∈ span k (S.M '' {α | f α = a}) ∧
      x - x₀ ∈ span k (S.M '' {α | f α < a}) := by
  classical
  obtain ⟨u, hu⟩ := S.exists_finset_mem_span f hx
  clear hx
  induction u using Finset.induction_on_max generalizing x with
  | empty => simp at hu; exact absurd hu h0
  | insert a u hlt ih =>
    obtain ⟨y, hy, z, hz, rfl⟩ := exists_add_of_mem_span {α | f α = a} hu
    rcases eq_or_ne y 0 with rfl | hy0
    · refine ih h0 ?_
      rw [zero_add]
      refine span_image_mono ?_ hz
      rintro α ⟨hα, hne⟩
      exact (Finset.mem_insert.1 hα).resolve_left hne
    · refine ⟨a, y, hy0, span_image_mono Set.inter_subset_right hy, ?_⟩
      rw [add_sub_cancel_left]
      refine span_image_mono ?_ hz
      rintro α ⟨hα, hne⟩
      exact hlt _ ((Finset.mem_insert.1 hα).resolve_left hne)

/-- A product whose top parts are not zero reaches the sum of their degrees. -/
theorem add_le_of_mul_mem {x x₀ y y₀ : F} {a b c : ℤ} (hx₀ : x₀ ≠ 0)
    (hxa : x₀ ∈ span k (S.M '' {α | f α = a})) (hx : x - x₀ ∈ span k (S.M '' {α | f α < a}))
    (hy₀ : y₀ ≠ 0) (hyb : y₀ ∈ span k (S.M '' {α | f α = b}))
    (hy : y - y₀ ∈ span k (S.M '' {α | f α < b}))
    (hxy : x * y ∈ span k (S.M '' {α | f α ≤ c})) : a + b ≤ c := by
  by_contra hlt
  refine mul_ne_zero hx₀ hy₀ (S.eq_zero_of_mem_span_of_mem_span
    (A := {α | f α = a + b}) (B := {α | f α < a + b}) ?_ ?_ ?_)
  · exact Set.disjoint_left.2 fun α (h : f α = a + b) (h' : f α < a + b) => h'.ne h
  · refine mul_mem_span_image ?_ hxa hyb
    intro α (hα : f α = a) β (hβ : f β = b)
    simp only [Set.mem_ofPred_eq, map_add, hα, hβ]
  · rw [← sub_sub_cancel (x * y) (x₀ * y₀)]
    refine sub_mem (span_image_mono (fun α (h : f α ≤ c) => ?_) hxy) ?_
    · exact h.trans_lt (not_le.1 hlt)
    · exact mul_sub_mul_mem hx (span_image_mono (fun α (h : f α = a) => (h.le : f α ≤ a)) hxa) hy
        (span_image_mono (fun α (h : f α = b) => (h.le : f α ≤ b)) hyb)

/-- If a product lies in degrees at most `a + b` and its second factor is not below degree `b`,
the first factor lies in degrees at most `a`. -/
theorem mem_span_le_of_mul_mem {x y : F} {a b : ℤ} (hx : x ∈ S.laurentTorus)
    (hy : y ∈ S.laurentTorus) (hyb : y ∉ span k (S.M '' {α | f α < b}))
    (hxy : x * y ∈ span k (S.M '' {α | f α ≤ a + b})) : x ∈ span k (S.M '' {α | f α ≤ a}) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  obtain ⟨a', x₀, hx₀, hxa, hxl⟩ := exists_top (f := f) hx hx0
  obtain ⟨b', y₀, hy₀, hyb', hyl⟩ :=
    exists_top (f := f) hy fun h => hyb (h ▸ zero_mem _)
  have hbb : b ≤ b' := not_lt.1 fun hlt => hyb <| by
    rw [← sub_add_cancel y y₀]
    exact add_mem (span_image_mono (fun α (h : f α < b') => h.trans hlt) hyl)
      (span_image_mono (fun α (h : f α = b') => h.trans_lt hlt) hyb')
  have := add_le_of_mul_mem hx₀ hxa hxl hy₀ hyb' hyl hxy
  rw [← sub_add_cancel x x₀]
  exact add_mem (span_image_mono (fun α (h : f α < a') => (by omega : f α ≤ a)) hxl)
    (span_image_mono (fun α (h : f α = a') => (by omega : f α ≤ a)) hxa)

/-- If a product lies in degrees at most `a + b` and its first factor is not below degree `a`,
the second factor lies in degrees at most `b`. -/
theorem mem_span_le_of_mul_mem_left {x y : F} {a b : ℤ} (hx : x ∈ S.laurentTorus)
    (hy : y ∈ S.laurentTorus) (hxa : x ∉ span k (S.M '' {α | f α < a}))
    (hxy : x * y ∈ span k (S.M '' {α | f α ≤ a + b})) : y ∈ span k (S.M '' {α | f α ≤ b}) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact zero_mem _
  obtain ⟨b', y₀, hy₀, hyb', hyl⟩ := exists_top (f := f) hy hy0
  obtain ⟨a', x₀, hx₀, hxa', hxl⟩ :=
    exists_top (f := f) hx fun h => hxa (h ▸ zero_mem _)
  have haa : a ≤ a' := not_lt.1 fun hlt => hxa <| by
    rw [← sub_add_cancel x x₀]
    exact add_mem (span_image_mono (fun α (h : f α < a') => h.trans hlt) hxl)
      (span_image_mono (fun α (h : f α = a') => h.trans_lt hlt) hxa')
  have := add_le_of_mul_mem hx₀ hxa' hxl hy₀ hyb' hyl hxy
  rw [← sub_add_cancel y y₀]
  exact add_mem (span_image_mono (fun α (h : f α < b') => (by omega : f α ≤ b)) hyl)
    (span_image_mono (fun α (h : f α = b') => (by omega : f α ≤ b)) hyb')

/-- An element with a term of degree at least `b` is not below degree `b`. -/
theorem notMem_span_lt {y : F} {b : ℤ} {β : ι → ℤ} {c : k} (hc : c ≠ 0) (hβ : b ≤ f β)
    (hy : y - c • S.M β ∈ span k (S.M '' {α | α ≠ β})) :
    y ∉ span k (S.M '' {α | f α < b}) := fun hlt => by
  refine (fun h => hc (linearIndependent_iff'.1 S.linearIndependent_M {β} (fun _ => c)
    (by simpa using h) β (Finset.mem_singleton_self β))) (S.eq_zero_of_mem_span_of_mem_span
    (A := {β}) (B := {α | α ≠ β}) (Set.disjoint_left.2 fun α (h : α = β) (h' : α ≠ β) => h' h)
    (smul_mem _ _ (M_mem_span_image rfl)) ?_)
  rw [← sub_sub_cancel y (c • S.M β)]
  exact sub_mem (span_image_mono (fun α (h : f α < b) => fun e => by subst e; omega) hlt) hy

end Canon.QuantumSeed
