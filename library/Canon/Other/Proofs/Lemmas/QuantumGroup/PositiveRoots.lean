import Canon.Other.Proofs.QuantumGroup.WeylGroup
import Mathlib.Tactic.FinCases

/-!
# Positive roots in small rank

A criterion for the set of positive roots and its use in types `A₁`, `A₂` and `B₂`.
-/

namespace Canon.CartanDatum

open Finsupp

variable {I : Type*}

/-- A set of non-negative vectors that contains the simple roots, is stable up to sign under the
simple reflections and lies in the orbits of the simple roots is the set of positive roots. -/
lemma positiveRoots_eq (D : CartanDatum I) (S : Set (I →₀ ℤ)) (hpos : ∀ x ∈ S, 0 ≤ x)
    (hsimple : ∀ i, single i 1 ∈ S)
    (hstable : ∀ i, ∀ x ∈ S, D.simpleReflection i x ∈ S ∨ -D.simpleReflection i x ∈ S)
    (horbit : ∀ x ∈ S, ∃ w i, D.wordProd w (single i 1) = x) : D.positiveRoots = S := by
  have hgen : ∀ i, ∀ x, (x ∈ S ∨ -x ∈ S) →
      D.simpleReflection i x ∈ S ∨ -D.simpleReflection i x ∈ S := by
    rintro i x (h | h)
    · exact hstable i x h
    · have := hstable i (-x) h
      rw [map_neg, neg_neg] at this
      exact this.symm
  have hword : ∀ w : List I, D.wordProd w ∈ D.weylGroup := fun w =>
    list_prod_mem fun g hg => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
      exact Subgroup.subset_closure ⟨i, rfl⟩
  have key : ∀ g ∈ D.weylGroup, ∀ y, (y ∈ S ∨ -y ∈ S) → g y ∈ S ∨ -g y ∈ S := by
    intro g hg
    induction hg using Subgroup.closure_induction'' with
    | mem s hs => obtain ⟨j, rfl⟩ := hs; exact hgen j
    | inv_mem s hs =>
      obtain ⟨j, rfl⟩ := hs
      intro y hy
      have e : (D.simpleReflection j)⁻¹ y = D.simpleReflection j y := by
        change (D.simpleReflection j).symm y = _
        rfl
      rw [e]
      exact hgen j y hy
    | one => exact fun y hy => hy
    | mul a b _ _ ha hb => exact fun y hy => ha _ (hb y hy)
  ext x
  constructor
  · rintro ⟨⟨g, hg, i, rfl⟩, hx⟩
    rcases key g hg _ (Or.inl (hsimple i)) with h | h
    · exact h
    · have h0 : g (single i 1) = 0 := le_antisymm (neg_nonneg.1 (hpos _ h)) hx
      rw [h0, neg_zero] at h
      rwa [h0]
  · intro hx
    obtain ⟨w, i, rfl⟩ := horbit x hx
    exact ⟨⟨_, hword w, i, rfl⟩, hpos _ hx⟩

lemma simpleReflection_single [DecidableEq I] (D : CartanDatum I) (i j : I) (n : ℤ) :
    D.simpleReflection i (single j n) = single j n - single i (n * D.a i j) := by
  simp [simpleReflection, RootDatum.reflection_apply, rootLattice,
    linearCombination_single]

/-- The Cartan datum of type `B₂`, with long root `α₀` and short root `α₁`. -/
def typeB2 : CartanDatum (Fin 2) where
  a := ![![2, -1], ![-2, 2]]
  d := ![2, 1]
  d_pos i := by fin_cases i <;> simp
  a_self i := by fin_cases i <;> simp
  a_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  symmetrizable i j := by fin_cases i <;> fin_cases j <;> simp

lemma positiveRoots_A1 : (typeA 1).positiveRoots = {single 0 1} := by
  refine positiveRoots_eq _ _ (by simp) (fun i => by fin_cases i; simp) ?_ ?_
  · intro i x hx
    fin_cases i
    subst x
    right
    simp [simpleReflection_single, a_self]
    rw [← single_sub]
    rfl
  · rintro x rfl
    exact ⟨[], 0, rfl⟩

lemma positiveRoots_A2 :
    (typeA 2).positiveRoots = {single 0 1, single 1 1, single 0 1 + single 1 1} := by
  refine positiveRoots_eq _ _ ?_ (fun i => by fin_cases i <;> simp) ?_ ?_
  · intro x hx k
    rcases hx with rfl | rfl | rfl <;> fin_cases k <;> simp
  · intro i x hx
    rcases hx with rfl | rfl | rfl <;> fin_cases i <;>
      simp [map_add, simpleReflection_single, typeA, CartanMatrix.A, Finsupp.ext_iff,
        Fin.forall_fin_two]
  · rintro x (rfl | rfl | rfl)
    · exact ⟨[], 0, rfl⟩
    · exact ⟨[], 1, rfl⟩
    · refine ⟨[0], 1, ?_⟩
      simp [wordProd, simpleReflection_single, typeA, CartanMatrix.A,
        Finsupp.ext_iff, Fin.forall_fin_two]

lemma positiveRoots_B2 :
    typeB2.positiveRoots =
      {single 0 1, single 1 1, single 0 1 + single 1 1, single 0 1 + (2 : ℤ) • single 1 1} := by
  refine positiveRoots_eq _ _ ?_ (fun i => by fin_cases i <;> simp) ?_ ?_
  · intro x hx k
    rcases hx with rfl | rfl | rfl | rfl <;> fin_cases k <;> simp
  · intro i x hx
    rcases hx with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [map_add, simpleReflection_single, typeB2, Finsupp.ext_iff, Fin.forall_fin_two]
  · rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨[], 0, rfl⟩
    · exact ⟨[], 1, rfl⟩
    · refine ⟨[0], 1, ?_⟩
      simp [wordProd, simpleReflection_single, typeB2, Finsupp.ext_iff,
        Fin.forall_fin_two]
    · refine ⟨[1], 0, ?_⟩
      simp [wordProd, simpleReflection_single, typeB2]

end Canon.CartanDatum
