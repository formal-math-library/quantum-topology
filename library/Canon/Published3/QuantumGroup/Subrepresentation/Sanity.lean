/-
Tests for subrepresentations of weight representations.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Published3.QuantumGroup.Subrepresentation

/-!
# Tests for `Canon.Published3.QuantumGroup.Subrepresentation`

The zero submodule and the whole module are subrepresentations, and a subrepresentation contains
the weight components of its vectors.  A submodule that is not graded, or not stable under an `F_i`,
is none.
-/

namespace Published3.QuantumGroup.SubrepresentationSanity

universe u

open _root_.QuantumGroup WeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} (M : WeightRep D k q)

/-- The zero submodule is a subrepresentation. -/
def zero : M.Subrepresentation where
  toSubmodule := ⊥
  le_iSup := bot_le
  E_mem i v hv := by rw [(Submodule.mem_bot k).1 hv, map_zero]; exact zero_mem _
  F_mem i v hv := by rw [(Submodule.mem_bot k).1 hv, map_zero]; exact zero_mem _

/-- The whole module is a subrepresentation. -/
def whole : M.Subrepresentation where
  toSubmodule := ⊤
  le_iSup := by simp only [top_inf_eq, M.iSup_weight, le_refl]
  E_mem _ _ _ := Submodule.mem_top
  F_mem _ _ _ := Submodule.mem_top

open Classical in
/-- The projection onto a weight space. -/
theorem exists_projection (x : X) : ∃ P : Module.End k M.V, ∀ y, ∀ v ∈ M.weight y,
    P v = if y = x then v else 0 := by
  refine ⟨DirectSum.toModule k X M.V (fun y => if y = x then (M.weight y).subtype else 0) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm.toLinearMap,
    fun y v hv => ?_⟩
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm v =
      DirectSum.lof k X (fun y => M.weight y) y ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of M.weight y ⟨v, hv⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e, DirectSum.toModule_lof]
  split_ifs <;> rfl

variable {M}

/-- A subrepresentation contains the weight components of its vectors: if a sum of vectors `f x` of
different weights `x` lies in it, then so does each of them. -/
theorem component_mem (N : M.Subrepresentation) {s : Finset X} {f : X → M.V}
    (hf : ∀ x, f x ∈ M.weight x) (hs : ∑ x ∈ s, f x ∈ N.toSubmodule) {x : X} (hx : x ∈ s) :
    f x ∈ N.toSubmodule := by
  classical
  obtain ⟨g, hg, hgs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (N.le_iSup hs)
  obtain ⟨P, hP⟩ := exists_projection M x
  have h₁ : P (∑ y ∈ s, f y) = f x := by
    rw [map_sum, Finset.sum_congr rfl fun y _ => hP y _ (hf y), Finset.sum_ite_eq' s x, if_pos hx]
  have h₂ : P (∑ y ∈ s, f y) = g x := by
    rw [← hgs, Finsupp.sum, map_sum, Finset.sum_congr rfl fun y _ => hP y _ (hg y).2,
      Finset.sum_ite_eq' g.support x]
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h).symm
  rw [← h₁, h₂]
  exact (hg x).1

/-- A submodule that contains the weight components of its vectors is the sum of its intersections
with the weight spaces. -/
theorem le_iSup_of_component_mem (N : Submodule k M.V)
    (hN : ∀ (s : Finset X) (f : X → M.V), (∀ x, f x ∈ M.weight x) → ∑ x ∈ s, f x ∈ N →
      ∀ x ∈ s, f x ∈ N) : N ≤ ⨆ x, N ⊓ M.weight x := by
  intro v hv
  have h₁ : v ∈ ⨆ x, M.weight x := M.iSup_weight ▸ Submodule.mem_top
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h₁
  exact Submodule.sum_mem _ fun x hx => Submodule.mem_iSup_of_mem x ⟨hN _ g hg hv x hx, hg x⟩

end General

/-- In the vector representation of quantum `sl₂` a subrepresentation that contains the highest
weight vector contains the other basis vector, because it is stable under `F`. -/
theorem second_mem_of_first_mem : ∀ N : (vectorRep ℚ 1).Subrepresentation,
    (![1, 0] : Fin 2 → ℚ) ∈ N.toSubmodule → (![0, 1] : Fin 2 → ℚ) ∈ N.toSubmodule := by
  intro N hN
  have h := N.F_mem () _ hN
  rwa [vectorRep_F] at h

/-- In the vector representation of quantum `sl₂` a subrepresentation that contains the lowest
weight vector contains the other basis vector, because it is stable under `E`. -/
theorem first_mem_of_second_mem : ∀ N : (vectorRep ℚ 1).Subrepresentation,
    (![0, 1] : Fin 2 → ℚ) ∈ N.toSubmodule → (![1, 0] : Fin 2 → ℚ) ∈ N.toSubmodule := by
  intro N hN
  have h := N.E_mem () _ hN
  rwa [vectorRep_E] at h

/-- In the sum of two different characters of a torus, a subrepresentation that contains the vector
`(1, 1)` contains `(1, 0)`: the diagonal is not a subrepresentation. -/
theorem first_mem_of_diagonal_mem : ∀ N : (torusRep ℚ 1 ![(0 : ℤ), 1]).Subrepresentation,
    (![1, 1] : Fin 2 → ℚ) ∈ N.toSubmodule → (![1, 0] : Fin 2 → ℚ) ∈ N.toSubmodule := by
  intro N hN
  let f : ℤ → Fin 2 → ℚ := fun x => ![if x = 0 then 1 else 0, if x = 1 then 1 else 0]
  have h : f 0 ∈ N.toSubmodule := by
    refine component_mem N (s := {0, 1}) (f := f) (fun x => ?_) ?_ (by simp)
    · exact Fin.forall_fin_two.2 ⟨fun h => if_neg (Ne.symm h), fun h => if_neg (Ne.symm h)⟩
    · have h : ∑ x ∈ ({0, 1} : Finset ℤ), f x = ![1, 1] := by
        simp [f]
      exact h ▸ hN
  simpa [f] using h

end Published3.QuantumGroup.SubrepresentationSanity
