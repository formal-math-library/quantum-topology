import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueLemmas

/-!
# Resolving several crossings at once

The state sum of a diagram is the sum of the state sums of the diagrams in which given crossings,
with disjoint windows, are smoothed in all ways.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface}

/-- The smoothing with a given choice: the first for `true`, the second for `false`. -/
def smoothingShape (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  bif b then smoothingShapeA else smoothingShapeB

lemma zero_mem_modelSquare : (0 : EuclideanSpace ℝ (Fin 2)) ∈ modelSquare := fun i => by simp

/-- **Resolution of several crossings**: the state sum is the sum over all choices of smoothings
in disjoint windows. -/
theorem CrossingCalculus.exists_states (hS : CrossingCalculus S) :
    ∀ (n : ℕ) (φ : Fin n → EuclideanSpace ℝ (Fin 2) → S.carrier) (D : CurveDiagram S),
      (∀ j, D.IsCrossingWindow (φ j)) → (∀ j, φ j 0 ∈ D.crossingPoints) →
      (∀ i j, i ≠ j → Disjoint (φ i '' modelSquare) (φ j '' modelSquare)) →
      ∃ E : (Fin n → Bool) → CurveDiagram S, D.value = ∑ c, (E c).value ∧
        ∀ c, (E c).crossingPoints = D.crossingPoints \ range (fun j => φ j 0) ∧
          (E c).image = D.image \ (⋃ j, φ j '' modelSquare) ∪
            ⋃ j, φ j '' (smoothingShape (c j) ∩ modelSquare) := by
  intro n
  induction n with
  | zero =>
    intro φ D _ _ _
    exact ⟨fun _ => D, by simp, fun c => by simp⟩
  | succ n ih =>
    intro φ D hw hx hdis
    obtain ⟨DA, DB, h⟩ := hS.exists_resolution (hw 0)
    obtain ⟨hcA, hcB⟩ := hS.crossingPoints_resolution h (hx 0)
    have hne : ∀ j : Fin n, φ j.succ 0 ≠ φ 0 0 := fun j e =>
      disjoint_left.1 (hdis _ _ (Fin.succ_ne_zero j)) (mem_image_of_mem _ zero_mem_modelSquare)
        (e ▸ mem_image_of_mem _ zero_mem_modelSquare)
    have key : ∀ Z : CurveDiagram S, ∀ b : Bool,
        Z.crossingPoints = D.crossingPoints \ {φ 0 0} →
        Z.image = D.image \ φ 0 '' modelSquare ∪ φ 0 '' (smoothingShape b ∩ modelSquare) →
        ∃ E : (Fin n → Bool) → CurveDiagram S, Z.value = ∑ c, (E c).value ∧
          ∀ c, (E c).crossingPoints = D.crossingPoints \ range (fun j => φ j 0) ∧
            (E c).image = D.image \ (⋃ j, φ j '' modelSquare) ∪
              ⋃ j : Fin (n + 1), φ j '' (smoothingShape
                ((Fin.cons b c : Fin (n + 1) → Bool) j) ∩ modelSquare) := by
      intro Z b hZc hZi
      have hd0 : ∀ j : Fin n,
          Disjoint (φ 0 '' (smoothingShape b ∩ modelSquare)) (φ j.succ '' modelSquare) := fun j =>
        (hdis 0 j.succ (Fin.succ_ne_zero j).symm).mono_left (image_mono inter_subset_right)
      obtain ⟨E, hE, hE'⟩ := ih (fun j => φ j.succ) Z (fun j => (hw j.succ).congr (by
          rw [hZi, union_inter_distrib_right, (hd0 j).inter_eq, union_empty,
            inter_comm _ (φ j.succ '' modelSquare), ← inter_sdiff_assoc,
            sdiff_eq_left.2 ((hdis j.succ 0 (Fin.succ_ne_zero j)).mono_left inter_subset_left),
            inter_comm]))
        (fun j => hZc ▸ ⟨hx j.succ, hne j⟩)
        fun i j hij => hdis _ _ fun e => hij (Fin.succ_injective _ e)
      refine ⟨E, hE, fun c => ⟨?_, ?_⟩⟩
      · rw [(hE' c).1, hZc, sdiff_sdiff]
        congr 1
        ext x
        simp [Fin.exists_fin_succ, eq_comm]
      · have hsplit : ∀ f : Fin (n + 1) → Set S.carrier, ⋃ j, f j = f 0 ∪ ⋃ j : Fin n, f j.succ :=
          fun f => by ext x; simp [Fin.exists_fin_succ]
        rw [(hE' c).2, hZi, hsplit (fun j => φ j '' modelSquare),
          hsplit (fun j => φ j '' (smoothingShape ((Fin.cons b c : Fin (n + 1) → Bool) j) ∩
            modelSquare)), union_sdiff_distrib,
          sdiff_eq_left.2 (disjoint_iUnion_right.2 hd0), sdiff_sdiff]
        simp only [Fin.cons_zero, Fin.cons_succ, union_assoc]
    obtain ⟨EA, hA, hA'⟩ := key DA true hcA h.image_left
    obtain ⟨EB, hB, hB'⟩ := key DB false hcB h.image_right
    refine ⟨fun c => (bif c 0 then EA else EB) (Fin.tail c), ?_, fun c => ?_⟩
    · rw [hS.value_eq_add h (hx 0), hA, hB,
        ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp [Fin.consEquiv]
    · have hc := Fin.cons_self_tail c
      cases h0 : c 0
      · rw [h0] at hc
        simpa [h0, hc] using hB' (Fin.tail c)
      · rw [h0] at hc
        simpa [h0, hc] using hA' (Fin.tail c)

end Canon.MarkedSurface

end
