import Canon.StandardForms.SpectralFlow
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Instances.Int

/-!
# Tests for the norm of an interaction

* The source's formula for one parameter and for a family: the suprema over the parameters sit
  inside the sum, so two terms largest at different parameters add up.
* At one parameter: a multiple bounds the norm exactly when it bounds every finite pair sum
  by that multiple of `F` at the distance.
* Values: the nearest-neighbour chain has norm `2` for `F r = 1 / (1 + r)`; one pair term at
  distance `3` has norm `1 / F 3`; a growing on-site interaction and one joining a site to all
  others have infinite norm.
* Properties: homogeneity, the triangle inequality, vanishing, and the bound `F 0 ‖Φ‖_F` on the
  terms at a site.
-/

namespace StandardForms.SpectralFlow.Sanity

open Quantum.Lattice
open scoped ENNReal

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ}

/-- At one parameter the suprema disappear. -/
theorem interactionNorm_singleton {κ : Type*} (F : ℝ → ℝ) (s : κ)
    (Φ : κ → ∀ X : Finset V, VolumeOp d X) :
    interactionNorm F {s} Φ = ⨆ (x : V) (y : V),
      (∑' X : {X : Finset V // x ∈ X ∧ y ∈ X}, ‖Φ s X.1‖ₑ) / ENNReal.ofReal (F (dist x y)) := by
  simp only [interactionNorm, iSup_singleton]

/-- The norm of each member is at most that of the family. -/
theorem interactionNorm_singleton_le {κ : Type*} {F : ℝ → ℝ} {S : Set κ} {s : κ} (hs : s ∈ S)
    (Φ : κ → ∀ X : Finset V, VolumeOp d X) :
    interactionNorm F {s} Φ ≤ interactionNorm F S Φ := by
  simp only [interactionNorm]
  refine iSup₂_mono fun x y => ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun X => ?_) _
  exact biSup_mono fun r (hr : r ∈ ({s} : Set κ)) => (Set.mem_singleton_iff.1 hr) ▸ hs

/-- A larger decay function gives a smaller norm. -/
theorem interactionNorm_anti {κ : Type*} {F G : ℝ → ℝ} (h : ∀ r, 0 ≤ r → F r ≤ G r) (S : Set κ)
    (Φ : κ → ∀ X : Finset V, VolumeOp d X) :
    interactionNorm G S Φ ≤ interactionNorm F S Φ :=
  iSup₂_mono fun _ _ =>
    ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (h _ dist_nonneg)) _

/-- A constant family has the norm of its member. -/
theorem interactionNorm_const {κ : Type*} (F : ℝ → ℝ) {S : Set κ} (hS : S.Nonempty)
    (Φ : ∀ X : Finset V, VolumeOp d X) :
    interactionNorm F S (fun _ => Φ) = interactionNorm F {()} (fun _ => Φ) := by
  rw [interactionNorm_singleton]
  exact iSup_congr fun x => iSup_congr fun y =>
    congrArg (· / _) (tsum_congr fun X => biSup_const hS)

/-- The norm is the least `B` with all finite pair sums at most `B * F (dist x y)`. -/
theorem interactionNorm_le_ofReal_iff {F : ℝ → ℝ} (hF : ∀ r, 0 ≤ r → 0 < F r)
    (Φ : ∀ X : Finset V, VolumeOp d X) {B : ℝ} (hB : 0 ≤ B) :
    interactionNorm F {()} (fun _ => Φ) ≤ ENNReal.ofReal B ↔
      ∀ (x y : V) (S : Finset (Finset V)), (∀ X ∈ S, x ∈ X ∧ y ∈ X) →
        ∑ X ∈ S, ‖Φ X‖ ≤ B * F (dist x y) := by
  classical
  have key : ∀ x y : V, (∑' X : {X : Finset V // x ∈ X ∧ y ∈ X}, ‖Φ X.1‖ₑ) /
      ENNReal.ofReal (F (dist x y)) ≤ ENNReal.ofReal B ↔ ∀ S : Finset (Finset V),
        (∀ X ∈ S, x ∈ X ∧ y ∈ X) → ∑ X ∈ S, ‖Φ X‖ ≤ B * F (dist x y) := by
    intro x y
    have h := hF _ (dist_nonneg (x := x) (y := y))
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hB, ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
    refine ⟨fun hh S hS => ?_, fun hh S => ?_⟩
    · have := hh (S.subtype _)
      rw [Finset.sum_subtype_eq_sum_filter (f := fun X => ‖Φ X‖ₑ),
        Finset.filter_true_of_mem hS] at this
      simp only [← ofReal_norm] at this
      rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB h.le)] at this
    · have := hh (S.map (Function.Embedding.subtype _)) fun X hX => by
        obtain ⟨Y, -, rfl⟩ := Finset.mem_map.1 hX
        exact Y.2
      rw [Finset.sum_map] at this
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      exact ENNReal.ofReal_le_ofReal this
  simp only [interactionNorm_singleton, iSup_le_iff]
  exact forall_congr' fun x => forall_congr' fun y => key x y

/-- The terms at a site add up to at most `F 0 * ‖Φ‖_F`. -/
theorem sum_site_le {F : ℝ → ℝ} (hF : 0 < F 0) (Φ : ∀ X : Finset V, VolumeOp d X) (x : V)
    (S : Finset (Finset V)) (hS : ∀ X ∈ S, x ∈ X) :
    ∑ X ∈ S, ‖Φ X‖ₑ ≤ interactionNorm F {()} (fun _ => Φ) * ENNReal.ofReal (F 0) := by
  classical
  rw [interactionNorm_singleton]
  have h1 := le_iSup₂ (f := fun x y : V =>
    (∑' X : {X : Finset V // x ∈ X ∧ y ∈ X}, ‖Φ X.1‖ₑ) / ENNReal.ofReal (F (dist x y))) x x
  simp only [dist_self] at h1
  have h2 := le_trans (ENNReal.sum_le_tsum (S.subtype fun X => x ∈ X ∧ x ∈ X))
    ((ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hF).ne' ENNReal.ofReal_ne_top).1 h1)
  rw [Finset.sum_subtype_eq_sum_filter (f := fun X => ‖Φ X‖ₑ),
    Finset.filter_true_of_mem fun X hX => ⟨hS X hX, hS X hX⟩] at h2
  exact h2

/-- The terms on the non-empty subsets of a finite volume add up to at most `F 0 ‖Φ‖_F |Λ|`. -/
theorem sum_volume_le {F : ℝ → ℝ} (hF : 0 < F 0) (Φ : ∀ X : Finset V, VolumeOp d X)
    (Λ : Finset V) :
    ∑ X ∈ Λ.powerset with X.Nonempty, ‖Φ X‖ₑ ≤
      interactionNorm F {()} (fun _ => Φ) * ENNReal.ofReal (F 0) * Λ.card := by
  calc ∑ X ∈ Λ.powerset with X.Nonempty, ‖Φ X‖ₑ
      ≤ ∑ X ∈ Λ.powerset with X.Nonempty, ∑ _x ∈ X, ‖Φ X‖ₑ :=
        Finset.sum_le_sum fun X hX => by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact le_mul_of_one_le_left zero_le
            (Nat.one_le_cast.2 (Finset.mem_filter.1 hX).2.card_pos)
    _ = ∑ x ∈ Λ, ∑ X ∈ Λ.powerset with x ∈ X, ‖Φ X‖ₑ :=
        Finset.sum_comm' fun X x => by
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun ⟨⟨hX, _⟩, hx⟩ => ⟨⟨hX, hx⟩, hX hx⟩,
            fun ⟨⟨hX, hx⟩, _⟩ => ⟨⟨hX, ⟨x, hx⟩⟩, hx⟩⟩
    _ ≤ ∑ _x ∈ Λ, interactionNorm F {()} (fun _ => Φ) * ENNReal.ofReal (F 0) :=
        Finset.sum_le_sum fun x _ => sum_site_le hF Φ x _ fun X hX => (Finset.mem_filter.1 hX).2
    _ = interactionNorm F {()} (fun _ => Φ) * ENNReal.ofReal (F 0) * Λ.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The zero interaction has norm zero. -/
theorem interactionNorm_zero (F : ℝ → ℝ) :
    interactionNorm F {()} (fun _ _ => 0 : Unit → ∀ X : Finset V, VolumeOp d X) = 0 := by
  simp [interactionNorm_singleton, ← ofReal_norm]

/-- Only interactions without terms on non-empty sets have norm zero. -/
theorem eq_zero_of_interactionNorm_eq_zero {F : ℝ → ℝ} {Φ : ∀ X : Finset V, VolumeOp d X}
    (h : interactionNorm F {()} (fun _ => Φ) = 0) {X : Finset V} {x : V} (hx : x ∈ X) :
    Φ X = 0 := by
  simp only [interactionNorm_singleton, ENNReal.iSup_eq_zero, ENNReal.div_eq_zero_iff,
    ENNReal.ofReal_ne_top, or_false, ENNReal.tsum_eq_zero] at h
  simpa [← ofReal_norm] using h x x ⟨X, hx, hx⟩

/-- Scalars come out by their absolute value. -/
theorem interactionNorm_smul (F : ℝ → ℝ) (c : ℂ) (Φ : ∀ X : Finset V, VolumeOp d X) :
    interactionNorm F {()} (fun _ X => c • Φ X) = ‖c‖ₑ * interactionNorm F {()} (fun _ => Φ) := by
  simp only [interactionNorm_singleton, ← ofReal_norm, norm_smul,
    ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.tsum_mul_left, mul_div_assoc, ENNReal.mul_iSup]

/-- The triangle inequality. -/
theorem interactionNorm_add_le (F : ℝ → ℝ) (Φ Ψ : ∀ X : Finset V, VolumeOp d X) :
    interactionNorm F {()} (fun _ X => Φ X + Ψ X) ≤
      interactionNorm F {()} (fun _ => Φ) + interactionNorm F {()} (fun _ => Ψ) := by
  simp only [interactionNorm_singleton]
  refine iSup₂_le fun x y => ?_
  refine le_trans ?_ (add_le_add (le_iSup₂ (f := fun x y : V =>
      (∑' X : {X : Finset V // x ∈ X ∧ y ∈ X}, ‖Φ X.1‖ₑ) / ENNReal.ofReal (F (dist x y))) x y)
    (le_iSup₂ (f := fun x y : V =>
      (∑' X : {X : Finset V // x ∈ X ∧ y ∈ X}, ‖Ψ X.1‖ₑ) / ENNReal.ofReal (F (dist x y))) x y))
  rw [← ENNReal.add_div, ← ENNReal.tsum_add]
  refine ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun X => ?_) _
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)

/-- Larger terms give a larger norm. -/
theorem interactionNorm_mono {F : ℝ → ℝ} {Φ Ψ : ∀ X : Finset V, VolumeOp d X}
    (h : ∀ X, ‖Φ X‖ ≤ ‖Ψ X‖) :
    interactionNorm F {()} (fun _ => Φ) ≤ interactionNorm F {()} (fun _ => Ψ) := by
  simp only [interactionNorm_singleton]
  refine iSup₂_mono fun x y => ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun X => ?_) _
  simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (h X.1)

section Chain

open scoped Classical

/-- One qubit at each site of the chain. -/
abbrev qubit (_ : ℤ) : ℕ := 2

/-- The interaction `1` on the sets in `T`. -/
noncomputable def onSets (T : Set (Finset ℤ)) : ∀ X : Finset ℤ, VolumeOp qubit X :=
  fun X => if X ∈ T then 1 else 0

/-- A term of the interaction has norm one or zero. -/
theorem enorm_onSets (T : Set (Finset ℤ)) (X : Finset ℤ) :
    ‖onSets T X‖ₑ = if X ∈ T then 1 else 0 := by
  unfold onSets
  split_ifs
  · rw [← ofReal_norm, norm_one, ENNReal.ofReal_one]
  · rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]

/-- The pair sum of the interaction counts the sets of `T` containing both sites. -/
theorem tsum_onSets {T : Set (Finset ℤ)} {x y : ℤ} {S : Finset (Finset ℤ)}
    (hS : ∀ X, X ∈ S ↔ X ∈ T ∧ x ∈ X ∧ y ∈ X) :
    ∑' X : {X : Finset ℤ // x ∈ X ∧ y ∈ X}, ‖onSets T X.1‖ₑ = S.card := by
  simp only [enorm_onSets]
  rw [tsum_eq_sum (s := S.subtype fun X => x ∈ X ∧ y ∈ X)]
  · rw [Finset.sum_subtype_eq_sum_filter (f := fun X : Finset ℤ => if X ∈ T then (1 : ℝ≥0∞) else 0),
      Finset.filter_true_of_mem fun X hX => ((hS X).1 hX).2,
      Finset.sum_congr rfl fun X hX => if_pos ((hS X).1 hX).1, Finset.sum_const, nsmul_one]
  · intro X hX
    refine if_neg fun h => hX ?_
    simpa [Finset.mem_subtype] using (hS X.1).2 ⟨h, X.2⟩

/-- The nearest-neighbour bonds. -/
def bonds : Set (Finset ℤ) := {X | ∃ i : ℤ, X = {i, i + 1}}

/-- The nearest-neighbour chain has norm two for `F r = 1 / (1 + r)`. -/
theorem interactionNorm_bonds :
    interactionNorm (fun r => (1 + r)⁻¹) {()} (fun _ => onSets bonds) = 2 := by
  have hx : ∀ x X, X ∈ ({{x - 1, x}, {x, x + 1}} : Finset (Finset ℤ)) ↔
      X ∈ bonds ∧ x ∈ X ∧ x ∈ X := by
    intro x X
    simp only [Finset.mem_insert, Finset.mem_singleton, bonds, Set.mem_ofPred_eq, and_self]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨x - 1, by rw [sub_add_cancel]⟩, by simp⟩
      · exact ⟨⟨x, rfl⟩, by simp⟩
    · rintro ⟨⟨i, rfl⟩, h⟩
      rcases Finset.mem_insert.1 h with rfl | h
      · exact Or.inr rfl
      · obtain rfl : x = i + 1 := Finset.mem_singleton.1 h
        left; rw [add_sub_cancel_right]
  rw [interactionNorm_singleton]
  refine le_antisymm (iSup₂_le fun x y => ?_) ?_
  · rcases eq_or_ne x y with rfl | hxy
    · simp only [tsum_onSets (hx x), dist_self, add_zero, inv_one, ENNReal.ofReal_one, div_one]
      exact_mod_cast Finset.card_le_two
    · rcases eq_or_ne (|x - y|) 1 with h | h
      · have hd : dist x y = 1 := by
          rw [Int.dist_eq]; exact_mod_cast h
        rw [tsum_onSets (S := {{min x y, min x y + 1}}) (fun X => ?_), hd]
        · norm_num [ENNReal.ofReal_div_of_pos]
        · simp only [Finset.mem_singleton, bonds, Set.mem_ofPred_eq]
          constructor
          · rintro rfl
            refine ⟨⟨_, rfl⟩, ?_, ?_⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;>
              rcases abs_cases (x - y) with h' | h' <;> omega
          · rintro ⟨⟨i, rfl⟩, h₁, h₂⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
            rw [show min x y = i by omega]
      · rw [tsum_onSets (S := ∅) (fun X => ?_)]
        · simp
        · simp only [Finset.notMem_empty, bonds, Set.mem_ofPred_eq, false_iff, not_and]
          rintro ⟨i, rfl⟩ h₁ h₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases abs_cases (x - y) with h' | h' <;> omega
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun x y : ℤ =>
      (∑' X : {X : Finset ℤ // x ∈ X ∧ y ∈ X}, ‖onSets bonds X.1‖ₑ) /
        ENNReal.ofReal (1 + dist x y)⁻¹) (0 : ℤ) 0)
    simp only [tsum_onSets (hx 0), dist_self, add_zero, inv_one, ENNReal.ofReal_one, div_one]
    rw [Finset.card_pair (by decide)]
    norm_num

/-- The norm is at least each pair quotient. -/
theorem le_interactionNorm_of_mem {F : ℝ → ℝ} {T : Set (Finset ℤ)} {X : Finset ℤ} {x y : ℤ}
    (hX : X ∈ T) (hx : x ∈ X) (hy : y ∈ X) :
    1 / ENNReal.ofReal (F (dist x y)) ≤ interactionNorm F {()} (fun _ => onSets T) := by
  rw [interactionNorm_singleton]
  refine le_trans (ENNReal.div_le_div_right ?_ _) (le_iSup₂ (f := fun x y : ℤ =>
    (∑' X : {X : Finset ℤ // x ∈ X ∧ y ∈ X}, ‖onSets T X.1‖ₑ) /
      ENNReal.ofReal (F (dist x y))) x y)
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ⟨X, hx, hy⟩)
  rw [enorm_onSets, if_pos hX]

/-- With `F r = (1 + r) ^ (-2)`, the source's choice on the line, two neighbours weigh `4`, more
than the two bonds at a site. -/
theorem interactionNorm_bonds_sq :
    interactionNorm (fun r => ((1 + r) ^ 2)⁻¹) {()} (fun _ => onSets bonds) = 4 := by
  refine le_antisymm ((interactionNorm_singleton _ _ _).trans_le (iSup₂_le fun x y => ?_))
    (le_trans (le_of_eq ?_)
      (le_interactionNorm_of_mem (T := bonds) (X := {0, 1}) (x := (0 : ℤ)) (y := 1) ⟨0, by simp⟩
      (by simp) (by simp)))
  · rcases eq_or_ne x y with rfl | hxy
    · simp only [dist_self, add_zero, one_pow, inv_one, ENNReal.ofReal_one, div_one]
      rw [tsum_onSets (S := {{x - 1, x}, {x, x + 1}}) (fun X => ?_)]
      · exact_mod_cast Finset.card_le_two.trans (by norm_num : (2 : ℕ) ≤ 4)
      simp only [Finset.mem_insert, Finset.mem_singleton, bonds, Set.mem_ofPred_eq, and_self]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨⟨x - 1, by rw [sub_add_cancel]⟩, by simp⟩
        · exact ⟨⟨x, rfl⟩, by simp⟩
      · rintro ⟨⟨i, rfl⟩, h⟩
        rcases Finset.mem_insert.1 h with rfl | h
        · exact Or.inr rfl
        · obtain rfl : x = i + 1 := Finset.mem_singleton.1 h
          left; rw [add_sub_cancel_right]
    · by_cases hX : ∃ X ∈ bonds, x ∈ X ∧ y ∈ X
      · obtain ⟨-, ⟨i, rfl⟩, hx, hy⟩ := hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hd : dist x y = 1 := by
          rw [Int.dist_eq]
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            first | exact absurd rfl hxy | norm_num
        rw [tsum_onSets (S := {{i, i + 1}}) (fun X => ?_), hd]
        · norm_num [ENNReal.ofReal_div_of_pos]
        · simp only [Finset.mem_singleton, bonds, Set.mem_ofPred_eq]
          constructor
          · rintro rfl
            exact ⟨⟨i, rfl⟩, by simpa using hx, by simpa using hy⟩
          · rintro ⟨⟨j, rfl⟩, h₁, h₂⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
            rw [show j = i by omega]
      · rw [tsum_onSets (S := ∅) (fun X => ?_)]
        · simp
        · simp only [Finset.notMem_empty, false_iff]
          exact fun h => hX ⟨X, h.1, h.2⟩
  · rw [show dist (0 : ℤ) 1 = 1 by rw [Int.dist_eq]; norm_num, one_div,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]
    norm_num

/-- A pair term at distance `3` weighs `1 / F 3`, here `4`. -/
theorem interactionNorm_pair :
    interactionNorm (fun r => (1 + r)⁻¹) {()} (fun _ => onSets {({0, 3} : Finset ℤ)}) = 4 := by
  refine le_antisymm ((interactionNorm_singleton _ _ _).trans_le (iSup₂_le fun x y => ?_))
    (le_trans (le_of_eq ?_) (le_interactionNorm_of_mem (x := (0 : ℤ)) (y := 3)
      (Set.mem_singleton _) (by simp) (by simp)))
  · by_cases h : x ∈ ({0, 3} : Finset ℤ) ∧ y ∈ ({0, 3} : Finset ℤ)
    · rw [tsum_onSets (S := {{0, 3}}) (fun X => ?_)]
      · have : dist x y ≤ 3 := by
          rw [Int.dist_eq]
          obtain ⟨hx, hy⟩ := h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
        rw [Finset.card_singleton, Nat.cast_one, one_div, ← ENNReal.ofReal_inv_of_pos
          (by positivity), inv_inv]
        exact ENNReal.ofReal_le_ofNat.2 (by linarith)
      · simp only [Finset.mem_singleton, Set.mem_singleton_iff]
        exact ⟨fun hX => ⟨hX, hX ▸ h.1, hX ▸ h.2⟩, fun hX => hX.1⟩
    · rw [tsum_onSets (S := ∅) (fun X => ?_)]
      · simp
      · simp only [Finset.notMem_empty, Set.mem_singleton_iff, false_iff, not_and]
        rintro rfl hx hy
        exact h ⟨hx, hy⟩
  · rw [show dist (0 : ℤ) 3 = 3 by rw [Int.dist_eq]; norm_num, one_div,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]
    norm_num

/-- Two terms at one site add up. -/
theorem interactionNorm_two :
    interactionNorm (fun _ => 1) {()} (fun _ => onSets {({0} : Finset ℤ), {0, 1}}) = 2 := by
  simp only [interactionNorm_singleton, ENNReal.ofReal_one, div_one]
  refine le_antisymm (iSup₂_le fun x y => ?_) ?_
  · rw [tsum_onSets (S := ({{0}, {0, 1}} : Finset (Finset ℤ)).filter fun X => x ∈ X ∧ y ∈ X)
      fun X => by simp]
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_le_two
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (0 : ℤ) 0)
    rw [tsum_onSets (S := {{0}, {0, 1}}) fun X => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, iff_self_and]
      rintro (rfl | rfl) <;> simp]
    rw [Finset.card_pair (by decide)]
    norm_num

/-- The suprema over the parameters sit inside the sum: two terms at a site, each present at one
of two parameters, weigh two, though either member alone weighs one. -/
theorem interactionNorm_alternating :
    interactionNorm (fun _ => 1) Set.univ (fun b : Bool =>
        onSets (if b then {({0} : Finset ℤ)} else {({0, 1} : Finset ℤ)})) = 2 := by
  rw [← interactionNorm_two]
  simp only [interactionNorm, ENNReal.ofReal_one, div_one, iSup_singleton]
  refine iSup_congr fun x => iSup_congr fun y => tsum_congr fun X => ?_
  simp only [Set.mem_univ, iSup_true, iSup_bool_eq, enorm_onSets, Bool.false_eq_true, if_false,
    if_true]
  by_cases h1 : X.1 = {0} <;> by_cases h2 : X.1 = {0, 1} <;> simp_all

/-- An on-site interaction growing along the chain has infinite norm. -/
theorem interactionNorm_growing :
    interactionNorm (fun r => (1 + r)⁻¹)
      {()} (fun _ (X : Finset ℤ) => ((∑ x ∈ X, |x| : ℤ) : ℂ) • (1 : VolumeOp qubit X)) = ⊤ := by
  rw [interactionNorm_singleton]
  refine ENNReal.eq_top_of_forall_nnreal_le fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge b
  refine le_trans ?_ (le_iSup₂ (f := fun x y : ℤ => (∑' X : {X : Finset ℤ // x ∈ X ∧ y ∈ X},
    ‖((∑ x ∈ X.1, |x| : ℤ) : ℂ) • (1 : VolumeOp qubit X.1)‖ₑ) /
      ENNReal.ofReal (1 + dist x y)⁻¹) (n : ℤ) n)
  simp only [dist_self, add_zero, inv_one, ENNReal.ofReal_one, div_one]
  refine le_trans ?_ (ENNReal.le_tsum ⟨{(n : ℤ)}, by simp⟩)
  rw [← ofReal_norm, norm_smul, norm_one, mul_one, Finset.sum_singleton,
    abs_of_nonneg (Int.natCast_nonneg n), Int.cast_natCast, Complex.norm_natCast,
    ENNReal.ofReal_natCast]
  exact_mod_cast hn

/-- An interaction joining a site to all others has infinite norm, though every site but `0` has
one term. -/
theorem interactionNorm_star :
    interactionNorm (fun r => (1 + r)⁻¹)
      {()} (fun _ => onSets {X | ∃ k : ℕ, X = ({0, (k : ℤ) + 1} : Finset ℤ)}) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge b
  refine le_trans ?_ (le_interactionNorm_of_mem (x := (0 : ℤ)) (y := (n : ℤ) + 1)
    (X := {0, (n : ℤ) + 1}) ⟨n, rfl⟩ (by simp) (by simp))
  have hd : dist (0 : ℤ) ((n : ℤ) + 1) = (n : ℝ) + 1 := by
    rw [Int.dist_eq]
    push_cast
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  rw [hd, one_div, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_inv,
    show (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) from (ENNReal.ofReal_coe_nnreal).symm]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (b : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end Chain

end StandardForms.SpectralFlow.Sanity
