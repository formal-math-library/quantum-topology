/-
Tests for the trace curves and the patches of two surfaces.
-/
import Canon.Published3.NormalSurface.Patch
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.UnitInterval

/-!
# Tests for `Published3.TraceCurve` and `Published3.Patch`

* Two planes in space that cross have one trace curve and four patches.
* For these planes, the pieces outside an open neighbourhood of the trace curve, which are the
  source's patches, correspond to the patches by inclusion.
* A plane and two parallel planes that cross it have two trace curves.
* Disjoint surfaces have no trace curve, and their patches are their components.
* The order of the two surfaces does not matter.
-/

namespace Published3

namespace PatchSanity

open Set

variable {X : Type*} [TopologicalSpace X]

/-- A space with a continuous map to two points and connected fibres has two components. -/
theorem card_connectedComponents {α : Type*} [TopologicalSpace α] {f : α → Bool} (hf : Continuous f)
    (h : ∀ b, IsConnected (f ⁻¹' {b})) : Nat.card (ConnectedComponents α) = 2 := by
  have h1 : Function.Bijective hf.connectedComponentsLift := by
    constructor
    · intro x y
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
      intro hxy
      exact ConnectedComponents.coe_eq_coe'.2
        ((h (f y)).isPreconnected.subset_connectedComponent rfl hxy)
    · intro b
      obtain ⟨x, hx⟩ := (h b).nonempty
      exact ⟨x, hx⟩
  rw [Nat.card_congr (Equiv.ofBijective _ h1), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- A set of points with `h p ≠ 0`, whose parts with `h p > 0` and with `h p < 0` are images of the
plane, has two components. -/
theorem card_connectedComponents_of_sign {S : Set X} {h : X → ℝ} (hh : Continuous h)
    (hS : ∀ p ∈ S, h p ≠ 0) (g : Bool → ℝ × ℝ → X) (hg : ∀ b, Continuous (g b))
    (hg' : ∀ b, range (g b) = {p ∈ S | decide (0 < h p) = b}) :
    Nat.card (ConnectedComponents S) = 2 := by
  refine card_connectedComponents (f := fun p : S => decide (0 < h p)) ?_ fun b => ?_
  · refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
    · have e : (fun p : S => decide (0 < h p)) ⁻¹' {true} = {p : S | 0 ≤ h p} := by
        ext p
        simp [(hS p p.2).symm.le_iff_lt]
      rw [e]
      exact isClosed_le continuous_const (hh.comp continuous_subtype_val)
    · have e : (fun p : S => decide (0 < h p)) ⁻¹' {true} = {p : S | 0 < h p} := by
        ext p
        simp
      rw [e]
      exact isOpen_lt continuous_const (hh.comp continuous_subtype_val)
  · have h1 (x : ℝ × ℝ) : g b x ∈ {p ∈ S | decide (0 < h p) = b} := hg' b ▸ mem_range_self x
    have e : (fun p : S => decide (0 < h p)) ⁻¹' {b} = range fun x => (⟨g b x, (h1 x).1⟩ : S) := by
      ext p
      constructor
      · intro hp
        obtain ⟨x, hx⟩ := (hg' b).ge ⟨p.2, hp⟩
        exact ⟨x, Subtype.ext hx⟩
      · rintro ⟨x, rfl⟩
        exact (h1 x).2
    have : ConnectedSpace ℝ := ⟨⟨0⟩⟩
    rw [e]
    exact isConnected_range ((hg b).subtype_mk _)

/-- Value. Two planes in space that cross have one trace curve. -/
theorem card_traceCurve_planes :
    Nat.card (TraceCurve {p : ℝ × ℝ × ℝ | p.1 = 0} {p | p.2.1 = 0}) = 1 := by
  let g (t : ℝ) : ({p : ℝ × ℝ × ℝ | p.1 = 0} ∩ {p | p.2.1 = 0} : Set _) := ⟨(0, 0, t), rfl, rfl⟩
  have h1 : Function.Surjective g := by
    rintro ⟨⟨x, y, t⟩, hx, hy⟩
    exact ⟨t, Subtype.ext (Prod.ext hx.symm (Prod.ext hy.symm rfl))⟩
  have : ConnectedSpace ℝ := ⟨⟨0⟩⟩
  have h2 := h1.connectedSpace (by fun_prop)
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstanceAs (Subsingleton (ConnectedComponents _)),
    ⟨ConnectedComponents.mk (g 0)⟩⟩

/-- Value. Two planes in space that cross have four patches, which are half-planes. -/
theorem card_patch_planes :
    Nat.card (Patch {p : ℝ × ℝ × ℝ | p.1 = 0} {p | p.2.1 = 0}) = 4 := by
  have key (b : Bool) (y : ℝ) : (∃ s, (if b then 1 else -1) * Real.exp s = y) ↔
      y ≠ 0 ∧ decide (0 < y) = b := by
    cases b
    · constructor
      · rintro ⟨s, rfl⟩
        simp [(Real.exp_pos s).le]
      · rintro ⟨h1, h2⟩
        have h3 : y < 0 := lt_of_le_of_ne (by simpa using h2) h1
        exact ⟨Real.log (-y), by rw [Real.exp_log (neg_pos.2 h3)]; simp⟩
    · constructor
      · rintro ⟨s, rfl⟩
        simp [Real.exp_pos s]
      · rintro ⟨-, h2⟩
        exact ⟨Real.log y, by rw [Real.exp_log (by simpa using h2)]; simp⟩
  have h1 : Nat.card (ConnectedComponents
      ({p : ℝ × ℝ × ℝ | p.1 = 0} \ {p | p.2.1 = 0} : Set _)) = 2 :=
    card_connectedComponents_of_sign (h := fun p => p.2.1) (by fun_prop) (fun p hp => hp.2)
      (fun b x => (0, (if b then 1 else -1) * Real.exp x.1, x.2)) (fun b => by fun_prop) fun b => by
        ext ⟨x, y, t⟩
        simpa [and_assoc, eq_comm] using fun _ => key b y
  have h2 : Nat.card (ConnectedComponents
      ({p : ℝ × ℝ × ℝ | p.2.1 = 0} \ {p | p.1 = 0} : Set _)) = 2 :=
    card_connectedComponents_of_sign (h := fun p => p.1) (by fun_prop) (fun p hp => hp.2)
      (fun b x => ((if b then 1 else -1) * Real.exp x.1, 0, x.2)) (fun b => by fun_prop) fun b => by
        ext ⟨x, y, t⟩
        simpa [and_comm, and_assoc, eq_comm] using fun _ => key b x
  have := Nat.finite_of_card_ne_zero (h1.trans_ne two_ne_zero)
  have := Nat.finite_of_card_ne_zero (h2.trans_ne two_ne_zero)
  rw [Patch, Nat.card_sum, h1, h2]

open ConnectedComponents unitInterval in
/-- If a set can be pushed into a subset, within itself and keeping the subset, then the inclusion
is a bijection between the components of the two. -/
theorem bijective_connectedComponentsMap {A B : Set X} (h : A ⊆ B) {H : B → I → B}
    (hH : Continuous fun x : B × I => H x.1 x.2) (h0 : ∀ x, H x 0 = x) (h1 : ∀ x, (H x 1 : X) ∈ A)
    (hA : ∀ x : B, (x : X) ∈ A → ∀ s, (H x s : X) ∈ A) :
    Function.Bijective (continuous_inclusion h).connectedComponentsMap := by
  have path {Y : Type _} [TopologicalSpace Y] {γ : I → Y} (hγ : Continuous γ) :
      mk (γ 0) = mk (γ 1) :=
    congrArg hγ.connectedComponentsMap (Subsingleton.elim (mk 0) (mk 1))
  have hr : Continuous fun x : B => (⟨H x 1, h1 x⟩ : A) :=
    Continuous.subtype_mk (by fun_prop) _
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := surjective_coe x
    obtain ⟨y, rfl⟩ := surjective_coe y
    have key (x : A) : hr.connectedComponentsMap (mk (inclusion h x)) = mk x := by
      have h2 := path (γ := fun s => (⟨H (inclusion h x) s, hA _ x.2 s⟩ : A))
        (Continuous.subtype_mk (by fun_prop) _)
      simp only [h0] at h2
      exact h2.symm
    rw [← key x, ← key y]
    exact congrArg _ hxy
  · intro x
    obtain ⟨x, rfl⟩ := surjective_coe x
    refine ⟨mk ⟨H x 1, h1 x⟩, ?_⟩
    have h2 := path (γ := fun s => H x s) (by fun_prop)
    simp only [h0] at h2
    exact h2.symm

open unitInterval in
/-- Link. The source takes an open neighbourhood `N` of the trace curves away. For two planes that
cross, each component of what then remains lies in one patch, and each patch contains one of them.
-/
theorem bijective_patch_planes :
    let S₁ : Set (ℝ × ℝ × ℝ) := {p | p.1 = 0}
    let S₂ : Set (ℝ × ℝ × ℝ) := {p | p.2.1 = 0}
    let N : Set (ℝ × ℝ × ℝ) := {p | |p.1| < 1 ∧ |p.2.1| < 1}
    ∃ (h₁ : S₁ \ N ⊆ S₁ \ S₂) (h₂ : S₂ \ N ⊆ S₂ \ S₁), Function.Bijective
      (Sum.map (continuous_inclusion h₁).connectedComponentsMap
        (continuous_inclusion h₂).connectedComponentsMap : _ → Patch S₁ S₂) := by
  intro S₁ S₂ N
  have key {y : ℝ} (hy : y ≠ 0) (s : I) : |y + s * (y / |y|)| = |y| + s := by
    rcases hy.lt_or_gt with h | h
    · rw [abs_of_neg h, div_neg, div_self hy, abs_of_neg (by linarith [s.2.1])]
      ring
    · rw [abs_of_pos h, div_self hy, abs_of_pos (by linarith [s.2.1])]
      ring
  have key0 {y : ℝ} (hy : y ≠ 0) (s : I) : y + s * (y / |y|) ≠ 0 :=
    abs_pos.1 (key hy s ▸ add_pos_of_pos_of_nonneg (abs_pos.2 hy) s.2.1)
  have key1 {y : ℝ} (hy : y ≠ 0) : ¬ |y + (1 : I) * (y / |y|)| < 1 := by
    rw [key hy]
    simp
  have key2 {y : ℝ} (hy : y ≠ 0) (s : I) (h : |y + s * (y / |y|)| < 1) : |y| < 1 := by
    rw [key hy] at h
    linarith [s.2.1]
  have h₁ : S₁ \ N ⊆ S₁ \ S₂ := fun p hp => ⟨hp.1, fun h => hp.2 (by simp_all [S₁, S₂, N])⟩
  have h₂ : S₂ \ N ⊆ S₂ \ S₁ := fun p hp => ⟨hp.1, fun h => hp.2 (by simp_all [S₁, S₂, N])⟩
  refine ⟨h₁, h₂, Function.Bijective.sumMap ?_ ?_⟩
  · refine bijective_connectedComponentsMap h₁ (H := fun p s =>
      ⟨(p.1.1, p.1.2.1 + s * (p.1.2.1 / |p.1.2.1|), p.1.2.2), p.2.1, key0 p.2.2 s⟩)
      (Continuous.subtype_mk ?_ _) (fun p => by simp) (fun p => ⟨p.2.1, fun h => key1 p.2.2 h.2⟩)
      fun p hp s => ⟨p.2.1, fun h => hp.2 ⟨h.1, key2 p.2.2 s h.2⟩⟩
    have (x : (S₁ \ S₂ : Set _) × I) : |x.1.1.2.1| ≠ 0 := abs_ne_zero.2 x.1.2.2
    fun_prop (disch := assumption)
  · refine bijective_connectedComponentsMap h₂ (H := fun p s =>
      ⟨(p.1.1 + s * (p.1.1 / |p.1.1|), p.1.2.1, p.1.2.2), p.2.1, key0 p.2.2 s⟩)
      (Continuous.subtype_mk ?_ _) (fun p => by simp) (fun p => ⟨p.2.1, fun h => key1 p.2.2 h.1⟩)
      fun p hp s => ⟨p.2.1, fun h => hp.2 ⟨key2 p.2.2 s h.1, h.2⟩⟩
    have (x : (S₂ \ S₁ : Set _) × I) : |x.1.1.1| ≠ 0 := abs_ne_zero.2 x.1.2.2
    fun_prop (disch := assumption)

/-- Value. A plane and two parallel planes that cross it have two trace curves. -/
theorem card_traceCurve_parallel_planes :
    Nat.card (TraceCurve {p : ℝ × ℝ × ℝ | p.1 = 0} {p | p.2.1 ^ 2 = 1}) = 2 := by
  have key (b : Bool) (y : ℝ) : (if b then 1 else -1) = y ↔ y ^ 2 = 1 ∧ decide (0 < y) = b := by
    constructor
    · rintro rfl
      cases b <;> norm_num
    · rintro ⟨h1, rfl⟩
      rcases sq_eq_one_iff.1 h1 with rfl | rfl <;> norm_num
  exact card_connectedComponents_of_sign (h := fun p => p.2.1) (by fun_prop)
    (fun p hp h => by simpa [show p.2.1 = 0 from h] using hp.2)
    (fun b x => (0, if b then 1 else -1, x.1)) (fun b => by fun_prop)
    fun b => by
      ext ⟨x, y, t⟩
      simpa [and_assoc, eq_comm] using fun _ => key b y

/-- Value. Disjoint surfaces have no trace curve. -/
theorem isEmpty_traceCurve {S₁ S₂ : Set X} (h : Disjoint S₁ S₂) : IsEmpty (TraceCurve S₁ S₂) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
  exact disjoint_left.1 h x.2.1 x.2.2

/-- Value. The patches of disjoint surfaces are the components of the surfaces. -/
theorem nonempty_patch_equiv {S₁ S₂ : Set X} (h : Disjoint S₁ S₂) :
    Nonempty (Patch S₁ S₂ ≃ ConnectedComponents S₁ ⊕ ConnectedComponents S₂) := by
  rw [Patch, h.sdiff_eq_left, h.sdiff_eq_right]
  exact ⟨Equiv.refl _⟩

/-- Property. The order of the two surfaces does not matter. -/
theorem nonempty_patch_swap (S₁ S₂ : Set X) : Nonempty (Patch S₁ S₂ ≃ Patch S₂ S₁) :=
  ⟨Equiv.sumComm _ _⟩

end PatchSanity

end Published3
