import Mathlib.Topology.Subpath

/-!
# Injective paths made of injective paths

Injective paths that meet only where they are joined give an injective path. An injective path
between points of two disjoint injective paths can be cut back where it first meets them, so as
to give an injective path between their other ends.

## Main results

* `Canon.injective_trans`
* `Canon.exists_injective_path_between_ends`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Injective paths which share only the point where they are joined give an injective path. -/
theorem injective_trans {p q r : X} {P : Path p q} {Q : Path q r}
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (h : range P ∩ range Q ⊆ {q}) : Function.Injective (P.trans Q) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  have hmeet : ∀ {s t : I}, P s = Q t → (s : ℝ) = 1 ∧ (t : ℝ) = 0 := fun {s t} he ↦ by
    have hq : P s = q := h ⟨⟨s, rfl⟩, t, he.symm⟩
    exact ⟨congrArg Subtype.val (hP (hq.trans P.target.symm)),
      congrArg Subtype.val (hQ ((he.symm.trans hq).trans Q.source.symm))⟩
  split_ifs at hst with hs ht ht
  · have := congrArg Subtype.val (hP hst)
    exact Subtype.ext (by simpa using this)
  · obtain ⟨h₁, h₂⟩ := hmeet hst
    simp only at h₁ h₂
    exact absurd (by linarith) ht
  · obtain ⟨h₁, h₂⟩ := hmeet hst.symm
    simp only at h₁ h₂
    exact absurd (by linarith) hs
  · have := congrArg Subtype.val (hQ hst)
    exact Subtype.ext (by simpa using this)

/-- The part of an injective path between two different moments is injective. -/
theorem injective_subpath {x y : X} {γ : Path x y} (hγ : Injective γ) {s t : I} (hst : s ≠ t) :
    Injective (γ.subpath s t) := fun p q h => by
  have h' := congrArg Subtype.val (hγ h)
  simp only [Set.Icc.convexComb] at h'
  refine Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 fun e : (t : ℝ) = s =>
    hst (Subtype.ext e.symm)) ?_)
  linarith

/-- An injective path between points of two disjoint injective paths gives, cut back where it
first meets them, an injective path between their first points. -/
theorem exists_injective_path_between_ends [T2Space X] {a b x y : X} {α : Path a x}
    {ω : Path b y} {γ : Path x y} (hα : Injective α) (hω : Injective ω) (hγ : Injective γ)
    (hαω : Disjoint (range α) (range ω)) (ha : a ∉ range γ) (hb : b ∉ range γ) :
    ∃ δ : Path a b, Injective δ ∧ range δ ⊆ range α ∪ range γ ∪ range ω := by
  obtain ⟨s, hs, hsmin⟩ := ((isCompact_range γ.continuous).isClosed.preimage
    α.continuous).isCompact.exists_isLeast ⟨1, 0, γ.source.trans α.target.symm⟩
  obtain ⟨t, ht, htmin⟩ := ((isCompact_range γ.continuous).isClosed.preimage
    ω.continuous).isCompact.exists_isLeast ⟨1, 1, γ.target.trans ω.target.symm⟩
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq⟩ := ht
  have hs0 : (0 : I) ≠ s := fun e => ha ⟨p, by rw [hp, ← e, α.source]⟩
  have ht0 : (0 : I) ≠ t := fun e => hb ⟨q, by rw [hq, ← e, ω.source]⟩
  have hpq : p ≠ q := fun e =>
    disjoint_left.1 hαω ⟨s, hp.symm⟩ ⟨t, by rw [e, hq]⟩
  let δ₁ : Path a (γ p) := (α.subpath 0 s).cast α.source.symm hp
  let δ₂ : Path (γ p) (γ q) := γ.subpath p q
  let δ₃ : Path (γ q) b := ((ω.subpath 0 t).cast ω.source.symm hq).symm
  have h₁ : range δ₁ ⊆ α '' {u | u ≤ s} := by
    show range (α.subpath 0 s) ⊆ _
    rw [Path.range_subpath, uIcc_of_le (zero_le (a := s))]
    exact image_mono fun u hu => hu.2
  have h₂ : range δ₂ ⊆ range γ := range_subset_iff.2 fun u => mem_range_self _
  have h₃ : range δ₃ ⊆ ω '' {u | u ≤ t} := by
    rw [Path.symm_range]
    show range (ω.subpath 0 t) ⊆ _
    rw [Path.range_subpath, uIcc_of_le (zero_le (a := t))]
    exact image_mono fun u hu => hu.2
  have hi₁₂ : Injective (δ₁.trans δ₂) := by
    refine injective_trans (injective_subpath hα hs0) (injective_subpath hγ hpq) fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := h₁ hz.1
    rw [le_antisymm hu (hsmin (h₂ hz.2)), mem_singleton_iff, hp]
  have hi₃ : Injective δ₃ := by
    intro u v e
    exact unitInterval.symm_bijective.injective (injective_subpath hω ht0 e)
  refine ⟨(δ₁.trans δ₂).trans δ₃, injective_trans hi₁₂ hi₃ fun z hz => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := h₃ hz.2
    rcases (Path.trans_range δ₁ δ₂).le hz.1 with h | h
    · obtain ⟨u, -, e⟩ := h₁ h
      exact absurd (mem_range_self v) (disjoint_left.1 hαω ⟨u, e⟩)
    · rw [le_antisymm hv (htmin (h₂ h)), mem_singleton_iff, hq]
  · rw [Path.trans_range, Path.trans_range]
    exact union_subset_union (union_subset_union (h₁.trans (image_subset_range _ _)) h₂)
      (h₃.trans (image_subset_range _ _))

end Canon

end
