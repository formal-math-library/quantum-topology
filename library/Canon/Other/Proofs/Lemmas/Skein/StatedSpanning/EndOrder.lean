import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.IncreasingStates
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isotopy keeps edges and height orders of ends

In an isotopy of tangles every end moves in its boundary edge and the order of the heights of the
ends on one edge stays the same. Hence stated tangles with increasing states on isotopic tangles
are isotopic as soon as they have the same number of signs `+` on every edge.

## Main definitions

* `Canon.Skein.StatedTangle.plusOn`

## Main results

* `Canon.Skein.Tangle.IsIsotopic.exists_endEquiv_isAbove`
* `Canon.Skein.StatedTangle.IsIncreasing.isIsotopic`
-/

noncomputable section

open Set Finset
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

/-- An end is on its own edge. -/
lemma sameBoundaryEdge_endPoint (T : Tangle F) (p : T.End) :
    SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint p).proj.1 :=
  mem_connectedComponentIn (T.isTangleBand.end_boundary p.1 p.2)

/-- In a family of tangles an end stays on its edge, and so do the relations of height. -/
lemma IsotopicVia.endEquiv_spec {T T' : Tangle F} {e : Fin T.numArcs ≃ Fin T'.numArcs}
    {r : Fin T.numArcs → Bool} (h : T.IsotopicVia T' e r) :
    (∀ p : T.End, SameBoundaryEdge (T.endPoint p).proj.1
      (T'.endPoint (e p.1, xor (r p.1) p.2)).proj.1) ∧
    ∀ p q : T.End, T.IsAbove p q ↔
      T'.IsAbove (e p.1, xor (r p.1) p.2) (e q.1, xor (r q.1) q.2) := by
  obtain ⟨e', r', Φ, Ψ, -, hΨ, hb, -, h0, -, h1⟩ := h
  let g : T.End → ℝ → F × ℝ := fun p σ => (Ψ p.1 (σ, endTime p.2)).proj
  have hg : ∀ p, Continuous (g p) := fun p =>
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp
      ((hΨ p.1).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun σ => ⟨mem_univ _, endTime_mem p.2⟩)
  have hedge : ∀ p σ τ, SameBoundaryEdge (g p σ).1 (g p τ).1 := fun p σ τ =>
    (isPreconnected_range (continuous_fst.comp (hg p))).subset_connectedComponentIn ⟨σ, rfl⟩
      (range_subset_iff.2 fun s => (hb s).end_boundary p.1 p.2) ⟨τ, rfl⟩
  have g0 : ∀ p : T.End, g p 0 = (T.endPoint p).proj := fun p =>
    congrArg (fun x => x.proj) (h0 _ _ (endTime_mem p.2))
  have g1 : ∀ p : T.End, g p 1 = (T'.endPoint (e p.1, xor (r p.1) p.2)).proj := fun p => by
    refine congrArg (fun x => x.proj) ((h1 _ _ (endTime_mem p.2)).trans ?_)
    cases p.2 <;> cases r p.1 <;> simp [Tangle.endPoint, endTime]
  have htrans : ∀ {x y z : F}, SameBoundaryEdge x y → SameBoundaryEdge y z →
      SameBoundaryEdge x z := fun hxy hyz => by
    unfold SameBoundaryEdge at *
    rw [connectedComponentIn_eq hxy]
    exact hyz
  refine ⟨fun p => by simpa only [g0, g1] using hedge p 0 1, fun p q => ?_⟩
  have key : ∀ σ τ, SameBoundaryEdge (g p σ).1 (g q σ).1 → (g p σ).2 < (g q σ).2 →
      SameBoundaryEdge (g p τ).1 (g q τ).1 ∧ (g p τ).2 < (g q τ).2 := by
    intro σ τ hσ hlt
    rcases eq_or_ne p q with rfl | hpq
    · exact absurd hlt (lt_irrefl _)
    have hall : ∀ s, SameBoundaryEdge (g p s).1 (g q s).1 := fun s =>
      htrans (hedge p s σ) (htrans hσ (hedge q σ s))
    refine ⟨hall τ, lt_of_not_ge fun hle => ?_⟩
    have hc : Continuous fun s => (g q s).2 - (g p s).2 :=
      (continuous_snd.comp (hg q)).sub (continuous_snd.comp (hg p))
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := τ) (b := σ) hc.continuousOn
      (mem_uIcc.2 (.inl ⟨sub_nonpos.2 hle, (sub_pos.2 hlt).le⟩))
    exact (hb s).heights_ne p q hpq (hall s) (sub_eq_zero.1 hs).symm
  have h01 := key 0 1
  have h10 := key 1 0
  simp only [g0, g1] at h01 h10
  exact ⟨fun h => h01 h.1 h.2, fun h => h10 h.1 h.2⟩

/-- Isotopic tangles have corresponding ends on the same edges, in the same order of heights, and
states that correspond give isotopic stated tangles. -/
theorem IsIsotopic.exists_endEquiv_isAbove {T T' : Tangle F} (h : T.IsIsotopic T') :
    ∃ f : T.End ≃ T'.End,
      (∀ p, SameBoundaryEdge (T.endPoint p).proj.1 (T'.endPoint (f p)).proj.1) ∧
      (∀ p q, T.IsAbove p q ↔ T'.IsAbove (f p) (f q)) ∧
      ∀ s : T'.End → ℤˣ, StatedTangle.IsIsotopic
        (⟨T, fun p => s (f p)⟩ : StatedTangle F) ⟨T', s⟩ := by
  induction h with
  | refl T => exact ⟨Equiv.refl _, T.sameBoundaryEdge_endPoint, fun _ _ => .rfl, fun _ => .refl _⟩
  | symm T T' _ ih =>
    obtain ⟨f, hf, hab, hs⟩ := ih
    refine ⟨f.symm, fun q => ?_, fun p q => by
      rw [hab, f.apply_symm_apply, f.apply_symm_apply], fun s => ?_⟩
    · have e := hf (f.symm q)
      rw [f.apply_symm_apply] at e
      unfold SameBoundaryEdge at e ⊢
      rw [← connectedComponentIn_eq e]
      exact T.sameBoundaryEdge_endPoint _
    · have e := hs fun q => s (f.symm q)
      simp only [Equiv.symm_apply_apply] at e
      exact e.symm _ _
  | trans T T' T'' _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, hab, hs⟩ := ih₁
    obtain ⟨g, hg, hab', ht⟩ := ih₂
    exact ⟨f.trans g, fun p => by
        unfold SameBoundaryEdge at hf hg ⊢
        rw [connectedComponentIn_eq (hf p)]
        exact hg (f p),
      fun p q => (hab p q).trans (hab' _ _),
      fun s => (hs fun q => s (g q)).trans _ _ _ (ht s)⟩
  | rel T T' h =>
    obtain ⟨e, r, h⟩ := h
    let f : T.End ≃ T'.End :=
      { toFun := fun p => (e p.1, xor (r p.1) p.2)
        invFun := fun q => (e.symm q.1, xor (r (e.symm q.1)) q.2)
        left_inv := fun p => by simp
        right_inv := fun q => by simp }
    exact ⟨f, h.endEquiv_spec.1, h.endEquiv_spec.2,
      fun s => .rel _ _ ⟨e, r, h, fun _ _ => rfl⟩⟩

end Tangle

namespace StatedTangle

/-- The number of ends with sign `+` on the boundary edge of a point. -/
def plusOn (α : StatedTangle F) (x : F) : ℕ :=
  Nat.card {p : α.End // SameBoundaryEdge x (α.endPoint p).proj.1 ∧ α.state p = 1}

/-- Increasing states are determined by the numbers of signs `+` on the edges. -/
lemma IsIncreasing.state_eq {T : Tangle F} {s s' : T.End → ℤˣ} (h : IsIncreasing ⟨T, s⟩)
    (h' : IsIncreasing ⟨T, s'⟩) (hn : ∀ x, plusOn ⟨T, s⟩ x = plusOn ⟨T, s'⟩ x) : s = s' := by
  classical
  suffices H : ∀ {s s' : T.End → ℤˣ}, IsIncreasing ⟨T, s⟩ → IsIncreasing ⟨T, s'⟩ →
      (∀ x, plusOn ⟨T, s⟩ x = plusOn ⟨T, s'⟩ x) → ∀ p, s p = 1 → s' p = 1 by
    funext p
    rcases Int.units_eq_one_or (s p) with hp | hp
    · rw [hp, H h h' hn p hp]
    · rcases Int.units_eq_one_or (s' p) with hp' | hp'
      · rw [hp', H h' h (fun x => (hn x).symm) p hp']
      · rw [hp, hp']
  intro s s' h h' hn p hp
  by_contra hp'
  set x := (T.endPoint p).proj.1
  let A : (T.End → ℤˣ) → Finset T.End := fun t =>
    {q | SameBoundaryEdge x (T.endPoint q).proj.1 ∧ t q = 1}
  have hcard : (A s).card = (A s').card := by
    have := hn x
    simp only [plusOn, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  refine (Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2
    ⟨p, Finset.mem_filter.2 ⟨mem_univ _, T.sameBoundaryEdge_endPoint p, hp⟩,
      fun hm => hp' (Finset.mem_filter.1 hm).2.2⟩) : (A s').card < (A s).card).ne' hcard
  obtain ⟨-, hq, hq'⟩ := Finset.mem_filter.1 hq
  refine Finset.mem_filter.2 ⟨mem_univ _, hq, ?_⟩
  have hne : p ≠ q := fun e => hp' (e ▸ hq')
  have hsymm : SameBoundaryEdge (T.endPoint q).proj.1 x := by
    unfold SameBoundaryEdge at hq ⊢
    rw [← connectedComponentIn_eq hq]
    exact T.sameBoundaryEdge_endPoint p
  rcases lt_or_gt_of_ne (T.isTangleBand.heights_ne p q hne hq) with hlt | hgt
  · have hle : s p ≤ s q := h p q ⟨hq, hlt⟩
    rw [hp] at hle
    rcases Int.units_eq_one_or (s q) with hs | hs
    · exact hs
    · rw [hs] at hle; exact absurd hle (by decide)
  · have hle : s' q ≤ s' p := h' q p ⟨hsymm, hgt⟩
    rw [hq', (Int.units_eq_one_or (s' p)).resolve_left hp'] at hle
    exact absurd hle (by decide)

/-- Stated tangles with increasing states on isotopic tangles are isotopic when they have as many
signs `+` on every edge. -/
theorem IsIncreasing.isIsotopic {α β : StatedTangle F} (h : α.IsIncreasing)
    (h' : β.IsIncreasing) (hT : α.toTangle.IsIsotopic β.toTangle)
    (hn : ∀ x, α.plusOn x = β.plusOn x) : α.IsIsotopic β := by
  obtain ⟨f, hf, hab, hs⟩ := hT.exists_endEquiv_isAbove
  have h'' : IsIncreasing (⟨α.toTangle, fun p => β.state (f p)⟩ : StatedTangle F) :=
    fun p q hpq => h' _ _ ((hab p q).1 hpq)
  have e : α.state = fun p => β.state (f p) := h.state_eq h'' fun x => by
    refine (hn x).trans (Nat.card_congr (f.subtypeEquiv fun p => ?_)).symm
    refine and_congr ⟨fun hp => ?_, fun hp => ?_⟩ Iff.rfl
    · unfold SameBoundaryEdge at *
      rw [connectedComponentIn_eq hp]
      exact hf p
    · unfold SameBoundaryEdge at *
      rw [connectedComponentIn_eq hp, ← connectedComponentIn_eq (hf p)]
      exact α.toTangle.sameBoundaryEdge_endPoint p
  have := hs β.state
  rwa [← e] at this

end StatedTangle

end Canon.Skein

end
