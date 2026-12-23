import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinned
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EndOrder
import Mathlib.Data.Fintype.Sort
import Mathlib.Logic.Equiv.Fintype

/-!
# Ends matched with pinning points

The ends of a tangle are matched with points of the boundary when every end goes to a point of its
edge and higher ends go to later points. Isotopy keeps the number of ends on every edge and such
matchings; there is at most one, and there is one when a positively ordered tangle pinned at the
points has as many ends on every edge.

## Main definitions

* `Canon.Skein.Tangle.SameEndCounts`
* `Canon.Skein.Tangle.IsMatched`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

namespace Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T T' : Tangle F}

/-- Two tangles have equally many ends on every boundary edge. -/
def SameEndCounts (T T' : Tangle F) : Prop := ∀ x, T.endsOn x = T'.endsOn x

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma sameBoundaryEdge_iff {x y : F} (hy : (𝓡∂ 2).IsBoundaryPoint y) :
    SameBoundaryEdge x y ↔
      connectedComponentIn ((𝓡∂ 2).boundary F) x = connectedComponentIn ((𝓡∂ 2).boundary F) y :=
  ⟨connectedComponentIn_eq, fun h => (congrArg (y ∈ ·) h).mpr (mem_connectedComponentIn hy)⟩

/-- Isotopy keeps the number of ends on every edge. -/
theorem IsIsotopic.sameEndCounts (h : T.IsIsotopic T') : T.SameEndCounts T' := fun x => by
  obtain ⟨f, hf, -, -⟩ := h.exists_endEquiv_isAbove
  exact Nat.card_congr (f.subtypeEquiv fun p =>
    ⟨fun hx => hx.trans (hf p), fun hx => hx.trans (hf p).symm⟩)

/-- Tangles with equally many ends on every edge have their ends in a bijection that keeps the
edges and the orders of the heights. -/
theorem SameEndCounts.exists_endEquiv (h : T.SameEndCounts T') :
    ∃ f : T.End ≃ T'.End,
      (∀ p, SameBoundaryEdge (T.endPoint p).proj.1 (T'.endPoint (f p)).proj.1) ∧
        ∀ p q, T.IsAbove p q → T'.IsAbove (f p) (f q) := by
  classical
  let edge : ∀ (T : Tangle F), T.End → Set F := fun T p =>
    connectedComponentIn ((𝓡∂ 2).boundary F) (T.endPoint p).proj.1
  have hedge : ∀ (T : Tangle F) (c : Set F) (p : T.End) (x : F),
      (𝓡∂ 2).IsBoundaryPoint x → connectedComponentIn ((𝓡∂ 2).boundary F) x = c →
      (SameBoundaryEdge x (T.endPoint p).proj.1 ↔ edge T p = c) := fun T c p x hx hc => by
    refine (sameBoundaryEdge_iff (T.isTangleBand.end_boundary p.1 p.2)).trans ?_
    rw [hc]
    exact eq_comm
  have hinj : ∀ (T : Tangle F) (c : Set F),
      Function.Injective fun p : {p // edge T p = c} => (T.endPoint p.1).height :=
    fun T c p q e => Subtype.ext <| by_contra fun hne => T.isTangleBand.heights_ne p.1 q.1 hne
      ((sameBoundaryEdge_iff (T.isTangleBand.end_boundary _ _)).2 (p.2.trans q.2.symm)) e
  have key : ∀ c : Set F, ∃ g : {p // edge T p = c} ≃ {p // edge T' p = c},
      ∀ p q, (T.endPoint p.1).height < (T.endPoint q.1).height →
        (T'.endPoint (g p).1).height < (T'.endPoint (g q).1).height := fun c => by
    have hcard : Fintype.card {p // edge T p = c} = Fintype.card {p // edge T' p = c} := by
      by_cases hc : ∃ x, (𝓡∂ 2).IsBoundaryPoint x ∧
          connectedComponentIn ((𝓡∂ 2).boundary F) x = c
      · obtain ⟨x, hx, hxc⟩ := hc
        have e := h x
        simp only [endsOn, hedge _ c _ x hx hxc, Nat.card_eq_fintype_card] at e
        exact e
      · have : ∀ T : Tangle F, IsEmpty {p // edge T p = c} := fun T =>
          ⟨fun p => hc ⟨_, T.isTangleBand.end_boundary _ _, p.2⟩⟩
        simp
    let e₁ := Equiv.ofInjective _ (hinj T c)
    let e₂ := Equiv.ofInjective _ (hinj T' c)
    let ψ := (monoEquivOfFin _ ((Fintype.card_congr e₁).symm.trans hcard)).symm.trans
      (monoEquivOfFin _ (Fintype.card_congr e₂).symm)
    refine ⟨e₁.trans (ψ.toEquiv.trans e₂.symm), fun p q hpq => ?_⟩
    have hval : ∀ y, (T'.endPoint (e₂.symm y).1).height = y.1 := fun y =>
      congrArg Subtype.val (e₂.apply_symm_apply y)
    have hlt : (ψ (e₁ p) : ℝ) < ψ (e₁ q) := ψ.strictMono (show e₁ p < e₁ q from hpq)
    simpa [hval] using hlt
  choose g hg using key
  let f : T.End ≃ T'.End := Equiv.ofFiberEquiv g
  have hf : ∀ p, edge T' (f p) = edge T p := fun p => (g (edge T p) ⟨p, rfl⟩).2
  refine ⟨f, fun p => (sameBoundaryEdge_iff (T'.isTangleBand.end_boundary _ _)).2 (hf p).symm, fun p
      q hpq => ?_⟩
  have hc := (sameBoundaryEdge_iff (T.isTangleBand.end_boundary _ _)).1 hpq.1
  refine ⟨(sameBoundaryEdge_iff (T'.isTangleBand.end_boundary _ _)).2
      (((hf p).trans hc).trans (hf q).symm), ?_⟩
  have hval : ∀ (c : Set F) (r : T.End) (hr : edge T r = c), f r = (g c ⟨r, hr⟩).1 := by
    rintro c r rfl
    rfl
  rw [hval _ p rfl, hval (edge T p) q hc.symm]
  exact hg _ ⟨p, rfl⟩ ⟨q, hc.symm⟩ hpq.2

end Tangle

variable {S : MarkedSurface} {T T' : Tangle S.punctured} {k : ℕ} {b : Fin k → S.punctured}

/-- Every end lies on the edge of its point, and higher ends belong to later points. -/
structure Tangle.IsMatched (T : Tangle S.punctured) (b : Fin k → S.punctured)
    (e : T.End ≃ Fin k) : Prop where
  sameEdge : ∀ p, SameBoundaryEdge (T.endPoint p).proj.1 (b (e p))
  precedes : ∀ p q, T.IsAbove p q → S.BoundaryPrecedes (b (e p)).1 (b (e q)).1

namespace Tangle.IsMatched

variable {e e' : T.End ≃ Fin k}

/-- A bijection of ends that keeps edges and height orders carries matchings along. -/
lemma comp {e₁ : T'.End ≃ Fin k} (h : T'.IsMatched b e₁) {f : T.End ≃ T'.End}
    (hf : ∀ p, SameBoundaryEdge (T.endPoint p).proj.1 (T'.endPoint (f p)).proj.1)
    (ha : ∀ p q, T.IsAbove p q → T'.IsAbove (f p) (f q)) : T.IsMatched b (f.trans e₁) :=
  ⟨fun p => (hf p).trans (h.sameEdge (f p)), fun p q hpq => h.precedes _ _ (ha p q hpq)⟩

/-- In matched tangles ends on one edge are above one another as the points follow each other. -/
lemma isAbove_of_precedes (h : T.IsMatched b e) (hb : ∀ i, HasMarkedCircle (b i)) {p q : T.End}
    (hs : SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint q).proj.1)
    (hpq : S.BoundaryPrecedes (b (e p)).1 (b (e q)).1) : T.IsAbove p q := by
  refine ⟨hs, ?_⟩
  rcases eq_or_ne p q with rfl | hne
  · exact absurd hpq (MarkedSurface.not_boundaryPrecedes_self (hb _))
  rcases lt_or_gt_of_ne (T.isTangleBand.heights_ne p q hne hs) with hlt | hgt
  · exact hlt
  · exact absurd (h.precedes q p ⟨hs.symm, hgt⟩)
      (MarkedSurface.not_boundaryPrecedes_symm (hb _) hpq)

/-- There is at most one matching. -/
theorem unique (hb : ∀ i, HasMarkedCircle (b i)) (h : T.IsMatched b e) (h' : T.IsMatched b e') :
    e = e' := by
  classical
  set π : T.End ≃ T.End := e.trans e'.symm
  have hπb : ∀ p, b (e' (π p)) = b (e p) := fun p => by simp [π]
  have hedge : ∀ p, SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint (π p)).proj.1 := fun p =>
    (h.sameEdge p).trans (hπb p ▸ (h'.sameEdge (π p)).symm)
  have hmono : ∀ p q, T.IsAbove p q ↔ T.IsAbove (π p) (π q) := fun p q => by
    constructor <;> intro hpq
    · exact h'.isAbove_of_precedes hb ((hedge p).symm.trans (hpq.1.trans (hedge q)))
        (by rw [hπb, hπb]; exact h.precedes p q hpq)
    · have := h'.precedes _ _ hpq
      rw [hπb, hπb] at this
      exact h.isAbove_of_precedes hb ((hedge p).trans (hpq.1.trans (hedge q).symm)) this
  have hrank : ∀ p, T.rank (π p) = T.rank p := fun p => by
    refine (Finset.card_equiv π fun r => ?_).symm
    simp [hmono p r]
  refine Equiv.ext fun p => ?_
  have hp : π p = p := by
    by_contra hne
    rcases lt_or_gt_of_ne (T.isTangleBand.heights_ne _ _ hne (hedge p).symm) with hlt | hgt
    · exact (rank_lt ⟨(hedge p).symm, hlt⟩).ne (hrank p).symm
    · exact (rank_lt ⟨hedge p, hgt⟩).ne (hrank p)
  exact (congrArg e' hp).symm.trans (e'.apply_symm_apply (e p)) |>.symm

end Tangle.IsMatched

/-- A positively ordered tangle pinned at the points is matched with them. -/
theorem Tangle.IsPositivelyOrdered.isMatched (h : T.IsPositivelyOrdered)
    (hinj : Function.Injective b) {e : T.End ≃ Fin k}
    (he : ∀ p, (T.endPoint p).proj.1 = b (e p)) : T.IsMatched b e := by
  refine ⟨fun p => he p ▸ T.sameBoundaryEdge_endPoint p, fun p q hpq => ?_⟩
  have hne : b (e p) ≠ b (e q) := fun h' => lt_irrefl (T.endPoint q).height <| by
    have hh := hpq.2
    rwa [e.injective (hinj h')] at hh
  have hs : SameBoundaryEdge (b (e p)) (b (e q)) := he p ▸ he q ▸ hpq.1
  refine (boundaryPrecedes_or hs hne).resolve_right fun hr => ?_
  exact lt_asymm hpq.2 (h q p (by rw [he, he]; exact hr))

/-- A link with as many ends on every edge as a positively ordered tangle pinned at the points is
matched with them. -/
theorem Tangle.SameEndCounts.exists_isMatched (h : T.SameEndCounts T')
    (hT' : T'.IsPositivelyOrdered)
    (hinj : Function.Injective b) (hpin : T'.IsPinned b) : ∃ e, T.IsMatched b e := by
  obtain ⟨e, he⟩ := hpin
  obtain ⟨f, hf, ha⟩ := h.exists_endEquiv
  exact ⟨_, (hT'.isMatched hinj he).comp hf ha⟩

/-- Isotopy keeps matchings. -/
theorem Tangle.IsIsotopic.exists_isMatched (h : T.IsIsotopic T') {e : T'.End ≃ Fin k}
    (he : T'.IsMatched b e) : ∃ e₀, T.IsMatched b e₀ := by
  obtain ⟨f, hf, ha, -⟩ := h.exists_endEquiv_isAbove
  exact ⟨_, he.comp hf fun p q => (ha p q).1⟩

end Canon.Skein

end
