import Canon.Other.Proofs.Skein.Stated.Algebra
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Spanning by diagrams with increasing states

A stated tangle has increasing states when along each boundary edge the signs increase with the
height. Suppose the classes of stated tangles are combinations of classes of members of a family
of tangles with no more ends over each edge, and that two consecutive ends with the higher one
`-` and the lower one `+` can be exchanged up to a tangle without those ends. Then the members
of the family with increasing states suffice, with the same bounds on the ends.

## Main definitions

* `Canon.Skein.StatedTangle.IsIncreasing`
* `Canon.Skein.Tangle.endsOn`

## Main results

* `Canon.Skein.StatedSkeinAlgebra.mk_mem_span_increasing`
-/

noncomputable section

open Set Finset
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

/-- The number of ends of a tangle on the boundary edge of a point. -/
def endsOn (T : Tangle F) (x : F) : ℕ :=
  Nat.card {p : T.End // SameBoundaryEdge x (T.endPoint p).proj.1}

/-- Points on one boundary edge have as many ends on their edges. -/
lemma endsOn_eq_of_sameBoundaryEdge (T : Tangle F) {x y : F} (h : SameBoundaryEdge x y) :
    T.endsOn x = T.endsOn y := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  unfold SameBoundaryEdge at h ⊢
  rw [connectedComponentIn_eq h]

/-- The end `q` lies above the end `p` on one boundary edge. -/
def IsAbove (T : Tangle F) (p q : T.End) : Prop :=
  SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint q).proj.1 ∧
    (T.endPoint p).height < (T.endPoint q).height

/-- Lying above is transitive. -/
lemma IsAbove.trans {T : Tangle F} {p q r : T.End} (h : T.IsAbove p q) (h' : T.IsAbove q r) :
    T.IsAbove p r := by
  refine ⟨?_, h.2.trans h'.2⟩
  unfold SameBoundaryEdge
  rw [connectedComponentIn_eq h.1]
  exact h'.1

open Classical in
/-- The number of ends above an end on its edge. -/
def rank (T : Tangle F) (p : T.End) : ℕ :=
  #{r | T.IsAbove p r}

/-- An end above another one has a smaller rank. -/
lemma rank_lt {T : Tangle F} {p q : T.End} (h : T.IsAbove p q) : T.rank q < T.rank p := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨q, ?_, ?_⟩)
  · exact fun r hr => Finset.mem_filter.2 ⟨mem_univ _, h.trans (Finset.mem_filter.1 hr).2⟩
  · exact Finset.mem_filter.2 ⟨mem_univ _, h⟩
  · exact fun hq => lt_irrefl _ (Finset.mem_filter.1 hq).2.2

end Tangle

namespace StatedTangle

/-- Along every boundary edge the signs increase with the height. -/
def IsIncreasing (α : StatedTangle F) : Prop :=
  ∀ p q, α.toTangle.IsAbove p q → α.state p ≤ α.state q

open Classical in
/-- The sum of the ranks of the ends with sign `+`; the lower it is, the closer the states are to
increasing ones. -/
def disorder (α : StatedTangle F) : ℕ :=
  ∑ p, if α.state p = 1 then α.toTangle.rank p else 0

/-- States that do not increase have two neighbours, the higher `-` and the lower `+`. -/
lemma exists_descent {α : StatedTangle F} (h : ¬α.IsIncreasing) :
    ∃ p q, α.toTangle.IsAbove p q ∧ α.state p = 1 ∧ α.state q = -1 ∧
      ∀ r, α.toTangle.IsAbove p r → ¬α.toTangle.IsAbove r q := by
  classical
  simp only [IsIncreasing, not_forall] at h
  obtain ⟨p₀, q₀, h₀, hle⟩ := h
  let s : Finset (α.End × α.End) :=
    {x | α.toTangle.IsAbove x.1 x.2 ∧ α.state x.1 = 1 ∧ α.state x.2 = -1}
  have hne : (p₀, q₀) ∈ s := by
    rcases Int.units_eq_one_or (α.state p₀) with hp | hp <;>
      rcases Int.units_eq_one_or (α.state q₀) with hq | hq <;>
      first | exact Finset.mem_filter.2 ⟨mem_univ _, h₀, hp, hq⟩ |
        exact absurd (by rw [hp, hq] <;> decide) hle
  obtain ⟨⟨p, q⟩, hpq, hmin⟩ :=
    s.exists_min_image (fun x => α.toTangle.rank x.1 - α.toTangle.rank x.2) ⟨_, hne⟩
  obtain ⟨-, hab, hp, hq⟩ := Finset.mem_filter.1 hpq
  refine ⟨p, q, hab, hp, hq, fun r hr hr' => ?_⟩
  have h₁ := Tangle.rank_lt hr
  have h₂ := Tangle.rank_lt hr'
  rcases Int.units_eq_one_or (α.state r) with hs | hs
  · have := hmin (r, q) (Finset.mem_filter.2 ⟨mem_univ _, hr', hs, hq⟩)
    simp only at this
    omega
  · have := hmin (p, r) (Finset.mem_filter.2 ⟨mem_univ _, hr, hp, hs⟩)
    simp only at this
    omega

/-- Exchanging a `+` below with a `-` above lowers the disorder. -/
lemma disorder_swap_lt {α : StatedTangle F} {p q : α.End} (h : α.toTangle.IsAbove p q)
    (hp : α.state p = 1) (hq : α.state q = -1) :
    disorder ⟨α.toTangle, α.state ∘ Equiv.swap p q⟩ < α.disorder := by
  classical
  have hne : p ≠ q := fun e => lt_irrefl _ (e ▸ h.2)
  have hq' : α.state q ≠ 1 := by rw [hq]; decide
  simp only [disorder]
  rw [← Finset.add_sum_erase _ _ (mem_univ p), ← Finset.add_sum_erase _ _ (mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, mem_univ q⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, mem_univ q⟩)]
  have hrest : ∀ r ∈ (univ.erase p).erase q, (α.state ∘ Equiv.swap p q) r = α.state r := fun r hr =>
    congrArg α.state (Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
      (Finset.mem_erase.1 hr).1)
  rw [Finset.sum_congr rfl fun r hr => by rw [hrest r hr]]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, if_pos hp,
    if_neg hq']
  have := Tangle.rank_lt h
  omega

end StatedTangle

variable (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R] (u : Rˣ)

namespace StatedSkeinAlgebra

/-- If the tangles of a family span, keeping bounds on the ends, and two consecutive ends with the
higher one `-` and the lower one `+` can be exchanged up to tangles with fewer ends, then the
members with increasing states span with the same bounds. -/
theorem mk_mem_span_increasing (P : Tangle F → Prop)
    (hspan : ∀ α : StatedTangle F, mk o u α ∈ Submodule.span R {x | ∃ β : StatedTangle F,
      P β.toTangle ∧ (∀ y, β.endsOn y ≤ α.endsOn y) ∧ β.numArcs ≤ α.numArcs ∧ x = mk o u β})
    (hswap : ∀ (α : StatedTangle F) (p q : α.End), α.toTangle.IsAbove p q →
      α.state p = 1 → α.state q = -1 →
      (∀ r, α.toTangle.IsAbove p r → ¬α.toTangle.IsAbove r q) →
      mk o u α ∈ Submodule.span R (insert (mk o u ⟨α.toTangle, α.state ∘ Equiv.swap p q⟩)
        {x | ∃ β : StatedTangle F, (∀ y, β.endsOn y ≤ α.endsOn y) ∧ β.numArcs < α.numArcs ∧
          x = mk o u β}))
    (α : StatedTangle F) :
    mk o u α ∈ Submodule.span R {x | ∃ β : StatedTangle F, P β.toTangle ∧ β.IsIncreasing ∧
      (∀ y, β.endsOn y ≤ α.endsOn y) ∧ β.numArcs ≤ α.numArcs ∧ x = mk o u β} := by
  induction hn : α.numArcs using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    refine Submodule.span_le.2 ?_ (hspan α)
    rintro _ ⟨β, hP, hends, hle, rfl⟩
    induction hd : β.disorder using Nat.strong_induction_on generalizing β with
    | _ d ihd =>
      by_cases hinc : β.IsIncreasing
      · exact Submodule.subset_span ⟨β, hP, hinc, hends, hn ▸ hle, rfl⟩
      obtain ⟨p, q, hab, hp, hq, hadj⟩ := StatedTangle.exists_descent hinc
      refine Submodule.span_le.2 ?_ (hswap β p q hab hp hq hadj)
      rintro _ (rfl | ⟨γ, hγ, hlt, rfl⟩)
      · exact ihd _ (hd ▸ StatedTangle.disorder_swap_lt hab hp hq) _ hP hends hle rfl
      · refine Submodule.span_mono ?_ (ih _ (by omega) γ rfl)
        rintro _ ⟨δ, hP', hinc', hδ, hδle, rfl⟩
        exact ⟨δ, hP', hinc', fun y => (hδ y).trans ((hγ y).trans (hends y)), by omega, rfl⟩

end StatedSkeinAlgebra

end Canon.Skein

end
