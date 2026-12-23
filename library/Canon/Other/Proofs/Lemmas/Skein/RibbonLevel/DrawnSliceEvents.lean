import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnPass
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChartStable

/-!
# Kinds of events on a chart

Where no strand of a chart begins or ends and no coupon lies, every vertex is passed.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.exists_pass`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}

/-- An event is passed or is an extremum or a coupon. -/
theorem event_cases (L : Layout S) (a : S.EventNode) :
    (∃ x, (L.eventAt a).event = .pass x) ∨ (∃ x, (L.eventAt a).event = .minimum x) ∨
      (∃ x, (L.eventAt a).event = .maximum x) ∨ ∃ c, a = .inr c := by
  rcases a with v | c
  · by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1
    · exact .inl ⟨_, congrArg Shape.NodeEvent.event (L.eventAt_pass_up p₀ p₁)⟩
    · exact .inr (.inr (.inl ⟨_, congrArg Shape.NodeEvent.event (L.eventAt_maximum p₀ p₁)⟩))
    · exact .inr (.inl ⟨_, congrArg Shape.NodeEvent.event (L.eventAt_minimum p₀ p₁)⟩)
    · exact .inl ⟨_, congrArg Shape.NodeEvent.event (L.eventAt_pass_down p₀ p₁)⟩
  · exact .inr (.inr (.inr ⟨c, rfl⟩))

variable (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes) (hreg : L.IsRegular)
include hR hL hs hreg

/-- A minimum is the lower end of a strand. -/
theorem IsRead.exists_lo_of_minimum {a : S.EventNode} {x : TangleEnd κ}
    (hg : (L.eventAt a).event = .minimum x) : ∃ i, C.lo i = L.height a := by
  have h2 : (L.eventAt a).event.tgt.length = 2 := by rw [hg]; rfl
  have h0 : (L.eventAt a).event.src.length = 0 := by rw [hg]; rfl
  exact ⟨_, hR.lo_eq hL hs hreg ⟨0, by omega⟩ fun j => absurd j.2 (by omega)⟩

/-- A maximum is the upper end of a strand. -/
theorem IsRead.exists_hi_of_maximum {a : S.EventNode} {x : TangleEnd κ}
    (hg : (L.eventAt a).event = .maximum x) : ∃ i, C.hi i = L.height a := by
  have h2 : (L.eventAt a).event.src.length = 2 := by rw [hg]; rfl
  have h0 : (L.eventAt a).event.tgt.length = 0 := by rw [hg]; rfl
  exact ⟨_, hR.hi_eq hL hs hreg ⟨0, by omega⟩ fun j => absurd j.2 (by omega)⟩

/-- Where no strand ends and no coupon is, every event is passed. -/
theorem IsRead.exists_pass {a : S.EventNode} (hlo : ∀ i, C.lo i ≠ L.height a)
    (hhi : ∀ i, C.hi i ≠ L.height a) (hno : ∀ c, a ≠ .inr c) :
    ∃ x, (L.eventAt a).event = .pass x := by
  rcases L.event_cases a with h | ⟨x, h⟩ | ⟨x, h⟩ | ⟨c, h⟩
  · exact h
  · obtain ⟨i, hi⟩ := hR.exists_lo_of_minimum hL hs hreg h
    exact absurd hi (hlo i)
  · obtain ⟨i, hi⟩ := hR.exists_hi_of_maximum hL hs hreg h
    exact absurd hi (hhi i)
  · exact absurd h (hno c)

omit hR hL hs hreg in
/-- Strands that reach across a slab do not end inside it. -/
theorem ne_end_of_spanning {p q : ℝ} {A B : List (Fin C.size)}
    (hAB : C.IsSpanning p q (A ++ B)) {i : Fin C.size} (hi : i ∈ A ++ B) {a : S.EventNode}
    (ha : L.height a ∈ Ioo p q) : C.lo i ≠ L.height a ∧ C.hi i ≠ L.height a :=
  ⟨((hAB i hi).1.trans_lt ha.1).ne, (ha.2.trans_le (hAB i hi).2).ne'⟩

end Layout

end Canon.Skein.RibbonLevel

end
