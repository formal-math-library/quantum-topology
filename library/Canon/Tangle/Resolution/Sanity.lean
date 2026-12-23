import Canon.Tangle.Resolution
import Canon.Tangle.KauffmanBracket.Sanity

/-!
# Tests for resolutions of a tangle diagram

* A resolved diagram has no crossings; its arcs and closed curves are those from which the
  Kauffman bracket `TangleB.PD.bracket` is built, and the bracket is the sum over the resolutions.
* Values: the two resolutions of a crossing, for either strand in front; the two resolutions of a
  curl; the four resolutions of two strands that cross twice; the resolutions of the diagram of
  the Hopf link; diagrams without crossings.
* The two resolutions of a crossing are different diagrams, and changing the crossing exchanges
  them; a diagram with `k` crossings has `2 ^ k` choices of resolutions; a resolved diagram is
  its own resolution; the curves of a resolution of a diagram drawn in the strip do not cross.
-/

namespace TangleB

namespace PD

open Example LaurentPolynomial

variable {a b : ℕ}

/-! ### The resolved diagram -/

/-- A resolved diagram has no crossings. -/
theorem numCrossings_resolution (D : PD a b) (s : D.Crossing → Bool) :
    (D.resolution s).numCrossings = 0 :=
  rfl

/-- The arcs and the closed curves of a resolved diagram are the curves of the resolution from
which the Kauffman bracket is built: the arc from the end point `p` ends at `D.partner s p`, and
there are `D.numCircles s` closed curves. -/
theorem resolution_edge_loops (D : PD a b) (s : D.Crossing → Bool) :
    (∀ p, (D.resolution s).edge (Sum.inr p) = Sum.inr (D.partner s p)) ∧
      (D.resolution s).loops = D.numCircles s :=
  ⟨fun _ => rfl, rfl⟩

/-- **The Kauffman bracket is the sum over the resolutions.**  The coefficient of a crossingless
pairing `τ` in the bracket of `D` is the sum, over the resolutions of `D` whose arcs pair the end
points as `τ` does, of `(-q⁻¹)` to the number of `1`-resolutions times `q + q⁻¹` to the number of
closed curves of the resolved diagram. -/
theorem bracket_apply_resolution (D : PD a b) (τ : TemperleyLiebB.Diagram a b) :
    D.bracket τ = ∑ s ∈ Finset.univ.filter (fun s : D.Crossing → Bool =>
        ∀ p, (D.resolution s).edge (Sum.inr p) = Sum.inr (τ.1 p)),
      (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ (D.resolution s).loops := by
  classical
  rw [bracket_apply]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun s _ => rfl
  constructor
  · intro e p
    exact congrArg Sum.inr (congrFun e p)
  · intro e
    funext p
    exact Sum.inr_injective (e p)

/-- A diagram with `k` crossings has `2 ^ k` choices of resolutions. -/
theorem card_resolutions (D : PD a b) :
    Fintype.card (D.Crossing → Bool) = 2 ^ D.numCrossings :=
  card_state D

/-! ### Values -/

/-- Value. At the crossing whose strand from the lower left to the upper right is in front, the
`0`-resolution joins each bottom end point to the top end point above it, and the `1`-resolution
joins the two bottom end points and the two top end points. -/
theorem resolution_crossing_true :
    (∀ p, ((crossing true).resolution fun _ => false).edge (Sum.inr p) =
        Sum.inr (TemperleyLiebB.idPartner 2 p)) ∧
      ((crossing true).resolution fun _ => true).edge (Sum.inr (Sum.inl 0)) =
        Sum.inr (Sum.inl 1) ∧
      ((crossing true).resolution fun _ => true).edge (Sum.inr (Sum.inr 0)) =
        Sum.inr (Sum.inr 1) := by
  decide

/-- Value. Changing the crossing exchanges its two resolutions: with the other strand in front,
the `1`-resolution joins each bottom end point to the top end point above it, and the
`0`-resolution joins the two bottom end points and the two top end points. -/
theorem resolution_crossing_false :
    (∀ p, ((crossing false).resolution fun _ => true).edge (Sum.inr p) =
        Sum.inr (TemperleyLiebB.idPartner 2 p)) ∧
      ((crossing false).resolution fun _ => false).edge (Sum.inr (Sum.inl 0)) =
        Sum.inr (Sum.inl 1) ∧
      ((crossing false).resolution fun _ => false).edge (Sum.inr (Sum.inr 0)) =
        Sum.inr (Sum.inr 1) := by
  decide

/-- The two resolutions of a crossing are different diagrams, and neither has a closed curve. -/
theorem resolution_crossing_ne (ov : Bool) :
    (crossing ov).resolution (fun _ => false) ≠ (crossing ov).resolution (fun _ => true) ∧
      ∀ s, ((crossing ov).resolution s).loops = 0 := by
  refine ⟨fun h => ?_, fun s => numCircles_crossing ov s⟩
  have h1 := congrArg (fun P : PD 2 2 => P.partner (fun _ => false) (Sum.inl 0)) h
  revert h1
  cases ov <;> decide

/-- Value. Both resolutions of a curl join the bottom end point to the top end point.  For the
positive curl the `0`-resolution cuts off a closed curve and the `1`-resolution does not; for the
negative curl it is the other way round. -/
theorem resolution_curl :
    (∀ ov s p, ((curl ov).resolution s).edge (Sum.inr p) =
        Sum.inr (TemperleyLiebB.idPartner 1 p)) ∧
      ((curl true).resolution fun _ => false).loops = 1 ∧
      ((curl true).resolution fun _ => true).loops = 0 ∧
      ((curl false).resolution fun _ => false).loops = 0 ∧
      ((curl false).resolution fun _ => true).loops = 1 := by
  decide

/-- Value. The four resolutions of two strands that cross twice: one of them joins each bottom
end point to the top end point above it, the other three join the two bottom end points and the
two top end points, and one of these three has a closed curve between the two crossings. -/
theorem resolution_bigon :
    (∀ s p, (bigon.resolution s).edge (Sum.inr p) =
        Sum.inr (if s = ![false, true] then TemperleyLiebB.idPartner 2 p
          else (crossing true).partner (fun _ => true) p)) ∧
      ∀ s, (bigon.resolution s).loops = if s = ![true, false] then 1 else 0 := by
  decide

/-- Value. The resolutions of the diagram of the Hopf link have two closed curves if both
crossings are resolved in the same way, and one otherwise. -/
theorem loops_resolution_hopf : ∀ s, (hopf.resolution s).loops = if s 0 = s 1 then 2 else 1 := by
  decide

/-- Value. Two closed curves without crossings have one resolution, with the same two closed
curves: the closed components of the diagram are among the closed curves of a resolution. -/
theorem loops_resolution_circles : ((circles 2).resolution fun c => c.elim0).loops = 2 := by
  decide

/-- Value. The only resolution of vertical strands joins each bottom end point to the top end
point above it, and has no closed curve. -/
theorem resolution_strands (n : ℕ) (s : (strands n).Crossing → Bool) :
    (∀ p, ((strands n).resolution s).edge (Sum.inr p) = Sum.inr (TemperleyLiebB.idPartner n p)) ∧
      ((strands n).resolution s).loops = 0 :=
  ⟨fun p => congrArg Sum.inr (congrFun (partner_strands n s) p), rfl⟩

/-! ### Properties -/

/-- A resolved diagram is its own resolution: resolving a diagram without crossings changes
nothing. -/
theorem resolution_resolution (D : PD a b) (s : D.Crossing → Bool)
    (t : (D.resolution s).Crossing → Bool) :
    (∀ p, ((D.resolution s).resolution t).edge (Sum.inr p) = (D.resolution s).edge (Sum.inr p)) ∧
      ((D.resolution s).resolution t).loops = (D.resolution s).loops :=
  ⟨fun _ => rfl, rfl⟩

/-- The curves of a resolution of a diagram do not cross each other: the arcs of the resolved
diagram form a crossingless pairing of the end points. -/
theorem isDiagram_resolution (D : PD a b) (s : D.Crossing → Bool) :
    ∃ τ : TemperleyLiebB.Diagram a b,
      ∀ p, (D.resolution s).edge (Sum.inr p) = Sum.inr (τ.1 p) :=
  ⟨⟨D.partner s, D.partner_isDiagram s⟩, fun _ => rfl⟩

/-- In a resolved diagram every end point is joined to another end point, and the end point at
the other end of the arc from there is the first one. -/
theorem resolution_edge_edge (D : PD a b) (s : D.Crossing → Bool) (p : Fin a ⊕ Fin b) :
    ∃ q, q ≠ p ∧ (D.resolution s).edge (Sum.inr p) = Sum.inr q ∧
      (D.resolution s).edge (Sum.inr q) = Sum.inr p :=
  ⟨D.partner s p, D.partner_ne s p, rfl, congrArg Sum.inr (D.partner_partner s p)⟩

end PD

end TangleB
