/-
Tests for `Skein.StatedTangle.IsIncreasinglyStated`.
-/
import Canon.Skein.IncreasingState
import Canon.Skein.MullerBasis.Sanity
import Canon.Lemmas.Skein.TangleGluingUnique
import Canon.Lemmas.Skein.UTurnStates

/-!
# Tests for increasing states

The state of a stated tangle is increasing when no end with the state `+` comes before an end
with the state `-` on a boundary edge, in the direction that the orientation of the surface
induces on the boundary.  The empty tangle and the tangles all of whose ends have one state are
increasingly stated, and so is every tangle of a surface without boundary; the condition
depends only on the boundary points under the ends and on their states, not on the heights;
together with the positive order of the heights it says that on every edge the ends with the
state `-` lie below the ends with the state `+`.

Examples: the U-turn of the half-plane, whose two ends lie on one boundary line, is increasingly
stated for three of the four states and not for the fourth, whatever its heights; the arc
across the strip, whose ends lie on two different boundary lines, is increasingly stated for all
states; the arc of the closed annulus with both ends on one boundary circle is increasingly
stated exactly when its two states agree, since on a closed boundary curve every point comes
before every other point.
-/

namespace Skein.IncreasingStateSanity

open scoped Manifold ContDiff Topology

open Set Skein.MullerBasisSanity Skein.HalfPlaneBoundary Skein.StripBoundary Skein.AnnulusArc

/-! ### All oriented surfaces -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The empty tangle is increasingly stated: it has no end. -/
theorem isIncreasinglyStated_empty :
    (StatedTangle.empty I (I.boundary S) ℤˣ).IsIncreasinglyStated o :=
  fun _ _ _ hp => absurd hp (notMem_empty _)

/-- **No `+` before a `-`.**  The state of a stated tangle is increasing exactly when no end
with the state `+` lies over a boundary point that comes before the boundary point under an end
with the state `-`. -/
theorem isIncreasinglyStated_iff_not_exists {T : StatedSurfaceTangle I S} :
    T.IsIncreasinglyStated o ↔
      ¬ ∃ p ∈ T.1.2 1, ∃ q ∈ T.1.2 (-1), BoundaryPrecedes o p.1 q.1 := by
  constructor
  · rintro h ⟨p, hp, q, hq, hpq⟩
    exact absurd (h 1 (-1) p hp q hq hpq) (by norm_num)
  · intro h l l' p hp q hq hpq
    rcases Int.units_eq_one_or l with rfl | rfl <;> rcases Int.units_eq_one_or l' with rfl | rfl
    · exact le_rfl
    · exact absurd ⟨p, hp, q, hq, hpq⟩ h
    · norm_num
    · exact le_rfl

/-- A stated tangle all of whose ends have one and the same state, `+` or `-`, is increasingly
stated. -/
theorem isIncreasinglyStated_of_forall_eq {T : StatedSurfaceTangle I S} (ε : ℤˣ)
    (h : ∀ l, (T.1.2 l).Nonempty → l = ε) : T.IsIncreasinglyStated o := by
  intro l l' p hp q hq _
  rw [h l ⟨p, hp⟩, h l' ⟨q, hq⟩]

/-- In an increasing state every end that comes after an end with the state `+` has the state
`+`, and every end that comes before an end with the state `-` has the state `-`. -/
theorem state_eq_of_isIncreasinglyStated {T : StatedSurfaceTangle I S}
    (h : T.IsIncreasinglyStated o) {l : ℤˣ} {p q : S × ℝ} (hpq : BoundaryPrecedes o p.1 q.1) :
    (p ∈ T.1.2 1 → q ∈ T.1.2 l → l = 1) ∧ (p ∈ T.1.2 l → q ∈ T.1.2 (-1) → l = -1) := by
  constructor
  · intro hp hq
    have h1 := h 1 l p hp q hq hpq
    rcases Int.units_eq_one_or l with rfl | rfl
    · rfl
    · exact absurd h1 (by norm_num)
  · intro hp hq
    have h1 := h l (-1) p hp q hq hpq
    rcases Int.units_eq_one_or l with rfl | rfl
    · exact absurd h1 (by norm_num)
    · rfl

/-- **A closed boundary curve.**  If each of two ends of an increasingly stated tangle comes
before the other one, as on a closed boundary curve, the two ends have the same state. -/
theorem state_eq_of_boundaryPrecedes_of_boundaryPrecedes {T : StatedSurfaceTangle I S}
    (h : T.IsIncreasinglyStated o) {l l' : ℤˣ} {p q : S × ℝ} (hp : p ∈ T.1.2 l)
    (hq : q ∈ T.1.2 l') (hpq : BoundaryPrecedes o p.1 q.1) (hqp : BoundaryPrecedes o q.1 p.1) :
    l = l' :=
  Units.ext (le_antisymm (h l l' p hp q hq hpq) (h l' l q hq p hp hqp))

/-- **The states and the heights.**  In a positively ordered tangle whose state is increasing,
of two ends on one boundary edge, one with the state `-` and one with the state `+`, the end
with the state `-` is the lower one: on every edge the ends with the state `-` lie below the
ends with the state `+`. -/
theorem snd_lt_snd_of_isPositivelyOrdered_of_isIncreasinglyStated {T : StatedSurfaceTangle I S}
    (hT : T.IsPositivelyOrdered o) (hs : T.IsIncreasinglyStated o) {p q : S × ℝ}
    (hp : p ∈ T.1.2 (-1)) (hq : q ∈ T.1.2 1)
    (h : BoundaryPrecedes o p.1 q.1 ∨ BoundaryPrecedes o q.1 p.1) : p.2 < q.2 := by
  rcases h with h | h
  · exact hT p (T.ends_subset_inter_boundary _ hp).1 q (T.ends_subset_inter_boundary _ hq).1 h
  · exact absurd (hs 1 (-1) q hq p hp h) (by norm_num)

/-- **The heights play no part.**  Two stated tangles whose ends with each state lie over the
same boundary points are increasingly stated together: the condition depends only on the
stated diagram. -/
theorem isIncreasinglyStated_congr {T T' : StatedSurfaceTangle I S}
    (h : ∀ l, Prod.fst '' T.1.2 l = Prod.fst '' T'.1.2 l) :
    T.IsIncreasinglyStated o ↔ T'.IsIncreasinglyStated o := by
  have key : ∀ {T T' : StatedSurfaceTangle I S},
      (∀ l, Prod.fst '' T.1.2 l = Prod.fst '' T'.1.2 l) → T.IsIncreasinglyStated o →
        T'.IsIncreasinglyStated o := by
    intro T T' h hT l l' p hp q hq hpq
    obtain ⟨p', hp', e⟩ : p.1 ∈ Prod.fst '' T.1.2 l := by
      rw [h l]
      exact mem_image_of_mem _ hp
    obtain ⟨q', hq', e'⟩ : q.1 ∈ Prod.fst '' T.1.2 l' := by
      rw [h l']
      exact mem_image_of_mem _ hq
    exact hT l l' p' hp' q' hq' (by rw [e, e']; exact hpq)
  exact ⟨key h, key fun l => (h l).symm⟩

/-- **Surfaces without boundary.**  On a surface without boundary a stated tangle has no end,
so every stated tangle is increasingly stated. -/
theorem isIncreasinglyStated_of_boundaryless [BoundarylessManifold I S]
    (T : StatedSurfaceTangle I S) : T.IsIncreasinglyStated o := by
  intro l l' p hp
  rw [ends_eq_empty_of_boundaryless T l] at hp
  exact absurd hp (notMem_empty _)

/-- **Other dimensions.**  If the dimension of `S` is not two, there is no chart of `S` at a
boundary point that is defined on the half-plane, so no boundary point comes before another one
and every stated tangle is increasingly stated. -/
theorem isIncreasinglyStated_of_finrank_ne (h : Module.finrank ℝ E ≠ 2)
    (T : StatedSurfaceTangle I S) : T.IsIncreasinglyStated o := by
  rintro l l' p - q - ⟨ψ, ⟨-, hψ, -⟩, -⟩
  obtain ⟨A, -, -⟩ := hψ 0
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ E := A.finrank_eq
  rw [finrank_euclideanSpace_fin] at h1
  exact absurd h1.symm h

end General

/-! ### The half-plane -/

/-- **The half-plane.**  The boundary line of the half-plane `x₀ ≥ 0` runs in the direction of
decreasing `x₁`.  So the state of a stated tangle of the half-plane is increasing exactly when,
of two ends, the one over the boundary point with the larger coordinate `x₁` has the smaller
state, or the same state. -/
theorem isIncreasinglyStated_halfPlane_iff
    (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    T.IsIncreasinglyStated halfPlaneOrientation ↔
      ∀ l l' : ℤˣ, ∀ p ∈ T.1.2 l, ∀ q ∈ T.1.2 l', q.1.1 1 < p.1.1 1 → (l : ℤ) ≤ l' := by
  constructor
  · intro h l l' p hp q hq hlt
    exact h l l' p hp q hq ((boundaryPrecedes_halfPlane_iff _ _).2
      ⟨(Surface.HalfSpace.mem_boundary_iff _).1 (T.fst_mem_of_mem_ends hp),
        (Surface.HalfSpace.mem_boundary_iff _).1 (T.fst_mem_of_mem_ends hq), hlt⟩)
  · intro h l l' p hp q hq hpq
    exact h l l' p hp q hq ((boundaryPrecedes_halfPlane_iff _ _).1 hpq).2.2

/-- The end of the U-turn over the boundary point `(0, 0)`, at the height `h₀`, has the state
`ε₀`, and its end over the boundary point `(0, 1)`, at the height `h₁`, has the state `ε₁`. -/
theorem bpt_mem_uTurnTangle_ends (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    (bpt 0, h₀) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 ε₀ ∧
      (bpt 1, h₁) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 ε₁ :=
  ⟨bpt_zero_mem_uTurnTangle_ends hh ε₀ ε₁, bpt_one_mem_uTurnTangle_ends hh ε₀ ε₁⟩

/-- **The U-turn.**  The U-turn of the half-plane leaves the boundary point `(0, 0)` with the
state `ε₀` and returns to the boundary point `(0, 1)` with the state `ε₁`.  The point `(0, 1)`
comes first on the boundary line, so the state is increasing exactly when `ε₁ ≤ ε₀`, whatever
the heights `h₀` and `h₁` of the two ends. -/
theorem isIncreasinglyStated_uTurn_iff (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    (uTurnTangle h₀ h₁ hh ε₀ ε₁).IsIncreasinglyStated halfPlaneOrientation ↔
      (ε₁ : ℤ) ≤ ε₀ := by
  constructor
  · intro h
    exact h ε₁ ε₀ _ (bpt_mem_uTurnTangle_ends h₀ h₁ hh ε₀ ε₁).2 _
      (bpt_mem_uTurnTangle_ends h₀ h₁ hh ε₀ ε₁).1 boundaryPrecedes_one_zero.1
  · intro hle
    rw [isIncreasinglyStated_halfPlane_iff]
    intro l l' p hp q hq hlt
    rcases eq_or_eq_of_mem_uTurnTangle_ends hh ε₀ ε₁ hp with ⟨rfl, hp1⟩ | ⟨rfl, hp1⟩ <;>
      rcases eq_or_eq_of_mem_uTurnTangle_ends hh ε₀ ε₁ hq with ⟨rfl, hq1⟩ | ⟨rfl, hq1⟩
    · exact le_rfl
    · rw [hp1, hq1] at hlt
      exact absurd hlt (by norm_num)
    · exact hle
    · exact le_rfl

/-- **The four states of the U-turn.**  With the states `+ +`, `- -`, and `+` over `(0, 0)` and
`-` over `(0, 1)`, the U-turn is increasingly stated; with `-` over `(0, 0)` and `+` over
`(0, 1)` it is not: the end with the state `+` comes first.  The heights are arbitrary. -/
theorem isIncreasinglyStated_uTurn_states (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) :
    (uTurnTangle h₀ h₁ hh (1 : ℤˣ) 1).IsIncreasinglyStated halfPlaneOrientation ∧
      (uTurnTangle h₀ h₁ hh (-1 : ℤˣ) (-1)).IsIncreasinglyStated halfPlaneOrientation ∧
      (uTurnTangle h₀ h₁ hh (1 : ℤˣ) (-1)).IsIncreasinglyStated halfPlaneOrientation ∧
      ¬ (uTurnTangle h₀ h₁ hh (-1 : ℤˣ) 1).IsIncreasinglyStated halfPlaneOrientation := by
  simp only [isIncreasinglyStated_uTurn_iff]
  norm_num

/-! ### The strip -/

section Strip

variable (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))

/-- **Two edges.**  The arc across the strip `[0, 1] × ℝ` is increasingly stated for every
orientation of the strip, all heights and all four states: its two ends lie on the two
different boundary lines of the strip, and on each line there is nothing to compare. -/
theorem isIncreasinglyStated_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    (stripTangle h₀ h₁ r hr ε₀ ε₁).IsIncreasinglyStated o := by
  rintro l l' p hp q hq ⟨ψ, hψ, x, hxD, y, hyD, hx, hy, hyx, hpx, hqy⟩
  have h1 := fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx hy
  rw [hpx, hqy] at h1
  have h2 := fst_eq_of_mem_stripTangle hr ε₀ ε₁
    ((stripTangle h₀ h₁ r hr ε₀ ε₁).ends_subset_inter_boundary l hp).1
    ((stripTangle h₀ h₁ r hr ε₀ ε₁).ends_subset_inter_boundary l' hq).1 h1
  rw [← hpx, ← hqy] at h2
  rw [hψ.2.2.1 hxD hyD h2] at hyx
  exact absurd hyx (lt_irrefl _)

end Strip

/-! ### A closed boundary curve -/

/-- **The closed annulus.**  The arc of the closed annulus from the point `(0, 1)`, with the
state `ε₀`, to the point `(0, exp i)`, with the state `ε₁`, has both ends on the boundary circle
`{0} × Circle`, where each of the two points comes before the other one.  So its state is
increasing exactly when `ε₀ = ε₁`, whatever the heights; for the U-turn of the half-plane, whose
ends lie on a boundary line, the states `+` and `-` in one of the two orders are also
increasing. -/
theorem isIncreasinglyStated_turnTangle_iff (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    (turnTangle h₀ h₁ hh ε₀ ε₁).IsIncreasinglyStated
      ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) ↔ ε₀ = ε₁ := by
  have hmem := mem_arcTangle_ends (isTangleParam_turnPath hh _) ε₀ ε₁
  have h0 : (turnPath 0, h₀ + (h₁ - h₀) * 0 + 1 / 2 * 0) ∈ (turnTangle h₀ h₁ hh ε₀ ε₁).1.2 ε₀ :=
    (hmem ε₀ _).2 ⟨0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩
  have h1 : (turnPath 1, h₀ + (h₁ - h₀) * 1 + 1 / 2 * 0) ∈ (turnTangle h₀ h₁ hh ε₀ ε₁).1.2 ε₁ :=
    (hmem ε₁ _).2 ⟨0, ⟨by norm_num, by norm_num⟩, Or.inr ⟨rfl, rfl⟩⟩
  constructor
  · intro h
    refine state_eq_of_boundaryPrecedes_of_boundaryPrecedes _ h h0 h1 ?_ ?_
    · rw [turnPath_zero, turnPath_one]
      exact boundaryPrecedes_annulus_of_ne one_ne_exp_one
    · rw [turnPath_zero, turnPath_one]
      exact boundaryPrecedes_annulus_of_ne one_ne_exp_one.symm
  · rintro rfl
    refine isIncreasinglyStated_of_forall_eq _ ε₀ fun l hl => ?_
    obtain ⟨p, hp⟩ := hl
    obtain ⟨s, -, h | h⟩ := (hmem l p).1 hp
    · exact h.1.symm
    · exact h.1.symm

end Skein.IncreasingStateSanity
