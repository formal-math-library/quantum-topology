/-
Tests for `Skein.StatedTangle.HasIncreasingState`.
-/
import Canon.Skein.HeightOrderState
import Canon.Skein.IncreasingState.Sanity
import Canon.Lemmas.Skein.BigonCrossingPosition
import Canon.Lemmas.Skein.DiagramClass.Bigon
import Canon.Lemmas.Skein.TangleStates

/-!
# Tests for states that increase with the height

The empty tangle has an increasing state, and so do tangles whose ends all carry one state.  The
state is increasing exactly when no end with the state `+` is at most as high as an end with the
state `-` on the same edge.  For a positively ordered tangle it is then increasing along the
boundary.

Examples: for the U-turn of the half-plane the answer depends on the heights, unlike the
condition along the boundary; the arc across the strip has its ends on two edges, so every state
is increasing; for two crossed arcs of the bigon the condition is one inequality on each edge.
-/

namespace Skein.HeightOrderStateSanity

open scoped Manifold ContDiff

open Set Skein.HalfPlaneBoundary Skein.StripBoundary Skein.MullerBasisSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The empty tangle has an increasing state. -/
theorem hasIncreasingState_empty :
    (StatedTangle.empty I (I.boundary S) ℤˣ).HasIncreasingState :=
  fun _ _ _ hp => absurd hp (notMem_empty _)

/-- **All `+` above all `-`.**  The state is increasing exactly when no end with the state `+` is
at most as high as an end with the state `-` on the same edge. -/
theorem hasIncreasingState_iff_not_exists {T : StatedSurfaceTangle I S} :
    T.HasIncreasingState ↔ ¬ ∃ p ∈ T.1.2 1, ∃ q ∈ T.1.2 (-1),
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 ∧
        p.2 ≤ q.2 := by
  constructor
  · rintro h ⟨p, hp, q, hq, hc, hpq⟩
    exact absurd (h 1 (-1) p hp q hq hc hpq) (by norm_num)
  · intro h l l' p hp q hq hc hpq
    rcases Int.units_eq_one_or l with rfl | rfl <;> rcases Int.units_eq_one_or l' with rfl | rfl
    · exact le_rfl
    · exact absurd ⟨p, hp, q, hq, hc, hpq⟩ h
    · norm_num
    · exact le_rfl

/-- A tangle all of whose ends have one state has an increasing state. -/
theorem hasIncreasingState_of_forall_eq {T : StatedSurfaceTangle I S} (ε : ℤˣ)
    (h : ∀ l, (T.1.2 l).Nonempty → l = ε) : T.HasIncreasingState := by
  intro l l' p hp q hq _ _
  rw [h l ⟨p, hp⟩, h l' ⟨q, hq⟩]

/-- **Along the boundary.**  In the positive order an increasing state increases along the
boundary. -/
theorem isIncreasinglyStated_of_hasIncreasingState {o : Manifold.Orientation I S}
    {T : StatedSurfaceTangle I S} (hT : T.IsPositivelyOrdered o) (h : T.HasIncreasingState) :
    T.IsIncreasinglyStated o := by
  intro l l' p hp q hq hpq
  refine h l l' p hp q hq ?_
    (hT p (T.ends_subset_inter_boundary l hp).1 q (T.ends_subset_inter_boundary l' hq).1 hpq).le
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, e, e'⟩ := hpq
  rw [← e, ← e']
  have hx' : x ∈ {z : EuclideanHalfSpace 2 | z.1 0 = 0} := hx
  have hy' : y ∈ {z : EuclideanHalfSpace 2 | z.1 0 = 0} := hy
  have hline : IsPreconnected (ψ '' {z : EuclideanHalfSpace 2 | z.1 0 = 0}) := by
    have hr : {z : EuclideanHalfSpace 2 | z.1 0 = 0} = range bpt :=
      ext fun z => ⟨fun hz => ⟨z.1 1, (eq_bpt hz).symm⟩, fun ⟨u, hu⟩ => hu ▸ bpt_val_zero u⟩
    rw [hr, ← range_comp]
    exact isPreconnected_range (hψ.1.continuous.comp continuous_bpt)
  refine connectedComponentIn_eq
    (hline.subset_connectedComponentIn (mem_image_of_mem ψ hx') ?_ (mem_image_of_mem ψ hy'))
  rintro _ ⟨z, hz, rfl⟩
  exact (hψ.2.2.2 z).2 hz

omit [IsManifold I ∞ S] in
/-- Two different ends over one edge have disjoint intervals of heights: if some point of the
first is at most as high as some point of the second, then every point of the first is lower than
every point of the second. -/
theorem lt_of_mem_endSegment {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I (I.boundary S) c a) {e e' : Fin m × Bool} (hne : e ≠ e')
    (hc : connectedComponentIn (I.boundary S) (a e.1 (endParam e.2, 0)).1 =
      connectedComponentIn (I.boundary S) (a e'.1 (endParam e'.2, 0)).1)
    {p q : S × ℝ} (hp : p ∈ endSegment a e) (hq : q ∈ endSegment a e') (hpq : p.2 ≤ q.2)
    {p' q' : S × ℝ} (hp' : p' ∈ endSegment a e) (hq' : q' ∈ endSegment a e') : p'.2 < q'.2 := by
  have hdis : Disjoint (Prod.snd '' endSegment a e) (Prod.snd '' endSegment a e') := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hb : ∀ {k : Fin m × Bool} {z : S × ℝ}, z ∈ endSegment a k →
        z ∈ bandSystemSet c a ∧ z ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rintro k z ⟨s, hs, rfl⟩
      have hr := endParam_mem_bandRect k.2 hs
      exact ⟨Or.inr (mem_iUnion.2 ⟨k.1, _, hr, rfl⟩),
        (h.1.2.2.2.2.1 k.1 _ hr).2 (by simpa using endParam_mem k.2)⟩
    have := h.2.2.2 x (hb hx).1 y (hb hy).1 (hb hx).2 (hb hy).2
      (by rw [h.fst_eq_of_mem_endSegment hx, h.fst_eq_of_mem_endSegment hy, hc]) hxy.symm
    exact hne (h.eq_of_mem_endSegment hx (this ▸ hy))
  have hord : ∀ k, (Prod.snd '' endSegment a k).OrdConnected := fun k =>
    ((h.isPreconnected_endSegment k).image _ continuous_snd.continuousOn).ordConnected
  by_contra hlt
  have hlt := not_lt.1 hlt
  rcases le_or_gt p.2 q'.2 with h₁ | h₁
  · exact Set.disjoint_left.1 hdis ((hord e).out (mem_image_of_mem _ hp) (mem_image_of_mem _ hp')
      ⟨h₁, hlt⟩) (mem_image_of_mem _ hq')
  · exact Set.disjoint_left.1 hdis (mem_image_of_mem _ hp) ((hord e').out (mem_image_of_mem _ hq')
      (mem_image_of_mem _ hq) ⟨h₁.le, hpq⟩)

/-- **The source's wording.**  With each end taken as one point, its middle, and these points
ordered on each edge by their heights, the state is increasing exactly when it is monotone. -/
theorem hasIncreasingState_iff_ends {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ} {T : StatedSurfaceTangle I S}
    (h : IsTangleParam I (I.boundary S) c a) (hT : T.1.2 = bandEnds a σ) :
    T.HasIncreasingState ↔ ∀ e e' : Fin m × Bool,
      connectedComponentIn (I.boundary S) (a e.1 (endParam e.2, 0)).1 =
        connectedComponentIn (I.boundary S) (a e'.1 (endParam e'.2, 0)).1 →
      (a e.1 (endParam e.2, 0)).2 ≤ (a e'.1 (endParam e'.2, 0)).2 →
        (σ e.1 e.2 : ℤ) ≤ σ e'.1 e'.2 := by
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · intro hs e e' hc hle
    exact hs _ _ _ (hT ▸ mem_bandEnds_iff.2 ⟨e, rfl, 0, h00, rfl⟩) _
      (hT ▸ mem_bandEnds_iff.2 ⟨e', rfl, 0, h00, rfl⟩) hc hle
  · intro hm l l' p hp q hq hc hle
    rw [hT] at hp hq
    obtain ⟨e, rfl, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
    obtain ⟨e', rfl, s', hs', rfl⟩ := mem_bandEnds_iff.1 hq
    by_cases hne : e = e'
    · rw [hne]
    · have hp' : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs, rfl⟩
      have hq' : a e'.1 (endParam e'.2, s') ∈ endSegment a e' := ⟨s', hs', rfl⟩
      rw [h.fst_eq_of_mem_endSegment hp', h.fst_eq_of_mem_endSegment hq'] at hc
      exact hm e e' hc
        (lt_of_mem_endSegment h hne hc hp' hq' hle ⟨0, h00, rfl⟩ ⟨0, h00, rfl⟩).le

end General

/-! ### The half-plane and the strip -/

/-- **The U-turn.**  Its two ends lie on one edge at the heights `h₀` and `h₁`, and its state is
increasing exactly when the lower end has the smaller or the same state. -/
theorem hasIncreasingState_uTurn_iff (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    (uTurnTangle h₀ h₁ hh ε₀ ε₁).HasIncreasingState ↔
      (h₀ < h₁ → (ε₀ : ℤ) ≤ ε₁) ∧ (h₁ < h₀ → (ε₁ : ℤ) ≤ ε₀) := by
  have hc : ∀ {l l' : ℤˣ} {p q : EuclideanHalfSpace 2 × ℝ},
      p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l → q ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l' →
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) q.1 := fun hp hq =>
    connectedComponentIn_eq (isPreconnected_boundary_halfPlane.subset_connectedComponentIn
      ((uTurnTangle h₀ h₁ hh ε₀ ε₁).fst_mem_of_mem_ends hp) subset_rfl
      ((uTurnTangle h₀ h₁ hh ε₀ ε₁).fst_mem_of_mem_ends hq))
  constructor
  · intro h
    have m0 := bpt_zero_mem_uTurnTangle_ends hh ε₀ ε₁
    have m1 := bpt_one_mem_uTurnTangle_ends hh ε₀ ε₁
    exact ⟨fun e => h ε₀ ε₁ _ m0 _ m1 (hc m0 m1) e.le,
      fun e => h ε₁ ε₀ _ m1 _ m0 (hc m1 m0) e.le⟩
  · rintro ⟨h01, h10⟩ l l' p hp q hq - hle
    rw [uTurnTangle_ends] at hp hq
    have hh' := lt_abs.1 hh
    rcases hp.2 with ⟨rfl, -, ep⟩ | ⟨rfl, -, ep⟩ <;>
      rcases hq.2 with ⟨rfl, -, eq'⟩ | ⟨rfl, -, eq'⟩ <;>
      rw [abs_le] at ep eq'
    · refine h01 ?_
      rcases hh' with e | e <;> linarith [ep.1, ep.2, eq'.1, eq'.2]
    · refine h10 ?_
      rcases hh' with e | e <;> linarith [ep.1, ep.2, eq'.1, eq'.2]

/-- **The heights decide.**  With `-` over `(0, 0)` and `+` over `(0, 1)` the U-turn has an
increasing state when the second end is higher, although this state never increases along the
boundary, and not when it is lower. -/
theorem hasIncreasingState_uTurn_heights :
    (uTurnTangle 0 2 (by norm_num) (-1 : ℤˣ) 1).HasIncreasingState ∧
      ¬ (uTurnTangle 0 2 (by norm_num) (-1 : ℤˣ) 1).IsIncreasinglyStated halfPlaneOrientation ∧
      ¬ (uTurnTangle 2 0 (by norm_num) (-1 : ℤˣ) 1).HasIncreasingState := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hasIncreasingState_uTurn_iff]
    norm_num
  · rw [IncreasingStateSanity.isIncreasinglyStated_uTurn_iff]
    norm_num
  · rw [hasIncreasingState_uTurn_iff]
    norm_num

/-- **Two edges.**  Every state of the arc across the strip is increasing. -/
theorem hasIncreasingState_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    (stripTangle h₀ h₁ r hr ε₀ ε₁).HasIncreasingState := by
  intro l l' p hp q hq hc _
  have hp' := (stripTangle h₀ h₁ r hr ε₀ ε₁).ends_subset_inter_boundary l hp
  have hq' := (stripTangle h₀ h₁ r hr ε₀ ε₁).ends_subset_inter_boundary l' hq
  have hfst := Bigon.fst_eq_of_connectedComponentIn_eq
    ((stripTangle h₀ h₁ r hr ε₀ ε₁).fst_mem_of_mem_ends hp)
    ((stripTangle h₀ h₁ r hr ε₀ ε₁).fst_mem_of_mem_ends hq) hc
  have he := fst_eq_of_mem_stripTangle hr ε₀ ε₁ hp'.1 hq'.1 hfst
  rw [mem_stripTangle_ends] at hp hq
  rcases hp with ⟨-, ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩⟩ <;>
    rcases hq with ⟨-, ⟨rfl, e', -⟩ | ⟨rfl, e', -⟩⟩ <;>
    first | exact le_rfl | (rw [he, e'] at e; norm_num at e)

/-- **Two crossed arcs of the bigon.**  On each edge the end of the lower arc is the lower one,
so the state is increasing exactly when, on each edge, its state is at most that of the other
end. -/
theorem hasIncreasingState_crossDiagram_iff (σ : Fin 2 → Bool → ℤˣ) :
    (Bigon.crossDiagram σ).1.HasIncreasingState ↔
      (σ 0 false : ℤ) ≤ σ 1 false ∧ (σ 0 true : ℤ) ≤ σ 1 true := by
  constructor
  · intro h
    have hmem : ∀ (x : Icc (0 : ℝ) 1) (y z : ℝ) (j : Fin 2) (b : Bool),
        ((j = 0 ∧ z = -1 ∧ ((b = false ∧ (x : ℝ) = 0 ∧ y = 8) ∨
          (b = true ∧ (x : ℝ) = 1 ∧ y = -8))) ∨
        (j = 1 ∧ z = 1 ∧ ((b = false ∧ (x : ℝ) = 0 ∧ y = -8) ∨
          (b = true ∧ (x : ℝ) = 1 ∧ y = 8)))) →
        ((x, y), z) ∈ (Bigon.crossDiagram σ).1.1.2 (σ j b) := by
      intro x y z j b hyp
      rw [Bigon.mem_crossDiagram_ends]
      rcases hyp with ⟨rfl, rfl, ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩⟩ |
        ⟨rfl, rfl, ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩⟩
      · exact Or.inl ⟨rfl, e, rfl, by norm_num⟩
      · exact Or.inr (Or.inl ⟨rfl, e, rfl, by norm_num⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, e, rfl, by norm_num⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, e, rfl, by norm_num⟩))
    have hline : ∀ (x : Icc (0 : ℝ) 1), ((x : ℝ) = 0 ∨ (x : ℝ) = 1) → ∀ y y' : ℝ,
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (x, y) =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (x, y') := by
      intro x hx y y'
      have hpre : IsPreconnected (range fun t : ℝ => ((x, t) : Icc (0 : ℝ) 1 × ℝ)) :=
        isPreconnected_range (Continuous.prodMk continuous_const continuous_id)
      refine connectedComponentIn_eq (hpre.subset_connectedComponentIn ⟨y, rfl⟩ ?_ ⟨y', rfl⟩)
      rintro _ ⟨t, rfl⟩
      exact (mem_boundary_strip_iff _).2 hx
    constructor
    · exact h _ _ _ (hmem ⟨0, left_mem_Icc.2 zero_le_one⟩ 8 (-1) 0 false (by simp)) _
        (hmem ⟨0, left_mem_Icc.2 zero_le_one⟩ (-8) 1 1 false (by simp))
        (hline _ (Or.inl rfl) _ _) (by norm_num)
    · exact h _ _ _ (hmem ⟨1, right_mem_Icc.2 zero_le_one⟩ (-8) (-1) 0 true (by simp)) _
        (hmem ⟨1, right_mem_Icc.2 zero_le_one⟩ 8 1 1 true (by simp))
        (hline _ (Or.inr rfl) _ _) (by norm_num)
  · rintro ⟨hl, hr⟩ l l' p hp q hq hc hle
    have hfst := Bigon.fst_eq_of_connectedComponentIn_eq
      ((Bigon.crossDiagram σ).1.fst_mem_of_mem_ends hp)
      ((Bigon.crossDiagram σ).1.fst_mem_of_mem_ends hq) hc
    rw [Bigon.mem_crossDiagram_ends] at hp hq
    rcases hp with ⟨rfl, a, -, c⟩ | ⟨rfl, a, -, c⟩ | ⟨rfl, a, -, c⟩ | ⟨rfl, a, -, c⟩ <;>
      rcases hq with ⟨rfl, a', -, c'⟩ | ⟨rfl, a', -, c'⟩ | ⟨rfl, a', -, c'⟩ | ⟨rfl, a', -, c'⟩ <;>
      first
        | exact le_rfl
        | exact hl
        | exact hr
        | (exfalso; linarith [abs_le.1 c, abs_le.1 c'])

end Skein.HeightOrderStateSanity
