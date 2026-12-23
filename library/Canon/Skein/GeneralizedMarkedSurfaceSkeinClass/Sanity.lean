/-
Tests for the skein class of a `P`-link of a marked surface.
-/
import Canon.Lemmas.Skein.EmptyPLink
import Canon.Lemmas.Skein.HalfPlanePushOff
import Canon.Lemmas.Skein.IntervalArcLift
import Canon.Lemmas.Skein.TwoArcsLift
import Canon.Skein.GeneralizedMarkedSurfacePLink.Sanity
import Canon.Skein.GeneralizedMarkedSurfaceSkeinClass
import Canon.Skein.Muller.Witnesses.DiscCommute
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for the skein class of a `P`-link

The skein class of a `P`-link (`Skein.PointedSurface.IsSkeinClass`).

* Properties: a `P`-link has at most one skein class; a `P`-link that meets the boundary in its
  ends only is not moved before it is lifted, so that its lifts project onto it, as in the
  source; a `P`-link pushed off the boundary is a `P`-link that meets the boundary in its ends
  only, with the same ends and the same numbers of ends; when all the lifts of a `P`-link have one class, the skein class is this class times
  the power of `w`, and there is no power of `w` when the ends are at different marked points;
  no strand lies clockwise of itself; the empty `P`-link has the skein class `1`.
* A real example: the half-plane with the three marked points `(0, -10)`, `(0, -8)`, `(0, 9)`,
  the near arc from `(0, -8)` to `(0, 9)` and the far arc from `(0, -10)` to `(0, 9)`.  The two
  arcs together are a `P`-link with one end at `(0, -10)`, one end at `(0, -8)` and two ends at
  `(0, 9)`, where the near arc lies clockwise of the far arc.  Its lifts are the unions of the
  vertical bands over the two arcs in which the band over the far arc ends above the band over
  the near arc, and its skein class is `w ^ 2 • b * a`, for the classes `a` of the near arc and
  `b` of the far arc.  This is also `w ^ (-2) • a * b`, the product in the other order with the
  opposite power of `w`.  Over the ring `ℤ[q^{±1/8}]` of the source, with `w = q ^ (1/4)`, it is
  `q ^ (1/2) • b * a`.  The near arc alone has one end at each of two marked points, and its
  skein class is `a`, with no power of `w`.
* A compact example: in the closed disc with three marked points on its boundary circle, a chord
  between two marked points is a `P`-link, and its skein class is the class of the band over
  it.
* Independence of the lift, in general: on every marked surface, a `P`-arc between two different
  marked points that meets the boundary at its ends only has a lift, all its lifts have one
  class, and this class is its skein class, the only one.
* Along the boundary: a `P`-link that sends an interior point of its source to the boundary has
  no lift itself, and is pushed off the boundary first.  In the half-plane with two marked
  points the segment of the boundary line between them, a boundary edge, is pushed onto the
  half circle between them; all the ways of pushing it off the boundary line, and all the lifts,
  give one class, so the boundary edge has exactly one skein class, the skein class of the half
  circle.
* Things that fail: over `(ℤ/3)[i]` at `w = 1 - i`, the product `b * a` without the power of
  `w`, and the element `w ^ 2 • a * b` of the other order of the heights; a `P`-knot around a
  marked point in the interior of the surface, and the empty `P`-link of this surface; the near
  arc taken twice, which is no `P`-link.
-/

namespace SkeinClassSanity

open scoped Manifold ContDiff Topology
open Set Skein MullerSkein Skein.PointedSurface

/-! ### General properties -/

section Ends

variable {F : Type*} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [ChartedSpace H C] {α : C → F}

/-- **At most one end at each point** of a map that sends the boundary points of its source to
different points. -/
theorem endCount_le_one (hinj : InjOn α (J.boundary C)) (p : F) :
    IsSkeinClass.endCount J α p ≤ 1 := by
  unfold IsSkeinClass.endCount
  by_cases hf : {c | c ∈ J.boundary C ∧ α c = p}.Finite
  · exact (ncard_le_one hf).2 fun a ha b hb => hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
  · rw [Set.Infinite.ncard hf]
    exact Nat.zero_le 1

end Ends

section General

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [ChartedSpace H C] [T2Space C]
  [CompactSpace C] [IsManifold J ∞ C] {S : PointedSurface F} {R : Type*} [CommRing R]
  {w : Rˣ} {α : C → F}

/-- **A `P`-link has at most one skein class**: no lift is chosen, and no way of pushing the
link off the boundary. -/
theorem isSkeinClass_unique {x x' : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)}
    (h : IsSkeinClass S R w J α x) (h' : IsSkeinClass S R w J α x') : x = x' := by
  obtain ⟨β, T, η, r, hp, hl⟩ := h.2.2.1
  rw [h.2.2.2 β T η r hp hl, h'.2.2.2 β T η r hp hl]

/-- **Off the boundary nothing is moved**: a map that sends the interior points of its source to
interior points of the surface is pushed off the boundary by itself only. -/
theorem isPushOff_iff_of_interior (hoff : ∀ c ∈ J.interior C, α c ∈ (𝓡∂ 2).interior F)
    (β : C → F) : IsSkeinClass.IsPushOff S J α β ↔ β = α := by
  constructor
  · rintro (⟨-, rfl⟩ | ⟨⟨c, hc, hb⟩, -⟩)
    · rfl
    · exact absurd (⟨hoff c hc, hb⟩ : α c ∈ (𝓡∂ 2).interior F ∩ (𝓡∂ 2).boundary F)
        (fun hmem => ((𝓡∂ 2).disjoint_interior_boundary (M := F)).le_bot hmem)
  · rintro rfl
    exact Or.inl ⟨hoff, rfl⟩

/-- **A link pushed off the boundary meets the boundary in its ends only**: it sends the
interior points of its source to interior points of the surface. -/
theorem mem_interior_of_isPushOff {β : C → F} (hp : IsSkeinClass.IsPushOff S J α β) :
    ∀ c ∈ J.interior C, β c ∈ (𝓡∂ 2).interior F := by
  rcases hp with ⟨hoff, rfl⟩ | ⟨-, g, -, -, -, hg1, hgoff⟩
  · exact hoff
  · intro c hc
    rw [← hg1]
    exact hgoff 1 one_ne_zero c hc

/-- **A `P`-link pushed off the boundary is a `P`-link.** -/
theorem isPLink_of_isPushOff {β : C → F} (hα : S.IsPLink J α)
    (hp : IsSkeinClass.IsPushOff S J α β) : S.IsPLink J β := by
  rcases hp with ⟨-, rfl⟩ | ⟨-, g, -, hP, -, hg1, -⟩
  · exact hα
  · have e : β = fun c => g (1, c) := funext fun c => (hg1 c).symm
    rw [e]
    exact hP 1

/-- **The ends stay in place** when a map is pushed off the boundary: the boundary points of
the source have the same images, marked points, before and after. -/
theorem apply_eq_of_isPushOff {β : C → F} (hp : IsSkeinClass.IsPushOff S J α β) {c : C}
    (hc : c ∈ J.boundary C) : β c = α c := by
  rcases hp with ⟨-, rfl⟩ | ⟨-, g, hg, hP, hg0, hg1, -⟩
  · rfl
  · have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hcont : Continuous fun s : Icc (0 : ℝ) 1 => g (s, c) :=
      hg.continuous.comp (continuous_id.prodMk continuous_const)
    have hsub : range (fun s : Icc (0 : ℝ) 1 => g (s, c)) ⊆ (S.marked : Set F) := by
      rintro _ ⟨s, rfl⟩
      exact (hP s).2.2.2.2.2 c hc
    rw [← hg1, ← hg0]
    by_contra hne
    exact (isPreconnected_range hcont).infinite_of_nontrivial
      ⟨_, ⟨1, rfl⟩, _, ⟨0, rfl⟩, hne⟩ (S.marked.finite_toSet.subset hsub)

/-- **Pushing a `P`-link off the boundary does not change its numbers of ends.** -/
theorem endCount_eq_of_isPushOff {β : C → F} (hp : IsSkeinClass.IsPushOff S J α β) (p : F) :
    IsSkeinClass.endCount J β p = IsSkeinClass.endCount J α p := by
  have e : {c | c ∈ J.boundary C ∧ β c = p} = {c | c ∈ J.boundary C ∧ α c = p} := by
    ext c
    exact and_congr_right fun hc => by rw [apply_eq_of_isPushOff hp hc]
  rw [IsSkeinClass.endCount, IsSkeinClass.endCount, e]

/-- **The skein class of a `P`-link that meets the boundary in its ends only is taken over the
lifts of the link itself**, as in the source: let `α` send the interior points of its source to
interior points of the surface.  Then `x` is the skein class of `α` exactly when the surface is
a marked surface, `α` is a `P`-link, `α` has a lift `α'`, a vertical band over a curve
`c ↦ (α c, η c)` whose vertical projection is `α`, and every such lift gives
`x = w ^ (∑ k_p (k_p - 1)) • α'`. -/
theorem isSkeinClass_iff_of_interior (hoff : ∀ c ∈ J.interior C, α c ∈ (𝓡∂ 2).interior F)
    (x : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)) :
    IsSkeinClass S R w J α x ↔ S.IsMarkedOnBoundary ∧ S.IsPLink J α ∧
      (∃ (T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η : C → ℝ) (r : ℝ),
        IsSkeinClass.IsLift S J α T η r) ∧
      ∀ (T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η : C → ℝ) (r : ℝ),
        IsSkeinClass.IsLift S J α T η r →
          x = ((w ^ (∑ p ∈ S.marked, IsSkeinClass.endCount J α p *
              (IsSkeinClass.endCount J α p - 1)) : Rˣ) : R) •
            mk S.orientation (S.marked : Set F) R (w ^ 4) T := by
  constructor
  · rintro ⟨hS, hα, ⟨β, T, η, r, hp, hl⟩, hall⟩
    obtain rfl := (isPushOff_iff_of_interior hoff β).1 hp
    exact ⟨hS, hα, ⟨T, η, r, hl⟩, fun T' η' r' hl' => hall _ T' η' r' hp hl'⟩
  · rintro ⟨hS, hα, ⟨T, η, r, hl⟩, hall⟩
    refine ⟨hS, hα, ⟨α, T, η, r, (isPushOff_iff_of_interior hoff α).2 rfl, hl⟩,
      fun β T' η' r' hp hl' => ?_⟩
    obtain rfl := (isPushOff_iff_of_interior hoff β).1 hp
    exact hall T' η' r' hl'

/-- **The skein class is computed from any lift**: let `α` be a `P`-link of a marked surface,
let `β` be `α` pushed off the boundary, let `T` be a lift of `β`, and let all the lifts of `α`
pushed off the boundary, in any way, have the class of `T` in the skein module.  Then the skein
class of `α` is the class of `T` times `w` to the power `∑ k_p (k_p - 1)`, and nothing else
is. -/
theorem isSkeinClass_iff_of_isPushOff (hS : S.IsMarkedOnBoundary) (hα : S.IsPLink J α) {β : C → F}
    {T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)} {η : C → ℝ} {r : ℝ}
    (hp : IsSkeinClass.IsPushOff S J α β) (hl : IsSkeinClass.IsLift S J β T η r)
    (hall : ∀ (β' : C → F) (T' : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η' : C → ℝ) (r' : ℝ),
      IsSkeinClass.IsPushOff S J α β' → IsSkeinClass.IsLift S J β' T' η' r' →
        mk S.orientation (S.marked : Set F) R (w ^ 4) T' =
          mk S.orientation (S.marked : Set F) R (w ^ 4) T)
    (x : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)) :
    IsSkeinClass S R w J α x ↔
      x = ((w ^ (∑ p ∈ S.marked, IsSkeinClass.endCount J α p *
          (IsSkeinClass.endCount J α p - 1)) : Rˣ) : R) •
        mk S.orientation (S.marked : Set F) R (w ^ 4) T := by
  constructor
  · intro h
    exact h.2.2.2 β T η r hp hl
  · rintro rfl
    exact ⟨hS, hα, ⟨β, T, η, r, hp, hl⟩,
      fun β' T' η' r' hp' hl' => by rw [hall β' T' η' r' hp' hl']⟩

/-- **The skein class of a `P`-link that meets the boundary in its ends only is computed from
any of its lifts**: let `α` be a `P`-link of a marked surface that sends the interior points of
its source to interior points of the surface, let `T` be a lift of `α`, and let all the lifts
of `α` have the class of `T` in the skein module.  Then the skein class of `α` is the class of
`T` times `w` to the power `∑ k_p (k_p - 1)`, and nothing else is. -/
theorem isSkeinClass_iff_of_isLift (hS : S.IsMarkedOnBoundary) (hα : S.IsPLink J α)
    (hoff : ∀ c ∈ J.interior C, α c ∈ (𝓡∂ 2).interior F)
    {T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)} {η : C → ℝ} {r : ℝ}
    (hl : IsSkeinClass.IsLift S J α T η r)
    (hall : ∀ (T' : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η' : C → ℝ) (r' : ℝ),
      IsSkeinClass.IsLift S J α T' η' r' →
        mk S.orientation (S.marked : Set F) R (w ^ 4) T' =
          mk S.orientation (S.marked : Set F) R (w ^ 4) T)
    (x : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)) :
    IsSkeinClass S R w J α x ↔
      x = ((w ^ (∑ p ∈ S.marked, IsSkeinClass.endCount J α p *
          (IsSkeinClass.endCount J α p - 1)) : Rˣ) : R) •
        mk S.orientation (S.marked : Set F) R (w ^ 4) T :=
  isSkeinClass_iff_of_isPushOff hS hα ((isPushOff_iff_of_interior hoff α).2 rfl) hl
    (fun β' T' η' r' hp' hl' => by
      obtain rfl := (isPushOff_iff_of_interior hoff β').1 hp'
      exact hall T' η' r' hl') x

/-- A map with a skein class is a `P`-link of a marked surface: a map that is no `P`-link has
no skein class, and a surface with a marked point off its boundary has no skein classes. -/
theorem isPLink_of_isSkeinClass {x : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)}
    (h : IsSkeinClass S R w J α x) : S.IsMarkedOnBoundary ∧ S.IsPLink J α :=
  ⟨h.1, h.2.1⟩

/-- **No power of `w` when the ends are at different marked points**: let `α` be a `P`-link of a
marked surface that sends the boundary points of its source to different marked points, let `T`
be a lift of `α` pushed off the boundary, and let all the lifts of `α` pushed off the boundary
have the class of `T`.  Then the skein class of `α` is the class of `T`: every exponent
`k_p (k_p - 1)` vanishes. -/
theorem isSkeinClass_iff_of_injOn_boundary (hS : S.IsMarkedOnBoundary) (hα : S.IsPLink J α)
    (hinj : InjOn α (J.boundary C)) {β : C → F} {T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)}
    {η : C → ℝ} {r : ℝ} (hp : IsSkeinClass.IsPushOff S J α β)
    (hl : IsSkeinClass.IsLift S J β T η r)
    (hall : ∀ (β' : C → F) (T' : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η' : C → ℝ) (r' : ℝ),
      IsSkeinClass.IsPushOff S J α β' → IsSkeinClass.IsLift S J β' T' η' r' →
        mk S.orientation (S.marked : Set F) R (w ^ 4) T' =
          mk S.orientation (S.marked : Set F) R (w ^ 4) T)
    (x : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)) :
    IsSkeinClass S R w J α x ↔ x = mk S.orientation (S.marked : Set F) R (w ^ 4) T := by
  have h0 : ∑ p ∈ S.marked, IsSkeinClass.endCount J α p *
      (IsSkeinClass.endCount J α p - 1) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (endCount_le_one hinj p) with h | h <;> simp [h]
  rw [isSkeinClass_iff_of_isPushOff hS hα hp hl hall, h0, pow_zero, Units.val_one, one_smul]

end General

section Clockwise

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {C : Type*}
  [TopologicalSpace C]

/-- **No strand lies clockwise of itself**: a point `c` of the source, every neighbourhood of
which contains a point with another image, is not clockwise of itself. -/
theorem not_isClockwiseOf_self (S : PointedSurface F) (α : C → F) (c : C)
    (hc : ∀ U ∈ 𝓝 c, ∃ d ∈ U, α d ≠ α c) : ¬ IsSkeinClass.IsClockwiseOf S α c c := by
  rintro ⟨U, hU, U', hU', h⟩
  obtain ⟨d, hd, hne⟩ := hc _ (Filter.inter_mem hU hU')
  obtain ⟨e, β, -, h0, h1⟩ := h d hd.1 d hd.2 hne rfl
  exact absurd (e.injective (β.injective (h0.trans h1.symm))) (by decide)

end Clockwise

/-! ### The empty `P`-link -/

section Empty

attribute [local instance] ChartedSpace.empty

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **The skein class of the empty `P`-link** of a marked surface is the unit of the skein
algebra, the class of the empty tangle, and nothing else. -/
theorem isSkeinClass_empty_iff {S : PointedSurface F} (hS : S.IsMarkedOnBoundary)
    (R : Type*) [CommRing R] (w : Rˣ)
    (x : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)) :
    IsSkeinClass S R w (𝓡 1) (fun e : Empty => (e.elim : F)) x ↔ x = 1 := by
  have hl : IsSkeinClass.IsLift S (𝓡 1) (fun e : Empty => (e.elim : F))
      (StatedTangle.empty (𝓡∂ 2) (S.marked : Set F) Unit) (fun e => e.elim) 1 :=
    ⟨one_pos, fun e => e.elim, by
      ext p
      simp [StatedTangle.empty], fun e => e.elim⟩
  have hall : ∀ (T' : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η' : Empty → ℝ) (r' : ℝ),
      IsSkeinClass.IsLift S (𝓡 1) (fun e : Empty => (e.elim : F)) T' η' r' →
        mk S.orientation (S.marked : Set F) R (w ^ 4) T' =
          mk S.orientation (S.marked : Set F) R (w ^ 4)
            (StatedTangle.empty (𝓡∂ 2) (S.marked : Set F) Unit) := by
    intro T' η' r' hl'
    rw [← one_def]
    refine mk_eq_one_of_fst_eq_empty _ _ _ _ ?_
    rw [hl'.2.2.1]
    ext p
    simp
  have h0 : ∀ p : F, IsSkeinClass.endCount (𝓡 1) (fun e : Empty => (e.elim : F)) p = 0 := by
    intro p
    rw [IsSkeinClass.endCount, Set.eq_empty_of_isEmpty {c : Empty | _}, ncard_empty]
  rw [isSkeinClass_iff_of_isLift hS S.isPLink_empty (fun e => e.elim) hl hall, ← one_def]
  simp [h0]

end Empty

/-! ### `P`-arcs between two different marked points -/

section Arc

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {S : PointedSurface F} {R : Type*} [CommRing R] {w : Rˣ} {α : Icc (0 : ℝ) 1 → F}

/-- A `P`-arc of a marked surface with its two ends at different marked points, which meets the
boundary of the surface at its two ends only, is injective, meets the boundary exactly at its
ends, and its ends are in different connected components of the set of marked points. -/
theorem injective_of_isPLink_arc (hS : S.IsMarkedOnBoundary) (hα : S.IsPLink (𝓡∂ 1) α) (hne : α ⊥ ≠ α ⊤)
    (hoff : ∀ c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1), α c ∈ (𝓡∂ 2).interior F) :
    Function.Injective α ∧ (∀ c, α c ∈ (𝓡∂ 2).boundary F ↔ c = ⊥ ∨ c = ⊤) ∧
      (α ⊥ ∈ (S.marked : Set F) ∧ α ⊤ ∈ (S.marked : Set F)) ∧
      connectedComponentIn (S.marked : Set F) (α ⊥) ≠
        connectedComponentIn (S.marked : Set F) (α ⊤) := by
  have hb : ∀ c : Icc (0 : ℝ) 1, c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ c = ⊥ ∨ c = ⊤ := by
    intro c
    rw [boundary_Icc]
    rfl
  have hbot : α ⊥ ∈ S.marked := hα.2.2.2.2.2 ⊥ ((hb ⊥).2 (Or.inl rfl))
  have htop : α ⊤ ∈ S.marked := hα.2.2.2.2.2 ⊤ ((hb ⊤).2 (Or.inr rfl))
  have hbdy : ∀ c, α c ∈ (𝓡∂ 2).boundary F ↔ c = ⊥ ∨ c = ⊤ := by
    intro c
    rw [← hb]
    constructor
    · intro h
      by_contra hc
      rw [← ModelWithCorners.compl_interior, mem_compl_iff, not_not] at hc
      exact ((𝓡∂ 2).disjoint_interior_boundary (M := F)).le_bot ⟨hoff c hc, h⟩
    · intro h
      exact hS _ (hα.2.2.2.2.2 c h)
  refine ⟨fun c c' e => ?_, hbdy, ⟨hbot, htop⟩, ?_⟩
  · by_cases hc : c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) <;>
      by_cases hc' : c' ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1)
    · exact PLinkSanity.injOn_interior_of_isPLink hα hc hc' e
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hc'
      exact absurd (e ▸ hα.2.2.2.2.2 c' hc') (hα.2.2.2.2.1 c hc)
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hc
      exact absurd (e ▸ hα.2.2.2.2.2 c hc) (hα.2.2.2.2.1 c' hc')
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior, hb] at hc hc'
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
      · rfl
      · exact absurd e hne
      · exact absurd e.symm hne
      · rfl
  · rw [IntervalArcLift.connectedComponentIn_eq_singleton_of_finite S.marked.finite_toSet hbot,
      IntervalArcLift.connectedComponentIn_eq_singleton_of_finite S.marked.finite_toSet htop]
    exact fun e => hne (singleton_injective e)

/-- **Independence of the lift, for every `P`-arc between two different marked points.**  Let
`α` be a `P`-arc of a marked surface, with its two ends at different marked points, that meets
the boundary of the surface at its ends only.  Then any two lifts of `α` have the same class in
the skein module: the class does not depend on the height or on the half-width of the band. -/
theorem mk_eq_of_isLift_arc (hS : S.IsMarkedOnBoundary) (hα : S.IsPLink (𝓡∂ 1) α) (hne : α ⊥ ≠ α ⊤)
    (hoff : ∀ c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1), α c ∈ (𝓡∂ 2).interior F)
    {T T' : MarkedTangle (𝓡∂ 2) (S.marked : Set F)} {η η' : Icc (0 : ℝ) 1 → ℝ} {r r' : ℝ}
    (hl : IsSkeinClass.IsLift S (𝓡∂ 1) α T η r) (hl' : IsSkeinClass.IsLift S (𝓡∂ 1) α T' η' r') :
    mk S.orientation (S.marked : Set F) R (w ^ 4) T =
      mk S.orientation (S.marked : Set F) R (w ^ 4) T' := by
  obtain ⟨hinj, hbdy, hX, hcomp⟩ := injective_of_isPLink_arc hS hα hne hoff
  exact IntervalArcLift.mk_eq_of_band S.orientation R (w ^ 4) hα.2.1 hα.2.2.1 hinj hbdy hX hcomp
    hl.1 hl'.1 hl.2.1 hl'.2.1 hl.2.2.1 hl'.2.2.1

/-- **Every `P`-arc between two different marked points has a lift**: let `α` be a `P`-arc of a
marked surface, with its two ends at different marked points, that meets the boundary of the
surface at its ends only.  Then the band of height `0` and half-width `1` over `α` is a tangle,
and a lift of `α`. -/
theorem exists_isLift_arc (hS : S.IsMarkedOnBoundary) (hα : S.IsPLink (𝓡∂ 1) α) (hne : α ⊥ ≠ α ⊤)
    (hoff : ∀ c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1), α c ∈ (𝓡∂ 2).interior F) :
    ∃ T : MarkedTangle (𝓡∂ 2) (S.marked : Set F),
      IsSkeinClass.IsLift S (𝓡∂ 1) α T (fun _ => 0) 1 := by
  obtain ⟨hinj, hbdy, hX, hcomp⟩ := injective_of_isPLink_arc hS hα hne hoff
  obtain ⟨T, hT⟩ := IntervalArcLift.exists_statedTangle_band hα.2.1 hα.2.2.1 hinj hbdy hX hcomp
    (η := fun _ => 0) contMDiff_const one_pos
  refine ⟨T, one_pos, contMDiff_const, hT, fun c _ c' _ hcc hcw => ?_⟩
  obtain rfl : c = c' := hinj hcc
  refine absurd hcw (not_isClockwiseOf_self S _ c fun U hU => ?_)
  obtain ⟨d, hdne, hd⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {c}ᶜ hU)
  exact ⟨d, hd, fun e => hdne (hinj e)⟩

/-- **The skein class of a `P`-arc between two different marked points** is the class of each of
its lifts, with no power of `w`: let `α` be a `P`-arc of a marked surface, with its two ends at
different marked points, that meets the boundary of the surface at its ends only, and let `T` be
a lift of `α`.  Then the skein class of `α` is the class of `T`, and nothing else is. -/
theorem isSkeinClass_arc_iff (hS : S.IsMarkedOnBoundary) (hα : S.IsPLink (𝓡∂ 1) α) (hne : α ⊥ ≠ α ⊤)
    (hoff : ∀ c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1), α c ∈ (𝓡∂ 2).interior F)
    {T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)} {η : Icc (0 : ℝ) 1 → ℝ} {r : ℝ}
    (hl : IsSkeinClass.IsLift S (𝓡∂ 1) α T η r)
    (x : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)) :
    IsSkeinClass S R w (𝓡∂ 1) α x ↔ x = mk S.orientation (S.marked : Set F) R (w ^ 4) T :=
  isSkeinClass_iff_of_injOn_boundary hS hα (injective_of_isPLink_arc hS hα hne hoff).1.injOn
    ((isPushOff_iff_of_interior hoff α).2 rfl) hl
    (fun β' _ _ _ hp' hl' => by
      obtain rfl := (isPushOff_iff_of_interior hoff β').1 hp'
      exact mk_eq_of_isLift_arc hS hα hne hoff hl' hl) x

/-- **Every `P`-arc between two different marked points has exactly one skein class**: let `α`
be a `P`-arc of a marked surface, with its two ends at different marked points, that meets the
boundary of the surface at its ends only.  Then exactly one element of the skein module is the
skein class of `α`. -/
theorem existsUnique_isSkeinClass_arc (hS : S.IsMarkedOnBoundary) (hα : S.IsPLink (𝓡∂ 1) α)
    (hne : α ⊥ ≠ α ⊤)
    (hoff : ∀ c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1), α c ∈ (𝓡∂ 2).interior F)
    (R : Type*) [CommRing R] (w : Rˣ) : ∃! x, IsSkeinClass S R w (𝓡∂ 1) α x := by
  obtain ⟨T, hl⟩ := exists_isLift_arc hS hα hne hoff
  exact ⟨_, (isSkeinClass_arc_iff hS hα hne hoff hl _).2 rfl,
    fun y hy => (isSkeinClass_arc_iff hS hα hne hoff hl y).1 hy⟩

end Arc

/-! ### The near arc and the far arc of the half-plane with three marked points -/

section TwoArcs

open HalfPlaneBand HalfPlaneCrossing EndOrder TwoArcsLift

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-- **The numbers of ends of the near arc**: none at `(0, -10)`, one at `(0, -8)` and one at
`(0, 9)`. -/
theorem endCount_nearMap :
    IsSkeinClass.endCount (𝓡∂ 1) nearMap (pt 0 (-10)) = 0 ∧
      IsSkeinClass.endCount (𝓡∂ 1) nearMap (pt 0 (-8)) = 1 ∧
      IsSkeinClass.endCount (𝓡∂ 1) nearMap (pt 0 9) = 1 :=
  ncard_ends_nearMap

/-- **The numbers of ends of the two arcs together**: one at `(0, -10)`, one at `(0, -8)` and
two at `(0, 9)`, where the two arcs meet. -/
theorem endCount_linkMap :
    IsSkeinClass.endCount (𝓡∂ 1) linkMap (pt 0 (-10)) = 1 ∧
      IsSkeinClass.endCount (𝓡∂ 1) linkMap (pt 0 (-8)) = 1 ∧
      IsSkeinClass.endCount (𝓡∂ 1) linkMap (pt 0 9) = 2 :=
  ncard_ends_linkMap

/-- **The strand of the near arc at `(0, 9)` lies clockwise of the strand of the far arc.** -/
theorem isClockwiseOf_inl_inr :
    IsSkeinClass.IsClockwiseOf surface linkMap (Sum.inl ⊤) (Sum.inr ⊤) :=
  clockwise_inl_inr

/-- **The only ends in clockwise order**: if two boundary points `c` and `c'` of the two
intervals are sent to one marked point and the strand at `c'` lies clockwise of the strand at
`c`, then `c'` is the upper end of the near arc and `c` is the upper end of the far arc. -/
theorem eq_of_isClockwiseOf {c c' : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1}
    (hc : c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1))
    (hc' : c' ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1))
    (hcc : linkMap c = linkMap c') (h : IsSkeinClass.IsClockwiseOf surface linkMap c' c) :
    c' = Sum.inl ⊤ ∧ c = Sum.inr ⊤ :=
  eq_of_clockwise hc hc' hcc h

/-- The upper ends of the two arcs are boundary points of the two intervals. -/
theorem top_mem_boundary :
    (Sum.inl ⊤ : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∈
        (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∧
      (Sum.inr ⊤ : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∈
        (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) := by
  rw [boundary_sum_eq]
  exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩

/-- The strand of the far arc at `(0, 9)` does not lie clockwise of the strand of the near arc,
and no strand lies clockwise of itself. -/
theorem not_isClockwiseOf_inr_inl :
    ¬ IsSkeinClass.IsClockwiseOf surface linkMap (Sum.inr ⊤) (Sum.inl ⊤) ∧
      ¬ IsSkeinClass.IsClockwiseOf surface linkMap (Sum.inl ⊤) (Sum.inl ⊤) ∧
      ¬ IsSkeinClass.IsClockwiseOf surface linkMap (Sum.inr ⊤) (Sum.inr ⊤) :=
  ⟨fun h => Sum.inr_ne_inl (eq_of_isClockwiseOf top_mem_boundary.1 top_mem_boundary.2
      (linkMap_ends.2.1.trans linkMap_ends.2.2.2.symm) h).1,
    fun h => Sum.inl_ne_inr (eq_of_isClockwiseOf top_mem_boundary.1 top_mem_boundary.1 rfl h).2,
    fun h => Sum.inr_ne_inl (eq_of_isClockwiseOf top_mem_boundary.2 top_mem_boundary.2 rfl h).1⟩

/-- **The lifts of the near arc** are the vertical bands over it: it has one end at each of two
marked points, so no order of heights is asked. -/
theorem isLift_nearMap_iff
    (T : MarkedTangle (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)))
    (η : Icc (0 : ℝ) 1 → ℝ) (r : ℝ) :
    IsSkeinClass.IsLift surface (𝓡∂ 1) nearMap T η r ↔
      0 < r ∧ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η ∧
        T.1.1 = {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = nearMap c ∧ |p.2 - η c| ≤ r} :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2,
    fun _ _ _ _ hcc hcw => absurd hcw (not_clockwise_nearMap hcc)⟩⟩

/-- **The lifts of the two arcs together** are the unions of the vertical bands over the two
arcs in which, at the marked point `(0, 9)`, the band over the near arc ends below the band
over the far arc: the near arc lies clockwise of the far arc, and the heights descend in
clockwise order. -/
theorem isLift_linkMap_iff
    (T : MarkedTangle (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)))
    (η : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → ℝ) (r : ℝ) :
    IsSkeinClass.IsLift surface (𝓡∂ 1) linkMap T η r ↔
      0 < r ∧ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η ∧
        T.1.1 = {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = linkMap c ∧ |p.2 - η c| ≤ r} ∧
        η (Sum.inl ⊤) + r < η (Sum.inr ⊤) - r := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 _ top_mem_boundary.2 _ top_mem_boundary.1
      (linkMap_ends.2.2.2.trans linkMap_ends.2.1.symm) isClockwiseOf_inl_inr⟩
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, fun c hc c' hc' hcc hcw => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_of_isClockwiseOf hc hc' hcc hcw
    exact h.2.2.2

/-- **The skein class of the near arc** is the class of the near arc in the skein module, with
no power of `w`: a `P`-arc with its two ends at different marked points. -/
theorem isSkeinClass_nearMap_iff (R : Type*) [CommRing R] (w : Rˣ)
    (x : MullerSkein surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R
      (w ^ 4)) :
    IsSkeinClass surface R w (𝓡∂ 1) nearMap x ↔
      x = mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4)
        (nearArc pt_mem_marked) := by
  obtain ⟨T, η, r, hr, hη, hT⟩ := exists_band_nearMap
  have hl := (isLift_nearMap_iff T η r).2 ⟨hr, hη, hT⟩
  have hall : ∀ (T' : MarkedTangle (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)))
      (η' : Icc (0 : ℝ) 1 → ℝ) (r' : ℝ), IsSkeinClass.IsLift surface (𝓡∂ 1) nearMap T' η' r' →
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4) T' =
          mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4) T := by
    intro T' η' r' hl'
    rw [mk_eq_of_band_nearMap R (w ^ 4) hl'.1 hl'.2.1 hl'.2.2.1,
      mk_eq_of_band_nearMap R (w ^ 4) hr hη hT]
  obtain ⟨h10, h8, h9⟩ := endCount_nearMap
  rw [isSkeinClass_iff_of_isLift isMarkedSurface_surface isPLink_nearMap
      (fun _ hc => nearMap_mem_interior hc) hl hall, sum_marked,
    h10, h8, h9, mk_eq_of_band_nearMap R (w ^ 4) hr hη hT]
  simp

/-- **The skein class of the two arcs together** is `w ^ 2 • b * a`, for the classes `a` of the
near arc and `b` of the far arc: the two arcs have two ends at the marked point `(0, 9)`, so
the exponent is `2 * (2 - 1) = 2`, and in a lift the far arc, which comes first in clockwise
order, is above the near arc. -/
theorem isSkeinClass_linkMap_iff (R : Type*) [CommRing R] (w : Rˣ)
    (x : MullerSkein surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R
      (w ^ 4)) :
    IsSkeinClass surface R w (𝓡∂ 1) linkMap x ↔
      x = ((w ^ 2 : Rˣ) : R) •
        (mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4)
            (farArc pt_mem_marked) *
          mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4)
            (nearArc pt_mem_marked)) := by
  obtain ⟨T, hT⟩ := exists_bands_linkMap (-1) 1 (r := 1 / 2) (by norm_num) (Or.inr (by norm_num))
  have hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞
      (Sum.elim (fun _ : Icc (0 : ℝ) 1 => (-1 : ℝ)) (fun _ : Icc (0 : ℝ) 1 => (1 : ℝ))) :=
    contMDiff_const.sumElim contMDiff_const
  have hl := (isLift_linkMap_iff T _ (1 / 2)).2 ⟨by norm_num, hη, hT, by norm_num⟩
  have hT' := (mk_eq_of_bands_linkMap R (w ^ 4) (by norm_num) hη hT).2 (by norm_num)
  have hall : ∀ (T' : MarkedTangle (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)))
      (η' : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → ℝ) (r' : ℝ),
      IsSkeinClass.IsLift surface (𝓡∂ 1) linkMap T' η' r' →
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4) T' =
          mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4) T := by
    intro T' η' r' hl'
    obtain ⟨hr', hη', hT'', hlt⟩ := (isLift_linkMap_iff T' η' r').1 hl'
    rw [(mk_eq_of_bands_linkMap R (w ^ 4) hr' hη' hT'').2 hlt, hT']
  obtain ⟨h10, h8, h9⟩ := endCount_linkMap
  rw [isSkeinClass_iff_of_isLift isMarkedSurface_surface isPLink_linkMap
      (fun _ hc => linkMap_mem_interior hc) hl hall, sum_marked,
    h10, h8, h9, hT']

/-- **The other order of the product, with the opposite power of `w`**: the skein class of the
two arcs is also `w ^ (-2) • a * b`.  The product `a * b` is the class of the unions of bands in
which the band over the near arc ends above the band over the far arc
(`Skein.TwoArcsLift.mk_eq_of_bands_linkMap`): reflecting the heights and inverting `w` together
do not change the skein class. -/
theorem isSkeinClass_linkMap_iff' (R : Type*) [CommRing R] (w : Rˣ)
    (x : MullerSkein surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R
      (w ^ 4)) :
    IsSkeinClass surface R w (𝓡∂ 1) linkMap x ↔
      x = (((w ^ 2)⁻¹ : Rˣ) : R) •
        (mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4)
            (nearArc pt_mem_marked) *
          mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4)
            (farArc pt_mem_marked)) := by
  rw [isSkeinClass_linkMap_iff, mk_nearArc_mul_mk_farArc_eq, smul_smul, ← Units.val_mul]
  have e : (w ^ 2)⁻¹ * w ^ 4 = w ^ 2 := by
    rw [inv_mul_eq_iff_eq_mul, ← pow_add]
  rw [e]

/-- The unit `q ^ (1/4)` of the ring `ℤ[q^{±1/8}]`, the ring of the Laurent polynomials over `ℤ`
in the variable `T = q ^ (1/8)`: the monomial `T ^ 2`. -/
noncomputable def qQuarter : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 2, LaurentPolynomial.T (-2),
    by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero,
    by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero⟩

/-- **Over the ring `ℤ[q^{±1/8}]` of the source**, with `w = q ^ (1/4)`: the parameter of the
skein module is `q`, the eighth power of the variable `q ^ (1/8)`, and the skein class of the
two arcs is `q ^ (1/2) • b * a`, the fourth power of the variable times `b * a`. -/
theorem isSkeinClass_linkMap_laurent_iff
    (x : MullerSkein surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
      (LaurentPolynomial ℤ) (qQuarter ^ 4)) :
    ((qQuarter ^ 4 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T 8 ∧
      (IsSkeinClass surface (LaurentPolynomial ℤ) qQuarter (𝓡∂ 1) linkMap x ↔
        x = (LaurentPolynomial.T 4 : LaurentPolynomial ℤ) •
          (mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
              (LaurentPolynomial ℤ) (qQuarter ^ 4) (farArc pt_mem_marked) *
            mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
              (LaurentPolynomial ℤ) (qQuarter ^ 4) (nearArc pt_mem_marked))) := by
  have h2 : ((qQuarter ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 4 := by
    rw [Units.val_pow_eq_pow_val]
    change LaurentPolynomial.T 2 ^ 2 = _
    rw [LaurentPolynomial.T_pow]
    norm_num
  have h4 : ((qQuarter ^ 4 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 8 := by
    rw [Units.val_pow_eq_pow_val]
    change LaurentPolynomial.T 2 ^ 4 = _
    rw [LaurentPolynomial.T_pow]
    norm_num
  rw [isSkeinClass_linkMap_iff, h2]
  exact ⟨h4, Iff.rfl⟩

end TwoArcs

/-! ### A compact surface: the disc with three marked points -/

section Disc

open Manifold Surface Surface.MarkedDisc Skein.MarkedDisc TwoArcsLift

variable (S : PointedSurface (ClosedBall 2))
  (hm : (S.marked : Set (ClosedBall 2)) = marks) (k : Fin 3)

include hm

/-- The two ends of a chord of the disc are marked points, in different connected components of
the set of marked points. -/
theorem chord_ends :
    (arc k 0 ∈ (S.marked : Set (ClosedBall 2)) ∧ arc k 1 ∈ (S.marked : Set (ClosedBall 2))) ∧
      connectedComponentIn (S.marked : Set (ClosedBall 2)) (arc k 0) ≠
        connectedComponentIn (S.marked : Set (ClosedBall 2)) (arc k 1) := by
  rw [hm]
  exact ⟨⟨mem_marks_of_val_eq_vert k (arc_zero_val k),
      mem_marks_of_val_eq_vert (k + 1) (arc_one_val k)⟩,
    fun e => zero_ne_one (injOn_arc k ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (eq_of_connectedComponentIn_marks_eq (mem_marks_of_val_eq_vert k (arc_zero_val k))
        (mem_marks_of_val_eq_vert (k + 1) (arc_one_val k)) e))⟩

/-- **A chord of the disc is a `P`-link**: in the closed disc with three marked points on its
boundary circle, the chord from the marked point `k` to the next one is a `P`-arc. -/
theorem isPLink_chord : S.IsPLink (𝓡∂ 1) (fun t : Icc (0 : ℝ) 1 => arc k t) := by
  have hmem : ∀ p : ClosedBall 2, p ∈ S.marked ↔ p ∈ marks := fun p => by
    rw [← hm]
    exact Finset.mem_coe.symm
  rw [PLinkSanity.isPLink_iff_injOn]
  refine ⟨by simp, (contMDiffOn_arc k).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2,
    fun t => injective_mfderiv_comp_val t
      ((contMDiffOn_arc k t t.2).mdifferentiableWithinAt (by simp))
      (mfderivWithin_arc_ne_zero k t.2),
    fun a _ b _ e => Subtype.ext (injOn_arc k a.2 b.2 e), fun t ht hmk => ?_, fun t ht => ?_⟩
  · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
    exact arc_mem_opens (k := k) ⟨h0, h1⟩ ((hmem _).1 hmk)
  · rw [boundary_Icc] at ht
    rw [hmem]
    rcases ht with rfl | rfl
    · exact mem_marks_of_val_eq_vert k (arc_zero_val k)
    · exact mem_marks_of_val_eq_vert (k + 1) (arc_one_val k)

/-- The band of height `0` and half-width `1` over a chord of the disc is a tangle of the marked
disc. -/
theorem isTangleParam_chord :
    IsTangleParam (𝓡∂ 2) (S.marked : Set (ClosedBall 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arc k) (fun _ => 0) 1) :=
  isTangleParam_verticalArc _ (contMDiffOn_arc k) (fun _ ht => mfderivWithin_arc_ne_zero k ht)
    contDiffOn_const one_pos (injOn_arc k) (fun _ ht => arc_mem_boundary_iff k ht)
    (chord_ends S hm k).1.1 (chord_ends S hm k).1.2 fun e => absurd e (chord_ends S hm k).2

/-- **A compact example: the skein class of a chord of the disc.**  In the closed disc with
three marked points on its boundary circle, with any orientation, the chord from the marked
point `k` to the next one has the skein class of the band of height `0` and half-width `1` over
it, with no power of `w`: its two ends are at different marked points.  So the skein class of a
`P`-arc between two marked points is the class of the arc. -/
theorem isSkeinClass_chord_iff (R : Type*) [CommRing R] (w : Rˣ)
    (h : IsTangleParam (𝓡∂ 2) (S.marked : Set (ClosedBall 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arc k) (fun _ => 0) 1))
    (x : MullerSkein S.orientation (S.marked : Set (ClosedBall 2)) R (w ^ 4)) :
    IsSkeinClass S R w (𝓡∂ 1) (fun t : Icc (0 : ℝ) 1 => arc k t) x ↔
      x = mk S.orientation (S.marked : Set (ClosedBall 2)) R (w ^ 4) (arcTangle h () ()) := by
  have hS : S.IsMarkedOnBoundary := fun p hp => marks_subset_boundary (by
    rw [← hm]
    exact hp)
  have hinj : Function.Injective (fun t : Icc (0 : ℝ) 1 => arc k t) := fun a b e =>
    Subtype.ext (injOn_arc k a.2 b.2 e)
  have hl : IsSkeinClass.IsLift S (𝓡∂ 1) (fun t : Icc (0 : ℝ) 1 => arc k t)
      (arcTangle h () ()) (fun _ => 0) 1 := by
    refine ⟨one_pos, contMDiff_const, ?_, fun c _ c' _ hcc hcw => ?_⟩
    · rw [arcTangle_bands, image_verticalBand_bandRect _ _ one_pos]
      exact (band_eq (arc k) (fun _ => 0) 1).symm
    · obtain rfl : c = c' := hinj hcc
      refine absurd hcw (not_isClockwiseOf_self S _ c fun U hU => ?_)
      obtain ⟨d, hdne, hd⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {c}ᶜ hU)
      exact ⟨d, hd, fun e => hdne (hinj e)⟩
  have hoff : ∀ c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1),
      arc k c ∈ (𝓡∂ 2).interior (ClosedBall 2) := by
    intro c hc
    obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff c).1 hc
    by_contra hb
    rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hb
    rcases (arc_mem_boundary_iff k c.2).1 hb with e | e
    · exact h0.ne' e
    · exact h1.ne e
  exact isSkeinClass_iff_of_injOn_boundary hS (isPLink_chord S hm k) hinj.injOn
    ((isPushOff_iff_of_interior hoff _).2 rfl) hl
    (fun β' T' η' r' hp' hl' => by
      obtain rfl := (isPushOff_iff_of_interior hoff β').1 hp'
      exact mk_eq_of_band_arc S.orientation R (w ^ 4) (contMDiffOn_arc k)
        (fun _ ht => mfderivWithin_arc_ne_zero k ht) (injOn_arc k)
        (fun _ ht => arc_mem_boundary_iff k ht) (chord_ends S hm k).1 (chord_ends S hm k).2
        one_pos h hl'.1 hl'.2.1 hl'.2.2.1) x

end Disc

/-! ### `P`-links along the boundary -/

section Boundary

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [ChartedSpace H C] [T2Space C]
  [CompactSpace C] [IsManifold J ∞ C] {S : PointedSurface F} {α : C → F}

/-- **A `P`-link along the boundary has no lift itself**: the tangles of a marked surface meet
the boundary of the thickened surface in their ends only, which lie over marked points.  So a
`P`-link that sends an interior point of its source to the boundary of the surface has no lift,
and is pushed off the boundary before it is lifted. -/
theorem not_isLift_of_mem_boundary (hα : S.IsPLink J α) {c : C} (hc : c ∈ J.interior C)
    (hb : α c ∈ (𝓡∂ 2).boundary F) (T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η : C → ℝ)
    (r : ℝ) : ¬ IsSkeinClass.IsLift S J α T η r := by
  intro hl
  obtain ⟨n, m, b, a, σ, hpar, hB, -⟩ := T.2
  have hp : ((α c, η c) : F × ℝ) ∈ bandSystemSet b a := by
    rw [← hB, hl.2.2.1]
    exact ⟨c, rfl, by simpa using hl.1.le⟩
  have hbd : ((α c, η c) : F × ℝ) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := by
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨hb, mem_univ _⟩
  obtain ⟨j, t, ht, s, hs, e⟩ := hpar.exists_end_of_mem_boundary hp hbd
  have hm := (hpar.2.1 j t ht s hs).1
  rw [e] at hm
  exact hα.2.2.2.2.1 c hc hm

end Boundary

/-! ### A boundary edge and the same arc pushed inside -/

section Edge

open Manifold.HalfPlane HalfPlanePushOff

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

variable (S : PointedSurface (EuclideanHalfSpace 2))
  (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north})

include h

/-- **A boundary edge is a `P`-link**: in the closed half-plane with the marked points `south`
and `north`, the segment of the boundary line from `south` to `north` is a `P`-arc. -/
theorem isPLink_boundarySegment : S.IsPLink (𝓡∂ 1) boundarySegment := by
  rw [PLinkSanity.isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_boundarySegment, injective_mfderiv_boundarySegment,
    injective_boundarySegment.injOn, fun t ht hm => ?_, fun t ht => ?_⟩
  · obtain ⟨ht0, ht1⟩ := (Manifold.mem_interior_Icc_iff t).1 ht
    exact boundarySegment_notMem_pair t ht0 ht1 ((PLinkSanity.mem_marked_iff h _).1 hm)
  · rw [boundary_Icc] at ht
    rw [PLinkSanity.mem_marked_iff h]
    rcases ht with rfl | rfl
    · rw [boundarySegment_bot]
      exact mem_insert _ _
    · rw [boundarySegment_top]
      exact mem_insert_of_mem _ rfl

/-- Every arc of the family from the boundary segment to the half circle is a `P`-arc of the
half-plane with the marked points `south` and `north`. -/
theorem isPLink_pushOff (s : Icc (0 : ℝ) 1) : S.IsPLink (𝓡∂ 1) fun c => pushOff (s, c) := by
  change S.IsPLink (𝓡∂ 1) (pushArc (unitInterval.symm s))
  rw [PLinkSanity.isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_pushArc_right _, injective_mfderiv_pushArc _,
    (injective_pushArc _).injOn, fun t ht hm => ?_, fun t ht => ?_⟩
  · obtain ⟨ht0, ht1⟩ := (Manifold.mem_interior_Icc_iff t).1 ht
    exact pushArc_notMem_pair _ t ht0 ht1 ((PLinkSanity.mem_marked_iff h _).1 hm)
  · rw [boundary_Icc] at ht
    rw [PLinkSanity.mem_marked_iff h]
    rcases ht with rfl | rfl
    · exact Or.inl (pushArc_bot _)
    · exact Or.inr (pushArc_top _)

/-- **A boundary edge is pushed off the boundary onto the half circle**: in the closed
half-plane with the marked points `south` and `north`, the half circle from `south` to `north`
is the segment of the boundary line pushed off the boundary. -/
theorem isPushOff_boundarySegment_semicircle :
    IsSkeinClass.IsPushOff S (𝓡∂ 1) boundarySegment semicircle := by
  refine Or.inr ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩,
    (Manifold.mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩,
    boundarySegment_mem_boundary _⟩, pushOff, contMDiff_pushOff, isPLink_pushOff S h,
    pushOff_zero, pushOff_one, fun s hs c hc => ?_⟩
  obtain ⟨h0, h1⟩ := (Manifold.mem_interior_Icc_iff c).1 hc
  have hnb := pushOff_notMem_boundary (unitInterval.pos_iff_ne_zero.2 hs) h0 h1
  rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not] at hnb

omit h in
/-- **A boundary edge is moved**: the segment of the boundary line is not itself a push-off of
the segment, and the half circle, which meets the boundary line at its ends only, is pushed off
the boundary by itself only, not onto the segment. -/
theorem not_isPushOff_boundarySegment_self :
    ¬ IsSkeinClass.IsPushOff S (𝓡∂ 1) boundarySegment boundarySegment ∧
      ¬ IsSkeinClass.IsPushOff S (𝓡∂ 1) semicircle boundarySegment := by
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
      (𝓡∂ 1).interior (Icc (0 : ℝ) 1) :=
    (Manifold.mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩
  have hdisj := (𝓡∂ 2).disjoint_interior_boundary (M := EuclideanHalfSpace 2)
  exact ⟨fun hp => hdisj.le_bot ⟨mem_interior_of_isPushOff hp _ hmid,
      boundarySegment_mem_boundary _⟩,
    fun hp => hdisj.le_bot ⟨mem_interior_of_isPushOff hp _ hmid,
      boundarySegment_mem_boundary _⟩⟩

/-- **All the ways of pushing a boundary edge off the boundary give one class.**  In the closed
half-plane with the marked points `south` and `north`, let `β` be the segment of the boundary
line pushed off the boundary, in any way.  Then every lift of `β` has the class of every lift of
the half circle in the skein module. -/
theorem mk_eq_of_isPushOff_boundarySegment (R : Type*) [CommRing R] (w : Rˣ)
    {β : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2}
    {T T' : MarkedTangle (𝓡∂ 2) (S.marked : Set (EuclideanHalfSpace 2))}
    {η η' : Icc (0 : ℝ) 1 → ℝ} {r r' : ℝ}
    (hp : IsSkeinClass.IsPushOff S (𝓡∂ 1) boundarySegment β)
    (hl : IsSkeinClass.IsLift S (𝓡∂ 1) β T η r)
    (hl' : IsSkeinClass.IsLift S (𝓡∂ 1) semicircle T' η' r') :
    mk S.orientation (S.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4) T =
      mk S.orientation (S.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4) T' := by
  have hdisj := (𝓡∂ 2).disjoint_interior_boundary (M := EuclideanHalfSpace 2)
  rcases hp with ⟨hoff, -⟩ | ⟨-, g, hg, hP, hg0, hg1, hgoff⟩
  · exact absurd (⟨hoff ⟨1 / 2, by norm_num, by norm_num⟩
      ((Manifold.mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩),
      boundarySegment_mem_boundary _⟩ : _ ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ∩
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) fun hmem => hdisj.le_bot hmem
  · have hS : S.IsMarkedOnBoundary := by
      intro p hp
      rw [Manifold.mem_boundary_euclideanHalfSpace_iff]
      rcases (PLinkSanity.mem_marked_iff h p).1 hp with rfl | rfl
      · exact val_south_zero
      · exact val_north_zero
    have hsX : south ∈ (S.marked : Set (EuclideanHalfSpace 2)) := by
      rw [h]
      exact mem_insert _ _
    have hnX : north ∈ (S.marked : Set (EuclideanHalfSpace 2)) := by
      rw [h]
      exact mem_insert_of_mem _ rfl
    have hmem : ∀ s, ∀ c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1), g (s, c) = south ∨ g (s, c) = north :=
      fun s c hc => (PLinkSanity.mem_marked_iff h _).1 ((hP s).2.2.2.2.2 c hc)
    have hbb : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
      rw [boundary_Icc]
      exact mem_insert _ _
    have htb : (⊤ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
      rw [boundary_Icc]
      exact mem_insert_of_mem _ rfl
    have hbot : ∀ s, g (s, ⊥) = south :=
      eq_of_mem_pair (f := fun s => g (s, ⊥))
        (hg.continuous.comp (continuous_id.prodMk continuous_const)) south_ne_north
        (fun s => hmem s ⊥ hbb) ((hg0 ⊥).trans boundarySegment_bot)
    have htop : ∀ s, g (s, ⊤) = north :=
      eq_of_mem_pair (f := fun s => g (s, ⊤))
        (hg.continuous.comp (continuous_id.prodMk continuous_const)) south_ne_north.symm
        (fun s => (hmem s ⊤ htb).symm) ((hg0 ⊤).trans boundarySegment_top)
    have hinj : ∀ s : Icc (0 : ℝ) 1, 0 < s → Function.Injective fun c => g (s, c) := fun s hs =>
      (injective_of_isPLink_arc hS (hP s) (by rw [hbot, htop]; exact south_ne_north)
        (hgoff s hs.ne')).1
    have hoff' : ∀ s : Icc (0 : ℝ) 1, 0 < s → ∀ c : Icc (0 : ℝ) 1, 0 < (c : ℝ) → (c : ℝ) < 1 →
        g (s, c) ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun s hs c h0 h1 hb =>
      hdisj.le_bot ⟨hgoff s hs.ne' c ((Manifold.mem_interior_Icc_iff c).2 ⟨h0, h1⟩), hb⟩
    obtain rfl : β = fun c => g (1, c) := funext fun c => (hg1 c).symm
    exact HalfPlanePushOff.mk_eq_of_pushOff S.orientation S.marked.finite_toSet hsX hnX R (w ^ 4)
      hg hg0 (fun s => (hP s).2.2.1) hinj hoff' (fun s => ⟨hbot s, htop s⟩) hl.1 hl'.1 hl.2.1
      hl'.2.1 hl.2.2.1 hl'.2.2.1

/-- **A boundary edge has exactly one skein class, the skein class of the same arc pushed
inside.**  In the closed half-plane with the marked points `south` and `north`, the segment of
the boundary line from `south` to `north` is a `P`-arc whose vertical bands lie in the boundary
of the thickened half-plane.  It has exactly one skein class; an element of the skein module is
its skein class exactly when it is the skein class of the half circle from `south` to `north`,
the same arc pushed into the interior; and this is the class of each lift of the half
circle. -/
theorem isSkeinClass_boundarySegment_semicircle (R : Type*) [CommRing R] (w : Rˣ) :
    (∃! x, IsSkeinClass S R w (𝓡∂ 1) boundarySegment x) ∧
      (∀ x, IsSkeinClass S R w (𝓡∂ 1) boundarySegment x ↔
        IsSkeinClass S R w (𝓡∂ 1) semicircle x) ∧
      ∀ (T : MarkedTangle (𝓡∂ 2) (S.marked : Set (EuclideanHalfSpace 2)))
        (η : Icc (0 : ℝ) 1 → ℝ) (r : ℝ), IsSkeinClass.IsLift S (𝓡∂ 1) semicircle T η r →
        IsSkeinClass S R w (𝓡∂ 1) boundarySegment
          (mk S.orientation (S.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4) T) := by
  have hS : S.IsMarkedOnBoundary := by
    intro p hp
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff]
    rcases (PLinkSanity.mem_marked_iff h p).1 hp with rfl | rfl
    · exact val_south_zero
    · exact val_north_zero
  have hne : semicircle ⊥ ≠ semicircle ⊤ := by
    rw [semicircle_bot, semicircle_top]
    exact south_ne_north
  have hoff : ∀ c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1),
      semicircle c ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
    intro c hc
    obtain ⟨h0, h1⟩ := (Manifold.mem_interior_Icc_iff c).1 hc
    have := semicircle_notMem_boundary c h0 h1
    rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not] at this
  have hl := PLinkSanity.isPLink_semicircle S h
  have key : ∀ (T : MarkedTangle (𝓡∂ 2) (S.marked : Set (EuclideanHalfSpace 2)))
      (η : Icc (0 : ℝ) 1 → ℝ) (r : ℝ), IsSkeinClass.IsLift S (𝓡∂ 1) semicircle T η r →
      ∀ x, IsSkeinClass S R w (𝓡∂ 1) boundarySegment x ↔
        x = mk S.orientation (S.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4) T :=
    fun T η r hT x =>
      isSkeinClass_iff_of_injOn_boundary hS (isPLink_boundarySegment S h)
        injective_boundarySegment.injOn (isPushOff_boundarySegment_semicircle S h) hT
        (fun β' T' η' r' hp' hl' => mk_eq_of_isPushOff_boundarySegment S h R w hp' hl' hT) x
  obtain ⟨T₀, hT₀⟩ := exists_isLift_arc hS hl hne hoff
  refine ⟨⟨_, (key T₀ _ _ hT₀ _).2 rfl, fun y hy => (key T₀ _ _ hT₀ y).1 hy⟩,
    fun x => ?_, fun T η r hT => (key T η r hT _).2 rfl⟩
  rw [key T₀ _ _ hT₀, isSkeinClass_arc_iff hS hl hne hoff hT₀]

end Edge

/-! ### Things that fail -/

section Fail

open HalfPlaneBand HalfPlaneCrossing EndOrder TwoArcsLift Manifold.HalfPlane

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology
  ChartedSpace.empty

/-- **The power of `w` is needed**: over the ring `(ℤ/3)[i]` at `w = 1 - i`, the product
`b * a` of the classes of the far arc and of the near arc, the class of a lift of the two arcs,
is not their skein class. -/
theorem not_isSkeinClass_linkMap_mul :
    ¬ IsSkeinClass surface (QuadraticAlgebra (ZMod 3) (-1) 0) fourthRoot (𝓡∂ 1) linkMap
      (mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
          (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (farArc pt_mem_marked) *
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
          (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (nearArc pt_mem_marked)) := by
  rw [isSkeinClass_linkMap_iff]
  intro e
  refine smul_ne_smul mk_farArc_mul_mk_nearArc_ne_zero (u := 1)
    (v := ((fourthRoot ^ 2 : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) :
      QuadraticAlgebra (ZMod 3) (-1) 0)) (by decide) ?_
  rw [one_smul]
  exact e

/-- **The order of the heights matters**: over the ring `(ℤ/3)[i]` at `w = 1 - i`, the element
`w ^ 2 • a * b`, which the unions of bands with the near arc above the far arc would give, is
not the skein class of the two arcs. -/
theorem not_isSkeinClass_linkMap_other_order :
    ¬ IsSkeinClass surface (QuadraticAlgebra (ZMod 3) (-1) 0) fourthRoot (𝓡∂ 1) linkMap
      (((fourthRoot ^ 2 : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) :
          QuadraticAlgebra (ZMod 3) (-1) 0) •
        (mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
            (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (nearArc pt_mem_marked) *
          mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
            (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (farArc pt_mem_marked))) := by
  rw [isSkeinClass_linkMap_iff]
  intro e
  exact mk_nearArc_mul_mk_farArc_ne ((Units.isUnit _).smul_left_cancel.1 e)

/-- **The marked points lie on the boundary**: in the half-plane with the one marked point
`(2, 0)`, a point of its interior, the round circle about the marked point is a `P`-link, a
`P`-knot, but it has no skein class. -/
theorem not_isSkeinClass_roundCircle_center
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {center 2 one_le_two}) (R : Type*)
    [CommRing R] (w : Rˣ)
    (x : MullerSkein S.orientation (S.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4)) :
    S.IsPLink (𝓡 1) (roundCircle 2 one_le_two) ∧
      ¬ IsSkeinClass S R w (𝓡 1) (roundCircle 2 one_le_two) x := by
  have hm : center 2 one_le_two ∈ S.marked := by
    rw [PLinkSanity.mem_marked_iff h]
    rfl
  exact ⟨PLinkSanity.isPLink_roundCircle_center S h,
    fun hx => center_notMem_boundary one_lt_two (hx.1 _ hm)⟩

/-- In the half-plane with the one marked point `(2, 0)`, a point of its interior, the empty
`P`-link has no skein class either: the skein classes are those of the marked surfaces. -/
theorem not_isSkeinClass_empty_of_center_marked
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {center 2 one_le_two}) (R : Type*)
    [CommRing R] (w : Rˣ)
    (x : MullerSkein S.orientation (S.marked : Set (EuclideanHalfSpace 2)) R (w ^ 4)) :
    ¬ IsSkeinClass S R w (𝓡 1) (fun e : Empty => (e.elim : EuclideanHalfSpace 2)) x := by
  have hm : center 2 one_le_two ∈ S.marked := by
    rw [PLinkSanity.mem_marked_iff h]
    rfl
  exact fun hx => center_notMem_boundary one_lt_two (hx.1 _ hm)

/-- **A `P`-link is embedded away from its ends**: the near arc taken twice is no `P`-link, and
it has no skein class. -/
theorem not_isSkeinClass_sumElim_nearMap_nearMap (R : Type*) [CommRing R] (w : Rˣ)
    (x : MullerSkein surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R
      (w ^ 4)) :
    ¬ IsSkeinClass surface R w (𝓡∂ 1) (Sum.elim nearMap nearMap) x := fun hx => by
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
      (𝓡∂ 1).interior (Icc (0 : ℝ) 1) :=
    (Manifold.mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩
  have h1 := PLinkSanity.injOn_interior_of_isPLink hx.2.1
  rw [ModelWithCorners.interior_disjointUnion] at h1
  exact Sum.inl_ne_inr (h1 (Or.inl ⟨_, hmid, rfl⟩) (Or.inr ⟨_, hmid, rfl⟩) rfl)

end Fail

end SkeinClassSanity
