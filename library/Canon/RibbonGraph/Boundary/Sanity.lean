import Canon.RibbonGraph.Boundary
import Canon.RibbonGraph.Boundary.Witnesses.Surface
import Canon.Lemmas.RibbonGraph.Witness
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for boundaries of ribbon diagrams over the square

Boundaries with one point, with two points and with any number of points; configurations that
no boundary has (a point on the edge of the square, a point without framing, two points at one
position); and the consequences of finiteness: the points keep a positive distance from the
edge of the square and from each other. The empty set is a boundary, the unit object, and the
directions of a boundary can be flipped, which gives the dual object; two boundaries can be
juxtaposed in the two halves of the square, which gives their tensor product. Last, the
surface: the boundaries over the square are the case of the open square in the plane of the
boundaries over an open subset of an arbitrary manifold, `RibbonGraphB.SurfaceBoundary`, and an
embedding of the square into a surface carries the former to the latter. The determinant of three
vectors is the one of the matrix with these rows.
-/

namespace RibbonGraphB

namespace Boundary

open Set

/-- The determinant of three vectors of space is the determinant of the matrix that has them as
rows. -/
theorem det3_eq_det (a b c : ℝ × ℝ × ℝ) :
    det3 a b c = Matrix.det !![a.1, a.2.1, a.2.2; b.1, b.2.1, b.2.2; c.1, c.2.1, c.2.2] := by
  rw [Matrix.det_fin_three]
  simp [det3]
  ring

universe u

variable {C : Type u}

/-- The boundary with a single point has exactly that point. -/
theorem single_pts (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool) :
    (Boundary.single p hp v hv X ε).pts = {(p, v, X, ε)} :=
  rfl

/-- Any two framed, coloured, directed points at distinct positions of the open square form a
boundary. -/
theorem exists_pts_eq_pair (a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a.1 ∈ openSquare)
    (hb : b.1 ∈ openSquare) (ha' : a.2.1 ≠ 0) (hb' : b.2.1 ≠ 0) (hab : a.1 ≠ b.1) :
    ∃ A : Boundary C, A.pts = {a, b} := by
  refine ⟨⟨{a, b}, by simp, ?_, ?_, ?_⟩, rfl⟩
  · rintro x (rfl | rfl)
    · exact ha
    · exact hb
  · rintro x (rfl | rfl)
    · exact ha'
    · exact hb'
  · rintro x (rfl | rfl) y (rfl | rfl) h
    · rfl
    · exact absurd h hab
    · exact absurd h.symm hab
    · rfl

/-- No boundary has a point on the edge of the square or outside of it. -/
theorem position_mem_Ioo (A : Boundary C) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ A.pts) :
    0 < a.1.1 ∧ a.1.1 < 1 ∧ 0 < a.1.2 ∧ a.1.2 < 1 := by
  have h := A.mem_openSquare a ha
  simp only [openSquare, mem_prod, mem_Ioo] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- No boundary has two points at one position: a position carries at most one framing, one
colour and one direction. -/
theorem injOn_position (A : Boundary C) : InjOn Prod.fst A.pts :=
  fun a ha b hb h => A.position_injective a ha b hb h

/-- No boundary has a point with the framing vector zero, whatever its position, colour and
direction. -/
theorem zero_framing_notMem (A : Boundary C) (p : ℝ × ℝ) (X : C) (ε : Bool) :
    (p, (0 : ℝ × ℝ), X, ε) ∉ A.pts :=
  fun h => A.framing_ne_zero _ h rfl

/-- The points of a boundary keep a positive distance from the edge of the square. -/
theorem exists_margin (A : Boundary C) :
    ∃ δ > 0, ∀ a ∈ A.pts, δ ≤ a.1.1 ∧ a.1.1 ≤ 1 - δ ∧ δ ≤ a.1.2 ∧ a.1.2 ≤ 1 - δ := by
  have key : ∀ s : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool), s.Finite → s ⊆ A.pts →
      ∃ δ > 0, ∀ a ∈ s, δ ≤ a.1.1 ∧ a.1.1 ≤ 1 - δ ∧ δ ≤ a.1.2 ∧ a.1.2 ≤ 1 - δ := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, by simp⟩
    | @insert b s _ _ ih =>
      intro hsub
      obtain ⟨δ, hδ, h⟩ := ih ((subset_insert b s).trans hsub)
      obtain ⟨h1, h2, h3, h4⟩ := A.position_mem_Ioo b (hsub (mem_insert b s))
      refine ⟨min δ (min (min b.1.1 (1 - b.1.1)) (min b.1.2 (1 - b.1.2))), ?_, ?_⟩
      · simp only [gt_iff_lt, lt_min_iff]
        exact ⟨hδ, ⟨h1, by linarith⟩, h3, by linarith⟩
      · rintro a (rfl | ha)
        · have e1 := min_le_right δ (min (min a.1.1 (1 - a.1.1)) (min a.1.2 (1 - a.1.2)))
          have e2 := min_le_left (min a.1.1 (1 - a.1.1)) (min a.1.2 (1 - a.1.2))
          have e3 := min_le_right (min a.1.1 (1 - a.1.1)) (min a.1.2 (1 - a.1.2))
          have e4 := min_le_left a.1.1 (1 - a.1.1)
          have e5 := min_le_right a.1.1 (1 - a.1.1)
          have e6 := min_le_left a.1.2 (1 - a.1.2)
          have e7 := min_le_right a.1.2 (1 - a.1.2)
          refine ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have e1 := min_le_left δ (min (min b.1.1 (1 - b.1.1)) (min b.1.2 (1 - b.1.2)))
          obtain ⟨g1, g2, g3, g4⟩ := h a ha
          refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact key A.pts A.finite subset_rfl

/-- The points of a boundary are separated: around each of them some disc of positive radius
contains the position of no other point. -/
theorem exists_separation (A : Boundary C) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ A.pts) :
    ∃ δ > 0, ∀ b ∈ A.pts, dist b.1 a.1 < δ → b = a := by
  have key : ∀ s : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool), s.Finite → s ⊆ A.pts →
      ∃ δ > 0, ∀ b ∈ s, dist b.1 a.1 < δ → b = a := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, by simp⟩
    | @insert c s _ _ ih =>
      intro hsub
      obtain ⟨δ, hδ, h⟩ := ih ((subset_insert c s).trans hsub)
      by_cases hc : c.1 = a.1
      · refine ⟨δ, hδ, ?_⟩
        rintro b (rfl | hb) hd
        · exact A.position_injective b (hsub (mem_insert b s)) a ha hc
        · exact h b hb hd
      · refine ⟨min δ (dist c.1 a.1), lt_min hδ (dist_pos.2 hc), ?_⟩
        rintro b (rfl | hb) hd
        · exact absurd (lt_of_lt_of_le hd (min_le_right _ _)) (lt_irrefl _)
        · exact h b hb (lt_of_lt_of_le hd (min_le_left _ _))
  exact key A.pts A.finite subset_rfl

/-- The framing vectors of the points of a boundary are bounded away from zero: some positive
number is at most the length of each of them. -/
theorem exists_le_norm_framing (A : Boundary C) : ∃ δ > 0, ∀ a ∈ A.pts, δ ≤ ‖a.2.1‖ := by
  rcases A.pts.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image A.pts (fun a => ‖a.2.1‖) A.finite h
    exact ⟨‖a₀.2.1‖, norm_pos_iff.2 (A.framing_ne_zero a₀ ha₀), hmin⟩

/-- There are boundaries with any number of points, all of one colour. -/
theorem exists_ncard_eq (n : ℕ) (X : C) : ∃ A : Boundary C, A.pts.ncard = n := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let f : Fin n → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
    fun i => ((1 / 2, ((i : ℝ) + 1) / ((n : ℝ) + 1)), (1, 0), X, true)
  have hf : Function.Injective f := by
    intro i j h
    have h1 : ((i : ℝ) + 1) / ((n : ℝ) + 1) = ((j : ℝ) + 1) / ((n : ℝ) + 1) :=
      congrArg (fun z => z.1.2) h
    have h2 : (i : ℝ) + 1 = (j : ℝ) + 1 := by
      field_simp at h1
      exact h1
    have h3 : (i : ℝ) = (j : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  refine ⟨⟨range f, finite_range f, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    have hi : ((i : ℕ) : ℝ) + 1 < (n : ℝ) + 1 := by
      have : ((i : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast i.2
      linarith
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
    simp only [f, openSquare, mem_prod, mem_Ioo]
    refine ⟨⟨by norm_num, by norm_num⟩, by positivity, ?_⟩
    rw [div_lt_one hn]
    exact hi
  · rintro _ ⟨i, rfl⟩
    simp [f]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have h1 : ((i : ℝ) + 1) / ((n : ℝ) + 1) = ((j : ℝ) + 1) / ((n : ℝ) + 1) :=
      congrArg (fun z => z.2) h
    simp only [f]
    rw [h1]
  · show (range f).ncard = n
    rw [← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-- The empty set is a boundary: the unit object. -/
theorem exists_pts_eq_empty : ∃ A : Boundary C, A.pts = ∅ :=
  ⟨⟨∅, finite_empty, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
    fun _ h => absurd h (notMem_empty _)⟩, rfl⟩

/-- Flipping the directions of all points of a boundary gives a boundary, with the same
positions, framings and colours: the dual object. -/
theorem exists_pts_flip (A : Boundary C) :
    ∃ B : Boundary C, ∀ (p v : ℝ × ℝ) (X : C) (ε : Bool),
      (p, v, X, ε) ∈ B.pts ↔ (p, v, X, !ε) ∈ A.pts := by
  refine ⟨⟨(fun a => (a.1, a.2.1, a.2.2.1, !a.2.2.2)) '' A.pts, A.finite.image _, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  · rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]
  · intro p v X ε
    constructor
    · rintro ⟨a, ha, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e : a = (p, v, X, !ε) := by
        rw [← h1, ← h2, ← h3, ← h4, Bool.not_not]
      rw [← e]
      exact ha
    · intro h
      exact ⟨_, h, by simp⟩

/-- The juxtaposition of two boundaries is a boundary: the points of `A`, retracted into the half
`y < 1 / 2` of the square by `(x, y) ↦ (x, y / 2)`, together with the points of `B`, retracted
into the half `y > 1 / 2` by `(x, y) ↦ (x, (1 + y) / 2)`. The framings are moved by the
derivative of the two retractions, and the colours and directions are kept. It is the tensor
product of the two objects. -/
theorem exists_pts_juxtaposition (A B : Boundary C) :
    ∃ T : Boundary C, T.pts =
      (fun a => ((a.1.1, a.1.2 / 2), (a.2.1.1, a.2.1.2 / 2), a.2.2)) '' A.pts ∪
        (fun a => ((a.1.1, (1 + a.1.2) / 2), (a.2.1.1, a.2.1.2 / 2), a.2.2)) '' B.pts := by
  refine ⟨⟨_, (A.finite.image _).union (B.finite.image _), ?_, ?_, ?_⟩, rfl⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · have h := A.mem_openSquare a ha
      simp only [openSquare, mem_prod, mem_Ioo] at h ⊢
      exact ⟨⟨h.1.1, h.1.2⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
    · have h := B.mem_openSquare a ha
      simp only [openSquare, mem_prod, mem_Ioo] at h ⊢
      exact ⟨⟨h.1.1, h.1.2⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · intro h0
      apply A.framing_ne_zero a ha
      simp only [Prod.mk_eq_zero] at h0
      exact Prod.ext h0.1 (by simpa using h0.2)
    · intro h0
      apply B.framing_ne_zero a ha
      simp only [Prod.mk_eq_zero] at h0
      exact Prod.ext h0.1 (by simpa using h0.2)
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) h
    · have e : a = b := by
        apply A.position_injective a ha b hb
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (by linarith [h.2])
      rw [e]
    · exfalso
      have h1 := A.mem_openSquare a ha
      have h2 := B.mem_openSquare b hb
      simp only [openSquare, mem_prod, mem_Ioo] at h1 h2
      simp only [Prod.mk.injEq] at h
      linarith [h.2, h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    · exfalso
      have h1 := B.mem_openSquare a ha
      have h2 := A.mem_openSquare b hb
      simp only [openSquare, mem_prod, mem_Ioo] at h1 h2
      simp only [Prod.mk.injEq] at h
      linarith [h.2, h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    · have e : a = b := by
        apply B.position_injective a ha b hb
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (by linarith [h.2])
      rw [e]

/-! ### Other surfaces -/

section Surface

open Bundle TopologicalSpace
open scoped Manifold

/-- The boundaries over the square are the boundaries over the open square of the plane, in the
general form of the boundaries over an open subset of a manifold: the point at the position `p`
with the framing `v` corresponds to the tangent vector `v` of the plane at `p`, with the same
colour and direction. -/
theorem exists_equiv_surfaceBoundary :
    ∃ e : Boundary C ≃ SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C,
      ∀ (A : Boundary C) (p v : ℝ × ℝ) (X : C) (ε : Bool),
        ((⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, ε) ∈ (e A).pts ↔
          (p, v, X, ε) ∈ A.pts :=
  ⟨Boundary.surfaceEquiv, fun A p v X ε => A.mem_toSurface_pts p v X ε⟩

/-- An embedding of the square into a surface carries the boundaries over the square to
boundaries over that surface: for a map `f` of the plane into a manifold `M` that is injective
on the open square, sends it into the open subset `U` and has an injective differential at each
of its points, the points of a boundary over the square, moved by `f`, with their framings
moved by the differential of `f`, form a boundary over `U`. -/
theorem exists_surfaceBoundary_pts_eq_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (A : Boundary C) (f : ℝ × ℝ → M) (U : Opens M)
    (hU : ∀ p ∈ openSquare, f p ∈ U) (hinj : InjOn f openSquare)
    (hd : ∀ p ∈ openSquare, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p)) :
    ∃ B : SurfaceBoundary I U C, B.pts =
      (fun a => ((⟨f a.1, mfderiv 𝓘(ℝ, ℝ × ℝ) I f a.1 a.2.1⟩ : TangentBundle I M), a.2.2)) ''
        A.pts :=
  ⟨A.mapSurface I f U hU hinj hd, rfl⟩

end Surface

end Boundary

end RibbonGraphB
