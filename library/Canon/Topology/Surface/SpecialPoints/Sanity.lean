/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.SquareBoundary
import Canon.Topology.Surface.SpecialPoints

/-!
# Tests for choices of special points

* Special points are points of the boundary that are not marked, and the component of the
  boundary through a special point contains a marked point: a hole without marked points
  carries no special point (`IsSpecialPoints.subset_boundary`, `IsSpecialPoints.disjoint`,
  `IsSpecialPoints.nonempty_inter`).  If no marked point lies on the boundary, the only choice
  is the empty one (`isSpecialPoints_iff_eq_empty`).
* A choice of special points always exists (`exists_isSpecialPoints`), it has no two points on
  one component of the boundary without the marked points (`IsSpecialPoints.eq_of_mem`), and
  its points correspond to the components of the marked boundary
  (`IsSpecialPoints.nonempty_equiv`).  If the marked boundary is connected, the choices are its
  points (`isSpecialPoints_iff_singleton`).
* The square with one marked corner, a disc with one marked point on its boundary: the choices
  of special points are the single points of the boundary other than the corner
  (`isSpecialPoints_square_iff`); the empty set, the corner, and two points are no choices
  (`not_isSpecialPoints_square`).  The square without marked points has only the empty choice
  (`isSpecialPoints_square_empty_iff`).
-/

namespace ModelWithCorners

namespace SpecialPointsSanity

open Set

open scoped Manifold Fact.Manifold

section General

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {M P : Set S}

/-- The marked boundary consists of the points of the boundary without the marked points whose
component of the boundary contains a marked point. -/
theorem markedBoundary_subset : I.markedBoundary M ⊆ I.boundary S \ M :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

/-- The components of the marked boundary are components of the boundary without the marked
points: shrinking the holes without marked points removes whole components. -/
theorem connectedComponentIn_markedBoundary {x : S} (hx : x ∈ I.markedBoundary M) :
    connectedComponentIn (I.markedBoundary M) x = connectedComponentIn (I.boundary S \ M) x := by
  refine subset_antisymm (connectedComponentIn_mono x (markedBoundary_subset I)) ?_
  have hxF : x ∈ I.boundary S \ M := markedBoundary_subset I hx
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxF) fun z hz => ?_
  have hzF : z ∈ I.boundary S \ M := connectedComponentIn_subset _ _ hz
  have hzB : z ∈ connectedComponentIn (I.boundary S) x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxF) ((connectedComponentIn_subset _ _).trans sdiff_subset) hz
  exact ⟨hzF.1, hzF.2, by rw [← connectedComponentIn_eq hzB]; exact hx.2.2⟩

/-- Special points lie on the boundary. -/
theorem IsSpecialPoints.subset_boundary (h : I.IsSpecialPoints M P) : P ⊆ I.boundary S :=
  fun _ hy => (h.1 hy).1

/-- Special points are not marked points. -/
theorem IsSpecialPoints.disjoint (h : I.IsSpecialPoints M P) : Disjoint P M :=
  disjoint_left.2 fun _ hy => (h.1 hy).2.1

/-- **Holes without marked points.**  The component of the boundary through a special point
contains a marked point: a hole whose boundary has no marked point is shrunk to a puncture and
carries no special point. -/
theorem IsSpecialPoints.nonempty_inter (h : I.IsSpecialPoints M P) {y : S} (hy : y ∈ P) :
    (connectedComponentIn (I.boundary S) y ∩ M).Nonempty :=
  (h.1 hy).2.2

/-- **No marked point on the boundary.**  If no marked point lies on the boundary, every hole is
shrunk to a puncture and the only choice of special points is the empty set. -/
theorem isSpecialPoints_iff_eq_empty (hM : Disjoint M (I.boundary S)) :
    I.IsSpecialPoints M P ↔ P = ∅ := by
  have hmb : I.markedBoundary M = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨m, hmB, hmM⟩ := hx.2.2
    exact disjoint_left.1 hM hmM (connectedComponentIn_subset _ _ hmB)
  constructor
  · intro h
    exact subset_empty_iff.1 (hmb ▸ h.1)
  · rintro rfl
    exact ⟨empty_subset _, fun x hx => absurd (hmb ▸ hx) (notMem_empty x)⟩

/-- **Existence.**  For every set of marked points there is a choice of special points: choose
a point in each component of the marked boundary. -/
theorem exists_isSpecialPoints (M : Set S) : ∃ P, I.IsSpecialPoints M P := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨∅, empty_subset _, fun x => isEmptyElim x⟩
  let K : S → Set S := fun x => connectedComponentIn (I.markedBoundary M) x
  let pick : Set S → S := fun s => Classical.epsilon (· ∈ s)
  have hpick : ∀ x ∈ I.markedBoundary M, pick (K x) ∈ K x := fun x hx =>
    Classical.epsilon_spec (p := (· ∈ K x)) ⟨x, mem_connectedComponentIn hx⟩
  refine ⟨{y | y ∈ I.markedBoundary M ∧ y = pick (K y)}, fun y hy => hy.1, fun x hx => ?_⟩
  have hK : K (pick (K x)) = K x := (connectedComponentIn_eq (hpick x hx)).symm
  refine ⟨pick (K x), ⟨⟨connectedComponentIn_subset _ _ (hpick x hx), by rw [hK]⟩,
    hpick x hx⟩, ?_⟩
  rintro y ⟨⟨-, hy⟩, hyK⟩
  have : K y = K x := (connectedComponentIn_eq hyK).symm
  rw [hy, this]

/-- **One point on each arc.**  Two special points of one choice that lie on the same component
of the boundary without the marked points are equal. -/
theorem IsSpecialPoints.eq_of_mem (h : I.IsSpecialPoints M P) {x y : S} (hx : x ∈ P)
    (hy : y ∈ P) (hxy : y ∈ connectedComponentIn (I.boundary S \ M) x) : x = y := by
  obtain ⟨z, -, hz⟩ := h.2 x (h.1 hx)
  rw [← connectedComponentIn_markedBoundary I (h.1 hx)] at hxy
  exact (hz x ⟨hx, mem_connectedComponentIn (h.1 hx)⟩).trans (hz y ⟨hy, hxy⟩).symm

/-- **As many special points as arcs.**  The points of a choice of special points correspond to
the connected components of the marked boundary. -/
theorem IsSpecialPoints.nonempty_equiv (h : I.IsSpecialPoints M P) :
    Nonempty (P ≃ ConnectedComponents (I.markedBoundary M)) := by
  have hcomp : ∀ a b : I.markedBoundary M,
      (a : S) ∈ connectedComponentIn (I.markedBoundary M) b ↔ a ∈ connectedComponent b := by
    intro a b
    rw [connectedComponentIn_eq_image b.2]
    exact ⟨fun ⟨c, hc, hca⟩ => by rwa [← Subtype.ext hca], fun ha => ⟨a, ha, rfl⟩⟩
  refine ⟨Equiv.ofBijective (fun y => ConnectedComponents.mk ⟨y.1, h.1 y.2⟩) ⟨?_, ?_⟩⟩
  · intro y y' hyy'
    have h1 := (hcomp _ _).2 (ConnectedComponents.coe_eq_coe'.1 hyy')
    obtain ⟨z, -, hz⟩ := h.2 y'.1 (h.1 y'.2)
    exact Subtype.ext ((hz y.1 ⟨y.2, h1⟩).trans
      (hz y'.1 ⟨y'.2, mem_connectedComponentIn (h.1 y'.2)⟩).symm)
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨z, ⟨hzP, hzx⟩, -⟩ := h.2 x.1 x.2
    exact ⟨⟨z, hzP⟩, ConnectedComponents.coe_eq_coe'.2 ((hcomp ⟨z, h.1 hzP⟩ x).1 hzx)⟩

/-- **One arc.**  If the marked boundary is connected, the choices of special points are its
single points. -/
theorem isSpecialPoints_iff_singleton (hc : IsPreconnected (I.markedBoundary M))
    (hne : (I.markedBoundary M).Nonempty) :
    I.IsSpecialPoints M P ↔ ∃ p ∈ I.markedBoundary M, P = {p} := by
  constructor
  · rintro ⟨hsub, huniq⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, ⟨hpP, -⟩, hp⟩ := huniq x hx
    refine ⟨p, hsub hpP, Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 hpP)⟩
    exact hp y ⟨hy, by rw [hc.connectedComponentIn hx]; exact hsub hy⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨singleton_subset_iff.2 hp, fun x hx => ⟨p, ⟨rfl, ?_⟩, fun y hy => hy.1⟩⟩
    rw [hc.connectedComponentIn hx]
    exact hp

end General

section Square

variable (x y : ℝ) [Fact (x < y)]

/-- On the square with the marked corner `(x, x)`, the marked boundary is the boundary without
the corner. -/
theorem markedBoundary_square :
    ((𝓡∂ 1).prod (𝓡∂ 1)).markedBoundary ({(⊥, ⊥)} : Set (Icc x y × Icc x y)) =
      ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc x y × Icc x y) \ {(⊥, ⊥)} := by
  ext p
  refine ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun hp => ⟨hp.1, hp.2, (⊥, ⊥), ?_, rfl⟩⟩
  rw [(Manifold.isPreconnected_boundary_square x y).connectedComponentIn hp.1,
    Manifold.mem_boundary_square_iff]
  exact Or.inl rfl

/-- **The square with one marked corner.**  The square `[x, y] × [x, y]` with the marked point
`(x, x)` is a disc with one marked point on its boundary.  Its boundary without the marked
point is one arc, and the choices of special points are the sets of one point of the boundary
other than the corner. -/
theorem isSpecialPoints_square_iff (P : Set (Icc x y × Icc x y)) :
    ((𝓡∂ 1).prod (𝓡∂ 1)).IsSpecialPoints {(⊥, ⊥)} P ↔
      ∃ p : Icc x y × Icc x y,
        (p.1 = ⊥ ∨ p.1 = ⊤ ∨ p.2 = ⊥ ∨ p.2 = ⊤) ∧ p ≠ (⊥, ⊥) ∧ P = {p} := by
  have hbt : (⊥ : Icc x y) ≠ ⊤ := ne_of_lt (Fact.out : x < y)
  have hne : (((𝓡∂ 1).prod (𝓡∂ 1)).markedBoundary
      ({(⊥, ⊥)} : Set (Icc x y × Icc x y))).Nonempty := by
    rw [markedBoundary_square]
    exact ⟨(⊤, ⊤), (Manifold.mem_boundary_square_iff x y _).2 (Or.inr (Or.inl rfl)),
      fun h => hbt (Prod.ext_iff.1 h).1.symm⟩
  rw [isSpecialPoints_iff_singleton _
    (by rw [markedBoundary_square]; exact Manifold.isPreconnected_boundary_square_diff x y) hne,
    markedBoundary_square]
  simp only [mem_sdiff, Manifold.mem_boundary_square_iff, mem_singleton_iff, and_assoc]

/-- On the square with one marked corner the empty set, the marked corner itself, and a set of
two points of the boundary are not choices of special points; the opposite corner is one. -/
theorem not_isSpecialPoints_square :
    ¬ ((𝓡∂ 1).prod (𝓡∂ 1)).IsSpecialPoints {(⊥, ⊥)} (∅ : Set (Icc x y × Icc x y)) ∧
      ¬ ((𝓡∂ 1).prod (𝓡∂ 1)).IsSpecialPoints {(⊥, ⊥)} ({(⊥, ⊥)} : Set (Icc x y × Icc x y)) ∧
      ¬ ((𝓡∂ 1).prod (𝓡∂ 1)).IsSpecialPoints {(⊥, ⊥)}
        ({(⊤, ⊤), (⊤, ⊥)} : Set (Icc x y × Icc x y)) ∧
      ((𝓡∂ 1).prod (𝓡∂ 1)).IsSpecialPoints {(⊥, ⊥)} ({(⊤, ⊤)} : Set (Icc x y × Icc x y)) := by
  have hbt : (⊥ : Icc x y) ≠ ⊤ := ne_of_lt (Fact.out : x < y)
  simp only [isSpecialPoints_square_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p, -, -, hp⟩
    exact (singleton_ne_empty p) hp.symm
  · rintro ⟨p, -, hne, hp⟩
    exact hne (singleton_eq_singleton_iff.1 hp).symm
  · rintro ⟨p, -, -, hp⟩
    have h1 : ((⊤ : Icc x y), (⊤ : Icc x y)) = p := by
      have : ((⊤ : Icc x y), (⊤ : Icc x y)) ∈ ({p} : Set _) := hp ▸ mem_insert _ _
      exact this
    have h2 : ((⊤ : Icc x y), (⊥ : Icc x y)) = p := by
      have : ((⊤ : Icc x y), (⊥ : Icc x y)) ∈ ({p} : Set _) :=
        hp ▸ mem_insert_of_mem _ rfl
      exact this
    exact hbt (Prod.ext_iff.1 (h2.trans h1.symm)).2
  · exact ⟨(⊤, ⊤), Or.inr (Or.inl rfl), fun h => hbt (Prod.ext_iff.1 h).1.symm, rfl⟩

/-- **The square without marked points.**  Its one hole has no marked point and is shrunk to a
puncture: the only choice of special points is the empty set. -/
theorem isSpecialPoints_square_empty_iff (P : Set (Icc x y × Icc x y)) :
    ((𝓡∂ 1).prod (𝓡∂ 1)).IsSpecialPoints ∅ P ↔ P = ∅ :=
  isSpecialPoints_iff_eq_empty _ (empty_disjoint _)

end Square

end SpecialPointsSanity

end ModelWithCorners
