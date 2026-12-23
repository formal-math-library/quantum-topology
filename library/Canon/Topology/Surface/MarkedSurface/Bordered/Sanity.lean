/-
Tests for bordered surfaces with marked points.
-/
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Canon.Topology.Surface.MarkedSurface.Bordered
import Canon.Topology.Surface.MarkedSurface.Puncture
import Canon.Lemmas.Surface.Marked.Annulus
import Canon.Lemmas.Surface.Marked.Closed
import Canon.Lemmas.Surface.Marked.DiscBoundary
import Canon.Lemmas.Surface.Marked.OneHoledTorus
import Canon.Lemmas.Surface.Marked.Square

/-!
# Tests for `MarkedSurface.IsBordered`

* Discs: the square `[0,1]²` with a finite set `B` of points of its sides and a finite set `P`
  of interior points marked is a `|B|`-gon with `|P|` punctures. It is bordered exactly when
  `|B| ≥ 4`, or `|B| ≥ 2` and there is a puncture, or `|B| = 1` and there are at least two
  punctures (`isBordered_square_union_iff`). So the quadrilateral, the square with its four
  corners marked, is bordered; the unpunctured monogon, digon and triangle are not; the
  once-punctured monogon is not; the once-punctured digon and the twice-punctured monogon are;
  and a disc with no marked point on its boundary circle is not.
* Spheres: a sphere is bordered exactly when at least four points are marked
  (`isBordered_sphere_iff`).
* Tori: a torus is bordered as soon as a point is marked (`isBordered_torus_iff`), so the
  exclusion of few punctures concerns spheres only.
* Annuli: an annulus is bordered exactly when both boundary circles carry a marked point
  (`isBordered_annulus_iff`); one marked point on each circle is enough, the exclusion of digons
  concerning discs only.
* The one-holed torus is bordered exactly when its boundary circle carries a marked point
  (`isBordered_oneHoledTorus_iff`): the exclusion of monogons concerns discs only.
* `isBordered_iff`: on a surface, the six conditions in the words of the
  source: the excluded sphere is one whose marked points are punctures, as they all are.
* `IsBordered.polygon_cases`: on any surface that is a disc, a bordered pair has a marked point
  on the boundary circle and is one of the polygons found on the square.
* The punctures are those of `MarkedSurface.IsPuncture`.
-/

noncomputable section

open Set Metric

open scoped Manifold

namespace MarkedSurface.BorderedSanity

open MarkedModel

/-- The plane has dimension two. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩

/-- The product of two lines has dimension two. -/
local instance :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp⟩

/-- The sphere is connected. -/
local instance : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)

/-! ### Discs -/

/-- The square `[0,1]²` with the points of `B`, on its sides, and the points of `P`, in its
interior, marked, is a `|B|`-gon with `|P|` punctures. It is a bordered surface exactly when
`|B| ≥ 4`, or `|B| ≥ 2` and there is a puncture, or `|B| = 1` and there are at least two
punctures. -/
theorem isBordered_square_union_iff {B P : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)}
    (hB : ∀ q ∈ B, ((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∨ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1))
    (hP : ∀ q ∈ P, (0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1) ∧ (0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1)) :
    IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1)) (B ∪ P) ↔
      4 ≤ B.card ∨ (2 ≤ B.card ∧ 1 ≤ P.card) ∨ (B.card = 1 ∧ 2 ≤ P.card) := by
  have hb := ncard_union_inter_boundary_sq hB hP
  have hi := ncard_union_inter_interior_sq hB hP
  have hc := forall_exists_mem_connectedComponentIn_sq_iff (B ∪ P)
  constructor
  · intro h
    have hn : B.card ≠ 0 := (exists_mem_union_mem_boundary_sq_iff hB hP).1
      (hc.1 h.exists_mem_connectedComponentIn)
    have h4 := h.one_lt_ncard_of_monogon nonempty_sq_homeomorph_closedBall
    have h5 := h.ncard_ne_zero_of_digon nonempty_sq_homeomorph_closedBall
    have h6 := h.ncard_ne_zero_of_triangle nonempty_sq_homeomorph_closedBall
    rw [hb, hi] at h4 h5 h6
    omega
  · intro h
    have hn : B.card ≠ 0 := by omega
    have hex := (exists_mem_union_mem_boundary_sq_iff hB hP).2 hn
    refine ⟨?_, hc.2 hex, fun hs => absurd hs not_nonempty_sq_homeomorph_sphere, ?_, ?_, ?_⟩
    · obtain ⟨p, hp, -⟩ := hex
      exact ⟨p, hp⟩
    · intro _ h1
      rw [hb] at h1
      rw [hi]
      omega
    · intro _ h1
      rw [hb] at h1
      rw [hi]
      omega
    · intro _ h1
      rw [hb] at h1
      rw [hi]
      omega

/-- The unpunctured quadrilateral, the square with its four corners marked, is a bordered surface
with marked points. -/
theorem isBordered_quadrilateral :
    IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1))
      ({(0, 0), (1, 0), (1, 1), (0, 1)} : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
  have h := isBordered_square_union_iff (B := {(0, 0), (1, 0), (1, 1), (0, 1)}) (P := ∅)
    (by simp) (by simp)
  rw [Finset.union_empty, card_corners] at h
  exact h.2 (Or.inl le_rfl)

/-- A disc without marked points is not a bordered surface. -/
theorem not_isBordered_square_empty :
    ¬ IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1)) (∅ : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :=
  fun h => absurd h.nonempty Finset.not_nonempty_empty

/-- The unpunctured monogon, the square with one corner marked, is not a bordered surface. -/
theorem not_isBordered_monogon :
    ¬ IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1))
      ({(0, 0)} : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := fun h' => by
  have h := isBordered_square_union_iff (B := {(0, 0)}) (P := ∅) (by simp) (by simp)
  rw [Finset.union_empty, Finset.card_singleton, Finset.card_empty] at h
  have := h.1 h'
  omega

/-- The unpunctured digon, the square with two opposite corners marked, is not a bordered
surface. -/
theorem not_isBordered_digon :
    ¬ IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1))
      ({(0, 0), (1, 1)} : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := fun h' => by
  have h := isBordered_square_union_iff (B := {(0, 0), (1, 1)}) (P := ∅) (by simp) (by simp)
  rw [Finset.union_empty, card_two_corners, Finset.card_empty] at h
  have := h.1 h'
  omega

/-- The unpunctured triangle, the square with three corners marked, is not a bordered surface. -/
theorem not_isBordered_triangle :
    ¬ IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1))
      ({(0, 0), (1, 0), (1, 1)} : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := fun h' => by
  have h := isBordered_square_union_iff (B := {(0, 0), (1, 0), (1, 1)}) (P := ∅) (by simp)
    (by simp)
  rw [Finset.union_empty, card_three_corners, Finset.card_empty] at h
  have := h.1 h'
  omega

/-- The once-punctured monogon, the square with one corner and its centre marked, is not a
bordered surface. -/
theorem not_isBordered_oncePuncturedMonogon :
    ¬ IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1))
      ({(0, 0)} ∪ {(⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩)} :
        Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := fun h' => by
  have h := (isBordered_square_union_iff (by simp) (by
    simp only [Finset.mem_singleton, forall_eq]
    norm_num)).1 h'
  rw [Finset.card_singleton, Finset.card_singleton] at h
  omega

/-- The once-punctured digon, the square with two opposite corners and its centre marked, is a
bordered surface. -/
theorem isBordered_oncePuncturedDigon :
    IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1))
      ({(0, 0), (1, 1)} ∪ {(⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩)} :
        Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
  refine (isBordered_square_union_iff (by simp) (by
    simp only [Finset.mem_singleton, forall_eq]
    norm_num)).2 (Or.inr (Or.inl ?_))
  rw [card_two_corners, Finset.card_singleton]
  exact ⟨le_rfl, le_rfl⟩

/-- The twice-punctured monogon, the square with one corner and the interior points `(1/2, 1/2)`
and `(1/3, 1/2)` marked, is a bordered surface. -/
theorem isBordered_twicePuncturedMonogon :
    IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1))
      ({(0, 0)} ∪ {(⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩),
        (⟨1 / 3, by norm_num⟩, ⟨1 / 2, by norm_num⟩)} :
        Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
  refine (isBordered_square_union_iff (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    norm_num)).2 (Or.inr (Or.inr ⟨Finset.card_singleton _, ?_⟩))
  rw [Finset.card_pair (by simp)]

/-- A disc whose marked points are all punctures, none lying on the boundary circle, is not a
bordered surface, however many punctures there are. -/
theorem not_isBordered_square_of_interior {P : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)}
    (hP : ∀ q ∈ P, (0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1) ∧ (0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1)) :
    ¬ IsBordered ((Manifold.Orientation.icc (0 : ℝ) 1).prod (Manifold.Orientation.icc (0 : ℝ) 1)) P := fun h' => by
  have h := isBordered_square_union_iff (B := ∅) (by simp) hP
  rw [Finset.empty_union, Finset.card_empty] at h
  have := h.1 h'
  omega

/-! ### Spheres -/

/-- A sphere with marked points is a bordered surface exactly when at least four points are
marked. -/
theorem isBordered_sphere_iff (M : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsBordered (Manifold.sphereOrientation 2) M ↔ 4 ≤ M.card := by
  constructor
  · intro h
    have h1 := h.nonempty.card_pos
    have h3 := h.card_notMem_of_sphere ⟨Homeomorph.refl _⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h3
    omega
  · intro h
    refine ⟨Finset.card_pos.1 (by omega), fun x hx => ?_, fun _ => ?_,
      fun hd => absurd hd not_nonempty_sphere2_homeomorph_closedBall,
      fun hd => absurd hd not_nonempty_sphere2_homeomorph_closedBall,
      fun hd => absurd hd not_nonempty_sphere2_homeomorph_closedBall⟩
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      omega

/-- Some sphere with four punctures is a bordered surface. -/
theorem exists_isBordered_sphere :
    ∃ M : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), M.card = 4 ∧ IsBordered (Manifold.sphereOrientation 2) M :=
  ⟨sphereMarks, card_sphereMarks, (isBordered_sphere_iff sphereMarks).2 card_sphereMarks.ge⟩

/-- Some sphere with three punctures is not a bordered surface. -/
theorem exists_not_isBordered_sphere :
    ∃ M : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      M.card = 3 ∧ ¬ IsBordered (Manifold.sphereOrientation 2) M :=
  ⟨sphereTriple, card_sphereTriple, fun h => by
    have := (isBordered_sphere_iff sphereTriple).1 h
    rw [card_sphereTriple] at this
    omega⟩

/-- The sphere without marked points is not a bordered surface. -/
theorem not_isBordered_sphere_empty :
    ¬ IsBordered (Manifold.sphereOrientation 2) (∅ : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  fun h => absurd h.nonempty Finset.not_nonempty_empty

/-! ### Tori -/

/-- A torus with marked points is a bordered surface as soon as some point is marked. -/
theorem isBordered_torus_iff (M : Finset (Circle × Circle)) :
    IsBordered Surface.torusOrientation M ↔ M.Nonempty := by
  refine ⟨fun h => h.nonempty, fun h => ⟨h, fun x hx => ?_,
    fun hs => absurd hs not_nonempty_torus_homeomorph_sphere,
    fun hd => absurd hd not_nonempty_torus_homeomorph_closedBall,
    fun hd => absurd hd not_nonempty_torus_homeomorph_closedBall,
    fun hd => absurd hd not_nonempty_torus_homeomorph_closedBall⟩⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact hx.elim

/-- The once-punctured torus is a bordered surface. -/
theorem isBordered_oncePuncturedTorus :
    IsBordered Surface.torusOrientation ({((1 : Circle), (1 : Circle))} : Finset (Circle × Circle)) :=
  (isBordered_torus_iff _).2 (Finset.singleton_nonempty _)

/-! ### Annuli -/

/-- An annulus `S¹ × [0,1]` with marked points is a bordered surface exactly when each of its two
boundary circles, at heights `0` and `1`, carries a marked point. -/
theorem isBordered_annulus_iff (M : Finset (Circle × Icc (0 : ℝ) 1)) :
    IsBordered (Surface.circleOrientation.prod (Manifold.Orientation.icc (0 : ℝ) 1)) M ↔ (∃ p ∈ M, p.2 = 0) ∧ (∃ p ∈ M, p.2 = 1) := by
  rw [← forall_exists_mem_connectedComponentIn_ann_iff]
  refine ⟨fun h => h.exists_mem_connectedComponentIn, fun h => ⟨?_, h,
    fun hs => absurd hs not_nonempty_ann_homeomorph_sphere,
    fun hd => absurd hd not_nonempty_ann_homeomorph_closedBall,
    fun hd => absurd hd not_nonempty_ann_homeomorph_closedBall,
    fun hd => absurd hd not_nonempty_ann_homeomorph_closedBall⟩⟩
  obtain ⟨⟨p, hp, -⟩, -⟩ := (forall_exists_mem_connectedComponentIn_ann_iff M).1 h
  exact ⟨p, hp⟩

open Classical in
/-- The annulus with one marked point on each boundary circle is a bordered surface, although
it has two marked points on its boundary and no puncture. -/
theorem isBordered_annulus_pair :
    IsBordered (Surface.circleOrientation.prod (Manifold.Orientation.icc (0 : ℝ) 1)) ({(1, 0), (1, 1)} : Finset (Circle × Icc (0 : ℝ) 1)) :=
  (isBordered_annulus_iff _).2 ⟨⟨(1, 0), by simp, rfl⟩, ⟨(1, 1), by simp, rfl⟩⟩

/-- The annulus with a single marked point, on its lower boundary circle, is not a bordered
surface: the upper circle carries no marked point. -/
theorem not_isBordered_annulus_singleton :
    ¬ IsBordered (Surface.circleOrientation.prod (Manifold.Orientation.icc (0 : ℝ) 1)) ({(1, 0)} : Finset (Circle × Icc (0 : ℝ) 1)) := fun h => by
  obtain ⟨-, p, hp, hp'⟩ := (isBordered_annulus_iff _).1 h
  rw [Finset.mem_singleton.1 hp] at hp'
  exact absurd (congrArg (Subtype.val : Icc (0 : ℝ) 1 → ℝ) hp') (by norm_num)

/-! ### The one-holed torus -/

section OneHoledTorus

open BordismPresentation.OneHoledTorus
open scoped ContDiff

local instance : ConnectedSpace Body := connectedSpace_oneHoledTorus

local instance : IsManifold (𝓡∂ 2) 1 Body := .of_le (n := ∞) (by simp)

/-- The one-holed torus is a bordered surface exactly when its boundary circle carries a marked
point; a single one is enough. -/
theorem isBordered_oneHoledTorus_iff (M : Finset Body) :
    IsBordered orientation M ↔ ∃ p ∈ M, p ∈ (𝓡∂ 2).boundary Body := by
  have hc := isConnected_boundary_oneHoledTorus
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hc.nonempty
    obtain ⟨p, hp, hpx⟩ := h.exists_mem_connectedComponentIn x hx
    exact ⟨p, hp, connectedComponentIn_subset _ _ hpx⟩
  · rintro ⟨p, hp, hpb⟩
    have hd := not_nonempty_oneHoledTorus_homeomorph_closedBall
    exact ⟨⟨p, hp⟩, fun x hx => ⟨p, hp, hc.isPreconnected.subset_connectedComponentIn hx subset_rfl
      hpb⟩, fun h => absurd h not_nonempty_oneHoledTorus_homeomorph_sphere, fun h => absurd h hd,
      fun h => absurd h hd, fun h => absurd h hd⟩

end OneHoledTorus

/-! ### Surfaces in general -/

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [Fact (Module.finrank ℝ E = 2)] [IsManifold 𝓜 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation 𝓜 S}

/-- A bordered sphere has at least four marked points. -/
theorem IsBordered.four_le_card_of_sphere {M : Finset S} (h : IsBordered o M)
    (hs : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : 4 ≤ M.card := by
  have h1 := h.nonempty.card_pos
  have h3 := h.card_notMem_of_sphere hs
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h3
  omega

/-- A bordered disc has a marked point on its boundary circle, and it is an `m`-gon with `m ≥ 4`,
or with `m ≥ 2` and a puncture, or a monogon with at least two punctures. -/
theorem IsBordered.polygon_cases {M : Finset S} (h : IsBordered o M)
    (e : S ≃ₜ closedBall (0 : ℂ) 1) :
    4 ≤ ((M : Set S) ∩ 𝓜.boundary S).ncard ∨
      (2 ≤ ((M : Set S) ∩ 𝓜.boundary S).ncard ∧ 1 ≤ ((M : Set S) ∩ 𝓜.interior S).ncard) ∨
      (((M : Set S) ∩ 𝓜.boundary S).ncard = 1 ∧ 2 ≤ ((M : Set S) ∩ 𝓜.interior S).ncard) := by
  have h4 := h.one_lt_ncard_of_monogon ⟨e⟩
  have h5 := h.ncard_ne_zero_of_digon ⟨e⟩
  have h6 := h.ncard_ne_zero_of_triangle ⟨e⟩
  obtain ⟨x, hx⟩ := nonempty_boundary_of_homeomorph_closedBall 𝓜 Fact.out e
  obtain ⟨p, hpM, hpx⟩ := h.exists_mem_connectedComponentIn x hx
  have hb : ((M : Set S) ∩ 𝓜.boundary S).ncard ≠ 0 :=
    ((Set.ncard_pos (M.finite_toSet.inter_of_left _)).2
      ⟨p, hpM, connectedComponentIn_subset _ _ hpx⟩).ne'
  omega

/-- On a surface, the six conditions in the words of the source: some point is marked; every
boundary component carries a marked point; the pair is not a sphere whose marked points are one,
two or three punctures; not a monogon with at most one puncture; not a digon without punctures;
not a triangle without punctures. -/
theorem isBordered_iff (M : Finset S) :
    IsBordered o M ↔ M.Nonempty ∧
      (∀ x ∈ 𝓜.boundary S, ∃ p ∈ M, p ∈ connectedComponentIn (𝓜.boundary S) x) ∧
      ¬ (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        (M : Set S) ⊆ 𝓜.interior S ∧ (M.card = 1 ∨ M.card = 2 ∨ M.card = 3)) ∧
      ¬ (Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧ ((M : Set S) ∩ 𝓜.boundary S).ncard = 1 ∧
        ((M : Set S) ∩ 𝓜.interior S).ncard ≤ 1) ∧
      ¬ (Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧ ((M : Set S) ∩ 𝓜.boundary S).ncard = 2 ∧
        ((M : Set S) ∩ 𝓜.interior S).ncard = 0) ∧
      ¬ (Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧ ((M : Set S) ∩ 𝓜.boundary S).ncard = 3 ∧
        ((M : Set S) ∩ 𝓜.interior S).ncard = 0) := by
  constructor
  · intro h
    refine ⟨h.nonempty, h.exists_mem_connectedComponentIn, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hs, -, hc⟩
      have := IsBordered.four_le_card_of_sphere h hs
      omega
    · rintro ⟨hd, h1, h2⟩
      have := h.one_lt_ncard_of_monogon hd h1
      omega
    · rintro ⟨hd, h1, h2⟩
      exact h.ncard_ne_zero_of_digon hd h1 h2
    · rintro ⟨hd, h1, h2⟩
      exact h.ncard_ne_zero_of_triangle hd h1 h2
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, fun ⟨e⟩ hc => h3 ⟨⟨e⟩, ?_, ?_⟩, fun hd hb => ?_, fun hd hb hp => ?_,
      fun hd hb hp => ?_⟩
    · rw [← 𝓜.compl_boundary, boundary_eq_empty_of_homeomorph_sphere 𝓜 Fact.out e, compl_empty]
      exact subset_univ _
    · simpa only [mem_insert_iff, mem_singleton_iff] using hc
    · by_contra hlt
      exact h4 ⟨hd, hb, by omega⟩
    · exact h5 ⟨hd, hb, hp⟩
    · exact h6 ⟨hd, hb, hp⟩

/-! ### The punctures -/

/-- The punctures counted by `IsBordered` are those of `MarkedSurface.IsPuncture`: in a bordered
monogon at least two marked points are punctures. -/
theorem IsBordered.one_lt_ncard_isPuncture_of_monogon {M : Finset S} (h : IsBordered o M)
    (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1))
    (h1 : ((M : Set S) ∩ 𝓜.boundary S).ncard = 1) : 1 < {p | IsPuncture 𝓜 M p}.ncard :=
  h.one_lt_ncard_of_monogon hd h1

/-- A bordered digon or triangle has a puncture in the sense of `MarkedSurface.IsPuncture`. -/
theorem IsBordered.exists_isPuncture_of_polygon {M : Finset S} (h : IsBordered o M)
    (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1))
    (h1 : ((M : Set S) ∩ 𝓜.boundary S).ncard = 2 ∨ ((M : Set S) ∩ 𝓜.boundary S).ncard = 3) :
    ∃ p, IsPuncture 𝓜 M p := by
  have h0 : ((M : Set S) ∩ 𝓜.interior S).ncard ≠ 0 :=
    h1.elim (h.ncard_ne_zero_of_digon hd) (h.ncard_ne_zero_of_triangle hd)
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h0
  exact ⟨p, hp⟩

end General

end MarkedSurface.BorderedSanity

end
