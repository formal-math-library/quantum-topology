/-
Tests for the bordered surfaces with at least two marked points.
-/
import Canon.Manifold.PuncturedSurface.Sanity
import Canon.Published3.Surface.TwoMarkedPoints
import Canon.Lemmas.Links3.Surface.MarkedSquare

/-!
# Tests for the bordered surfaces with at least two marked points

The disc with two or more marked points on its boundary circle and the annulus with one marked
point on each circle are such surfaces.  The disc with one marked point, the disc with a puncture
inside, closed surfaces such as the sphere, and two discs with one marked point each are not.  A
connected surface without punctures inside whose boundary has several components is always one.
-/

namespace Published3.HasTwoMarkedPoints

open scoped Manifold
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] [CompactSpace S] [T2Space S]

/-- There are at least two marked points. -/
theorem two_le_card {X : Manifold.PuncturedSurface I S} (h : HasTwoMarkedPoints X) :
    2 ≤ X.punctures.card :=
  Finset.one_lt_card_iff_nontrivial.2 h.2.2

/-- More marked points on the boundary do no harm. -/
theorem mono {X X' : Manifold.PuncturedSurface I S} (h : HasTwoMarkedPoints X)
    (hs : X.punctures ⊆ X'.punctures) (hb : ∀ p ∈ X'.punctures, p ∈ I.boundary S) :
    HasTwoMarkedPoints X' :=
  ⟨h.1, hb, h.2.2.mono hs⟩

/-- A connected surface without punctures inside whose boundary is not connected has two marked
points, since every boundary component contains one. -/
theorem of_not_isPreconnected [ConnectedSpace S] (X : Manifold.PuncturedSurface I S)
    (hb : ∀ p ∈ X.punctures, p ∈ I.boundary S) (h : ¬ IsPreconnected (I.boundary S)) :
    HasTwoMarkedPoints X := by
  refine ⟨inferInstance, hb, ?_⟩
  by_contra hn
  replace hn := Set.not_nontrivial_iff.1 hn
  refine h (isPreconnected_of_forall_pair fun x hx y hy => ?_)
  obtain ⟨p, hp, hpx⟩ := X.exists_mem_connectedComponentIn x hx
  obtain ⟨q, hq, hqy⟩ := X.exists_mem_connectedComponentIn y hy
  obtain rfl : p = q := hn hp hq
  exact ⟨connectedComponentIn (I.boundary S) x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, by
      rw [connectedComponentIn_eq hpx, ← connectedComponentIn_eq hqy]
      exact mem_connectedComponentIn hy, isPreconnected_connectedComponentIn⟩

/-- A closed surface is not bordered. -/
theorem not_of_boundaryless [BoundarylessManifold I S] (X : Manifold.PuncturedSurface I S) :
    ¬ HasTwoMarkedPoints X := fun h => by
  obtain ⟨p, hp⟩ := h.2.2.nonempty
  exact (ModelWithCorners.Boundaryless.boundary_eq_empty (I := I) (M := S)).le (h.2.1 p hp)

end General

/-- The disc with any finite set of at least two points on its boundary. -/
theorem exists_square (P : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) (hP : P.Nontrivial)
    (hb : ∀ p ∈ P, p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    ∃ X : Manifold.PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1),
      X.punctures = P ∧ HasTwoMarkedPoints X := by
  obtain ⟨p, hp⟩ := hP.nonempty
  obtain ⟨X, rfl⟩ := TwoMarkedPoints.exists_square hp (hb p hp)
  exact ⟨X, rfl, inferInstance, hb, hP⟩

/-- The annulus with one marked point on each of its two boundary circles. -/
theorem exists_annulus (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ X : Manifold.PuncturedSurface ((𝓡 1).prod (𝓡∂ 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1),
      (∀ q, q ∈ X.punctures ↔ q = (c, ⊥) ∨ q = (c, ⊤)) ∧ HasTwoMarkedPoints X := by
  obtain ⟨X, hX, -⟩ := Manifold.PuncturedSurface.exists_annulus c
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      exact_mod_cast Module.lt_rank_of_lt_finrank (by simp : 1 < Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 2)))) 0 zero_le_one)
  refine ⟨X, hX, inferInstance, fun q hq => ?_, (c, ⊥), (hX _).2 (Or.inl rfl), (c, ⊤),
    (hX _).2 (Or.inr rfl), fun h => by simpa using congrArg Prod.snd h⟩
  rw [Manifold.PuncturedSurface.mem_boundary_annulus]
  rcases (hX q).1 hq with rfl | rfl <;> simp

/-- The disc with one marked point is not such a surface. -/
theorem exists_card_eq_one_not :
    ∃ X : Manifold.PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1),
      X.punctures.card = 1 ∧ ¬ HasTwoMarkedPoints X := by
  obtain ⟨X, hX⟩ := TwoMarkedPoints.exists_square (Finset.mem_singleton_self (⊥, ⊥))
    ((TwoMarkedPoints.mem_boundary_square _).2 (Or.inr (Or.inl rfl)))
  have h : X.punctures.card = 1 := by simp [hX]
  exact ⟨X, h, fun h' => absurd (two_le_card h') (by simp [h])⟩

/-- A marked point inside the disc is a puncture, which is not allowed, however many marked points
there are on the boundary. -/
theorem not_of_inner_puncture
    (X : Manifold.PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1))
    (h : (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩) ∈ X.punctures) :
    ¬ HasTwoMarkedPoints X := fun hX => by
  have := hX.2.1 _ h
  rw [TwoMarkedPoints.mem_boundary_square] at this
  simp only [Subtype.ext_iff, Icc.coe_bot, Icc.coe_top] at this
  norm_num at this

/-- The sphere has no boundary, so it is not such a surface, whatever its punctures. -/
theorem not_sphere (X : Manifold.PuncturedSurface (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ¬ HasTwoMarkedPoints X :=
  not_of_boundaryless X

/-- Two discs with one marked point each have two marked points, but they are not connected. -/
theorem not_two_squares (X : Manifold.PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1))
    ((Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ⊕ (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1))) :
    ¬ HasTwoMarkedPoints X := fun h => by
  have := h.1
  have hc := isClopen_iff.1 (isClopen_range_inl (X := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
    (Y := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1))
  rcases hc with hc | hc
  · exact (range_nonempty _).ne_empty hc
  · obtain ⟨x, hx⟩ := (hc ▸ mem_univ (Sum.inr (⊥, ⊥)) :
      (Sum.inr (⊥, ⊥) : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ⊕ (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) ∈
        range Sum.inl)
    cases hx

end Published3.HasTwoMarkedPoints
