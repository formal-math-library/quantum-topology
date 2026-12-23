import Canon.Lemmas.Links2.MarkedSurface.CirclePoints
import Canon.Lemmas.TopManifold.Boundary
import Canon.Published2.MarkedSurface.Polygon

/-!
# Tests for polygons

* The disc with the `n`-th roots of unity as marked points is an `n`-gon, and any two `n`-gons are
  homeomorphic, vertices to vertices.
* The number of vertices of a polygon is determined, and the vertices are on its boundary as a
  manifold, so that a disc with a marked point inside is no polygon.
-/

namespace Published2.MarkedSurface.PolygonSanity

open Metric Set

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- The `n`-th roots of unity, as points of the closed unit disc. -/
noncomputable def root (n : ℕ) : Fin n ↪ closedBall (0 : ℂ) 1 where
  toFun k := ⟨Circle.exp (2 * Real.pi * (k / n)),
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
  inj' k l h := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 k.pos
    have hlt : ∀ i : Fin n, 2 * Real.pi * (i / n) ∈ Ico 0 (2 * Real.pi) := fun i =>
      ⟨by positivity, mul_lt_of_lt_one_right Real.two_pi_pos
        ((div_lt_one hn).2 (Nat.cast_lt.2 i.2))⟩
    have h1 := Circle.exp_injOn_Ico (sub_zero (2 * Real.pi)).le (hlt k) (hlt l)
      (Subtype.ext (congrArg Subtype.val h :))
    rw [mul_right_inj' Real.two_pi_pos.ne', div_left_inj' hn.ne'] at h1
    exact Fin.ext (Nat.cast_injective h1)

/-- **Example.** The closed unit disc with the `n`-th roots of unity as marked points is an
`n`-gon. -/
theorem isPolygon_root (n : ℕ) : IsPolygon (Finset.univ.map (root n)) n := by
  refine ⟨by simp, Homeomorph.refl _, fun p hp => ?_⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hp
  exact Circle.norm_coe _

/-- A surface with marked points that is homeomorphic to an `n`-gon is an `n`-gon. -/
theorem isPolygon_of_homeomorph {M : Finset S} {N : Finset T} {n : ℕ} (h : IsPolygon M n)
    (e : S ≃ₜ T) (he : e '' M = N) : IsPolygon N n := by
  obtain ⟨rfl, f, hf⟩ := h
  refine ⟨?_, e.symm.trans f, fun p hp => ?_⟩
  · rw [← Set.ncard_coe_finset, ← he, Set.ncard_image_of_injective _ e.injective,
      Set.ncard_coe_finset]
  · obtain ⟨q, hq, rfl⟩ : p ∈ e '' M := he ▸ hp
    simpa using hf q hq

/-- **Uniqueness.** Any two `n`-gons are homeomorphic, vertices to vertices. -/
theorem exists_homeomorph {M : Finset S} {N : Finset T} {n : ℕ} (hM : IsPolygon M n)
    (hN : IsPolygon N n) : ∃ e : S ≃ₜ T, e '' M = N := by
  classical
  obtain ⟨hMn, e, he⟩ := hM
  obtain ⟨hNn, f, hf⟩ := hN
  obtain ⟨φ, hφ⟩ := CirclePoints.exists_homeomorph_closedBall (V := M.image e) (W := N.image f)
    (by rw [Finset.card_image_of_injective _ e.injective,
      Finset.card_image_of_injective _ f.injective, hMn, hNn])
    (by simpa using he) (by simpa using hf)
  refine ⟨(e.trans φ).trans f.symm, ?_⟩
  rw [Finset.coe_image, Finset.coe_image] at hφ
  change (fun x => f.symm (φ (e x))) '' M = N
  rw [← image_image (fun y => f.symm (φ y)) e, ← image_image f.symm φ, hφ, image_image]
  simp

/-- An `n`-gon is a disc with `n` marked points on its boundary in the sense of topological
manifolds. -/
theorem isPolygon_iff {M : Finset S} {n : ℕ} :
    IsPolygon M n ↔ M.card = n ∧ Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧
      (M : Set S) ⊆ TopManifold.boundary 2 S := by
  have key : ∀ (e : S ≃ₜ closedBall (0 : ℂ) 1) (p : S),
      p ∈ TopManifold.boundary 2 S ↔ ‖(e p : ℂ)‖ = 1 := fun e p => by
    rw [← TopManifold.preimage_boundary e, TopManifold.boundary_complexClosedBall]
    rfl
  refine and_congr_right fun _ => ⟨fun ⟨e, he⟩ => ⟨⟨e⟩, fun p hp => (key e p).2 (he p hp)⟩,
    fun ⟨⟨e⟩, he⟩ => ⟨e, fun p hp => (key e p).1 (he hp)⟩⟩

/-- A disc with marked points is an `n`-gon for at most one `n`. -/
theorem eq_of_isPolygon {M : Finset S} {m n : ℕ} (hm : IsPolygon M m) (hn : IsPolygon M n) :
    m = n :=
  hm.1.symm.trans hn.1

/-- **Non-example.** A disc whose centre is marked is not a polygon. -/
theorem not_isPolygon_center (n : ℕ) :
    ¬ IsPolygon {(⟨0, by simp⟩ : closedBall (0 : ℂ) 1)} n := fun h => by
  have h1 := (isPolygon_iff.1 h).2.2 (Finset.mem_coe.2 (Finset.mem_singleton_self _))
  rw [TopManifold.boundary_complexClosedBall] at h1
  exact zero_ne_one (norm_zero.symm.trans h1)

end Published2.MarkedSurface.PolygonSanity
