/-
Tests for `Canon.Published2.Heegaard.ThinBigon`.
-/
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.Manifold3.PointedSphere
import Canon.Lemmas.Manifold3.SphereQuarterClosure
import Canon.Published2.Heegaard.ThinBigon

/-!
# Tests for thin bigons

* The crossings in the closure of a thin bigon are its two corners, and one of the four quarters at
  each corner lies in the bigon.
* Two great circles cut the sphere into four thin bigons, two for each way to turn one circle into
  the other.  Circles that do not cross have none.
-/

namespace Published2.ThinBigonSanity

open Set Manifold3 HeegaardFloer Heegaard

section General

variable {S : Type*} [TopologicalSpace S] {n : ℕ} {α β : Fin n → Circle → S} {i : Fin n} {x y : S}
  {R : Set S}

/-- The two corners play the same role. -/
theorem symm (h : IsThinBigon α β i x y R) : IsThinBigon α β i y x R :=
  ⟨h.isPolygonRegion, by rw [h.inter_eq, pair_comm], h.ne.symm, by
    rw [pair_comm]
    exact h.exists_closure_inter_eq⟩

/-- The second bigon region is a thin bigon as well. -/
theorem exists_isThinBigon (h : IsThinBigon α β i x y R) :
    ∃ R', IsThinBigon α β i x y R' ∧ closure R ∩ closure R' = {x, y} := by
  obtain ⟨R', h', hR'⟩ := h.exists_closure_inter_eq
  exact ⟨R', ⟨h', h.inter_eq, h.ne, R, h.isPolygonRegion, by rw [inter_comm, hR']⟩, hR'⟩

/-- The two circles cross in two points. -/
theorem ncard_inter (h : IsThinBigon α β i x y R) : (range (α i) ∩ range (β i)).ncard = 2 := by
  rw [h.inter_eq, ncard_pair h.ne]

/-- Circles without a common point have no thin bigon. -/
theorem not_isThinBigon_of_disjoint (h : Disjoint (range (α i)) (range (β i))) :
    ¬ IsThinBigon α β i x y R := fun h' => by
  have := ncard_inter h'
  rw [h.inter_eq, ncard_empty] at this
  exact absurd this (by decide)

/-- A thin bigon contains no point of the circles. -/
theorem disjoint_circleSet (h : IsThinBigon α β i x y R) :
    Disjoint R (circleSet α ∪ circleSet β) := by
  obtain ⟨⟨p, -, rfl⟩, -⟩ := h.isPolygonRegion
  exact disjoint_left.2 fun q hq => (connectedComponentIn_subset _ _ hq).2

/-- A region comes arbitrarily near to a crossing exactly when it contains one of the four quarters
there. -/
theorem mem_closure_iff_exists {A B : Set S} {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ A B p c) (hR : ∃ q, R = connectedComponentIn (univ \ (A ∪ B)) q) :
    p ∈ closure R ↔ ∃ j, cornerSet c j ⊆ R := by
  obtain ⟨q, rfl⟩ := hR
  have h₀ : (0 : ℂ) ∈ c.target := by
    rw [hc.1]
    simp
  constructor
  · intro hp
    have hV : IsOpen ((↑) '' c.source : Set S) := isOpen_univ.isOpenMap_subtype_val _ c.open_source
    obtain ⟨_, ⟨r, hr, rfl⟩, hrR⟩ := mem_closure_iff.1 hp _ hV
      ⟨c.symm 0, c.map_target h₀, hc.2.1⟩
    have hz : c r ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← hc.1]
      exact c.map_source hr
    have hA := hc.2.2 _ hz
    rw [c.left_inv hr] at hA
    have hr' := (connectedComponentIn_subset _ _ hrR).2
    obtain ⟨j, hj⟩ := exists_mem_sector (mem_ball_zero_iff.1 hz)
      (fun h => hr' (Or.inr (hA.2.2 h))) (fun h => hr' (Or.inl (hA.1.2 h)))
    exact ⟨j, (hc.cornerSet_subset_iff j q).2 ⟨r, ⟨c r, hj, congrArg _ (c.left_inv hr)⟩, hrR⟩⟩
  · rintro ⟨j, hj⟩
    have h₁ : (0 : ℂ) ∈ closure (sector j) := Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨z, hz, hz'⟩ := exists_mem_sector_inter_ball j hε
      exact ⟨z, hz, by rwa [dist_comm]⟩
    have h₂ : ContinuousAt (fun z => ((c.symm z : (univ : Set S)) : S)) 0 :=
      continuous_subtype_val.continuousAt.comp (c.symm.continuousAt h₀)
    exact closure_mono hj (hc.2.1 ▸ h₂.continuousWithinAt.mem_closure_image h₁)

/-- The circles cross in the two corners. -/
theorem mem_inter (h : IsThinBigon α β i x y R) {p : S} (hp : p = x ∨ p = y) :
    p ∈ circleSet α ∩ circleSet β := by
  have : p ∈ range (α i) ∩ range (β i) := by
    rw [h.inter_eq]
    exact hp
  exact ⟨mem_iUnion_of_mem i this.1, mem_iUnion_of_mem i this.2⟩

/-- One of the four quarters at each of the two points is a corner of the bigon, and no quarter at
another crossing is one. -/
theorem exists_corners_eq (h : IsThinBigon α β i x y R)
    {c : (circleSet α ∩ circleSet β : Set S) → OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : ∀ p : (circleSet α ∩ circleSet β : Set S),
      IsCrossingChart univ (circleSet α) (circleSet β) p (c p)) :
    ∃ k l, {d | cornerSet (c d.1) d.2 ⊆ R} =
      {(⟨x, mem_inter h (Or.inl rfl)⟩, k), (⟨y, mem_inter h (Or.inr rfl)⟩, l)} := by
  obtain ⟨⟨q, -, hq⟩, -, -, hall⟩ := isPolygonRegion_iff_forall.1 h.isPolygonRegion
  obtain ⟨k, hk⟩ := (mem_closure_iff_exists (hc ⟨x, mem_inter h (Or.inl rfl)⟩) ⟨q, hq⟩).1
    (h.subset_closure (Or.inl rfl))
  obtain ⟨l, hl⟩ := (mem_closure_iff_exists (hc ⟨y, mem_inter h (Or.inr rfl)⟩) ⟨q, hq⟩).1
    (h.subset_closure (Or.inr rfl))
  refine ⟨k, l, ((toFinite _).eq_of_subset_of_encard_le ?_ ?_).symm⟩
  · rintro _ (rfl | rfl)
    · exact hk
    · exact hl
  · rw [hall c hc, encard_pair fun h' => h.ne (congrArg (fun d => (d.1 : S)) h')]
    rfl

/-- The crossings on the boundary of a thin bigon are its two corners. -/
theorem mem_closure_iff (h : IsThinBigon α β i x y R) {p : S}
    (hp : p ∈ circleSet α ∩ circleSet β) : p ∈ closure R ↔ p = x ∨ p = y := by
  refine ⟨fun hR => ?_, fun h' => h.subset_closure h'⟩
  obtain ⟨⟨q, -, hq⟩, -, hex, -⟩ := isPolygonRegion_iff_forall.1 h.isPolygonRegion
  choose c hc using fun p : (circleSet α ∩ circleSet β : Set S) => hex p p.2
  obtain ⟨k, l, hkl⟩ := exists_corners_eq h hc
  obtain ⟨j, hj⟩ := (mem_closure_iff_exists (hc ⟨p, hp⟩) ⟨q, hq⟩).1 hR
  have : ((⟨p, hp⟩, j) : (circleSet α ∩ circleSet β : Set S) × ZMod 4) ∈
      {d | cornerSet (c d.1) d.2 ⊆ R} := hj
  rw [hkl] at this
  exact this.imp (fun h' => congrArg (fun d => (d.1 : S)) h') fun h' =>
    congrArg (fun d => (d.1 : S)) h'

end General

/-! ### Two great circles -/

/-- Two great circles cut the sphere into four thin bigons, all with the corners at the two
poles. -/
theorem isThinBigon_sphere {α β : Fin 1 → Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * Complex.I, (u : ℂ).im)) (k : ZMod 4) :
    IsThinBigon α β 0 (polePoint 0) (sphereFlip (polePoint 0)) (sphereQuarter k) where
  isPolygonRegion := (isPolygonRegion_sphereQuarter_iff hα hβ k).2 rfl
  inter_eq := by
    ext q
    have h := mem_circleSet_inter_circleSet_sphere hα hβ q
    simpa [circleSet, Fin.exists_fin_one] using h
  ne := polePoint_zero_ne_sphereFlip
  exists_closure_inter_eq := ⟨sphereQuarter (k + 2),
    (isPolygonRegion_sphereQuarter_iff hα hβ (k + 2)).2 rfl, closure_sphereQuarter_inter_closure k⟩

end Published2.ThinBigonSanity
