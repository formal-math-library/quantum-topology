/-
The shears along the circles of a triangulated surface and of its parts.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.EndShear
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.FollowsAlong
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ShearedSurface

/-!
# Shears of parts of a surface

A map of triangulated surfaces that carries the edges on the circles to edges on the circles carries
the one shear to the other, when the families depend on the arcs alone.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.IsCircleEmbedding.circleShear_eq`: the shears correspond.
* `ShortProofs.TuraevViroExtended.Vectors.IsCircleEmbedding.toHomeomorph_sheared`: maps of surfaces.
-/

open Function Set AbstractSimplicialComplex BordismB TuraevViro TuraevViro.Surfaces
open ShortProofs.TuraevViro (eq_of_isCirclePoint map_coordinate)
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

variable {N N' : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'} {ι ι' : Type} {p : ι → N.carrier}
  {p' : ι' → N'.carrier}

/-- The point of an edge with given barycentric coordinate. -/
def edgePoint {n : ℕ} (q : Fin n × Fin n) (s : I) : stdSimplex ℝ (Fin n) :=
  ⟨Pi.single q.1 (1 - (s : ℝ)) + Pi.single q.2 (s : ℝ), fun v => by
    simp only [Pi.add_apply, Pi.single_apply]
    have := s.2.1
    have := s.2.2
    split_ifs <;> linarith, by simp [Finset.sum_add_distrib]⟩

theorem coe_edgePoint {n : ℕ} (q : Fin n × Fin n) (s : I) :
    (edgePoint q s : Fin n → ℝ) = Pi.single q.1 (1 - (s : ℝ)) + Pi.single q.2 (s : ℝ) :=
  rfl

/-- Maps of vertices keep the barycentric coordinate on an edge. -/
theorem map_edgePoint {m n : ℕ} (i : Fin m → Fin n) (q : Fin m × Fin m) (s : I) :
    stdSimplex.map i (edgePoint q s) = edgePoint (Prod.map i i q) s := by
  refine stdSimplex.ext ?_
  rw [stdSimplex.map_coe, coe_edgePoint, coe_edgePoint, map_add, FunOnFinite.linearMap_piSingle,
    FunOnFinite.linearMap_piSingle]
  rfl

/-- The points of an edge on the circles, by their barycentric coordinate. -/
theorem mem_edgeGraph_iff {T : SurfaceTriangulation reversed S p}
    {q : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices} (hq : q.1 ≠ q.2)
    {x : ℝ × N.carrier} :
    x ∈ edgeGraph T q ↔ ∃ s : I, (s : ℝ) = x.1 ∧ T.IsCirclePoint (edgePoint q s) x.2 := by
  constructor
  · rintro ⟨z, hz, hc⟩
    have h0 := z.2.1 q.1
    have h1 := z.2.1 q.2
    rw [show z.1 = _ from hz] at h0 h1
    simp [hq, hq.symm] at h0 h1
    obtain rfl : z = edgePoint q ⟨x.1, h1, h0⟩ := Subtype.ext hz
    exact ⟨_, rfl, hc⟩
  · rintro ⟨s, hs, hc⟩
    exact ⟨_, hs ▸ coe_edgePoint q s, hc⟩

/-- A point on an edge that lies on the circles. -/
theorem exists_isCirclePoint_edgePoint {T : SurfaceTriangulation reversed S p}
    {q : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices}
    (h : T.OnCircles {q.1, q.2}) (s : I) : ∃ y, T.IsCirclePoint (edgePoint q s) y :=
  exists_isCirclePoint_of_onCircles h _ fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    show (Pi.single q.1 (1 - (s : ℝ)) + Pi.single q.2 (s : ℝ) : Fin _ → ℝ) v = 0
    simp [hv.1, hv.2]

namespace IsCircleEmbedding

variable {T : SurfaceTriangulation reversed S p} {U : SurfaceTriangulation reversed S' p'}
  {ν : N.carrier → N'.carrier}
  {i : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices}
  (h : IsCircleEmbedding T U ν i)
include h

/-- The parametrisations of the edges on the circles correspond. -/
theorem edgeGraph_map {q : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices}
    (hq : q ∈ circleEdges T) :
    edgeGraph U (Prod.map i i q) = Prod.map id ν '' edgeGraph T q := by
  obtain ⟨hlt, hc⟩ := mem_circleEdges.1 hq
  ext ⟨t, y'⟩
  rw [mem_edgeGraph_iff (h.lt _ _ hc hlt).ne]
  constructor
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨y, hy⟩ := exists_isCirclePoint_edgePoint hc s
    refine ⟨(s, y), (mem_edgeGraph_iff hlt.ne).2 ⟨s, rfl, hy⟩, Prod.ext rfl ?_⟩
    exact eq_of_isCirclePoint (map_edgePoint i q s ▸ h.point _ y hy) hs
  · rintro ⟨⟨_, y⟩, hy, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    obtain ⟨s, hs, hc'⟩ := (mem_edgeGraph_iff hlt.ne).1 hy
    exact ⟨s, hs, map_edgePoint i q s ▸ h.point _ y hc'⟩

variable {Φ : Set (ℝ × N.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F}}
  {Φ' : Set (ℝ × N'.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F}} (hi : Injective i)
  (hc : ∀ a b, U.OnCircles {i a, i b} → T.OnCircles {a, b})
  (hΦ : ∀ A, Φ' (Prod.map id ν '' A) = Φ A)
include hi hc hΦ

/-- **The shears correspond.** -/
theorem circleShear_eq (y : T.triangulation.complex.stdRealization)
    (y' : U.triangulation.complex.stdRealization)
    (hy : (y' : Fin U.triangulation.numVertices → ℝ) =
      extend i (y : Fin T.triangulation.numVertices → ℝ) 0) :
    (circleShear Φ' U y' : Fin U.triangulation.numVertices → ℝ) =
      extend i (circleShear Φ T y : Fin T.triangulation.numVertices → ℝ) 0 := by
  classical
  rw [coe_circleShear, coe_circleShear, hy, ← shearMap_push hi
    (G := fun q => (Φ' (edgeGraph U q)).1) (fun q hq => by rw [h.edgeGraph_map hq, hΦ])]
  have hsub : (circleEdges T).image (Prod.map i i) ⊆ circleEdges U := fun q' hq' => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    obtain ⟨hlt, x, z, hx, hpos⟩ := mem_circleEdges.1 hq
    refine mem_circleEdges.2 ⟨h.lt _ _ ⟨x, z, hx, hpos⟩ hlt, _, _, h.point x z hx, fun v hv => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact (map_coordinate hi x _).symm ▸ hpos _ (by simp)
  rw [shearMap, shearMap, Finset.sum_subset hsub]
  · rintro ⟨a, b⟩ hq hn
    rw [shearCoeff_eq_zero (Φ' _).2.map_zero (Φ' _).2.map_one, zero_smul]
    by_contra! hne
    have hr : ∀ v, extend i (y : Fin T.triangulation.numVertices → ℝ) 0 v ≠ 0 → v ∈ range i :=
      fun v hv => by_contra fun hv' => hv (extend_apply' _ _ _ hv')
    obtain ⟨a, rfl⟩ := hr _ hne.1
    obtain ⟨b, rfl⟩ := hr _ hne.2
    obtain ⟨hlt, hab⟩ := mem_circleEdges.1 hq
    have hab := hc _ _ hab
    refine hn (Finset.mem_image.2 ⟨(a, b), mem_circleEdges.2 ⟨?_, hab⟩, rfl⟩)
    rcases lt_trichotomy a b with h₁ | rfl | h₁
    · exact h₁
    · exact (lt_irrefl _ hlt).elim
    · exact (hlt.asymm (h.lt _ _ (Finset.pair_comm a b ▸ hab) h₁)).elim

/-- **A map of triangulated surfaces** is one of the sheared surfaces. -/
theorem toHomeomorph_sheared {E : S.carrier → S'.carrier}
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map i x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = E (T.triangulation.toHomeomorph ⟨_, hx⟩))
    (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map i x : Fin U.triangulation.numVertices → ℝ) ∈
      U.triangulation.complex.stdRealization) :
    (sheared Φ' U).triangulation.toHomeomorph ⟨_, hy⟩ =
      E ((sheared Φ T).triangulation.toHomeomorph ⟨_, hx⟩) := by
  let w : stdSimplex ℝ (Fin T.triangulation.numVertices) :=
    ⟨_, T.triangulation.complex.realization_subset_stdSimplex (circleShear Φ T ⟨_, hx⟩).2⟩
  have hw : (circleShear Φ' U ⟨_, hy⟩ : Fin U.triangulation.numVertices → ℝ) = stdSimplex.map i w :=
    (h.circleShear_eq hi hc hΦ _ _ (map_eq_extend hi x)).trans (map_eq_extend hi w).symm
  exact (congrArg U.triangulation.toHomeomorph (Subtype.ext hw)).trans
    (hpoint w (circleShear Φ T ⟨_, hx⟩).2 (hw ▸ (circleShear Φ' U ⟨_, hy⟩).2))

end IsCircleEmbedding

end ShortProofs.TuraevViroExtended.Vectors
