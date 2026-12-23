/-
Surfaces that cut a part of their circles as a given triangulation does.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumCircles
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.SubTriangulation
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MarkedCurve

/-!
# Parts of the circles that are cut in a given way

A triangulated surface cuts a part of its circles as a triangulation of the part does, when the
edges have the same directions.  Maps of the vertices that carry circles to circles and keep the
directions of their edges keep this relation, in both directions.

## Main definitions

* `ShortProofs.TuraevViroExtended.Vectors.FollowsAlong`: the relation.
* `ShortProofs.TuraevViroExtended.Vectors.IsCircleEmbedding`: the maps of vertices.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.IsCircleEmbedding.followsAlong_iff`: they keep it.
-/

open Set Function AbstractSimplicialComplex BordismB DefectTQFT TuraevViro
open TuraevViro.SurfaceTriangulation

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

variable {reversed : Bool} {N N' : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'} {ι ι' : Type} {p : ι → N.carrier}
  {p' : ι' → N'.carrier}

/-- The triangulated surface cuts the image of `j` in its circles as `B` does, with the same order
of the vertices of every edge. -/
def FollowsAlong (T : SurfaceTriangulation reversed S p) {X : Type} [TopologicalSpace X]
    (B : TriangulationB X) (j : X → N.carrier) : Prop :=
  ∃ κ : Fin B.numVertices → Fin T.triangulation.numVertices,
    (∀ s ∈ B.faces, StrictMonoOn κ (s : Set (Fin B.numVertices))) ∧
      ∀ y : B.complex.stdRealization, T.IsCirclePoint
        (stdSimplex.map κ ⟨y, B.complex.realization_subset_stdSimplex y.2⟩) (j (B.toHomeomorph y))

/-- The map `φ` of vertices carries the circles of `T` into those of `U` along `ε` and keeps the
directions of their edges. -/
structure IsCircleEmbedding (T : SurfaceTriangulation reversed S p)
    (U : SurfaceTriangulation reversed S' p') (ε : N.carrier → N'.carrier)
    (φ : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices) : Prop where
  injOn : InjOn φ {v | T.OnCircles {v}}
  lt : ∀ u w, T.OnCircles {u, w} → u < w → φ u < φ w
  point : ∀ x y, T.IsCirclePoint x y → U.IsCirclePoint (stdSimplex.map φ x) (ε y)

variable {T : SurfaceTriangulation reversed S p} {U : SurfaceTriangulation reversed S' p'}
  {X : Type} [TopologicalSpace X] {B : TriangulationB X} {j : X → N.carrier}

/-- The simplices of `B` lie on the circles. -/
theorem onCircles_of_mem {κ : Fin B.numVertices → Fin T.triangulation.numVertices}
    (hκ : ∀ y : B.complex.stdRealization, T.IsCirclePoint
      (stdSimplex.map κ ⟨y, B.complex.realization_subset_stdSimplex y.2⟩) (j (B.toHomeomorph y)))
    {s : Finset (Fin B.numVertices)} (hs : s ∈ B.faces) : T.OnCircles (s.image κ) := by
  obtain ⟨z, hz⟩ := exists_carrier_eq (B.nonempty_of_mem s hs)
  have hm : (z : Fin B.numVertices → ℝ) ∈ B.complex.stdRealization :=
    (mem_stdRealization_iff B.complex z).2 (hz ▸ hs)
  refine ⟨_, _, hκ ⟨_, hm⟩, fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  exact map_pos κ _ (lt_of_le_of_ne (z.2.1 v) (mem_carrier.1 (hz ▸ hv)).symm)

/-- The edges of `B` lie on the circles. -/
theorem onCircles_pair_of_mem {κ : Fin B.numVertices → Fin T.triangulation.numVertices}
    (hκ : ∀ y : B.complex.stdRealization, T.IsCirclePoint
      (stdSimplex.map κ ⟨y, B.complex.realization_subset_stdSimplex y.2⟩) (j (B.toHomeomorph y)))
    {s : Finset (Fin B.numVertices)} (hs : s ∈ B.faces) {u v : Fin B.numVertices} (hu : u ∈ s)
    (hv : v ∈ s) : T.OnCircles {κ u, κ v} := by
  have h := onCircles_of_mem hκ (B.down_closed s hs {u, v}
    (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _))
  rwa [Finset.image_insert, Finset.image_singleton] at h

namespace IsCircleEmbedding

variable {ε : N.carrier → N'.carrier}
  {φ : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices}

/-- Points of the circles are determined by their images. -/
theorem eq_of_map_eq (h : IsCircleEmbedding T U ε φ)
    {x x' : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    (hx : ∀ v, x v ≠ 0 → T.OnCircles {v}) (hx' : ∀ v, x' v ≠ 0 → T.OnCircles {v})
    (he : stdSimplex.map φ x = stdSimplex.map φ x') : x = x' := by
  classical
  have key : ∀ (z : stdSimplex ℝ (Fin T.triangulation.numVertices)),
      (∀ v, z v ≠ 0 → T.OnCircles {v}) → ∀ v, T.OnCircles {v} →
        stdSimplex.map φ z (φ v) = z v := fun z hz v hv => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single v]
    · exact fun w hw hne => by_contra fun h0 =>
        hne (h.injOn (hz w h0) hv (Finset.mem_filter.1 hw).2)
    · simp
  refine stdSimplex.ext (funext fun v => ?_)
  by_cases hv : T.OnCircles {v}
  · exact (key x hx v hv).symm.trans ((congrArg (fun z => z (φ v)) he).trans (key x' hx' v hv))
  · exact (by_contra fun h0 => hv (hx v h0) : x v = 0).trans
      (by_contra fun h0 => hv (hx' v h0) : x' v = 0).symm

/-- **Maps of vertices that keep the circles keep what they follow.** -/
theorem followsAlong_iff (h : IsCircleEmbedding T U ε φ) :
    FollowsAlong U B (ε ∘ j) ↔ FollowsAlong T B j := by
  constructor
  · rintro ⟨κ', hm, hp⟩
    have key : ∀ (y : B.complex.stdRealization) x, T.IsCirclePoint x (j (B.toHomeomorph y)) →
        stdSimplex.map φ x =
          stdSimplex.map κ' ⟨y, B.complex.realization_subset_stdSimplex y.2⟩ := fun y x hx =>
      (h.point _ _ hx).unique (hp y)
    have hv : ∀ v, ∃ u, φ u = κ' v ∧ T.OnCircles {u} := fun v => by
      obtain ⟨x, hx⟩ := T.exists_isCirclePoint (j (B.toHomeomorph (B.complex.vertex v)))
      have hpos := map_pos κ' ⟨_, B.complex.realization_subset_stdSimplex
        (B.complex.vertex v).2⟩ (v := v)
        (zero_lt_one.trans_eq ((B.complex.vertex_apply v v).trans (if_pos rfl)).symm)
      rw [← key _ x hx] at hpos
      obtain ⟨u, hu, hux⟩ := exists_pos_of_map_pos φ x hpos
      exact ⟨u, hu, hx.onCircles_singleton hux⟩
    choose κ hκ hκc using hv
    obtain rfl : φ ∘ κ = κ' := funext hκ
    have hp' : ∀ y : B.complex.stdRealization, T.IsCirclePoint
        (stdSimplex.map κ ⟨y, B.complex.realization_subset_stdSimplex y.2⟩)
        (j (B.toHomeomorph y)) := fun y => by
      obtain ⟨x, hx⟩ := T.exists_isCirclePoint (j (B.toHomeomorph y))
      rwa [← h.eq_of_map_eq (fun v hv => hx.onCircles_singleton
        (lt_of_le_of_ne (x.2.1 v) hv.symm)) (fun v hv => ?_)
        ((key y x hx).trans (stdSimplex.map_comp_apply _ _ _).symm)]
      obtain ⟨u, rfl, -⟩ := exists_of_map_ne_zero hv
      exact hκc u
    refine ⟨κ, fun s hs u hu v hv huv => ?_, hp'⟩
    have hlt := hm s hs hu hv huv
    rcases lt_trichotomy (κ u) (κ v) with hc | hc | hc
    · exact hc
    · exact absurd (congrArg φ hc) hlt.ne
    · exact absurd (h.lt _ _ (onCircles_pair_of_mem hp' hs hv hu) hc) hlt.asymm
  · rintro ⟨κ, hm, hp⟩
    refine ⟨φ ∘ κ, fun s hs u hu v hv huv =>
      h.lt _ _ (onCircles_pair_of_mem hp hs hu hv) (hm s hs hu hv huv), fun y => ?_⟩
    rw [← stdSimplex.map_comp_apply]
    exact h.point _ _ (hp y)

end IsCircleEmbedding

/-- A surface that follows two triangulations follows their disjoint union. -/
theorem FollowsAlong.sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : TriangulationB X} {B : TriangulationB Y} {j : X ⊕ Y → N.carrier}
    (hA : FollowsAlong T A (j ∘ Sum.inl)) (hB : FollowsAlong T B (j ∘ Sum.inr)) :
    FollowsAlong T (A.sum B) j := by
  obtain ⟨κ, hm, hp⟩ := hA
  obtain ⟨κ', hm', hp'⟩ := hB
  have h := Pieces.isSumTriangulation_sum A B
  have hl : ∀ v, sumCasesV κ κ' (inlV v) = κ v := fun v => sumCasesV_inlV _ _ _
  have hr : ∀ v, sumCasesV κ κ' (inrV v) = κ' v := fun v => sumCasesV_inrV _ _ _
  have hz : ∀ (z : stdSimplex ℝ (Fin (A.sum B).numVertices))
      (hz : (z : Fin (A.sum B).numVertices → ℝ) ∈ (A.sum B).complex.stdRealization),
      T.IsCirclePoint (stdSimplex.map (sumCasesV κ κ') z)
        (j ((A.sum B).toHomeomorph ⟨_, hz⟩)) := fun z hz => by
    rcases (h.faces_iff _).1 ((mem_stdRealization_iff (A.sum B).complex z).1 hz) with
      ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
    · obtain ⟨x, hx, rfl⟩ := exists_map_eq_of_carrier h.strictMono_left.injective hc.symm
      have hxm := (mem_stdRealization_iff A.complex x).2 (hx ▸ ht)
      rw [h.point_left x hxm hz, stdSimplex.map_comp_apply, show sumCasesV κ κ' ∘ inlV = κ from
        funext hl]
      exact hp ⟨_, hxm⟩
    · obtain ⟨x, hx, rfl⟩ := exists_map_eq_of_carrier h.strictMono_right.injective hc.symm
      have hxm := (mem_stdRealization_iff B.complex x).2 (hx ▸ ht)
      rw [h.point_right x hxm hz, stdSimplex.map_comp_apply, show sumCasesV κ κ' ∘ inrV = κ' from
        funext hr]
      exact hp' ⟨_, hxm⟩
  refine ⟨sumCasesV κ κ', fun s hs => ?_, fun y => hz _ y.2⟩
  rcases (h.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> rintro _ hu _ hv huv <;>
    obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu) <;>
    obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  · rw [hl, hl]
    exact hm t ht hu' hv' (h.strictMono_left.lt_iff_lt.1 huv)
  · rw [hr, hr]
    exact hm' t ht hu' hv' (h.strictMono_right.lt_iff_lt.1 huv)

/-- The vertices of an edge on the circles span a simplex. -/
theorem mem_faces_of_onCircles {a : Finset (Fin T.triangulation.numVertices)} (ha : a.Nonempty)
    (h : T.OnCircles a) : a ∈ T.triangulation.faces := by
  obtain ⟨x, y, ⟨hx, -⟩, hpos⟩ := h
  exact T.triangulation.down_closed _ ((mem_stdRealization_iff T.triangulation.complex x).1 hx) _
    (fun v hv => mem_carrier.2 (hpos v hv).ne') ha

/-- Surfaces carried along a map of surfaces that keeps the directions of the sides of the discs
are carried on the circles. -/
theorem isCircleEmbedding_of_carried {e : S.carrier → S'.carrier} {ε : N.carrier → N'.carrier}
    (hε : ∀ y, e (S.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, ε y))
    (τ : Fin T.triangulation.numVertices ≃ Fin U.triangulation.numVertices)
    (hf : ∀ s, s.image τ ∈ U.triangulation.faces ↔ s ∈ T.triangulation.faces)
    (hp : ∀ (y : T.triangulation.complex.stdRealization)
      (y' : U.triangulation.complex.stdRealization),
      (∀ v, (y' : Fin U.triangulation.numVertices → ℝ) (τ v) =
        (y : Fin T.triangulation.numVertices → ℝ) v) →
      U.triangulation.toHomeomorph y' = e (T.triangulation.toHomeomorph y))
    (hd : ∀ j, ∀ d ∈ StringNet.walk T.closure.toMap (T.closure.base.1 (Sum.inr j)),
      (d.1.2 < d.1.1 ↔ τ d.1.2 < τ d.1.1)) : IsCircleEmbedding T U ε τ where
  injOn := τ.injective.injOn
  lt u w h hlt := by
    obtain ⟨j, d, hd', hsub⟩ :=
      exists_discDart_of_onCircles (mem_faces_of_onCircles (Finset.insert_nonempty _ _) h) h
    have key := hd j d ((StringNet.mem_walk_base_iff T.closure.toMap T.closure.base.2 _ d).2 hd')
    have hu := hsub (Finset.mem_insert_self u _)
    have hw := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · exact lt_of_le_of_ne (not_lt.1 fun h' => hlt.asymm (key.2 h')) fun h' =>
        hlt.ne (τ.injective h')
    · exact key.1 hlt
    · exact absurd hlt (lt_irrefl _)
  point x y := by
    rintro ⟨hx, he⟩
    have hm := map_mem_stdRealization (K := T.triangulation.complex) (L := U.triangulation.complex)
      τ.injective (fun s hs => (hf s).2 hs) hx
    refine ⟨hm, (hp ⟨_, hx⟩ ⟨_, hm⟩ fun v => map_apply_injective τ.injective x v).trans ?_⟩
    rw [he, hε]

/-- The map of the circles between the ends of a triangulated cobordism. -/
theorem isCircleEmbedding_of_isCircleMap {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    {T₁ : SurfaceTriangulation reversed S₁ p}
    {φ : Fin T.triangulation.numVertices → Fin T₁.triangulation.numVertices}
    (h : IsCircleMap T T₁ φ) : IsCircleEmbedding T T₁ id φ where
  injOn := h.1.injOn
  lt u w huw hlt := by
    have hmem : ∀ v ∈ ({u, w} : Finset _), T.OnCircles {v} := fun v hv => by
      obtain ⟨x, y, hxy, hpos⟩ := huw
      exact hxy.onCircles_singleton (hpos v hv)
    exact h.1 (hmem u (Finset.mem_insert_self _ _))
      (hmem w (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hlt
  point := h.2

section Sum

open scoped Manifold ContDiff

variable {N₁ N₂ : BordismB.ClosedOrientedManifold 1}
  {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₂} {ι₁ ι₂ : Type}
  {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier} {T₁ : SurfaceTriangulation reversed S₁ p₁}
  {T₂ : SurfaceTriangulation reversed S₂ p₂}
  {q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices}
  {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}
  (h : ShortProofs.TuraevViro.IsSumSurface T T₁ T₂ q i₁ i₂ j₁ j₂)

include h in
/-- The first part of a union on the circles. -/
theorem isCircleEmbedding_left
    (hν : ∀ y, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₁ y)) :
    IsCircleEmbedding T₁ T ν₁ i₁ :=
  ⟨h.triangulation.strictMono_left.injective.injOn,
    fun _ _ _ hlt => h.triangulation.strictMono_left hlt, fun _ _ => h.isCirclePoint_left hν⟩

include h in
/-- The second part of a union on the circles. -/
theorem isCircleEmbedding_right
    (hν : ∀ y, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₂ y)) :
    IsCircleEmbedding T₂ T ν₂ i₂ :=
  ⟨h.triangulation.strictMono_right.injective.injOn,
    fun _ _ _ hlt => h.triangulation.strictMono_right hlt, fun _ _ => h.isCirclePoint_right hν⟩

end Sum

end ShortProofs.TuraevViroExtended.Vectors
