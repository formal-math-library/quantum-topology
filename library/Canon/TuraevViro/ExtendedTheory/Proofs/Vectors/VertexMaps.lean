/-
Maps of vertices that keep the points of a triangulated surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionMoved

/-!
# Maps of vertices that keep the points

A map between the vertices of two triangulated spaces which carries the points of one to those of
the other, along a bijection of the spaces, is a bijection that keeps the simplices.  For
triangulated surfaces with marked circles and an orientation-preserving diffeomorphism it is a
relabelling of their closures by discs.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_equiv_of_points`: triangulated spaces.
* `ShortProofs.TuraevViroExtended.Pieces.exists_isRelabelling_of_points`: triangulated surfaces.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open ShortProofs.TuraevViro
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

section Triangulations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB X}
  {T' : TriangulationB Y}

/-- The point of a vertex is in the complex. -/
theorem vertex_mem_stdRealization (v : Fin T.numVertices) :
    ((stdSimplex.vertex v : stdSimplex ℝ (Fin T.numVertices)) : Fin T.numVertices → ℝ) ∈
      T.complex.stdRealization :=
  mem_iUnion₂.2 ⟨_, T.singleton_mem v, (stdSimplex.vertex v).2, fun w hw => by
    simp [stdSimplex.vertex, Finset.mem_singleton.not.1 hw]⟩

/-- **A map of vertices which keeps the points** under a bijection of the spaces is a bijection
which keeps the simplices. -/
theorem exists_equiv_of_points (e : X ≃ Y) {i : Fin T.numVertices → Fin T'.numVertices}
    (hi : ∀ (x : stdSimplex ℝ (Fin T.numVertices))
      (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      ∃ hy : (stdSimplex.map i x : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization,
        T'.toHomeomorph ⟨_, hy⟩ = e (T.toHomeomorph ⟨_, hx⟩)) :
    ∃ σ : Fin T.numVertices ≃ Fin T'.numVertices, ⇑σ = i ∧
      ∀ s, s.image i ∈ T'.faces ↔ s ∈ T.faces := by
  classical
  have hinj : Function.Injective i := fun v w h => by
    obtain ⟨hv, ev⟩ := hi _ (vertex_mem_stdRealization v)
    obtain ⟨hw, ew⟩ := hi _ (vertex_mem_stdRealization w)
    have key : T.toHomeomorph ⟨_, vertex_mem_stdRealization v⟩ =
        T.toHomeomorph ⟨_, vertex_mem_stdRealization w⟩ := by
      refine e.injective (ev.symm.trans (Eq.trans (congrArg T'.toHomeomorph (Subtype.ext ?_)) ew))
      simp only [stdSimplex.map_vertex, h]
    have hvw : ((stdSimplex.vertex v : stdSimplex ℝ (Fin T.numVertices)) : Fin T.numVertices → ℝ) =
      (stdSimplex.vertex w : stdSimplex ℝ (Fin T.numVertices)) :=
        Subtype.mk_eq_mk.1 (T.toHomeomorph.injective key)
    exact stdSimplex.vertex_injective (stdSimplex.ext hvw)
  -- every point of the second complex comes from one of the first
  have hlift : ∀ z : T'.complex.stdRealization, ∃ (x : stdSimplex ℝ (Fin T.numVertices))
      (_ : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      (stdSimplex.map i x : Fin T'.numVertices → ℝ) = z := fun z => by
    let y := T.toHomeomorph.symm (e.symm (T'.toHomeomorph z))
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 y.2
    obtain ⟨hy, ey⟩ := hi ⟨y, hs.1⟩ y.2
    refine ⟨⟨y, hs.1⟩, y.2, congrArg Subtype.val (T'.toHomeomorph.injective (ey.trans ?_))⟩
    exact (congrArg e (T.toHomeomorph.apply_symm_apply _)).trans (e.apply_symm_apply _)
  have hsurj : Surjective i := fun w => by
    obtain ⟨x, -, hx⟩ := hlift ⟨_, vertex_mem_stdRealization w⟩
    obtain ⟨v, hv, -⟩ := SurfaceTriangulation.exists_pos_of_map_pos i x (v' := w) (by
      rw [hx]
      simp [stdSimplex.vertex])
    exact ⟨v, hv⟩
  refine ⟨Equiv.ofBijective i ⟨hinj, hsurj⟩, rfl, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · obtain ⟨z, hz, hpos, -⟩ := TriangulationB.exists_barycentre (T := T') hs
    obtain ⟨x, hx, hxz⟩ := hlift z
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    refine T.down_closed t ht s (fun v hv => by_contra fun hvt => ?_)
      (Finset.image_nonempty.1 (T'.nonempty_of_mem _ hs))
    have h := hpos (i v) (Finset.mem_image_of_mem i hv)
    rw [← hxz, map_coordinate hinj, hxt.2 v hvt] at h
    exact h.false
  · obtain ⟨x, hx, hpos, -⟩ := TriangulationB.exists_barycentre (T := T) hs
    obtain ⟨hy, -⟩ := hi ⟨x, hx.1⟩ x.2
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    refine T'.down_closed t ht _ (fun w hw => by_contra fun hwt => ?_)
      (Finset.image_nonempty.2 (T.nonempty_of_mem _ hs))
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have h := hyt.2 _ hwt
    rw [map_coordinate hinj] at h
    exact (hpos v hv).ne' h

end Triangulations

/-- The vertex of a marked point is there. -/
theorem toHomeomorph_marked {N : BordismB.ClosedOrientedManifold 1} {ι : Type}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {p : ι → N.carrier}
    (T : SurfaceTriangulation false S p) (a : ι) :
    T.triangulation.toHomeomorph ⟨_, vertex_mem_stdRealization (T.marked a)⟩ =
      S.outCollar (⟨0, le_rfl⟩, p a) := by
  classical
  exact Set.mem_singleton_iff.1 ((T.simplex_marked a).le ⟨_, ⟨(stdSimplex.vertex _).2,
    fun w hw => by simp [stdSimplex.vertex, Finset.mem_singleton.not.1 hw]⟩, rfl⟩)

/-- **A map of vertices which keeps the points** of a triangulated surface under a diffeomorphism
relabels its closure by discs. -/
theorem exists_isRelabelling_of_points {N N' : BordismB.ClosedOrientedManifold 1} {ι ι' : Type}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'} {p : ι → N.carrier}
    {p' : ι' → N'.carrier} (T : SurfaceTriangulation false S p)
    (T' : SurfaceTriangulation false S' p') (h : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier)
    (ho : S.orientation.Preserves S'.orientation h) (e : ι ≃ ι')
    (hp : ∀ a, h (S.outCollar (⟨0, le_rfl⟩, p a)) = S'.outCollar (⟨0, le_rfl⟩, p' (e a)))
    {i : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices}
    (hi : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map i x : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization,
        T'.triangulation.toHomeomorph ⟨_, hy⟩ = h (T.triangulation.toHomeomorph ⟨_, hx⟩)) :
    ∃ σ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices, ⇑σ = i ∧
      IsRelabelling T.closure T'.closure σ e ∧
      (∀ s, s.image σ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      ∀ (y : T.triangulation.complex.stdRealization) (y' : T'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (σ u) =
          (y : Fin T.triangulation.numVertices → ℝ) u) →
        T'.triangulation.toHomeomorph y' = h (T.triangulation.toHomeomorph y) := by
  classical
  obtain ⟨σ, rfl, hfaces⟩ := exists_equiv_of_points h.toEquiv hi
  have hpoint : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map σ x : Fin T'.triangulation.numVertices → ℝ) ∈
        T'.triangulation.complex.stdRealization),
      T'.triangulation.toHomeomorph ⟨_, hy⟩ = h (T.triangulation.toHomeomorph ⟨_, hx⟩) :=
    fun x hx _ => (hi x hx).choose_spec
  refine ⟨σ, rfl, isRelabelling_of_iff (isTriangleOrder_positive T.smooth)
    (isTriangleOrder_positive T'.smooth) σ e (fun a b _ => ?_) (fun a b c => ?_) (fun a => ?_),
    hfaces, point_of_map σ hpoint⟩
  · rw [← hfaces, Finset.image_insert, Finset.image_singleton]
  · have hvec : (![σ a, σ b, σ c] : Fin 3 → Fin T'.triangulation.numVertices) =
        σ ∘ ![a, b, c] := funext fun j => by fin_cases j <;> rfl
    show T'.triangulation.IsPositiveOrdering S'.orientation _ ↔
      T.triangulation.IsPositiveOrdering S.orientation _
    rw [hvec]
    exact isPositiveOrderingOver_part_iff σ.injective hfaces h.injective hpoint h.injective
      h.isLocalDiffeomorph ho (fun _ => rfl) (fun _ => id) _
  · obtain ⟨hy, e'⟩ := hi _ (vertex_mem_stdRealization (T.marked a))
    have h₁ := (toHomeomorph_marked T' (e a)).trans ((hp a).symm.trans
      ((congrArg h (toHomeomorph_marked T a)).symm.trans e'.symm))
    have h₂ : ((stdSimplex.vertex (T'.marked (e a)) :
        stdSimplex ℝ (Fin T'.triangulation.numVertices)) : Fin T'.triangulation.numVertices → ℝ) =
      stdSimplex.map σ (stdSimplex.vertex (T.marked a)) :=
        Subtype.mk_eq_mk.1 (T'.triangulation.toHomeomorph.injective h₁)
    exact stdSimplex.vertex_injective ((stdSimplex.ext h₂).trans (stdSimplex.map_vertex _ _))

end ShortProofs.TuraevViroExtended.Pieces

end
