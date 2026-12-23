/-
Tests of maps between manifolds glued along collars.
-/
import Canon.Lemmas.Links2.CollarGluing.Map
import Canon.Published2.CollarGluing.Map

/-!
# Tests of maps between manifolds glued along collars

The glued map is determined by the two maps, respects identities and composites, and is smooth when
the maps are.  For two half planes glued to a plane, a translation along the edge preserves the
collars, and so does a map that changes only the points far from the edge; the map that doubles the
distance from the edge does not.
-/

namespace Published2.CollarGluingMapSanity

noncomputable section

open Set Filter Topology Manifold CollarGluing
open scoped ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {Z Z' W : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace Z'] [ChartedSpace H Z'] [IsManifold I ∞ Z']
  [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W]
  {P P' V : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  [TopologicalSpace V] [ChartedSpace H' V] [IsManifold J ∞ V]
  {c : CollarGluing I J X X' Y} {d : CollarGluing I J Z Z' W} {b : CollarGluing I J P P' V}
  {f : X → Z} {f' : X' → Z'} {g : Y → W}

/-- The glued map is the only map that is the first map on the first piece and the second map on
the second piece. -/
theorem eq_map (h : PreservesCollars c d f f' g) (F : c.Space → d.Space)
    (hl : ∀ x, F (c.inl x) = d.inl (f x)) (hr : ∀ x, F (c.inr x) = d.inr (f' x)) : F = map h := by
  funext p
  rcases c.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact hl x
  · exact hr x

/-- On the common piece the glued map is the map of the common pieces. -/
theorem map_seam (h : PreservesCollars c d f f' g) (y : Y) :
    map h (c.inl (c.left (0, y))) = d.inl (d.left (0, g y)) :=
  congrArg d.inl (h.left y).self_of_nhds

/-- The identity maps preserve the collars, and they are glued to the identity. -/
theorem map_id : ∃ h : PreservesCollars c c id id id, map h = id := by
  refine ⟨⟨fun _ => Eventually.of_forall fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl⟩,
    (eq_map _ id (fun _ => rfl) fun _ => rfl).symm⟩

/-- Gluing respects composites. -/
theorem map_comp (h : PreservesCollars c d f f' g) (hg : Continuous g) {k : Z → P} {k' : Z' → P'}
    {l : W → V} (h' : PreservesCollars d b k k' l) :
    ∃ h'' : PreservesCollars c b (k ∘ f) (k' ∘ f') (l ∘ g), map h'' = map h' ∘ map h := by
  have ht (y : Y) : Tendsto (fun p : EuclideanHalfSpace 1 × Y => (p.1, g p.2)) (𝓝 (0, y))
      (𝓝 ((0 : EuclideanHalfSpace 1), g y)) :=
    (continuous_fst.prodMk (hg.comp continuous_snd)).tendsto (0, y)
  refine ⟨⟨fun y => ?_, fun y => ?_⟩, (eq_map _ (map h' ∘ map h) (fun _ => rfl) fun _ => rfl).symm⟩
  · filter_upwards [h.left y, (ht y).eventually (h'.left (g y))] with p hp hp'
    rw [Function.comp_apply, hp, hp', Function.comp_apply]
  · filter_upwards [h.right y, (ht y).eventually (h'.right (g y))] with p hp hp'
    rw [Function.comp_apply, hp, hp', Function.comp_apply]

/-- The map glued from smooth maps is smooth. -/
theorem smooth_map (h : PreservesCollars c d f f' g) (hf : ContMDiff I I ∞ f)
    (hf' : ContMDiff I I ∞ f') (hg : ContMDiff J J ∞ g) : ContMDiff I I ∞ (map h) :=
  contMDiff_map h hf hf' hg

end General

/-! ### Two half planes -/

/-- The end point of the half line has the coordinate `0`. -/
theorem halfLineCoord_zero : halfLineCoord 0 = 0 := by
  rw [← CollarPieces.halfLineMk_zero, halfLineCoord_mk, max_self]

/-- The edge of a half plane is a closed subset. -/
theorem isClosed_edge : IsClosed (range fun y : ℝ => id ((0 : EuclideanHalfSpace 1), y)) := by
  have h : (range fun y : ℝ => id ((0 : EuclideanHalfSpace 1), y)) =
      {p | halfLineCoord p.1 = 0} := by
    ext ⟨t, y⟩
    refine ⟨?_, fun ht => ⟨y, Prod.ext ?_ rfl⟩⟩
    · rintro ⟨y, hy⟩
      exact (congrArg (fun p => halfLineCoord p.1) hy).symm.trans halfLineCoord_zero
    · exact CollarPieces.halfLineMk_zero.symm.trans ((congrArg halfLineMk ht).symm.trans
        (halfLineMk_coord t))
  rw [h]
  exact isClosed_eq (continuous_halfLineCoord.comp continuous_fst) continuous_const

/-- Two half planes `[0, ∞) × ℝ`, to be glued along their edges; each is its own collar. -/
def halfPlanes : CollarGluing ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ) (EuclideanHalfSpace 1 × ℝ)
    (EuclideanHalfSpace 1 × ℝ) ℝ where
  left := id
  right := id
  isLocalDiffeomorph_left := (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  isLocalDiffeomorph_right := (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  injective_left := Function.injective_id
  injective_right := Function.injective_id
  isClosed_left := isClosed_edge
  isClosed_right := isClosed_edge

/-- A translation along the edge preserves the collars. -/
theorem preservesCollars_translate (a : ℝ) :
    PreservesCollars halfPlanes halfPlanes (fun p => (p.1, p.2 + a)) (fun p => (p.1, p.2 + a))
      fun y => y + a :=
  ⟨fun _ => Eventually.of_forall fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl⟩

/-- A map that changes only the points at distance more than one from the edge preserves the
collars. -/
theorem preservesCollars_truncate :
    PreservesCollars halfPlanes halfPlanes (fun p => (halfLineMk (min (halfLineCoord p.1) 1), p.2))
      id id := by
  refine ⟨fun y => ?_, fun _ => Eventually.of_forall fun _ => rfl⟩
  have h : ∀ᶠ p : EuclideanHalfSpace 1 × ℝ in 𝓝 (0, y), halfLineCoord p.1 < 1 :=
    ((continuous_halfLineCoord.comp continuous_fst).tendsto ((0 : EuclideanHalfSpace 1), y)
      ).eventually (Iio_mem_nhds (by
        rw [Function.comp_apply, halfLineCoord_zero]; exact one_pos))
  filter_upwards [h] with p hp
  exact Prod.ext ((congrArg halfLineMk (min_eq_left hp.le)).trans (halfLineMk_coord p.1)) rfl

/-- The map that doubles the distance from the edge of one half plane does not preserve the
collars, although it fixes the edge. -/
theorem not_preservesCollars_double :
    ¬ PreservesCollars halfPlanes halfPlanes (fun p => (halfLineMk (2 * halfLineCoord p.1), p.2))
      id id := by
  intro h
  have ht : Tendsto (fun t : ℝ => (halfLineMk t, (0 : ℝ))) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have hc : Continuous fun t : ℝ => (halfLineMk t, (0 : ℝ)) :=
      continuous_halfLineMk.prodMk continuous_const
    have h0 := hc.tendsto 0
    rw [CollarPieces.halfLineMk_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((ht.eventually (h.left 0)).and self_mem_nhdsWithin).exists
  have h3 : halfLineMk (2 * halfLineCoord (halfLineMk t)) = halfLineMk t := congrArg Prod.fst h1
  have h4 := congrArg halfLineCoord h3
  have ht0 : 0 < t := h2
  rw [halfLineCoord_mk_of_nonneg ht0.le, halfLineCoord_mk_of_nonneg (by positivity)] at h4
  linarith

end

end Published2.CollarGluingMapSanity
