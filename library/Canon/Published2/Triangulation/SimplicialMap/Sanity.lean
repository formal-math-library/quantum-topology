import Canon.AlgebraicTopology.SimplicialComplex.Constructible
import Canon.Published2.Triangulation.SimplicialMap

/-!
# Tests for simplicial maps between triangulated spaces

The vertex map of a simplicial map sends simplices to simplices, and every vertex map with this
property belongs to exactly one simplicial map, which is continuous: the realisation of the
library's `AbstractSimplicialComplex.SimplicialMap`.  Identities, composites and maps to a point are
simplicial. For an injective vertex map the coordinates are only renumbered, and the simplicial map
is injective.  A constant map whose value is no vertex is not simplicial.
-/

namespace Published2.TriangulationSimplicialMapTests

open AbstractSimplicialComplex Triangulation

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {T : TriangulationB X} {T' : TriangulationB Y} {T'' : TriangulationB Z}
  {φ : Fin T.numVertices → Fin T'.numVertices} {ψ : Fin T'.numVertices → Fin T''.numVertices}
  {f f' : X → Y} {g : Y → Z}

/-- The coordinates determine the point. -/
theorem barycentricCoord_injective : Function.Injective (barycentricCoord T) :=
  Subtype.val_injective.comp T.toHomeomorph.symm.injective

/-- The coordinates are non-negative, have sum one, and vanish outside a simplex. -/
theorem exists_mem_closedFace (x : X) : ∃ s ∈ T.faces, barycentricCoord T x ∈ closedFace s := by
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact ⟨s, hs, h⟩

/-- Every point of the realisation consists of the coordinates of a point. -/
theorem exists_barycentricCoord_eq {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    {p : Fin T.numVertices → ℝ} (hp : p ∈ closedFace s) : ∃ x, barycentricCoord T x = p :=
  ⟨T.toHomeomorph ⟨p, Set.mem_biUnion hs hp⟩, by
    funext v
    rw [barycentricCoord, Homeomorph.symm_apply_apply]⟩

/-- The identity is simplicial. -/
theorem isSimplicialMap_id : IsSimplicialMap T T id id := fun x w => by
  simp [Finset.filter_eq']

/-- Composites of simplicial maps are simplicial. -/
theorem IsSimplicialMap.comp (hg : IsSimplicialMap T' T'' ψ g) (hf : IsSimplicialMap T T' φ f) :
    IsSimplicialMap T T'' (ψ ∘ φ) (g ∘ f) := fun x w => by
  rw [Function.comp_apply, hg, Finset.sum_congr rfl fun v _ => hf x v,
    Finset.sum_fiberwise_eq_sum_filter]
  simp

/-- The vertex map determines the simplicial map. -/
theorem eq_of_isSimplicialMap (hf : IsSimplicialMap T T' φ f) (hf' : IsSimplicialMap T T' φ f') :
    f = f' :=
  funext fun x => barycentricCoord_injective (funext fun w => (hf x w).trans (hf' x w).symm)

/-- A simplicial map is continuous. -/
theorem continuous_of_isSimplicialMap (hf : IsSimplicialMap T T' φ f) : Continuous f := by
  have h (v : Fin T.numVertices) : Continuous fun x => barycentricCoord T x v :=
    (continuous_apply v).comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)
  refine T'.toHomeomorph.symm.comp_continuous_iff.1 (continuous_induced_rng.2
    (continuous_pi fun w => ?_))
  exact (continuous_finsetSum _ fun v _ => h v).congr fun x => (hf x w).symm

/-- A simplicial map with an injective vertex map renumbers the coordinates, and is injective. -/
theorem isSimplicialMap_iff_of_injective (hφ : Function.Injective φ) :
    IsSimplicialMap T T' φ f ↔ ∀ x v, barycentricCoord T' (f x) (φ v) = barycentricCoord T x v := by
  refine ⟨fun h x v => by simp [h x, hφ.eq_iff, Finset.filter_eq'], fun h x w => ?_⟩
  obtain ⟨v, rfl⟩ | hw := em (w ∈ Set.range φ)
  · simp [h x, hφ.eq_iff, Finset.filter_eq']
  · obtain ⟨s, hs, hx⟩ := exists_mem_closedFace (T := T) x
    obtain ⟨s', hs', hx'⟩ := exists_mem_closedFace (T := T') (f x)
    have h1 := Finset.sum_add_sum_compl (Finset.univ.image φ) (barycentricCoord T' (f x))
    rw [Finset.sum_image hφ.injOn, Finset.sum_congr rfl fun v _ => h x v, hx.1.2, hx'.1.2,
      add_eq_left] at h1
    rw [Finset.filter_false_of_mem fun v _ hv => hw ⟨v, hv⟩, Finset.sum_empty]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx'.1.1 v).1 h1 w (by simpa using hw)

/-- A simplicial map with an injective vertex map is injective. -/
theorem injective_of_isSimplicialMap (hφ : Function.Injective φ) (hf : IsSimplicialMap T T' φ f) :
    Function.Injective f := fun x y h => barycentricCoord_injective (funext fun v => by
  rw [← (isSimplicialMap_iff_of_injective hφ).1 hf, h, (isSimplicialMap_iff_of_injective hφ).1 hf])

/-- There is a simplicial map with a given vertex map exactly when this sends simplices to
simplices. -/
theorem exists_isSimplicialMap_iff :
    (∃ f : X → Y, IsSimplicialMap T T' φ f) ↔ ∀ s ∈ T.faces, s.image φ ∈ T'.faces := by
  refine ⟨fun ⟨f, hf⟩ s hs => ?_, fun h => ?_⟩
  · have hs0 : 0 < (s.card : ℝ) := Nat.cast_pos.2 (T.nonempty_of_mem s hs).card_pos
    obtain ⟨x, hx⟩ := exists_barycentricCoord_eq hs
      (p := fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0)
      ⟨⟨fun v => by positivity, by simp [hs0.ne']⟩, fun v hv => if_neg hv⟩
    obtain ⟨s', hs', hx'⟩ := exists_mem_closedFace (T := T') (f x)
    refine T'.down_closed s' hs' _ (Finset.image_subset_iff.2 fun v hv => ?_)
      ((T.nonempty_of_mem s hs).image φ)
    by_contra hv'
    have h0 := (hf x (φ v)).symm.trans (hx'.2 _ hv')
    rw [hx, Finset.sum_eq_zero_iff_of_nonneg fun v _ => by positivity] at h0
    exact hs0.ne' (by simpa [hv] using h0 v (by simp))
  · have h1 (x : X) : ∃ y : Y, ∀ w, barycentricCoord T' y w =
        ∑ v with φ v = w, barycentricCoord T x v := by
      obtain ⟨s, hs, hx⟩ := exists_mem_closedFace (T := T) x
      obtain ⟨y, hy⟩ := exists_barycentricCoord_eq (h s hs)
        (p := fun w => ∑ v with φ v = w, barycentricCoord T x v)
        ⟨⟨fun w => Finset.sum_nonneg fun v _ => hx.1.1 v, by
          rw [Finset.sum_fiberwise, hx.1.2]⟩, fun w hw => Finset.sum_eq_zero fun v hv =>
            hx.2 v fun hvs => hw ((Finset.mem_filter.1 hv).2 ▸ Finset.mem_image_of_mem φ hvs)⟩
      exact ⟨y, congrFun hy⟩
    choose f hf using h1
    exact ⟨f, hf⟩

/-- The simplicial maps are the realisations of the library's simplicial maps of complexes. -/
theorem isSimplicialMap_iff_realize (g : SimplicialMap T.complex T'.complex) :
    IsSimplicialMap T T' g.toFun f ↔ ∀ (x : X) (p : T.complex.polyhedron),
      (p : Fin T.numVertices → ℝ) = barycentricCoord T x →
        (g.realize p : Fin T'.numVertices → ℝ) = barycentricCoord T' (f x) := by
  have h (x : X) (p : T.complex.polyhedron)
      (hp : (p : Fin T.numVertices → ℝ) = barycentricCoord T x) (w : Fin T'.numVertices) :
      (g.realize p : Fin T'.numVertices → ℝ) w =
        ∑ v with g.toFun v = w, barycentricCoord T x v := by
    rw [← hp, ← finsum_mem_coe_finset]
    simp [SimplicialMap.realize]
  refine ⟨fun hf x p hp => funext fun w => (h x p hp w).trans (hf x w).symm, fun hf x w => ?_⟩
  obtain ⟨s, hs, hx⟩ := exists_mem_closedFace (T := T) x
  have h0 : ∑ v with barycentricCoord T x v ≠ 0, barycentricCoord T x v = 1 := by
    rw [Finset.sum_filter_ne_zero, hx.1.2]
  have hσ : ({v | barycentricCoord T x v ≠ 0} : Finset (Fin T.numVertices)) ∈ T.complex := by
    refine T.down_closed s hs _ (fun v hv => ?_) ?_
    · by_contra hvs
      exact (Finset.mem_filter.1 hv).2 (hx.2 v hvs)
    · exact Finset.nonempty_of_sum_ne_zero (h0.trans_ne one_ne_zero)
  rw [← h x ⟨barycentricCoord T x, _, hσ, by simp, fun v hv =>
    (hx.1.1 v).lt_of_ne' (Finset.mem_filter.1 hv).2, h0⟩ rfl w, hf x _ rfl]

/-- A simplicial map sends vertices to vertices, so a constant map whose value is no vertex is not
simplicial. -/
theorem not_isSimplicialMap_const {y : Y} (h : ∀ w, barycentricCoord T' y w ≠ 1)
    (v : Fin T.numVertices) : ¬ IsSimplicialMap T T' φ fun _ => y := fun hf => by
  obtain ⟨x, hx⟩ := exists_barycentricCoord_eq (T.singleton_mem v) (p := Pi.single v 1)
    ⟨single_mem_stdSimplex ℝ v, fun u hu => Pi.single_eq_of_ne (by simpa using hu) 1⟩
  refine h (φ v) ((hf x (φ v)).trans ?_)
  rw [hx, Finset.sum_eq_single v (fun u _ hu => Pi.single_eq_of_ne hu 1) (by simp),
    Pi.single_eq_same]

/-- All maps to a space with a triangulation by one vertex are simplicial. -/
theorem isSimplicialMap_point (h : T'.numVertices = 1) : IsSimplicialMap T T' φ f := fun x w => by
  have : Subsingleton (Fin T'.numVertices) := h ▸ inferInstance
  obtain ⟨s, hs, hx⟩ := exists_mem_closedFace (T := T) x
  obtain ⟨s', hs', hx'⟩ := exists_mem_closedFace (T := T') (f x)
  rw [Finset.filter_true_of_mem fun v _ => Subsingleton.elim _ _, hx.1.2, ← hx'.1.2,
    Fintype.sum_subsingleton _ w]

end Published2.TriangulationSimplicialMapTests
