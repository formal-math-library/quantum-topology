import Canon.Published2.Polyhedra.Embedding
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine
import Canon.Lemmas.StatementNotions.PLTopology.Embeddings
import Canon.PL.Groupoid.Sanity
import Canon.Topology.PiecewiseLinear.Spine
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Tests for piecewise-linear embeddings

On a compact polyhedron the embeddings are the injective piecewise-linear maps; those of the
polyhedron of a finite complex in `ℝⁿ` are the piecewise-linear homeomorphisms onto subsets of `ℝⁿ`,
and the injective maps that are affine on the simplices of a finite subdivision.
The map `t ↦ (t, t²)` is an embedding that is not piecewise linear; an injective piecewise-linear
map that closes a gap is no embedding.
-/

namespace Published2.PolyhedraEmbeddingTests

open Set Topology Polyhedra
open scoped Manifold

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (I : ModelWithCorners ℝ E H)
  [HasGroupoid M (PL.plGroupoid I)] {P : Set V}

/-- An injective piecewise-linear map of a compact polyhedron is an embedding. -/
theorem isEmbedding_iff_injective [T2Space M] (hP : IsCompact P) {g : P → M} :
    IsEmbedding I g ↔ PL.IsPLMap I g ∧ Function.Injective g := by
  have := isCompact_iff_compactSpace.1 hP
  exact and_congr_right fun h => ⟨fun h' => h'.injective,
    fun h' => (h.1.isClosedEmbedding h').isEmbedding⟩

/-- A piecewise-linear homeomorphism onto a subset of a normed space is an embedding. -/
theorem isEmbedding_plHomeo {Q : Set W} (e : PLBlob.PLHomeo P Q) :
    IsEmbedding 𝓘(ℝ, W) fun x => (e x : W) :=
  ⟨e.isPL, IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding⟩

/-- The embeddings of the polyhedron of a finite complex in `ℝⁿ` are the piecewise-linear
homeomorphisms onto subsets of `ℝⁿ`: the inverse is piecewise linear too. -/
theorem isEmbedding_iff_plHomeo [FiniteDimensional ℝ V] {n : ℕ} (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.faces.Finite) {g : K.space → Fin n → ℝ} : IsEmbedding 𝓘(ℝ, Fin n → ℝ) g ↔
      ∃ (Q : Set (Fin n → ℝ)) (e : PLBlob.PLHomeo K.space Q), ∀ x, (e x : Fin n → ℝ) = g x := by
  refine ⟨fun ⟨hg, he⟩ => ?_, fun ⟨Q, e, he⟩ => funext he ▸ isEmbedding_plHomeo e⟩
  have := hK.to_subtype
  have hS : K.space = ⋃ s : K.faces, convexHull ℝ (s.1 : Set V) := biUnion_eq_iUnion _ _
  have hc : IsCompact K.space :=
    hS ▸ isCompact_iUnion fun s => s.1.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨F, hF⟩ :=
    PLTopology.exists_extension fun x => (⟨g x, mem_univ _⟩ : (univ : Set (Fin n → ℝ)))
  have hFP := PLTopology.isPLOn_of_isCompact hc ((PLTopology.isPL_iff_isPLOn hF).1 hg)
  have hinj : InjOn F K.space := fun x hx y hy h => congrArg Subtype.val <|
    he.injective <| (hF ⟨x, hx⟩).symm.trans (h.trans (hF ⟨y, hy⟩))
  obtain ⟨B, hB⟩ := PiecewiseLinear.exists_inverse_selection (fun s => convex_convexHull ℝ _) hS
    hFP.1 hinj hFP.2
  let h := he.toHomeomorph
  have hi : PLBlob.IsPL h.symm := by
    refine PLBlob.isPL_iff.2 ⟨h.symm.continuous, fun y => ⟨univ, Filter.univ_mem, B, ?_⟩⟩
    rintro ⟨_, x, rfl⟩ -
    obtain ⟨b, hb, hbx⟩ := hB x x.2
    refine ⟨b, hb, ?_⟩
    rw [hF] at hbx
    exact (congrArg Subtype.val (h.symm_apply_apply x)).trans hbx.symm
  exact ⟨range g, { h with isPL_toFun := hg, isPL_invFun := hi }, fun x => rfl⟩

/-- The embeddings of the polyhedron of a finite complex in `ℝⁿ` are the injective maps that are affine
on the simplices of a finite subdivision. -/
theorem isEmbedding_iff_isPLEmbeddingOn [FiniteDimensional ℝ V] {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite) {f : V → Fin n → ℝ} :
    (IsEmbedding 𝓘(ℝ, Fin n → ℝ) fun x : K.space => f x) ↔
      Geometry.SimplicialComplex.IsPLEmbeddingOn K.space f := by
  classical
  have hPL : PL.IsPLMap 𝓘(ℝ, Fin n → ℝ) (fun x : K.space => f x) ↔
      ∀ x ∈ K.space, ∃ U ∈ 𝓝[K.space] x, PLTopology.IsPLOn f U :=
    PLTopology.isPL_iff_isPLOn (f := fun x : K.space => (⟨f x, mem_univ _⟩ : (univ : Set _)))
      fun _ => rfl
  have hc : IsCompact K.space := hK.isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull ℝ
  rw [isEmbedding_iff_injective _ hc, hPL, and_comm]
  refine and_congr injOn_iff_injective.symm ⟨fun h => ?_, ?_⟩
  · obtain ⟨hf, A, hA⟩ := PLTopology.isPLOn_of_isCompact hc h
    exact ⟨K, rfl, Geometry.SimplicialComplex.isPLMap_of_forall_exists_mem hK hf hA⟩
  · rintro ⟨L, hL, -, T, hT, hTL, h⟩ x hx
    choose! g hg using h
    have hTK : K.space = ⋃ s ∈ T.faces, convexHull ℝ (s : Set V) := hL.symm.trans hTL.symm
    have hgf (s) (hs : s ∈ T.faces) : EqOn f (g s) (convexHull ℝ (s : Set V)) := fun y hy =>
      hg s hs ⟨y, hTL ▸ T.convexHull_subset_space hs hy⟩ hy
    refine ⟨K.space, self_mem_nhdsWithin, ?_, hT.toFinset.image g, fun y hy => ?_⟩
    · have := hT.to_subtype
      rw [hTK, biUnion_eq_iUnion]
      exact (locallyFinite_of_finite _).continuousOn_iUnion
        (fun s => (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed) fun s =>
          (g s.1).continuous_of_finiteDimensional.continuousOn.congr (hgf s.1 s.2)
    · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (hTK ▸ hy)
      exact ⟨g s, Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hs), hgf s hs hys⟩

/-- The map `t ↦ (t, t²)` of the line is a topological embedding, but it is not piecewise linear. -/
theorem not_isEmbedding_parabola :
    Topology.IsEmbedding (fun t : (univ : Set ℝ) => ((t : ℝ), (t : ℝ) ^ 2)) ∧
      ¬ IsEmbedding 𝓘(ℝ, ℝ × ℝ) fun t : (univ : Set ℝ) => ((t : ℝ), (t : ℝ) ^ 2) := by
  classical
  refine ⟨.of_leftInverse (f := fun p : ℝ × ℝ => ⟨p.1, trivial⟩) (fun _ => rfl) (by fun_prop)
    (by fun_prop), fun ⟨h, _⟩ => ?_⟩
  obtain ⟨u, hu, A, hA⟩ := (PLBlob.isPL_iff (Q := univ)
    (f := fun t : (univ : Set ℝ) => ⟨((t : ℝ), (t : ℝ) ^ 2), trivial⟩)).1 h |>.2 ⟨0, trivial⟩
  have hc : Continuous fun t : ℝ => (⟨t, trivial⟩ : (univ : Set ℝ)) := by fun_prop
  refine PL.GroupoidSanity.not_isAffineSelectionAt_sq 0 ⟨_, hc.continuousAt hu,
    A.image (LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp, fun t ht => ?_⟩
  obtain ⟨a, ha, h⟩ := hA _ ht
  exact ⟨_, Finset.mem_image_of_mem _ ha, congrArg Prod.snd h⟩

/-- An injective piecewise-linear map need not be an embedding: the point `2` is put at the missing
end of the half-open interval `[0, 1)`. -/
theorem not_isEmbedding_gap :
    PL.IsPLMap 𝓘(ℝ, ℝ) (fun t : ↥(Ico (0 : ℝ) 1 ∪ {2}) => min (t : ℝ) 1) ∧
      (Function.Injective fun t : ↥(Ico (0 : ℝ) 1 ∪ {2}) => min (t : ℝ) 1) ∧
      ¬ IsEmbedding 𝓘(ℝ, ℝ) fun t : ↥(Ico (0 : ℝ) 1 ∪ {2}) => min (t : ℝ) 1 := by
  classical
  refine ⟨(PLBlob.isPL_iff (Q := univ)
    (f := fun t : ↥(Ico (0 : ℝ) 1 ∪ {2}) => ⟨min (t : ℝ) 1, trivial⟩)).2 ⟨by fun_prop, fun p =>
      ⟨univ, Filter.univ_mem, {AffineMap.id ℝ ℝ, AffineMap.const ℝ ℝ 1}, fun t _ => ?_⟩⟩, ?_,
    fun ⟨_, h⟩ => ?_⟩
  · rcases min_choice (t : ℝ) 1 with h | h
    · exact ⟨AffineMap.id ℝ ℝ, by simp, h⟩
    · exact ⟨AffineMap.const ℝ ℝ 1, by simp, h⟩
  · rintro ⟨x, hx | rfl⟩ ⟨y, hy | rfl⟩ h
    · exact Subtype.ext (by simpa [hx.2.le, hy.2.le] using h)
    · exact absurd h (by simpa [hx.2.le] using hx.2.ne)
    · exact absurd h (by simpa [hy.2.le] using hy.2.ne')
    · rfl
  · have hr : (fun t : ↥(Ico (0 : ℝ) 1 ∪ {2}) => min (t : ℝ) 1) '' univ = Icc 0 1 := by
      rw [image_univ]
      ext y
      constructor
      · rintro ⟨⟨x, hx | rfl⟩, rfl⟩
        · simpa [hx.2.le] using hx.1
        · simp
      · rintro ⟨h0, h1⟩
        rcases h1.lt_or_eq with h1 | rfl
        · exact ⟨⟨y, Or.inl ⟨h0, h1⟩⟩, min_eq_left h1.le⟩
        · exact ⟨⟨2, Or.inr rfl⟩, by simp⟩
    have hp := (h.isInducing.isPreconnected_image.1 (hr ▸ isPreconnected_Icc)).image _
      continuous_subtype_val.continuousOn
    rw [image_univ, Subtype.range_coe] at hp
    have := hp.ordConnected.out (Or.inl (by norm_num : (0 : ℝ) ∈ Ico 0 1)) (Or.inr rfl)
      (by norm_num : (3 / 2 : ℝ) ∈ Icc 0 2)
    norm_num at this

end Published2.PolyhedraEmbeddingTests
