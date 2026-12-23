import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BandCoord
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Links over a surface transverse to a triangulation

A link in the thickened punctured surface is transverse to an ideal triangulation when its
projection is embedded in the interior and crosses every edge transversally. Such a projection
meets each edge in finitely many points; their numbers are the crossing numbers of the link.

## Main declarations

* `Canon.IdealTriangulation.IsTransverseToEdges`
* `Canon.IdealTriangulation.edgeCount`
* `Canon.IdealTriangulation.IsNormal`: each component meets an edge and no arc of the projection
  in a face has both ends on one side.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface}

/-- The projection of a component of a link over the punctured surface, as a curve on the
surface. -/
def surfaceCurve (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval))
    (i : Fin L.numComponents) : ℝ → S.carrier :=
  fun u => ((L.curve i u).1 : S.carrier)

/-- The projection to the punctured surface is immersed when its image in the surface is. -/
lemma curveVelocity_fst_ne_zero
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}
    {i : Fin L.numComponents} {t : ℝ} (h : curveVelocity (𝓡∂ 2) (surfaceCurve L i) t ≠ 0) :
    curveVelocity (𝓡∂ 2) (fun u => (L.curve i u).1) t ≠ 0 := fun h0 => h <| by
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (L.curve i u).1) t :=
    ((contMDiff_fst.comp (FramedLink.contMDiff_curve L i)) t).mdifferentiableAt (by simp)
  show mfderiv 𝓘(ℝ) (𝓡∂ 2) (Subtype.val ∘ fun u => (L.curve i u).1) t (1 : ℝ) = _
  rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hd]
  exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier) _) h0).trans
    (map_zero _)

/-- The projection is embedded and immersed, in the interior of the surface. -/
structure HasEmbeddedProjection
    (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)) : Prop where
  embedded : ∀ i j t u, surfaceCurve L i t = surfaceCurve L j u → i = j ∧ ∃ k : ℤ, u = t + k
  immersed : ∀ i t, curveVelocity (𝓡∂ 2) (surfaceCurve L i) t ≠ 0
  mem_interior : ∀ i t, surfaceCurve L i t ∈ S.interior

variable (T : IdealTriangulation S)
  (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval))

/-- The projection is embedded and immersed in the interior and crosses the edges transversally. -/
structure IsTransverseToEdges : Prop extends HasEmbeddedProjection L where
  transverse : ∀ i t e, surfaceCurve L i t ∈ (T.edge e).inner →
    T.CrossesTransversally (surfaceCurve L i) t e

/-- The points at which the projection meets an edge. -/
def crossingPoints (e : Fin T.numEdges) : Set S.carrier :=
  (⋃ i, range (surfaceCurve L i)) ∩ (T.edge e).inner

/-- The number of points at which the projection meets an edge. -/
def edgeCount (e : Fin T.numEdges) : ℕ :=
  (T.crossingPoints L e).ncard

/-- Between the times `a` and `b` the component `i` runs in the face of the side `p` from this
side back to it. -/
structure IsBackArc (i : Fin L.numComponents) (a b : ℝ) (p : Fin T.numFaces × Fin 3) : Prop where
  lt : a < b
  left_mem : surfaceCurve L i a ∈ (T.edge (T.side p.1 p.2)).inner
  right_mem : surfaceCurve L i b ∈ (T.edge (T.side p.1 p.2)).inner
  mapsTo : MapsTo (surfaceCurve L i) (Ioo a b) (T.openFace p.1)
  left_sector : ∀ᶠ u in 𝓝[>] a, surfaceCurve L i u ∈ T.face p.1 '' stdTriangleSector p.2
  right_sector : ∀ᶠ u in 𝓝[<] b, surfaceCurve L i u ∈ T.face p.1 '' stdTriangleSector p.2

/-- The link is transverse to the edges, each of its components meets an edge, and its projection
has no arc in a face with both ends on one side. -/
structure IsNormal : Prop extends T.IsTransverseToEdges L where
  meets_edge : ∀ i, ∃ t e, surfaceCurve L i t ∈ (T.edge e).inner
  not_isBackArc : ∀ i a b p, ¬T.IsBackArc L i a b p

variable {T L}

/-- The projections of the components are smooth. -/
lemma contMDiff_surfaceCurve (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (surfaceCurve L i) :=
  contMDiff_subtype_val.comp (contMDiff_fst.comp (FramedLink.contMDiff_curve L i))

/-- The projections of the components have period one. -/
lemma periodic_surfaceCurve (i : Fin L.numComponents) : Periodic (surfaceCurve L i) 1 := fun t =>
  congrArg (fun x : S.punctured × openUnitInterval => (x.1 : S.carrier))
    (FramedLink.periodic_curve L i t)

/-- The projections miss the marked points. -/
lemma surfaceCurve_notMem_marked (i : Fin L.numComponents) (t : ℝ) :
    surfaceCurve L i t ∉ S.marked := fun h => (L.curve i t).1.2 h

variable (T) in
/-- The skeleton is closed. -/
lemma isClosed_skeleton : IsClosed T.skeleton := by
  have h : T.skeleton = (⋃ f, T.openFace f)ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · exact fun hx ⟨f, hf⟩ => disjoint_left.1 (T.disjoint_openFace_skeleton f) hf hx
    · intro hx
      rcases T.cover x with hm | ⟨i, hi⟩ | hf
      exacts [.inl hm, .inr (mem_iUnion.2 ⟨i, hi⟩), absurd hf hx]
  rw [h]
  exact (isOpen_iUnion T.isOpen_openFace).isClosed_compl

namespace IsTransverseToEdges

variable (h : T.IsTransverseToEdges L)
include h

/-- An edge met by the projection is interior. -/
lemma isInterior {i : Fin L.numComponents} {t : ℝ} {e : Fin T.numEdges}
    (he : surfaceCurve L i t ∈ (T.edge e).inner) : (T.edge e).IsInterior :=
  (T.edge e).isInterior_or_isBoundary.resolve_right fun hb =>
    (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h.mem_interior i t) (hb he)

/-- Near a crossing the projection meets the skeleton at no other time. -/
lemma eventually_notMem_skeleton {i : Fin L.numComponents} {t : ℝ} {e : Fin T.numEdges}
    (he : surfaceCurve L i t ∈ (T.edge e).inner) :
    ∀ᶠ u in 𝓝[≠] t, surfaceCurve L i u ∉ T.skeleton := by
  obtain ⟨p, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e := by
    exact T.exists_side_eq e
  obtain ⟨B, -⟩ := T.exists_sideBand (h.isInterior he) isOpen_univ (subset_univ _)
  have hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 (surfaceCurve L i) t :=
    ((contMDiff_surfaceCurve i) t).of_le (by simp)
  have hin : surfaceCurve L i t ∈ range B.toFun := by
    rw [← B.range_line] at he
    obtain ⟨s, hs⟩ := he
    exact ⟨_, hs⟩
  obtain ⟨h0, h2⟩ := (B.crossesTransversally_iff hγ hin).1 (h.transverse i t _ he)
  have hd : DifferentiableAt ℝ (B.coord ∘ surfaceCurve L i) t :=
    ((((B.contMDiffAt_coord hin).of_le (by simp)).comp t hγ).contDiffAt).differentiableAt (by simp)
  have h1 : HasDerivAt (fun u => (B.coord (surfaceCurve L i u)).2)
      (deriv (B.coord ∘ surfaceCurve L i) t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  filter_upwards [h1.eventually_ne h2,
    nhdsWithin_le_nhds (hγ.continuousAt.eventually_mem
      (B.isOpenEmbedding.isOpen_range.mem_nhds hin))] with u hu hur
  rw [← B.toFun_coord hur]
  rintro (hm | hm)
  · exact B.notMem_marked _ hm
  · obtain ⟨e', he'⟩ := mem_iUnion.1 hm
    have hmem := B.eq_of_mem_inner he' ▸ he'
    exact hu (((B.mem_inner_iff _).1 hmem).trans h0.symm)

/-- The times of a period at which a component meets the edges are finite in number. -/
lemma finite_times (i : Fin L.numComponents) (a b : ℝ) :
    (Icc a b ∩ surfaceCurve L i ⁻¹' T.skeleton).Finite := by
  have hK : IsCompact (Icc a b ∩ surfaceCurve L i ⁻¹' T.skeleton) :=
    isCompact_Icc.inter_right
      (T.isClosed_skeleton.preimage (contMDiff_surfaceCurve i).continuous)
  refine hK.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun t ht => ?_)
  rcases ht.2 with hm | hm
  · exact absurd hm (surfaceCurve_notMem_marked i t)
  obtain ⟨e, he⟩ := mem_iUnion.1 hm
  obtain ⟨U, hU, htU, hUs⟩ := mem_nhdsWithin.1 (h.eventually_notMem_skeleton he)
  refine ⟨U, hU, ?_⟩
  ext u
  constructor
  · rintro ⟨huU, hu⟩
    by_contra hne
    exact hUs ⟨huU, hne⟩ hu.2
  · rintro rfl
    exact ⟨htU, ht⟩

/-- The projection meets each edge in finitely many points. -/
lemma finite_crossingPoints (e : Fin T.numEdges) : (T.crossingPoints L e).Finite := by
  refine (finite_iUnion fun i => (h.finite_times i 0 1).image (surfaceCurve L i)).subset ?_
  rintro x ⟨hx, he⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨i, Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩, ?_⟩
  all_goals
    have hp : surfaceCurve L i (Int.fract t) = surfaceCurve L i t := by
      have := (periodic_surfaceCurve (L := L) i).sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one] at this
  · rw [mem_preimage, hp]
    exact .inr (mem_iUnion.2 ⟨e, he⟩)
  · exact hp

end IsTransverseToEdges

end Canon.IdealTriangulation

end
