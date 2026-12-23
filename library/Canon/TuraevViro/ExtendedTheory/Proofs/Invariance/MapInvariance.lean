/-
The map of a triangulated cobordism with corners depends only on the class of the cobordism.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ChangeInvariance
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.Proofs.BoundarySetInvariance
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.VertexLink
import Canon.Lemmas.ShortProofs.TuraevViro.RelativeMoves.PatternIdentity
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Equiv
import Canon.Lemmas.StateSum.Swap
import Canon.Lemmas.Triangulation.Realization
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.CollapsedOrientation
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.EndMatch
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.FrozenMiddleSum

/-!
# Independence of the triangulation of a cobordism with corners

Two triangulations of one cobordism with corners between the same triangulated surfaces have the
same boundary, so an invariant of the changes in the interior takes one value on both.  Applied to
the coefficients of the map of a triangulation this gives one map for all triangulations, and one
for all equivalent cobordisms.

## Main results

* `ShortProofs.TVInvariance.map_eq_map`: two triangulations have the same map.
* `ShortProofs.TVInvariance.map_eq_of_equiv`: equivalent cobordisms have the same maps.
* `ShortProofs.TVInvariance.map_eq_of_mk_eq_mk`: the map depends only on the class.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat StateSum PreAbstractSimplicialComplex
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TVInvariance

/-- Every triangle of a 3-manifold is a face of an ordered tetrahedron. -/
theorem exists_ordTetrahedron_face {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    (hL : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L).IsCombinatorialManifoldWithBoundary 3)
    (t : L.OrdTriangle) :
    ∃ σ : L.OrdTetrahedron, t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3 := by
  obtain ⟨c, hc, htc, hcard⟩ := ShortProofs.TuraevViroExtended.exists_tetrahedron hL t.2.2.2
  obtain ⟨σ, rfl⟩ := OrdTetrahedron.exists_verts_eq hc hcard
  refine ⟨σ, ?_⟩
  obtain ⟨⟨x, y, z⟩, hxy, hyz, _⟩ := t
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, _⟩ := σ
  simp only [OrdTetrahedron.verts, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_insert, Finset.mem_singleton] at htc
  obtain ⟨hx, hy, hz⟩ := htc
  suffices h : (x, y, z) = (b, c, d) ∨ (x, y, z) = (a, c, d) ∨ (x, y, z) = (a, b, d) ∨
      (x, y, z) = (a, b, c) from
    h.imp Subtype.ext (Or.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
  simp only [Prod.mk.injEq] at hxy hyz hab hbc hcd hx hy hz ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> omega

variable {N : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} [Fintype ι] {p : ι → N.carrier} {W W' : BordismB.TwoBordism S S'}
  {T : TuraevViro.SurfaceTriangulation reversed S p}
  {T' : TuraevViro.SurfaceTriangulation reversed S' p}
  {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι → Center C)
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **Two triangulations of one cobordism with corners have the same map.** -/
theorem map_eq_map (hD : D.1 ≠ 0) (K K' : TuraevViro.CobordismTriangulation W T T') :
    K.relative.map k Y r D = K'.relative.map k Y r D := by
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian (k := k) (C := C)
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨M, Dswap, hstar, hd, h23, h14, hvan, hweight⟩ :=
    ShortProofs.TuraevViroRelative.exists_labelModel (C := C) k
  have hd0 : ∀ j, M.d j ≠ 0 := fun j => by
    rw [hd]
    exact scalarDim_ne_zero_of_isSimpleObject k IsFusion.unit_end
      (isNonDegenerate_of_isFusion k inferInstance)
      ((isSimpleObject_iff_simple_of_isSemisimple k j.out).2 inferInstance)
  have hdim : (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out) ≠ 0 := by
    rw [PivotalCategoryB.categoryDim, ← show D.1 ^ 2 = _ from D.2]
    exact pow_ne_zero 2 hD
  refine ShortProofs.TuraevViroRelative.map_eq_map_of_frozenSum_eq k K.relative hvan hweight
    K'.relative Y hd hd0 hdim (source_eq_target_iff K K')
    (exists_ordTetrahedron_face K.relative.isManifold)
    (exists_ordTetrahedron_face K'.relative.isManifold) (fun β => ?_) r D
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace
    (ShortProofs.TuraevViroExtended.isTopologicalManifold_collapsed W)
  let _ := cs
  have : T2Space W.Collapsed := t2Space_collapsed K
  have : IsManifold (𝓡∂ 3) ∞ W.Collapsed := hcs
  have : IsManifold (𝓡∂ (2 + 1)) 1 W.Collapsed := IsManifold.of_le (n := ∞) (mod_cast le_top)
  have hK : CompactSpace K.triangulation.complex.stdRealization := inferInstance
  have : CompactSpace W.Collapsed :=
    @Homeomorph.compactSpace _ _ _ _ hK K.triangulation.toHomeomorph
  obtain ⟨o, ho⟩ := exists_orientation_isFundamentalCycle_signedChain K
  have : Nonempty (TensorCat.SimpleClass C) := ⟨TensorCat.SimpleClass.unit k C⟩
  set c := PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out
  have hdc : ∑ j, M.d j ^ 2 = c := by
    simp only [c, PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype, hd]
  have hmove := isMoveInvariant_middleSum (o := o) M c (endsWeight k W T T' β)
    (fun P hP hP' => ShortProofs.TuraevViroRelative.isPatternIdentity_labelModel Dswap
      (fun j => by rw [hstar, hstar, TensorCat.SimpleClass.dual_dual]) h23 h14 hdc hdim hP hP')
    (fun x hx i => endsWeight_eq_one k β (by rwa [← boundary_collapsed_eq]) i)
  obtain ⟨n, left, right, hl, hr, hiff, hlt, hsame⟩ := exists_endMatch K K'
  rw [frozenSum_eq_middleSum k K M β, frozenSum_eq_middleSum k K' M β]
  exact (eq_of_boundarySet hmove.isChangeInvariant (endFaces_subset K) (isBoundarySet_endFaces K)
    (endFaces_subset K') (isBoundarySet_endFaces K') left.injective right.injective
    (fun a => by rw [hl]; rfl) (fun a => by rw [hr]; rfl) hiff hlt hsame (ho K) (ho K') _ _).symm

/-- **Equivalent cobordisms with corners have the same maps.** -/
theorem map_eq_of_equiv (hD : D.1 ≠ 0) (h : W.Equiv W')
    (K : TuraevViro.CobordismTriangulation W T T')
    (K' : TuraevViro.CobordismTriangulation W' T T') :
    K.relative.map k Y r D = K'.relative.map k Y r D := by
  obtain ⟨L, hL⟩ := ShortProofs.TuraevViroExtended.exists_map_eq_of_equiv k Y r D h K
  rw [← hL]
  exact map_eq_map Y r D hD L K'

/-- **The map depends only on the class of the cobordism and the two triangulated surfaces.** -/
theorem map_eq_of_mk_eq_mk (hD : D.1 ≠ 0)
    (h : BordismB.TwoBordism.Class.mk W = BordismB.TwoBordism.Class.mk W')
    (K : TuraevViro.CobordismTriangulation W T T')
    (K' : TuraevViro.CobordismTriangulation W' T T') :
    K.relative.map k Y r D = K'.relative.map k Y r D :=
  map_eq_of_equiv Y r D hD (BordismB.TwoBordism.Class.mk_eq_mk_iff.1 h) K K'

end ShortProofs.TVInvariance
