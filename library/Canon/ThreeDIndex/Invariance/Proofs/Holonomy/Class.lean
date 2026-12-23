/-
The holonomy of a peripheral cycle as a function of its singular class on the boundary.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Displacement
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CornerPosition

/-!
# Holonomy and singular classes

For a development of the lifts of a triangulation on the parabolic fixed points the holonomy of a
peripheral cycle is the vector, in the planes of the cusps, of the displacement of its singular
class on the boundary tori.  As displacements tell classes apart, two cycles, of two triangulations
of one manifold, are one class exactly when they have one holonomy.

## Main definitions

* `SpineCalculus.IsLiftDevelopment`: a development of lifts with their ideal vertices.
* `SpineCalculus.planeVector`: the vector of a displacement in the planes of the cusps.

## Main results

* `SpineCalculus.IsLiftDevelopment.holonomy_eq`: the holonomy is read from the class.
* `SpineCalculus.IsLiftDevelopment.isImageClass_iff`: one class exactly for one holonomy.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology Hyperbolic
open Hyperbolic.CompleteStructure
open scoped MatrixGroups Manifold OnePoint

namespace SpineCalculus

open Canon.UpperHalfSpace3 (Gaussian.torusExp)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (hS : S.IsOriented)
  (h : S.IsCuspCoordinates m l g a b) (C : CuspCover S g)

/-- The development is that of lifts, one for each tetrahedron, with their ideal vertices: the
deck of a side carries the lift of the neighbour to the lift glued to it there. -/
def IsLiftDevelopment (D : letI := cuspAction hS; Development T S.Γ S.Cusp) : Prop :=
  letI := cuspAction hS
  ∃ L : T.Tet → T.Lift S, (∀ t, (L t).tet = t) ∧
    (∀ t b, (L t).IsGlued b (Lift.smul (D.deck t b) (L (T.neighbourSide t b).1))) ∧
    ∀ t, (L t).HasIdealVertices fun a => (D.vertex t a).1

/-- The vector in the planes of the cusps of a displacement in the coordinates of the tori. -/
def planeVector : (Fin k × Bool → ℝ) →ₗ[ℤ] (Fin k → ℂ) :=
  (AddMonoidHom.mk' (fun f i => C.vec i (f (i, false), f (i, true))) fun f f' => funext fun i => by
    simp only [Pi.add_apply, ← Prod.mk_add_mk, map_add]).toIntLinearMap

/-- A displacement is recovered from its vector. -/
theorem planeVector_injective : Function.Injective (planeVector C) := fun f f' hff => by
  funext ⟨i, q⟩
  have h1 := (C.vec i).injective (congrFun hff i)
  cases q
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.snd h1

variable [T2Space M] [CompactSpace M] {C}
  {ℓ : Fin k × Bool → C((𝓡∂ 3).boundary M, Circle)} (hℓ : IsTorusCoordinates C.torus ℓ)
  (hI : ∀ t e, T.ideal t e)

/-- A chart at a truncation triangle maps it into the torus of the cusp at the plane
coordinates. -/
theorem CornerChart.cutPoint_eq (hI : ∀ t e, T.ideal t e) {L : T.Lift S} {d : Fin 4}
    (c : CornerChart C L d) (y : trianglePoints d) :
    cutPoint T L.tet ⟨y.1, (trianglePoints_subset_cornerNhd one_pos y.2).1⟩ =
      C.torus c.idx (Gaussian.torusExp
        (c.plane ⟨y.1, trianglePoints_subset_cornerNhd c.width_pos y.2⟩)) := by
  set x : cornerNhd d c.width := ⟨y.1, trianglePoints_subset_cornerNhd c.width_pos y.2⟩
  rw [c.torusExp_plane x]
  refine C.torus_coord c.idx ⟨_, c.mem_band x⟩ (le_antisymm (C.coord_mem _ _).2 (not_lt.1 ?_))
  intro hlt
  have h1 := (S.proj (C.lift c.idx (c.plane x, (C.coord c.idx ⟨_, c.mem_band x⟩).2))).2
  rw [C.proj_lift c.idx ⟨_, c.mem_band x⟩ _ hlt (c.torusExp_plane x)] at h1
  have h2 : cutPoint T L.tet ⟨x.1, x.2.1⟩ ∈ T.truncationSurface :=
    ⟨L.tet, d, ⟨y.1, trianglePoints_subset_truncated _ _ y.2⟩, hI _ _, y.2.2, rfl⟩
  rw [truncationSurface_eq_boundary, ← ModelWithCorners.compl_interior] at h2
  exact h2 h1

include hℓ in
/-- The vector of the displacement along a segment in a triangle is the difference of the
positions at its ends. -/
theorem planeVector_displacementVec_segment (L : T.Lift S) (d : Fin 4) (x y : trianglePoints d) :
    planeVector C (displacementVec ℓ (chainClass ((𝓡∂ 3).boundary M)
      (Finsupp.single (triangleSimplex T L.tet d ![x, y]) 1))) =
      cornerVector hS h C hI L d y - cornerVector hS h C hI L d x := by
  unfold cornerVector
  set c := (nonempty_cornerChart C hI L d).some
  let p : C(stdSimplex ℝ (Fin 2), ℝ × ℝ) := c.plane.comp
    ⟨fun s => ⟨(affineIn ![x, y] s).1,
      trianglePoints_subset_cornerNhd c.width_pos (affineIn ![x, y] s).2⟩,
      (continuous_subtype_val.comp (affineIn ![x, y]).continuous).subtype_mk _⟩
  rw [displacementVec_single hℓ (i := c.idx) p fun s => ?_]
  · have e : ∀ j, affineIn ![x, y] (stdSimplex.vertex j) = ![x, y] j := fun j => Subtype.ext <| by
      fin_cases j <;> simp [affineIn, SingularSimplex.affine]
    funext i
    simp only [planeVector, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply,
      CornerChart.vector, CornerChart.position, CornerChart.positionAt, Pi.sub_apply]
    rcases eq_or_ne i c.idx with rfl | hi
    · simp only [if_true, Bool.false_eq_true, if_false, Pi.single_eq_same]
      rw [← Prod.mk_sub_mk, map_sub, add_sub_add_right_eq_sub]
      simp only [p, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e]
      rfl
    · simp [hi]
  · rw [triangleSimplex, SingularSimplex.toMap_ofMap]
    exact c.cutPoint_eq hI (affineIn ![x, y] s)

variable {D : letI := cuspAction hS; Development T S.Γ S.Cusp}

include hℓ hI in
/-- **The holonomy is the vector of the displacement of the singular class.** -/
theorem IsLiftDevelopment.holonomy_eq (hD : IsLiftDevelopment hS D) (hT : T.IsOrientedIdeal)
    (φ : T.peripheralCycles) :
    (letI := cuspAction hS; D.holonomy (cuspShift hS h) φ) = planeVector C (displacementVec ℓ
      (fluxClass hT (truncationSurface_eq_boundary T) (QuotientAddGroup.mk φ))) := by
  let := cuspAction hS
  obtain ⟨L, hLt, hLg, hLv⟩ := hD
  have hS' := truncationSurface_eq_boundary T
  let μ : T.Tet → Fin 4 → Fin 4 → Fin k → ℂ := fun t d e =>
    cornerVector hS h C hI (L t) d (midDot d e)
  let ν : T.Tet → Fin 4 → Fin k → ℂ := fun t d => cornerVector hS h C hI (L t) d (centreDot d)
  -- the chain, side by side
  have hchain : planeVector C (displacementVec ℓ
      (fluxClass hT hS' (QuotientAddGroup.mk φ))) =
      ∑ t, ∑ d, ∑ e, φ.1 t d e • (μ t d e - ν t d) := by
    have key : ∀ (A : Set M) (hA : T.truncationSurface = A) (w : T.Tet → Fin 4 → Fin 4 → Fin k → ℂ)
        (F : singularChain M 1 ⧸ boundariesIn A →ₗ[ℤ] Fin k → ℂ),
        (∀ t d e, F (chainClass A (Finsupp.single (triangleSimplex T t d
          ![centreDot d, midDot d e]) 1)) = w t d e) →
        F (chainClass A (T.peripheralChain (ContinuousMap.id M) φ.1)) =
          ∑ t, ∑ d, ∑ e, φ.1 t d e • w t d e := by
      rintro _ rfl w F hF
      rw [chainClass_peripheralChain hT.1]
      simp only [map_sum, map_smul, spoke, segmentClass, hF]
    rw [fluxClass_mk]
    refine key _ hS' (fun t d e => μ t d e - ν t d) ((planeVector C).comp (displacementVec ℓ))
      fun t d e => ?_
    have := planeVector_displacementVec_segment hS h hℓ hI (L t) d (centreDot d) (midDot d e)
    rw [hLt] at this
    exact this
  rw [hchain]
  -- the centres cancel
  have hcentre : ∀ t d, ∑ e, φ.1 t d e • ν t d = 0 := fun t d => by
    rw [← sum_smul, peripheralCycle_sum φ.2, zero_smul]
  simp only [smul_sub, sum_sub_distrib, hcentre, sub_zero]
  rw [sum_congr rfl fun t _ => sum_comm, Development.sum_sides, Development.holonomy_apply]
  refine sum_congr rfl fun f _ => ?_
  have hdiag : ∀ (t : T.Tet) (e : Fin 4),
      ∑ d, φ.1 t d e • μ t d e = ∑ d with d ≠ e, φ.1 t d e • μ t d e := fun t e =>
    (sum_subset (filter_subset _ _) fun d _ hd => by
      obtain rfl : d = e := by simpa using hd
      rw [peripheralCycle_self φ.2, zero_smul]).symm
  rw [hdiag, hdiag, Development.sum_perm f, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd' : d ≠ (T.side (f, false)).2 := (mem_filter.1 hd).2
  rw [peripheralCycle_glue φ.2 f hd', neg_smul, ← sub_eq_add_neg, ← smul_sub]
  congr 1
  set t := (T.side (f, false)).1
  set e := (T.side (f, false)).2
  have hg := cornerVector_gluing hS h C hI (hLg t e) hd' (midDot d e)
    (midDot_apply_apex (Ne.symm hd')) (midDot (T.gluingPerm (L t).tet e d)
      (T.gluingPerm (L t).tet e e)) (midDot_map _ d e)
  rw [cornerVector_smul hS h C hI (D.deck t e) _ (hLv _) _ rfl] at hg
  rw [show μ t d e = _ from hg.symm, add_comm, eq_sub_iff_add_eq]
  have key : ∀ u (σ : Equiv.Perm (Fin 4)), u = (T.side (f, true)).1 → σ = T.perm f →
      cornerVector hS h C hI (L u) (σ d) (midDot (σ d) (σ e)) =
        μ (T.side (f, true)).1 (T.perm f d) (T.side (f, true)).2 := by
    rintro _ _ rfl rfl
    rw [← T.perm_apex f]
  rw [hLt, key _ _ (by rw [T.neighbourSide_side_false]) (T.gluingPerm_side_false f)]
  rfl

omit [CompactSpace M] in
/-- The boundary tori of a cover of the cusps have coordinates. -/
theorem exists_isTorusCoordinates_cuspCover :
    ∃ ℓ : Fin k × Bool → C((𝓡∂ 3).boundary M, Circle), IsTorusCoordinates C.torus ℓ :=
  exists_isTorusCoordinates C.isEmbedding_torus C.disjoint_torus C.iUnion_torus

variable {T₁ : GluedTetrahedra M} {D₁ : letI := cuspAction hS; Development T₁ S.Γ S.Cusp}

/-- **Cycles of two triangulations are one class exactly when their holonomies are equal.** -/
theorem IsLiftDevelopment.isImageClass_iff {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hD : IsLiftDevelopment hS D) (hD₁ : IsLiftDevelopment hS D₁) (hT : T.IsOrientedIdeal)
    (hT₁ : T₁.IsOrientedIdeal) (φ : T.peripheralCycles) (φ₁ : T₁.peripheralCycles) :
    T.IsImageClass (Homeomorph.refl M) T₁ (QuotientAddGroup.mk φ) (QuotientAddGroup.mk φ₁) ↔
      (letI := cuspAction hS;
        D₁.holonomy (cuspShift hS h) φ₁ = D.holonomy (cuspShift hS h) φ) := by
  obtain ⟨C⟩ := hM.elim fun Tb => nonempty_cuspCover Tb S h
  obtain ⟨ℓ, hℓ⟩ := exists_isTorusCoordinates_cuspCover (C := C)
  rw [hD.holonomy_eq hS h hℓ hT.1 hT, hD₁.holonomy_eq hS h hℓ hT₁.1 hT₁]
  refine ⟨fun hx => ?_, fun he => ?_⟩
  · rw [(SpineCalculus.isImageClass_iff hT (truncationSurface_eq_boundary T) hT₁
      (truncationSurface_eq_boundary T₁) _ _).1 hx]
  · obtain ⟨y, hy, -⟩ := existsUnique_isImageClass hM (Homeomorph.refl M) hT hT₁
      (QuotientAddGroup.mk φ)
    have h1 := (SpineCalculus.isImageClass_iff hT (truncationSurface_eq_boundary T) hT₁
      (truncationSurface_eq_boundary T₁) _ _).1 hy
    convert hy using 1
    refine displacementVec_fluxClass_injective (hT₁.isTorusCusped hM)
      (truncationSurface_eq_boundary T₁) C.isEmbedding_torus C.iUnion_torus hℓ ?_
    show displacementVec ℓ (fluxClass hT₁ _ _) = displacementVec ℓ (fluxClass hT₁ _ y)
    rw [h1]
    exact planeVector_injective C he

/-- **The holonomy tells classes apart.** -/
theorem IsLiftDevelopment.mk_eq_of_holonomy_eq {r : ℕ}
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hD : IsLiftDevelopment hS D)
    (hT : T.IsOrientedIdeal) (φ ψ : T.peripheralCycles)
    (he : letI := cuspAction hS;
      D.holonomy (cuspShift hS h) φ = D.holonomy (cuspShift hS h) ψ) :
    (QuotientAddGroup.mk φ : T.PeripheralHomology) = QuotientAddGroup.mk ψ := by
  obtain ⟨C⟩ := hM.elim fun Tb => nonempty_cuspCover Tb S h
  obtain ⟨ℓ, hℓ⟩ := exists_isTorusCoordinates_cuspCover (C := C)
  rw [hD.holonomy_eq hS h hℓ hT.1 hT, hD.holonomy_eq hS h hℓ hT.1 hT] at he
  exact displacementVec_fluxClass_injective (hT.isTorusCusped hM) (truncationSurface_eq_boundary T)
    C.isEmbedding_torus C.iUnion_torus hℓ (planeVector_injective C he)

end SpineCalculus

end
