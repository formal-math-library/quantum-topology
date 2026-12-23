/-
Positive numberings carried along orientation-preserving homeomorphisms.
-/
import Canon.RelativeModular.Spherical.StateSum.Proofs.Transport.Triangulation
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior

/-!
# Positive numberings and orientation-preserving homeomorphisms

Near the barycentre of a tetrahedron the coordinates at three of its vertices are local
coordinates, so the map in the definition of a positive numbering is continuous there. Local
degrees multiply, so an orientation-preserving homeomorphism carries positive numberings to
positive numberings.

## Main results

* `SpineCalculus.continuousAt_of_coordinateExtension`: continuity at the barycentre.
* `SpineCalculus.isPositiveNumbering_imageTriangulation`: the transport of positivity.
-/

open scoped Manifold Topology
open TuraevViro Set Filter Module

namespace SpineCalculus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A map into `M` that extends the tetrahedron `t`, read in the barycentric coordinates at the
vertices `π 1, π 2, π 3`, is continuous at the barycentre. -/
theorem continuousAt_of_coordinateExtension (T : GluedTetrahedra M) (t : T.Tet)
    (π : Equiv.Perm (Fin 4)) {g : EuclideanSpace ℝ (Fin 3) → M}
    (hg : ∀ (y : EuclideanSpace ℝ (Fin 3)) (x : TuraevViro.truncatedTetrahedron (T.ideal t)),
      (∀ i : Fin 3, (x : Fin 4 → ℝ) (π i.succ) = y i) → g y = T.tetrahedronMap t x) :
    ContinuousAt g (WithLp.toLp 2 fun _ => 1 / 4) := by
  let q : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun y a =>
    (Fin.cons (1 - ∑ i, y i) (fun i => y i) : Fin 4 → ℝ) (π.symm a)
  have hq : Continuous q := by
    refine continuous_pi fun a => ?_
    cases h : π.symm a using Fin.cases with
    | zero => simp only [q, h, Fin.cons_zero]; fun_prop
    | succ i => simp only [q, h, Fin.cons_succ]; fun_prop
  let W : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∀ a, q y a ∈ Ioo (0 : ℝ) (2 / 3)}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_Ioo.preimage ((continuous_apply a).comp hq)
  have hmem : ∀ y ∈ W, q y ∈ TuraevViro.truncatedTetrahedron (T.ideal t) := fun y hy => by
    refine ⟨⟨fun a => (hy a).1.le, ?_⟩, fun a _ => (hy a).2.le⟩
    show ∑ a, (Fin.cons (1 - ∑ i, y i) (fun i => y i) : Fin 4 → ℝ) (π.symm a) = 1
    rw [Equiv.sum_comp π.symm (Fin.cons (1 - ∑ i, y i) (fun i => y i) : Fin 4 → ℝ),
      Fin.sum_cons]
    ring
  have hc : WithLp.toLp 2 (fun _ => (1 : ℝ) / 4) ∈ W := fun a => by
    cases h : π.symm a using Fin.cases with
    | zero => simp only [q, h, Fin.cons_zero, Fin.sum_univ_three]; norm_num
    | succ i => simp only [q, h, Fin.cons_succ]; norm_num
  have heq : W.domRestrict g = fun y : W => T.tetrahedronMap t ⟨q y, hmem y y.2⟩ :=
    funext fun y => hg y _ fun i => by simp [q]
  have hgW : ContinuousOn g W := by
    rw [continuousOn_iff_continuous_domRestrict, heq]
    exact T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
      ((hq.comp continuous_subtype_val).subtype_mk _)))
  exact hgW.continuousAt (hW.mem_nhds hc)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']

/-- An orientation-preserving homeomorphism carries positive numberings of a triangulation to
positive numberings of its image. -/
theorem isPositiveNumbering_imageTriangulation {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} {e : M ≃ₜ M'} (he : o.HomeomorphPreserves o' e)
    {T : GluedTetrahedra M} {π : T.Tet → Equiv.Perm (Fin 4)} (hπ : T.IsPositiveNumbering o π) :
    (imageTriangulation T e).IsPositiveNumbering o' π := by
  intro t
  obtain ⟨g, A, hg, hA, hdeg⟩ := hπ t
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4
  obtain ⟨B, U, D, hB, hU, hD, hDv⟩ :=
    Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.1 he (g c)
      BoundarylessManifold.isInteriorPoint
  let B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := B
  refine ⟨e ∘ g, A.trans B', fun y x hyx => congrArg e (hg y x hyx), ?_, ?_⟩
  · show o'.toFun (e (g c)) = _
    rw [← hB, hA]
    refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    exact (Basis.orientation_map _ B').symm.trans rfl
  · let Ac := A.toContinuousLinearEquiv
    let Cc := (A.trans B').symm.toContinuousLinearEquiv
    let φ := extChartAt (𝓡 3) (g c)
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
      extChartAt (𝓡 3) (e (g c)) (e (φ.symm v))
    have hAc : Ac (A.symm (φ (g c))) = φ (g c) := A.apply_symm_apply _
    have hF : IsOrientationPreservingAt (Cc ∘ F ∘ Ac) (A.symm (φ (g c))) := by
      refine isOrientationPreservingAt_comp_of_deformation (A := B') (U := U) (G := D) (Da := Ac)
        (Db := (Cc : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
        (by rw [hAc]; exact hU) hD (fun v hv => ?_) Ac.hasFDerivAt
        (Eventually.of_forall fun v => Ac.continuous.continuousAt) Cc.hasFDerivAt
        (Eventually.of_forall fun v => Cc.continuous.continuousAt) ?_
      · rw [hAc]
        have hF0 : F (φ (g c)) = extChartAt (𝓡 3) (e (g c)) (e (g c)) := by
          simp only [F, φ, PartialEquiv.left_inv _ (mem_extChartAt_source (g c))]
        rw [hF0]
        exact hDv v hv
      · have h : (Cc : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap ∘ₗ
            (B'.toLinearMap ∘ₗ Ac.toLinearEquiv.toLinearMap) = LinearMap.id :=
          LinearMap.ext fun v => (A.trans B').symm_apply_apply v
        show 0 < LinearMap.det (_ ∘ₗ _ ∘ₗ _)
        rw [h, LinearMap.det_id]
        exact one_pos
    have hsrc : ∀ᶠ y in 𝓝 c, g y ∈ φ.source :=
      (continuousAt_of_coordinateExtension T t (π t) hg).preimage_mem_nhds
        (extChartAt_source_mem_nhds (g c))
    refine (IsOrientationPreservingAt.comp
      (g := fun y => A.symm (φ (g y))) (k := Cc ∘ F ∘ Ac) hF hdeg).congr ?_
    filter_upwards [hsrc] with y hy
    show Cc (F (A (A.symm (φ (g y))))) = _
    rw [A.apply_symm_apply]
    simp only [F, φ.left_inv hy]
    rfl

end SpineCalculus
