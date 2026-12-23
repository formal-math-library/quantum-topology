/-
A smooth model in `Type` of a closed oriented 3-manifold with a tame link.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.PositiveClass
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.TopManifold.Closed
import Canon.QuantumHyperbolic.StateSum.Proofs.StraightLink
import Canon.RelativeModular.Spherical.StateSum.Proofs.Transport.Triangulation

/-!
# A smooth model

A closed 3-manifold with a tame link in any universe is homeomorphic to a `C¹` manifold in `Type`
as soon as it is homeomorphic to a space in `Type`, for example a glued space. A `ℤ`-orientation
gives an orientation of the tangent spaces of the model in which the numberings whose simplices
have the class of the orientation are those of local sign one.

## Main results

* `SpineCalculus.exists_smoothModel`: the model.
-/

open Set Module AlgebraicTopology TuraevViro QuantumHyperbolic
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace SpineCalculus

variable {W : Type u} [TopologicalSpace W]

/-- **The smooth model.** A space in `Type` homeomorphic to a closed oriented 3-manifold with a
tame link is a `C¹` manifold with an orientation of the tangent spaces in which an embedded
tetrahedron, read in the order of a numbering, has local sign one exactly when it has the class
of the orientation in the 3-manifold. -/
theorem exists_smoothModel (hW : TopManifold.IsClosedManifold 3 W)
    (μ : TopManifold.ROrientation ℤ 3 W) {L : Set W} (hL : IsTameLink L) {M : Type}
    [TopologicalSpace M] (e : W ≃ₜ M) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) 1 M)
      (o : Manifold.Orientation (𝓡 3) M),
      ∀ (T : GluedTetrahedra W) (hT : T.IsQuasiRegular) (t : T.Tet) (π : Equiv.Perm (Fin 4))
        (σ : C(stdSimplex ℝ (Fin 4), W)),
        (∀ x, σ x = T.tetrahedronMap t (simplexPoint hT t (stdSimplex.map π x))) →
          (o.HasLocalSign (tetPoint (isQuasiRegular_imageTriangulation T e hT) t π) barycentre 1 ↔
            relativeHomology.ofSimplex ℤ (univ : Set W) ({σ stdSimplex.barycenter}ᶜ : Set W)
              (subset_univ _) 3 σ = (μ.toFun (σ stdSimplex.barycenter)).val) := by
  have := hW.compactSpace
  have := hW.t2Space
  have := e.t2Space
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hW
  obtain ⟨O, csO, hO, hOu, -, -⟩ := hL.exists_straight fun y =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩
  let q : M ≃ₜ O := e.symm.trans ((Homeomorph.Set.univ W).symm.trans (Homeomorph.setCongr hOu.symm))
  let := q.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := q.isManifold_pullback (𝓡 3) ∞
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ν, hν⟩ := exists_rOrientation_transport (d := 2) e μ
  obtain ⟨o, ho⟩ := exists_orientation_of_rOrientation (I := 𝓡 3) finrank_euclideanSpace_fin
    (by norm_num) ν
  refine ⟨inferInstance, inferInstance, o, fun T hT t π σ hσ => ?_⟩
  let τ : C(stdSimplex ℝ (Fin 4), M) := (e : C(W, M)).comp σ
  rw [hasLocalSign_one_iff_relChainClass ho (isQuasiRegular_imageTriangulation T e hT) t π
    (σ := τ) fun x => congrArg e (hσ x), ofSimplex_univ_eq_relChainClass]
  have hbd : singularChainBoundary W (2 + 1) (Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ)) ∈
      singularChainsIn W ({σ stdSimplex.barycenter}ᶜ : Set W) 2 := by
    refine singularChainsIn_mono ?_ 2
      (singularChainBoundary_single_mem (n := 3) (SingularSimplex.ofMap σ) 1)
    rw [SingularSimplex.toMap_ofMap]
    rintro _ ⟨x, ⟨i, hi⟩, rfl⟩ h
    have h' := congrArg (fun w : TuraevViro.truncatedTetrahedron (T.ideal t) =>
      (w : Fin 4 → ℝ) (π i)) (hT.2 t ((hσ x).symm.trans (h.trans (hσ _))))
    have hmap : ∀ (x : stdSimplex ℝ (Fin 4)), stdSimplex.map π x (π i) = x i := fun x => by
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_eq_single i] <;> simp +contextual
    replace h' : x i = (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) i :=
      (hmap x).symm.trans (h'.trans (hmap _))
    rw [hi, show (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) i = 1 / 4 by
      show (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 i = 1 / 4
      simp [stdSimplex.barycenter]] at h'
    norm_num at h'
  refine (Eq.to_iff ?_).trans (hν (σ stdSimplex.barycenter) _ hbd).symm
  rw [singularChainTransport, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    SingularSimplex.toMap_ofMap]
  rfl

end SpineCalculus

end
