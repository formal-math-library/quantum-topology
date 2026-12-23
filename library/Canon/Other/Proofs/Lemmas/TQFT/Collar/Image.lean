import Canon.Other.Proofs.Lemmas.TQFT.Collar.Kernel

/-!
# The vector of a skein of the boundary

An operator applied to the empty vector gives the image of the skein in the handlebodies, so a
skein acting by zero has an image in the radical of the bracket pairing.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IsBoundaryCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [IsManifold J ∞ G] [CompactSpace G]
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J G} {genera : List ℕ}
  {R : Type*} [CommRing R] {A : Rˣ} {e : F → G}
  {c : G × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation o')
    (standardHandlebodyOrientation genera) c)
  (he : ContMDiff I J ∞ e) (hei : Function.Injective e)
  (heo : IsOrientationPreserving o o' e)
  {Φ : SkeinAlgebra o' R A →ₗ[R] Module.End R (bhmvStateSpace R A genera)}
  (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o' R A L)))

include hΦ in
/-- A skein acting by zero through a collar has its image in the handlebodies in the radical of
the bracket pairing. -/
theorem map_mem_pairingRadical_of_operator_eq_zero {x : SkeinAlgebra o R A}
    (hx : Φ (SkeinAlgebra.inducedMap R A he hei heo x) = 0) :
    SkeinModule.map R A (hc.contMDiff_upperEmbedding he) (hc.injective_upperEmbedding hei)
        (hc.isOrientationPreserving_upperEmbedding he heo) x ∈
      pairingRadical R A (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) := by
  have hK : Disjoint (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion genera)).image
      (c '' (univ ×ˢ Ici halfHeight)) := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  have h := hc.operator_map_vector he hei heo hΦ hK x
  rw [hx, LinearMap.zero_apply] at h
  rw [← Submodule.Quotient.mk_eq_zero, h]
  refine congrArg Submodule.Quotient.mk (LinearMap.congr_fun (SkeinModule.hom_ext fun L => ?_) x)
  rw [SkeinModule.map_mk, SkeinModule.unionMap_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ (.of_band_eq
    (finCongr (Nat.add_zero _).symm) (fun _ => false) fun i t => ?_))
  show Fin.append (L.map _ _ _).band (FramedLink.emptyLink _ _).band _ t = _
  exact congrFun (Fin.append_left _ _ i) t

end Canon.IsBoundaryCollar

end
