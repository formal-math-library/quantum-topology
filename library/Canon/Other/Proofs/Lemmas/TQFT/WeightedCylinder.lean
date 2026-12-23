import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Gluing
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.TQFT.Weighted.WeightedBordism

/-!
# Lagrangians along cylinders

The subspaces pushed and pulled along the cylinder of a diffeomorphism of surfaces are the images
under the maps that it induces on cohomology.
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem RealFirstCohomology.map_map (g : C(Y, Z)) (f : C(X, Y)) (u : RealFirstCohomology Z) :
    RealFirstCohomology.map f (RealFirstCohomology.map g u) =
      RealFirstCohomology.map (g.comp f) u :=
  AddMonoidHom.ext fun a => (congrArg u (singularHomologyMap_comp g f a)).symm

/-- Pullback along the identity is the identity. -/
theorem RealFirstCohomology.map_id_apply (u : RealFirstCohomology X) :
    RealFirstCohomology.map (ContinuousMap.id X) u = u :=
  AddMonoidHom.ext fun a => congrArg u (singularHomologyMap_id a)

/-- Pullback along a map undoes pullback along a left inverse of it. -/
theorem RealFirstCohomology.map_map_of_leftInverse (f : C(X, Y)) (g : C(Y, X))
    (h : ∀ x, g (f x) = x) (u : RealFirstCohomology X) :
    RealFirstCohomology.map f (RealFirstCohomology.map g u) = u := by
  rw [RealFirstCohomology.map_map, show g.comp f = ContinuousMap.id X from ContinuousMap.ext h,
    RealFirstCohomology.map_id_apply]

/-- Homotopic maps have the same pullback. -/
theorem RealFirstCohomology.map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g)
    (u : RealFirstCohomology Y) :
    RealFirstCohomology.map f u = RealFirstCohomology.map g u :=
  AddMonoidHom.ext fun a =>
    congrArg u (Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic h a)

namespace Bordism

variable {S T : ClosedOrientedManifold 2} (φ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier)
  (hφ : IsOrientationPreserving S.orientation T.orientation φ)

/-- Restricting to the source of a cylinder is onto. -/
theorem restrictIn_cylinder_surjective :
    Function.Surjective (cylinder φ hφ).restrictIn := fun u => by
  refine ⟨RealFirstCohomology.map
    (ContinuousMap.fst : C(S.carrier × Icc (0 : ℝ) 1, S.carrier)) u, ?_⟩
  refine (RealFirstCohomology.map_map _ _ u).trans ?_
  refine Eq.trans ?_ (RealFirstCohomology.map_id_apply u)
  exact congrArg (fun f => RealFirstCohomology.map f u)
    (ContinuousMap.ext fun x => congrArg Prod.fst (Manifold.cylinderCollarBot_zero x))

/-- Restricting to the target of a cylinder is restricting to the source followed by the pullback
along the inverse diffeomorphism. -/
theorem restrictOut_cylinder (w : RealFirstCohomology (cylinder φ hφ).carrier) :
    (cylinder φ hφ).restrictOut w =
      RealFirstCohomology.map (φ.symm.toHomeomorph : C(T.carrier, S.carrier))
        ((cylinder φ hφ).restrictIn w) := by
  refine Eq.trans ?_ (RealFirstCohomology.map_map _ _ w).symm
  refine RealFirstCohomology.map_eq_of_homotopic ⟨{
    toFun := fun q => (φ.symm q.2, unitInterval.symm q.1)
    continuous_toFun := (φ.symm.continuous.comp continuous_snd).prodMk
      (unitInterval.continuous_symm.comp continuous_fst)
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩ w
  · show _ = Manifold.cylinderCollarTop S.carrier (φ.symm y, 0)
    rw [Manifold.cylinderCollarTop_zero]
    exact Prod.ext rfl (Subtype.ext (by simp))
  · show _ = Manifold.cylinderCollarBot S.carrier (φ.symm y, 0)
    rw [Manifold.cylinderCollarBot_zero]
    exact Prod.ext rfl (Subtype.ext (by simp))

/-- A subspace is pushed along a cylinder by the pullback along the inverse diffeomorphism. -/
theorem pushLagrangian_cylinder (L : Submodule ℝ (RealFirstCohomology S.carrier)) :
    (cylinder φ hφ).pushLagrangian L =
      L.map (RealFirstCohomology.map (φ.symm.toHomeomorph : C(T.carrier, S.carrier))) := by
  ext v
  simp only [pushLagrangian, Submodule.mem_map, Submodule.mem_comap, restrictOut_cylinder]
  exact ⟨fun ⟨w, hw, h⟩ => ⟨_, hw, h⟩, fun ⟨u, hu, h⟩ => by
    obtain ⟨w, rfl⟩ := restrictIn_cylinder_surjective φ hφ u
    exact ⟨w, hu, h⟩⟩

/-- A subspace is pulled along a cylinder by the pullback along the diffeomorphism. -/
theorem pullLagrangian_cylinder (L : Submodule ℝ (RealFirstCohomology T.carrier)) :
    (cylinder φ hφ).pullLagrangian L =
      L.map (RealFirstCohomology.map (φ.toHomeomorph : C(S.carrier, T.carrier))) := by
  have key : ∀ u : RealFirstCohomology S.carrier,
      RealFirstCohomology.map (φ.toHomeomorph : C(S.carrier, T.carrier))
        (RealFirstCohomology.map (φ.symm.toHomeomorph : C(T.carrier, S.carrier)) u) = u :=
    fun u => (RealFirstCohomology.map_map _ _ u).trans (Eq.trans (by
      congr 2
      exact ContinuousMap.ext fun x => φ.symm_apply_apply x) (RealFirstCohomology.map_id_apply u))
  ext v
  simp only [pullLagrangian, Submodule.mem_map, Submodule.mem_comap, restrictOut_cylinder]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, key _⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw⟩ := restrictIn_cylinder_surjective φ hφ
      (RealFirstCohomology.map (φ.toHomeomorph : C(S.carrier, T.carrier)) u)
    refine ⟨w, ?_, hw⟩
    have e : RealFirstCohomology.map (φ.symm.toHomeomorph : C(T.carrier, S.carrier))
        ((cylinder φ hφ).restrictIn w) = u := by
      rw [hw, RealFirstCohomology.map_map]
      refine Eq.trans ?_ (RealFirstCohomology.map_id_apply u)
      exact congrArg (fun f => RealFirstCohomology.map f u)
        (ContinuousMap.ext fun y => φ.apply_symm_apply y)
    rw [e]
    exact hu

/-- Along the cylinder of the identity a subspace is pushed to itself. -/
theorem pushLagrangian_cylinder_refl (S : ClosedOrientedManifold 2)
    (h : IsOrientationPreserving S.orientation S.orientation
      (Diffeomorph.refl (𝓡 2) S.carrier ∞))
    (L : Submodule ℝ (RealFirstCohomology S.carrier)) :
    (cylinder (Diffeomorph.refl (𝓡 2) S.carrier ∞) h).pushLagrangian L = L := by
  rw [pushLagrangian_cylinder]
  convert Submodule.map_id L using 2
  exact LinearMap.ext fun u => RealFirstCohomology.map_id_apply u

/-- Along the cylinder of the identity a subspace is pulled to itself. -/
theorem pullLagrangian_cylinder_refl (S : ClosedOrientedManifold 2)
    (h : IsOrientationPreserving S.orientation S.orientation
      (Diffeomorph.refl (𝓡 2) S.carrier ∞))
    (L : Submodule ℝ (RealFirstCohomology S.carrier)) :
    (cylinder (Diffeomorph.refl (𝓡 2) S.carrier ∞) h).pullLagrangian L = L := by
  rw [pullLagrangian_cylinder]
  convert Submodule.map_id L using 2
  exact LinearMap.ext fun u => RealFirstCohomology.map_id_apply u

end Bordism

end Canon

end
