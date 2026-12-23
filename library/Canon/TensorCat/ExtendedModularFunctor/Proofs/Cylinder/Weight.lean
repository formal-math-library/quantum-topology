/-
Mapping cylinders of decorated surfaces with an arbitrary weight.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Basic
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.LinearAlgebra.MaslovEquiv

/-!
# Weighted mapping cylinders

A morphism `(f, n)` of extended surfaces acts through the mapping cylinder of a diffeomorphism `f`
of decorated surfaces with the weight `n`.  The diffeomorphism carries the marked points but not
necessarily the Lagrangian subspaces.  Two such cylinders glue to the cylinder of the composite,
with the weight of the composite morphism: the sum of the weights minus the Maslov index, on the
last surface, of the images of the first two Lagrangian subspaces and the third one.

## Main definitions

* `BordismPresentation.ModularFunctor.IsWeightedCylinder M f n`.

## Main results

* `BordismPresentation.ModularFunctor.maslovIndexB_comap_diffeomorph`: the Maslov index of a
  middle surface read on the last surface.
* `BordismPresentation.ModularFunctor.IsWeightedCylinder.of_isGluing`: composition.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

open DGGPR

/-- The Maslov index, for the intersection form of `T`, of two subspaces and of the pull-back
along a diffeomorphism `g : T → U` of a third one is the index for the intersection form of `U`
of the images of the first two and the third one. -/
theorem maslovIndexB_comap_diffeomorph {T U : ClosedOrientedManifold 2}
    (g : T.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.carrier) (hg : T.orientation.Preserves U.orientation g)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ T.carrier ℝ 1)}
    {β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.carrier ℝ 1)}
    (hβ : T.IsCupPairing (p := 1) (q := 1) ℝ β) (hβ' : U.IsCupPairing (p := 1) (q := 1) ℝ β')
    (A B : Submodule ℝ (singularCohomologyB ℝ T.carrier ℝ 1))
    (L : Submodule ℝ (singularCohomologyB ℝ U.carrier ℝ 1)) :
    β.maslovIndexB A B (L.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩)) =
      β'.maslovIndexB (A.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩))
        (B.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩)) L := by
  set e := singularCohomologyB.map ℝ ℝ 1 (⟨g, g.continuous⟩ : C(T.carrier, U.carrier))
  have hs : Function.Surjective e :=
    CGP.surjective_map_of_leftInverse ⟨g, g.continuous⟩ ⟨g.symm, g.symm.continuous⟩
      g.symm_apply_apply
  have hi : Function.Injective e := by
    refine Function.LeftInverse.injective (g := singularCohomologyB.map ℝ ℝ 1
      (⟨g.symm, g.symm.continuous⟩ : C(U.carrier, T.carrier))) fun c => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (⟨g, g.continuous⟩ : C(T.carrier, U.carrier)).comp ⟨g.symm, g.symm.continuous⟩ =
        ContinuousMap.id U.carrier from ContinuousMap.ext g.apply_symm_apply,
      singularCohomologyB.map_id, LinearMap.id_apply]
  have heq : β.compl₁₂ e e = β' :=
    LinearMap.ext fun a => LinearMap.ext fun b => hβ.apply_map_map (k := 1) hβ' g hg a b
  rw [← heq, LinearMap.BilinForm.maslovIndexB_compl₁₂ β e ⟨hi, hs⟩,
    Submodule.map_comap_eq_of_surjective hs, Submodule.map_comap_eq_of_surjective hs]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T U : DecoratedSurface C}

/-- `M` is a mapping cylinder of `f` with the weight `n`: with the weight `0` it is one, and its
weight is `n`. -/
def IsWeightedCylinder (M : DecoratedCobordism S T)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) (n : ℤ) : Prop :=
  ({ M with weight := 0 } : DecoratedCobordism S T).IsMappingCylinder f ∧ M.weight = n

namespace IsWeightedCylinder

variable {M M' : DecoratedCobordism S T} {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  {n : ℤ}

/-- A mapping cylinder is a weighted one of weight zero. -/
theorem of_isMappingCylinder (h : M.IsMappingCylinder f) : IsWeightedCylinder M f 0 := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  exact ⟨⟨ψ, hψ, hfig, rfl⟩, hw⟩

/-- Weighted cylinders are admissible. -/
theorem isAdmissible (h : IsWeightedCylinder M f n) : M.IsAdmissible :=
  h.1.isAdmissible

/-- A weighted cylinder of a diffeomorphism is unique up to diffeomorphism. -/
theorem isDiffeomorphic (h : IsWeightedCylinder M f n) (h' : IsWeightedCylinder M' f n) :
    M.IsDiffeomorphic M' := by
  have hd := (h.1.isDiffeomorphic h'.1).withWeight n
  rw [show ({ ({ M with weight := 0 } : DecoratedCobordism S T) with weight := n } :
      DecoratedCobordism S T) = M by cases M; cases h.2; rfl,
    show ({ ({ M' with weight := 0 } : DecoratedCobordism S T) with weight := n } :
      DecoratedCobordism S T) = M' by cases M'; cases h'.2; rfl] at hd
  exact hd

/-- Weighted cylinders exist. -/
theorem exists_of_image_marks (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) (n : ℤ) :
    ∃ M : DecoratedCobordism S T, IsWeightedCylinder M f n := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder_of_image_marks f hf hm
  obtain ⟨ψ, hψ, hfig, -⟩ := hA
  exact ⟨{ A with weight := n }, ⟨ψ, hψ, hfig, rfl⟩, rfl⟩

/-- The subspace carried forward by a weighted cylinder. -/
theorem pushLagrangian_eq (h : IsWeightedCylinder M f n)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    M.toBordismB.pushLagrangian L =
      L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
  obtain ⟨⟨ψ, hψ, -, -⟩, -⟩ := h
  exact hψ.pushLagrangian_eq L

/-- The subspace carried back by a weighted cylinder. -/
theorem pullLagrangian_eq (h : IsWeightedCylinder M f n)
    (L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)) :
    M.toBordismB.pullLagrangian L =
      L.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
  obtain ⟨⟨ψ, hψ, -, -⟩, -⟩ := h
  exact hψ.pullLagrangian_eq L

/-- **Weighted cylinders compose as morphisms of extended surfaces do.** A gluing of the cylinders
of `(f, n)` and `(g, k)` is a cylinder of `g ∘ f` whose weight is `k + n` minus the Maslov index on
the last surface of the images of the first two Lagrangian subspaces and the third. -/
theorem of_isGluing {A : DecoratedCobordism S T} {B : DecoratedCobordism T U}
    {X : DecoratedCobordism S U}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hfm : MarkedPoint.map f '' S.marks = T.marks) (hA : IsWeightedCylinder A f n)
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier} {k : ℤ}
    (hg : T.surface.orientation.Preserves U.surface.orientation g)
    (hgm : MarkedPoint.map g '' T.marks = U.marks) (hB : IsWeightedCylinder B g k)
    (h : A.IsGluing B X) {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1)}
    (hβ : U.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    IsWeightedCylinder X (f.trans g) (k + n -
      β.maslovIndexB
        ((S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)).comap
          (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩))
        (T.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩))
        U.lagrangian) := by
  obtain ⟨j₁, j₂, hj, hs, h₁, h₂, βT, hβT, hw⟩ := h
  constructor
  · have h0 : DecoratedCobordism.IsGluing ({ A with weight := 0 } : DecoratedCobordism S T)
        ({ B with weight := 0 } : DecoratedCobordism T U)
        ({ X with weight := (0 + 0 - βT.maslovIndexB (A.toBordismB.pushLagrangian S.lagrangian)
          T.lagrangian (B.toBordismB.pullLagrangian U.lagrangian)) } : DecoratedCobordism S U) :=
      ⟨j₁, j₂, hj, hs, h₁, h₂, βT, hβT, rfl⟩
    have hX := DecoratedCobordism.IsMappingCylinder.of_isGluing hf hfm hA.1 hg hgm hB.1 h0
    exact hX
  · rw [hw, hA.2, hB.2, hA.pushLagrangian_eq, hB.pullLagrangian_eq,
      maslovIndexB_comap_diffeomorph g hg hβT hβ]
    ring

end IsWeightedCylinder

end BordismPresentation.ModularFunctor

end
