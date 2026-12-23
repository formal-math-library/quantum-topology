import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceLink
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Squeeze
import Mathlib.LinearAlgebra.Determinant

/-!
# Orientation of maps into the thickened disc given in space coordinates

A map into the thickened disc given in space coordinates on the thickened plane preserves
orientation where the triple product of the images of the three axes is positive.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Module

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The standard orientation of space, as that of a plane times a line. -/
def spaceOrientation : Orientation ℝ ((ℝ × ℝ) × ℝ) (Fin (finrank ℝ ((ℝ × ℝ) × ℝ))) :=
  prodOrientation Torus.planeOrientation realOrientation

lemma heightOrientation_orient (t : openUnitInterval) :
    heightOrientation.orient t = realOrientation := by
  have h := ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real
    openUnitInterval t
  rw [show differential 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) t =
    ContinuousLinearMap.id ℝ ℝ from differential_height t] at h
  exact (preservesOrientation_id _).unique h

/-- The thickened disc is oriented as space. -/
lemma discOrientation_orient (x : twicePuncturedDisc × openUnitInterval) :
    (thickeningOrientation orientation).orient x = spaceOrientation := by
  show prodOrientation (orientation.orient x.1) (heightOrientation.orient x.2) = _
  rw [heightOrientation_orient, spaceOrientation]
  congr 1
  have hp := isOrientationPreserving_val x.1
  rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : twicePuncturedDisc → ℝ × ℝ) x.1 =
    ContinuousLinearMap.id ℝ _ from mfderiv_opens_val _ _] at hp
  exact ((preservesOrientation_id _).unique hp).trans rfl

/-- The thickened plane is oriented as space. -/
lemma planeOrientation_orient (y : (ℝ × ℝ) × openUnitInterval) :
    (thickeningOrientation planeManifoldOrientation).orient y = spaceOrientation := by
  show prodOrientation Torus.planeOrientation (heightOrientation.orient y.2) = _
  rw [heightOrientation_orient, spaceOrientation]

/-- The triple product of three vectors of space. -/
def triple (u v w : (ℝ × ℝ) × ℝ) : ℝ :=
  u.1.1 * (v.1.2 * w.2 - v.2 * w.1.2) - v.1.1 * (u.1.2 * w.2 - u.2 * w.1.2) +
    w.1.1 * (u.1.2 * v.2 - u.2 * v.1.2)

/-- The determinant of a linear map of space is the triple product of the images of the axes. -/
lemma det_eq_triple (L : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) :
    LinearMap.det L = triple (L ((1, 0), 0)) (L ((0, 1), 0)) (L ((0, 0), 1)) := by
  let b : Basis (Fin 3) ℝ ((ℝ × ℝ) × ℝ) :=
    ((Basis.finTwoProd ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv
  have e0 : b 0 = ((1, 0), 0) := by
    simp [b, Basis.reindex_apply, show finSumFinEquiv.symm (0 : Fin (2 + 1)) = .inl 0 from rfl]
  have e1 : b 1 = ((0, 1), 0) := by
    simp [b, Basis.reindex_apply, show finSumFinEquiv.symm (1 : Fin (2 + 1)) = .inl 1 from rfl]
  have e2 : b 2 = ((0, 0), 1) := by
    simp [b, Basis.reindex_apply, show finSumFinEquiv.symm (2 : Fin (2 + 1)) = .inr 0 from rfl,
      Prod.ext_iff]
  have c0 : ∀ p, b.repr p 0 = p.1.1 := fun p => by
    simp [b, show finSumFinEquiv.symm (0 : Fin (2 + 1)) = .inl 0 from rfl]
  have c1 : ∀ p, b.repr p 1 = p.1.2 := fun p => by
    simp [b, show finSumFinEquiv.symm (1 : Fin (2 + 1)) = .inl 1 from rfl]
  have c2 : ∀ p, b.repr p 2 = p.2 := fun p => by
    simp [b, show finSumFinEquiv.symm (2 : Fin (2 + 1)) = .inr 0 from rfl]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, e0, e1, e2, c0, c1, c2, triple]
  ring

/-- The change from the thickened plane to space coordinates. -/
def planeToSpace (y : (ℝ × ℝ) × openUnitInterval) : (ℝ × ℝ) × ℝ := (y.1, y.2)

lemma contMDiff_planeToSpace :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) spaceModel ∞ planeToSpace :=
  contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)

lemma differential_planeToSpace (y : (ℝ × ℝ) × openUnitInterval) :
    differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) spaceModel planeToSpace y =
      ContinuousLinearMap.id ℝ _ := by
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) spaceModel planeToSpace y :=
    contMDiff_planeToSpace.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp y
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt) hd
  have e2 := mfderiv_comp y
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt) hd
  have f1 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun z : (ℝ × ℝ) × openUnitInterval => z.1) y = ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
    mfderiv_fst
  have f2 := mfderiv_comp y
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)))
    (g := (Subtype.val : openUnitInterval → ℝ))
  rw [mfderiv_opens_val, mfderiv_snd] at f2
  rw [(ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mfderiv] at e1
  rw [(ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mfderiv] at e2
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · exact (DFunLike.congr_fun e1 v).symm.trans (DFunLike.congr_fun f1 v)
  · exact (DFunLike.congr_fun e2 v).symm.trans (DFunLike.congr_fun f2 v)

/-- The differential of a map from the thickened plane written in space coordinates. -/
lemma differential_spaceToDisc_comp {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    {D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ} {y : (ℝ × ℝ) × openUnitInterval}
    (hG : HasFDerivAt G D (planeToSpace y)) (hy : G (planeToSpace y) ∈ discRegion) :
    differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) discModel (spaceToDisc ∘ G ∘ planeToSpace) y = D := by
  have hGd : MDifferentiableAt spaceModel spaceModel G (planeToSpace y) :=
    hG.hasMFDerivAt.mdifferentiableAt
  have hd := contMDiff_planeToSpace.mdifferentiableAt (by simp) (x := y)
  have e : differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) discModel (spaceToDisc ∘ G ∘ planeToSpace) y =
      (differential spaceModel discModel spaceToDisc (G (planeToSpace y))).comp
        ((differential spaceModel spaceModel G (planeToSpace y)).comp
          (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) spaceModel planeToSpace y)) := by
    have h1 : differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) discModel (spaceToDisc ∘ (G ∘ planeToSpace)) y =
        (differential spaceModel discModel spaceToDisc (G (planeToSpace y))).comp
          (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) spaceModel (G ∘ planeToSpace) y) :=
      mfderiv_comp y (mdifferentiableAt_spaceToDisc hy) (hGd.comp y hd)
    rw [h1, differential_comp hGd hd]
  rw [e, differential_spaceToDisc hy, differential_planeToSpace, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]
  exact hG.hasMFDerivAt.mfderiv

/-- A map from the thickened plane written in space coordinates preserves orientation where the
triple product of its partial derivatives is positive. -/
lemma preservesOrientationAt_spaceToDisc_comp {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    {D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ} {y : (ℝ × ℝ) × openUnitInterval}
    (hG : HasFDerivAt G D (planeToSpace y)) (hy : G (planeToSpace y) ∈ discRegion)
    (hpos : 0 < triple (D ((1, 0), 0)) (D ((0, 1), 0)) (D ((0, 0), 1))) :
    PreservesOrientationAt (thickeningOrientation planeManifoldOrientation)
      (thickeningOrientation orientation) (spaceToDisc ∘ G ∘ planeToSpace) y := by
  unfold PreservesOrientationAt
  rw [differential_spaceToDisc_comp hG hy, planeOrientation_orient, discOrientation_orient]
  exact (preservesOrientation_self_iff_det_pos _ _).2 ((det_eq_triple _).symm ▸ hpos)

end Canon.Skein.TwicePuncturedDisc

end
