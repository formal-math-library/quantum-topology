import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.PositiveFrame
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedCrossing
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Maps given in angles and heights

A map of the thickened torus that near a point is given by a function of two angles and the height
has there the derivative of that function: it preserves orientations if that function sends the
standard frame to a positive one, and it frames vertical vectors as that function does.
-/

noncomputable section

open Function Module Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Plumbing

open Torus

/-- A point of the thickened plane as a point of space with the height as last coordinate. -/
def planeInclusion (p : (ℝ × ℝ) × openUnitInterval) : (ℝ × ℝ) × ℝ := (p.1, (p.2 : ℝ))

lemma contMDiff_planeInclusion :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ planeInclusion :=
  contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)

lemma mfderiv_planeInclusion_apply (p : (ℝ × ℝ) × openUnitInterval) (w : (ℝ × ℝ) × ℝ) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) planeInclusion p w = w := by
  have hid : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id p.1 := mdifferentiableAt_id
  have hval : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) p.2 :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have h := mfderiv_prodMap (p := p) hid hval
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  show mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
    (Prod.map id (Subtype.val : openUnitInterval → ℝ)) p w = w
  rw [h, mfderiv_id, differential_height]
  rfl

/-- The standard frame of the thickened plane. -/
lemma isPositiveFrame_thickenedPlane (h : finrank ℝ ((ℝ × ℝ) × ℝ) = 3)
    (p : (ℝ × ℝ) × openUnitInterval) :
    IsPositiveFrame ((thickeningOrientation planeManifoldOrientation).orient p)
      (triple h ((1, 0), 0) ((0, 1), 0) ((0, 0), 1)) := by
  have e : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp := (isPositiveFrame_prodOrientation_iff planeOrientation (heightOrientation.orient p.2)
    (fun i => ![((1, 0) : ℝ × ℝ), (0, 1)] (Fin.cast e i)) fun _ => (1 : ℝ)).2
      (Or.inl ⟨Window.isPositiveFrame_plane _ _ (by norm_num) e,
        Window.isPositiveFrame_height _ one_pos⟩)
  refine Eq.mp (congrArg (IsPositiveFrame _) ?_) hp
  funext i
  obtain ⟨s, rfl⟩ := (prodFrameEquiv (ℝ × ℝ) ℝ).surjective i
  rw [prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
  rcases s with j | j
  · obtain ⟨k, rfl⟩ : ∃ k, Fin.cast e.symm k = j := ⟨Fin.cast e j, rfl⟩
    have hidx : ∀ k : Fin 2, (Fin.cast h (prodFrameEquiv (ℝ × ℝ) ℝ
        (Sum.inl (Fin.cast e.symm k)))).val = k.val := fun k => rfl
    revert k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [triple, show Fin.cast h (prodFrameEquiv (ℝ × ℝ) ℝ (Sum.inl (Fin.cast e.symm 0))) = 0 from
        Fin.ext (hidx 0)]
      simp
    · rw [triple, show Fin.cast h (prodFrameEquiv (ℝ × ℝ) ℝ (Sum.inl (Fin.cast e.symm 1))) = 1 from
        Fin.ext (hidx 1)]
      simp
  · rw [triple, show Fin.cast h (prodFrameEquiv (ℝ × ℝ) ℝ (Sum.inr j)) = 2 from Fin.ext (by
      have hj : j.val = 0 := by have := j.isLt; simp at this; omega
      simp [prodFrameEquiv, hj])]
    simp [Prod.ext_iff]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : Torus × openUnitInterval → M} {g : (ℝ × ℝ) × ℝ → M}
  {p : (ℝ × ℝ) × openUnitInterval}

lemma tangentMap_angleCover (c : ℝ) (p : (ℝ × ℝ) × openUnitInterval) :
    tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) torusModel angleCover ⟨p, ((0, 0), c)⟩ =
      framedPoint c p.1 p.2 := by
  simp only [tangentMap, framedPoint, equivTangentBundleProd]
  refine Bundle.TotalSpace.ext (Prod.ext rfl (Subtype.ext (coe_toHeight p.2.2).symm))
    (heq_of_eq ?_)
  rw [show angleCover = Prod.map (angleMap 1) id from rfl,
    mfderiv_prodMap ((contMDiff_angleMap 1).mdifferentiableAt (by simp)) mdifferentiableAt_id,
    mfderiv_id]
  exact Prod.ext (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) p.1).map_zero rfl

/-- The derivative of a map given in angles and heights is that of the formula. -/
lemma differential_formula (hg : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g (planeInclusion p))
    (he : f ∘ angleCover =ᶠ[𝓝 p] g ∘ planeInclusion) (w : (ℝ × ℝ) × ℝ) :
    differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) I (f ∘ angleCover) p w =
      differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g (planeInclusion p) w := by
  show mfderiv _ I (f ∘ angleCover) p w = mfderiv _ I g (planeInclusion p) w
  rw [he.mfderiv_eq, mfderiv_comp p hg (contMDiff_planeInclusion.mdifferentiableAt (by simp))]
  exact congrArg (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g (planeInclusion p))
    (mfderiv_planeInclusion_apply p w)

/-- Vertical vectors are carried as the formula carries them. -/
lemma tangentMap_formula (hg : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g (planeInclusion p))
    (hf : MDifferentiableAt torusModel I f (angleCover p))
    (he : f ∘ angleCover =ᶠ[𝓝 p] g ∘ planeInclusion) (c : ℝ) :
    tangentMap torusModel I f (framedPoint c p.1 p.2) =
      tangentMap 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g ⟨planeInclusion p, ((0, 0), c)⟩ := by
  rw [← tangentMap_angleCover, ← tangentMap_comp_at _ hf
    (contMDiff_angleCover.mdifferentiableAt (by simp))]
  exact Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq (differential_formula hg he _))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {o : ManifoldOrientation I M}

/-- A map whose formula sends the standard frame to a positive one preserves orientations. -/
lemma preservesOrientationAt_formula (hE : finrank ℝ E = 3)
    (hg : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g (planeInclusion p))
    (hf : MDifferentiableAt torusModel I f (angleCover p))
    (he : f ∘ angleCover =ᶠ[𝓝 p] g ∘ planeInclusion)
    (hpos : IsPositiveFrame (o.orient (g (planeInclusion p))) (triple hE
      (differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g (planeInclusion p) ((1, 0), 0))
      (differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g (planeInclusion p) ((0, 1), 0))
      (differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I g (planeInclusion p) ((0, 0), 1)))) :
    PreservesOrientationAt (thickeningOrientation orientation) o f (angleCover p) := by
  refine PreservesOrientationAt.of_comp_right (isOrientationPreserving_angleCover p) ?_ hf
    (contMDiff_angleCover.mdifferentiableAt (by simp))
  have h3 : finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp
  refine preservesOrientation_of_triple (hV := h3) (hE := hE)
    (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) I (f ∘ angleCover) p).toLinearMap
    (isPositiveFrame_thickenedPlane h3 p) ?_
  simp only [ContinuousLinearMap.coe_coe, differential_formula hg he]
  rw [show (f ∘ angleCover) p = g (planeInclusion p) from he.self_of_nhds]
  exact hpos

end Canon.Skein.Plumbing

end
