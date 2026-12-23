import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks

/-!
# Motions of the plane acting on the links of a handlebody

A family of embeddings of the plane, times the identity of the heights, moves space. A link of a
standard handlebody whose points stay in it on the way is isotopic to the moved one, and flat
framed points over a plane set go to those over its image.

## Main definitions

* `Canon.BHMVPlanar.levelMap`: a map of the plane on the first two coordinates of space.

## Main results

* `Canon.BHMVPlanar.exists_moved_levelMap`
* `Canon.BHMVPlanar.tangentMap_levelMap_image`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift)

/-- A map of the plane on the first two coordinates of space. -/
def levelMap (F : ℝ × ℝ → ℝ × ℝ) (p : Space) : Space :=
  !₂[(F (p 0, p 1)).1, (F (p 0, p 1)).2, p 2]

variable {F : ℝ × ℝ → ℝ × ℝ}

@[simp] lemma levelMap_zero (p : Space) : levelMap F p 0 = (F (p 0, p 1)).1 := rfl

@[simp] lemma levelMap_one (p : Space) : levelMap F p 1 = (F (p 0, p 1)).2 := rfl

@[simp] lemma levelMap_two (p : Space) : levelMap F p 2 = p 2 := rfl

lemma levelMap_comp_slabMap (F G : ℝ × ℝ → ℝ × ℝ) :
    levelMap F ∘ slabMap G = slabMap (F ∘ G) := by
  funext p; ext i; fin_cases i <;> simp

/-- The two coordinates of the plane of a point of space. -/
private def planePart : Space →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

lemma contDiff_levelMap (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (levelMap F) := by
  have h : ContDiff ℝ ∞ fun p : Space => F (p 0, p 1) := hF.comp planePart.contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h.fst, h.snd, (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff]

/-- A family of embeddings of the plane, times the identity of the heights, moves space. -/
theorem isEmbeddingFamily_levelMap {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΦ : IsEmbeddingFamily Φ) :
    IsEmbeddingFamily fun s => levelMap (Φ s) := by
  refine ⟨?_, fun s p q h => ?_, fun s p => ?_, ?_⟩
  · have h : ContDiff ℝ ∞ fun q : ℝ × Space => Φ q.1 (q.2 0, q.2 1) :=
      hΦ.smooth.comp (contDiff_fst.prodMk (planePart.contDiff.comp contDiff_snd))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [h.fst, h.snd,
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd]
  · have e := hΦ.injective s (Prod.ext (congrArg (fun v : Space => v 0) h :)
      (congrArg (fun v : Space => v 1) h :))
    ext i
    fin_cases i
    exacts [(congrArg Prod.fst e :), (congrArg Prod.snd e :), (congrArg (fun v : Space => v 2) h :)]
  · have hd := ((contDiff_levelMap (hΦ.contDiff_member s)).differentiable (by simp) p).hasFDerivAt
    have h₁ := planePart.hasFDerivAt.comp p hd
    have h₂ : HasFDerivAt (fun z : Space => Φ s (planePart z)) _ p :=
      ((hΦ.contDiff_member s).differentiable (by simp) _).hasFDerivAt.comp p planePart.hasFDerivAt
    have h₃ := (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e₁ := DFunLike.congr_fun (h₁.unique h₂) v
    have e₂ := DFunLike.congr_fun (h₃.unique
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt) v
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at e₁ e₂
    have e := hΦ.injective_fderiv s _ (e₁.symm.trans (map_zero _).symm)
    ext i
    fin_cases i
    exacts [(congrArg Prod.fst e :), (congrArg Prod.snd e :), e₂.symm]
  · funext p; ext i; fin_cases i <;> simp [hΦ.zero]

/-- Flat framed points over a plane set go to those over its image. -/
theorem tangentMap_levelMap_image (hF : ContDiff ℝ ∞ F) (S : Set (ℝ × ℝ)) :
    tangentMap (𝓡 3) (𝓡 3) (levelMap F) '' (framed (𝓡 3) (slabMap id) '' planarLift S) =
      framed (𝓡 3) (slabMap id) '' planarLift (F '' S) := by
  rw [← framed_image_planarLift hF, image_image]
  refine image_congr fun q _ => ?_
  show tangentMap (𝓡 3) (𝓡 3) (levelMap F) (tangentMap (𝓡 3) (𝓡 3) (slabMap id) ⟨q.1, q.2⟩) =
    tangentMap (𝓡 3) (𝓡 3) (slabMap F) ⟨q.1, q.2⟩
  rw [← tangentMap_comp_at _ ((contDiff_levelMap hF).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((contDiff_slabMap contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp)),
    levelMap_comp_slabMap, comp_id]

/-- A link whose points stay in the handlebodies under a motion of the plane is isotopic to the
moved one. -/
theorem exists_moved_levelMap {genera : List ℕ}
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hΦ : IsEmbeddingFamily Φ)
    (hU : ∀ s, ∀ x ∈ (inSpace L).image, levelMap (Φ s) x ∈ standardHandlebodyUnion genera) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera), L.IsIsotopic L' ∧
      (inSpace L').support =
        tangentMap (𝓡 3) (𝓡 3) (levelMap (Φ 1)) '' (inSpace L).support ∧
      (inSpace L').image = levelMap (Φ 1) '' (inSpace L).image := by
  obtain ⟨L', hL', hiso⟩ := exists_moved L (isEmbeddingFamily_levelMap hΦ) fun s => by
    rintro _ ⟨x, hx, rfl⟩; exact hU s x hx
  exact ⟨L', hiso, by rw [hL', FramedLink.support_map]; rfl,
    by rw [hL', FramedLink.image_map]; rfl⟩

end Canon.BHMVPlanar

end
