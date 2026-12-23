/-
Tests of Ricci flows with surgery.
-/
import Canon.Lemmas.Published5.CutBall
import Canon.Lemmas.Published5.ScalarCurvatureMap
import Canon.Lemmas.Published5.ShortFlow
import Canon.Lemmas.Published5.SurgeryFlow
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Published5.RicciSurgery.Removable.Sanity
import Canon.Published5.RicciSurgery.ScalarCurvature.Sanity
import Canon.Published5.RicciSurgery.SurgeryFlow

/-!
# Tests for `Published5.RicciSurgery.SurgeryFlow`
-/

namespace Published5.RicciSurgery.SurgeryFlow

universe u

open scoped Manifold ContDiff
open Metric Riemannian Set TopologicalSpace

/-- Every closed Riemannian three-manifold starts a Ricci flow with surgery, in which there is no
surgery. -/
theorem exists_isIsometry {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (g : RiemannianMetric 3 M)
    (a : ℝ) : ∃ F : SurgeryFlow.{u}, F.card = 0 ∧ F.start 0 = a ∧
      ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier 0, IsIsometry g (F.metric 0 a) f := by
  obtain ⟨b, -, h, hh, h0⟩ := exists_isRicciFlowOn_Icc g a
  refine ⟨ofFlow hh, rfl, rfl, Diffeomorph.refl _ _ _, fun x v w => ?_⟩
  change (h a).inner x (mfderiv (𝓡 3) (𝓡 3) id x v) (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id, h0]
  rfl

/-- The round three-sphere can be thrown away before it shrinks to a point; then there is nothing
left, for any time `T`. -/
theorem exists_isEmpty {T : ℝ} (hT : 1 / 8 < T) : ∃ F : SurgeryFlow.{0}, F.card = 1 ∧
    F.start 0 = 0 ∧
    F.finish (Fin.last _) = T ∧ IsEmpty (F.carrier (Fin.last _)) ∧
      ∃ f : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier 0,
        IsIsometry (sphereRoundMetric 3) (F.metric 0 0) f := by
  let N : Opens (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := ⊥
  have hN : IsEmpty N := isEmpty_coe_sort.2 rfl
  obtain ⟨g', -⟩ := exists_metric_restrict (sphereRoundMetric 3) N
  have hg : IsRicciFlowOn (homotheticFlow (sphereRoundMetric 3) 1) (Icc 0 (1 / 8)) :=
    isRicciFlowOn_homotheticFlow (hasConstantCurvature_sphereRoundMetric 3) ordConnected_Icc
      ⟨0, by norm_num, 1 / 8, by norm_num, by norm_num⟩ fun t ht => by norm_num; linarith [ht.2]
  have hg' : IsRicciFlowOn (fun _ => g') (Icc (1 / 8) T) := isRicciFlowOn_of_isEmpty _
    ordConnected_Icc ⟨1 / 8, left_mem_Icc.2 hT.le, T, right_mem_Icc.2 hT.le, hT.ne⟩
  refine ⟨cons hg (ofFlow hg') rfl (K := ⊥) (φ := id)
    (.of_isClosed isClosed_empty (fun p => p.2.elim) Function.bijective_id) fun p => p.2.elim, rfl,
    rfl, rfl, hN, Diffeomorph.refl _ _ _, fun x v w => ?_⟩
  change (homotheticFlow (sphereRoundMetric 3) 1 0).inner x (mfderiv (𝓡 3) (𝓡 3) id x v)
    (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id, homotheticFlow, scaleMetric_inner (by norm_num)]
  norm_num

/-- **A surgery.** Every closed Riemannian three-manifold starts a Ricci flow in which it is cut
along a two-sphere: the part that is kept is not closed, and the next manifold has new points. -/
theorem exists_not_surjective_next {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
    (g : RiemannianMetric 3 M) (a : ℝ) : ∃ (F : SurgeryFlow.{0}) (i : Fin F.card),
      ¬ IsClosed (F.kept i : Set (F.carrier i.castSucc)) ∧ ¬ Function.Surjective (F.next i) ∧
        F.start 0 = a ∧ ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier 0, IsIsometry g (F.metric 0 a) f := by
  obtain ⟨b, hb, h, hh, h0⟩ := exists_isRicciFlowOn_Icc g a
  obtain ⟨ρ, K, e, c, hK⟩ := exists_isCapped_of_nonempty M (Fin 1)
  have h1 : a < (a + b) / 2 := by linarith
  have h2 : (a + b) / 2 < b := by linarith
  have hh1 : IsRicciFlowOn h (Icc a ((a + b) / 2)) := hh.mono (Icc_subset_Icc_right h2.le)
    ordConnected_Icc ⟨a, left_mem_Icc.2 h1.le, _, right_mem_Icc.2 h1.le, h1.ne⟩
  have hh2 : IsRicciFlowOn h (Icc ((a + b) / 2) b) := hh.mono (Icc_subset_Icc_left h1.le)
    ordConnected_Icc ⟨_, left_mem_Icc.2 h2.le, b, right_mem_Icc.2 h2.le, h2.ne⟩
  let F : SurgeryFlow.{0} :=
    cons hh1 (ofFlow hh2) rfl (φ := (Subtype.val : K → M)) ⟨1, ρ, _, _, hK⟩ fun p v w => rfl
  have hF : ¬ Function.Surjective (F.next (0 : Fin 1)) := fun h => hK.range_ne_univ h.range_eq
  refine ⟨F, (0 : Fin 1), fun h => hF ((F.isClosing_next _).surjective h), hF, rfl,
    Diffeomorph.refl _ _ _, fun x v w => ?_⟩
  change (h a).inner x (mfderiv (𝓡 3) (𝓡 3) id x v) (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id, h0]
  rfl

variable (F : SurgeryFlow.{u})

/-- Each of the flows takes some time. -/
theorem start_lt_finish (i : Fin (F.card + 1)) : F.start i < F.finish i := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (F.isRicciFlowOn i).nontrivial
  exact (hx.1.trans hx.2).lt_of_ne fun h => hxy
    ((hx.2.trans (h.ge.trans hy.1)).antisymm (hy.2.trans (h.ge.trans hx.1)))

/-- The flows follow one after the other. -/
theorem strictMono_start : StrictMono F.start :=
  Fin.strictMono_iff_lt_succ.2 fun i => F.start_succ i ▸ F.start_lt_finish i.castSucc

/-- The part that is kept is an open part of the next manifold. -/
theorem isOpenEmbedding_next (i : Fin F.card) : Topology.IsOpenEmbedding (F.next i) :=
  (F.isLocalDiffeomorph_next i).isLocalHomeomorph.isOpenEmbedding_of_injective (F.injective_next i)

/-- If nothing is cut, then nothing new appears. -/
theorem surjective_next {i : Fin F.card} (h : IsClosed (F.kept i : Set (F.carrier i.castSucc))) :
    Function.Surjective (F.next i) :=
  (F.isClosing_next i).surjective h

/-- If nothing is kept, then nothing is left. -/
theorem isEmpty_of_kept_eq_bot {i : Fin F.card} (h : F.kept i = ⊥) : IsEmpty (F.carrier i.succ) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨y, -⟩ := F.surjective_next (h ▸ isClosed_empty) x
  exact (h ▸ y.2 : (y : F.carrier i.castSucc) ∈ (⊥ : Opens _))

/-- In the part that is kept the scalar curvature does not change. -/
theorem scalarCurvature_next (i : Fin F.card) (p : F.kept i) :
    scalarCurvature (F.metric i.succ (F.start i.succ)) (F.next i p) =
      scalarCurvature (F.metric i.castSucc (F.finish i.castSucc)) p := by
  rw [scalarCurvature.eq_scal, scalarCurvature.eq_scal]
  exact scal_eq_of_isLocalDiffeomorph (Manifold.isLocalDiffeomorph_subtype_val _)
    (F.isLocalDiffeomorph_next i) (F.inner_next i) p

end Published5.RicciSurgery.SurgeryFlow
