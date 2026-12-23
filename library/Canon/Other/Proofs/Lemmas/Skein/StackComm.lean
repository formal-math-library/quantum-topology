import Canon.Other.Proofs.Lemmas.Skein.Stacking

/-!
# Links over disjoint parts of the surface commute

Two framed links in a thickening whose projections to the manifold are disjoint can be slid past
each other, so their two stacks are isotopic.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

open Skein

/-- Framed links with disjoint projections to the manifold commute up to isotopy. -/
theorem stack_comm_of_disjoint (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (h : Disjoint (Prod.fst '' L.image) (Prod.fst '' K.image)) :
    (L.stack K).IsIsotopic (K.stack L) := by
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun i p => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      ((upperHalf.slide lowerHalf p.1).vmap F) (L.band i p.2)
  let Ψ : Fin K.numComponents → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun i p => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      ((lowerHalf.slide upperHalf p.1).vmap F) (K.band i p.2)
  have hA : IsSmoothFamily Φ :=
    isSmoothFamily_map L (g := fun s => (upperHalf.slide lowerHalf s).vmap F)
      (Subinterval.contMDiff_slide I _ _) (fun s => Subinterval.vmap_injective _)
      fun s x => Subinterval.injective_mfderiv_vmap I _ x
  have hB : IsSmoothFamily Ψ :=
    isSmoothFamily_map K (g := fun s => (lowerHalf.slide upperHalf s).vmap F)
      (Subinterval.contMDiff_slide I _ _) (fun s => Subinterval.vmap_injective _)
      fun s x => Subinterval.injective_mfderiv_vmap I _ x
  have hfst : ∀ (P : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (J : Subinterval) (i t),
      ((tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap F) (P.band i t)).proj).1 ∈
        Prod.fst '' P.image := fun P J i t =>
    ⟨(P.band i t).proj, P.proj_band_mem_image i t, rfl⟩
  have hAB := hA.append hB fun s => Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, t, rfl⟩ := mem_image.1 hx
    obtain ⟨j, u, hu⟩ := mem_image.1 hx'
    exact Set.disjoint_left.1 h (hfst L (upperHalf.slide lowerHalf s) i t)
      (Set.mem_of_eq_of_mem (congrArg Prod.fst hu).symm (hfst K (lowerHalf.slide upperHalf s) j u))
  refine .trans _ (hAB.member 0) _ (isIsotopic_of_band_eq (Equiv.refl _) ?_)
    (.trans _ (hAB.member 1) _ hAB.isIsotopic (isIsotopic_of_band_eq
      (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)) ?_))
  · refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i => ?_) fun i => ?_ <;>
      funext t
    · show Fin.append Φ Ψ (Fin.castAdd K.numComponents i) (0, t) = _
      rw [Fin.append_left]
      refine Eq.trans ?_ (congrFun (stack_band_left L K i) t).symm
      simp only [Φ, Subinterval.slide_of_nonpos _ _ le_rfl, raise_eq_vmap]
    · show Fin.append Φ Ψ (Fin.natAdd L.numComponents i) (0, t) = _
      rw [Fin.append_right]
      refine Eq.trans ?_ (congrFun (stack_band_right L K i) t).symm
      simp only [Ψ, Subinterval.slide_of_nonpos _ _ le_rfl, lower_eq_vmap]
  · refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i => ?_) fun i => ?_ <;>
      funext t
    · show (K.stack L).band _ t = Fin.append Φ Ψ (Fin.castAdd K.numComponents i) (1, t)
      rw [Fin.append_left]
      have e : ((finSumFinEquiv (m := L.numComponents) (n := K.numComponents)).symm.trans
          ((Equiv.sumComm _ _).trans finSumFinEquiv)) (Fin.castAdd K.numComponents i) =
          Fin.natAdd K.numComponents i := by simp
      refine Eq.trans (congrArg (fun j => (K.stack L).band j t) e)
        ((congrFun (stack_band_right K L i) t).trans ?_)
      simp only [Φ, Subinterval.slide_of_one_le _ _ le_rfl, lower_eq_vmap]
    · show (K.stack L).band _ t = Fin.append Φ Ψ (Fin.natAdd L.numComponents i) (1, t)
      rw [Fin.append_right]
      have e : ((finSumFinEquiv (m := L.numComponents) (n := K.numComponents)).symm.trans
          ((Equiv.sumComm _ _).trans finSumFinEquiv)) (Fin.natAdd L.numComponents i) =
          Fin.castAdd L.numComponents i := by simp
      refine Eq.trans (congrArg (fun j => (K.stack L).band j t) e)
        ((congrFun (stack_band_left K L i) t).trans ?_)
      simp only [Ψ, Subinterval.slide_of_one_le _ _ le_rfl, raise_eq_vmap]

end Canon.FramedLink
