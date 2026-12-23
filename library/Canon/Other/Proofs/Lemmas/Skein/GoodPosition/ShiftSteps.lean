import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.TangleShift

/-!
# Steps between moved tangles

Shifts of levels carry admissible steps to admissible steps, and two shifts that agree at the
levels of a tangle are joined by shifts that agree there too, so the moved tangles differ by an
admissible step.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι ι' : Type*} [Finite ι] {b : ι → LevelBand F}
  (hb : Pairwise (Disjoint on fun e => (b e).range))
include hb

/-- Moved members of an admissible step form an admissible step at the shifted levels. -/
theorem isAdmissibleStep_map (σ : ι → LevelShift) {r : ι → ℝ} {α β : StatedTangle F}
    (h : StatedTangle.IsAdmissibleStep b r α β) :
    StatedTangle.IsAdmissibleStep b (fun e => (σ e).toFun (r e))
      (α.map (bandsDiffeomorph hb σ)) (β.map (bandsDiffeomorph hb σ)) := by
  obtain ⟨a, a', t, G, hG, hT, hadm, h₀, h₁, hs⟩ := h
  refine ⟨a, a', t, fun c q => framedMap (bandsDiffeomorph hb σ) (G c q), fun c => ?_,
    fun x => ?_, fun x => ?_, fun c s hs => ?_, fun c s hs => ?_, hs⟩
  · exact (((contMDiff_thickMap (bandsDiffeomorph hb σ)).contMDiff_tangentMap (m := ∞)
      (by simp)).comp_contMDiffOn (hG c))
  · dsimp only
    exact (hT x).shift hb σ
  · dsimp only
    exact (hadm x).shift hb σ (hT x)
  · exact (congrArg (framedMap (bandsDiffeomorph hb σ)) (h₀ c s hs)).trans
      (α.strands_map _ c s).symm
  · exact (β.strands_map _ _ _).trans (congrArg (framedMap (bandsDiffeomorph hb σ)) (h₁ c s hs))

/-- Images of a tangle under two shifts differ by a step of the shifts between them, admissible
where all of these images are. -/
theorem isAdmissibleStep_interpolate (σ τ : ι → LevelShift) {b' : ι' → LevelBand F} {ρ : ι' → ℝ}
    (α : StatedTangle F) (h : ∀ (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1),
      IsAdmissible b' ρ (shiftStrands hb (fun e => (σ e).interpolate (τ e) l hl) α.strands)) :
    StatedTangle.IsAdmissibleStep b' ρ
      (α.map (bandsDiffeomorph hb σ)) (α.map (bandsDiffeomorph hb τ)) := by
  have hu : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  set L : ℝ → ι → LevelShift := fun x e => (σ e).interpolate (τ e) _ (hu x)
  have hL : ∀ e, ContDiff ℝ ∞ fun p : ℝ × ℝ => (L p.1 e).toFun p.2 := fun e => by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hs).mul ((σ e).contDiff.comp contDiff_snd)).add
      (hs.mul ((τ e).contDiff.comp contDiff_snd))
  have hend : ∀ (x : ℝ) (ρ : ι → LevelShift), (∀ e, (L x e).toFun = (ρ e).toFun) →
      ∀ p : FramedPoint F,
        framedMap (bandsDiffeomorph hb (L x)) p = framedMap (bandsDiffeomorph hb ρ) p := by
    intro x ρ hx p
    have he : thickMap (bandsDiffeomorph hb (L x)) = thickMap (bandsDiffeomorph hb ρ) :=
      funext fun z => Prod.ext (congrFun (congrArg (bandsMap b) (funext hx)) z.1) rfl
    simp only [framedMap, he]
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => false,
    fun c q => framedMap (bandsDiffeomorph hb (L q.1)) (α.strands c q.2), fun c => ?_,
    fun x => ?_, fun x => ?_, fun c s _ => ?_, fun c s hs => ?_,
    fun i e => congrArg (fun b => α.state (i, b)) (Bool.false_xor e)⟩
  · exact contMDiffOn_framedMap_shift hb hL (fun _ _ => rfl) (fun _ _ => rfl)
      (G := fun q : ℝ × ℝ => α.strands c q.2) (α.isTangle_strands.contMDiffOn_family c)
  · dsimp only
    exact α.isTangle_strands.shift hb (L x)
  · dsimp only
    exact h _ (hu x)
  · exact (hend 0 σ (fun e => by simp [L, LevelShift.interpolate]) _).trans
      (α.strands_map _ c s).symm
  · refine (α.strands_map _ _ _).trans ?_
    rcases c with i | i <;>
      exact (hend 1 τ (fun e => by simp [L, LevelShift.interpolate]) _).symm

/-- Shifts that agree at the levels give images that differ by an admissible step. -/
theorem isAdmissibleStep_of_eq_levels (σ τ : ι → LevelShift) {r : ι → ℝ} {α : StatedTangle F}
    (h : IsAdmissible b r α.strands) (he : ∀ e, (σ e).toFun (r e) = (τ e).toFun (r e)) :
    StatedTangle.IsAdmissibleStep b (fun e => (σ e).toFun (r e))
      (α.map (bandsDiffeomorph hb σ)) (α.map (bandsDiffeomorph hb τ)) := by
  refine isAdmissibleStep_interpolate hb σ τ α fun l hl => ?_
  have hr : (fun e => ((σ e).interpolate (τ e) l hl).toFun (r e)) =
      fun e => (σ e).toFun (r e) := funext fun e => by
    simp only [LevelShift.interpolate, ← he e]
    ring
  exact hr ▸ h.shift hb _ α.isTangle_strands

/-- The shift that moves nothing gives a tangle a step away. -/
theorem isAdmissibleStep_refl_map {b' : ι' → LevelBand F} {ρ : ι' → ℝ} (σ : ι → LevelShift)
    (hσ : ∀ e x, (σ e).toFun x = x) (α : StatedTangle F)
    (h : IsAdmissible b' ρ α.strands) :
    StatedTangle.IsAdmissibleStep b' ρ α (α.map (bandsDiffeomorph hb σ)) :=
  StatedTangle.isAdmissibleStep_of_isRenumbering (a := Equiv.refl _) (a' := Equiv.refl _)
    (t := fun _ => false) (fun c s _ => by
      have he : thickMap (bandsDiffeomorph hb σ) = id := funext fun z => by
        refine Prod.ext ?_ rfl
        show bandsMap b (fun e => (σ e).toFun) z.1 = z.1
        by_cases hz : ∃ e, z.1 ∈ (b e).range
        · obtain ⟨e, q, hq⟩ := hz
          rw [← hq, bandsMap_toFun hb, hσ]
        · exact bandsMap_of_notMem _ (not_exists.1 hz)
      refine (α.strands_map _ _ _).trans ?_
      rw [framedMap, he, tangentMap_id]
      cases c <;> rfl)
    (fun i e => congrArg (fun b => α.state (i, b)) (Bool.false_xor e)) h

/-- A tangle is isotopic to its image under shifts of the levels. -/
theorem isIsotopic_map (σ : ι → LevelShift) (α : StatedTangle F) :
    α.IsIsotopic (α.map (bandsDiffeomorph hb σ)) :=
  .trans _ _ _ (.rel _ _ (isAdmissibleStep_refl_map hb (b' := Empty.elim) (ρ := Empty.elim)
      (fun _ => LevelShift.refl) (fun _ _ => rfl) α fun e => e.elim).isotopyStep)
    (.rel _ _ (isAdmissibleStep_interpolate hb (b' := Empty.elim) (ρ := Empty.elim)
      (fun _ => LevelShift.refl) σ α fun _ _ e => e.elim).isotopyStep)

end Canon.Skein
