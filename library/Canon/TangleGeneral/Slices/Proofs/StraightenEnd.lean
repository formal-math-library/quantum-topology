import Canon.TangleGeneral.Slices.Proofs.StraightenFamily
import Canon.TangleGeneral.Slices.Proofs.ToRegular

/-!
# The end of straightening

A framed family without critical points of the last time, pulled back along a change of that time
of rate zero onto the interval of the framed point, is the product of its level at the offset,
labelled by the straightened paths, with that interval.

## Main results

* `TangleGeneral.Slices.timeChangeTang_eq_susp`: the pullback at rate zero.
* `TangleGeneral.Slices.straightStage_one`: the last stage is the product with the middle level.
-/

open Set ContinuousLinearMap HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Slices

variable {r e n l : ℕ}

/-- At rate zero the change of the last time forgets that time and puts the offset in its place. -/
theorem fibreTimeChange_zero {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) :
    fibreTimeChange r d 0 c v = inclTime r d (dropTime v) + c • lastVec r d := by
  ext i
  rcases i with i | j
  · simp [fibreTimeChange, lastShrinkMap_apply, lastVec, inclTime, dropTime]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [fibreTimeChange, lastShrinkMap_apply, lastVec, inclTime]
    · simp [fibreTimeChange, lastShrinkMap_apply, lastVec, inclTime, dropTime,
        Fin.castSucc_ne_last]

/-- **The pullback at rate zero is the product with the level at the offset.** -/
theorem timeChangeTang_eq_susp {k : Fin (e + n + 1) → ℕ} (σ : TangSimplex r e (n + 1) k l)
    (hσ : IsRegular σ.toPBordSimplex) (ρ : ExtSimplex l → unitInterval) (C : ExtSimplex l → ℝ)
    (J : ∀ i, IntSimplex (k i) l)
    (h : IsTimeChangeInto (d := e + n) (fun s => (ρ s : ℝ)) C σ.I J) (hρ : ∀ s, ρ s = 0)
    {P : Type} [TopologicalSpace P]
    {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (γ : C(P × unitInterval,
      RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1))))))
    (h₀ : ∀ z, γ (z, 0) = includePlane (inclTime r (e + n)) (a z))
    (h₁ : ∀ z, (γ (z, 1)).toSubmodule = basePlane r e (n + 1))
    (τ : Labels.LabelledSimplex a (fun i => k i.castSucc) l)
    (hI : ∀ i : Fin (e + n), J i.castSucc = τ.I i)
    (hM : ∀ x : Total r (e + n) l, x ∈ τ.M ↔
      ((x.1, Fin.snoc x.2.1 (C x.2.2), x.2.2) : Total r (e + n + 1) l) ∈ σ.M)
    (hlabel : ∀ (q : Labels.points τ.M)
      (hq : inclTime r (e + n) q.1.1 + C q.1.2 • lastVec r (e + n) ∈ fibre σ.M q.1.2)
      (t : unitInterval), γ (τ.label q, t) = straightPath (lastVec r (e + n))
        (basePoint r e (n + 1)) ((1, regularPaths σ hσ ⟨(_, q.1.2), hq⟩), t)) :
    timeChangeTang σ hσ ρ C J h =
      suspLabelledSimplex γ h₀ h₁ τ (J (Fin.last (e + n))) := by
  have hJ : J = IntSimplex.snocFamily τ.I (J (Fin.last (e + n))) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [hI]
  have hx : ∀ x : Total r (e + n + 1) l, Total.timeChange (fun s => (ρ s : ℝ)) C x =
      (x.1, Fin.snoc x.initBox.2.1 (C x.2.2), x.2.2) := fun x => by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [Total.timeChange, hρ]
    · simp [Total.timeChange, hρ, Total.initBox, Fin.castSucc_ne_last]
  refine TangSimplex.ext_framing (PBordSimplex.ext hJ (Set.ext fun x => ?_))
    fun s v hv hv' t => ?_
  · change Total.timeChange _ C x ∈ σ.M ∧ x.2 ∈ boxFamily J ↔
      x.initBox ∈ τ.M ∧ x.2 ∈ boxFamily (IntSimplex.snocFamily τ.I (J (Fin.last (e + n))))
    rw [hM, hx, ← hJ]
    rfl
  · have hv₁ : fibreTimeChange r (e + n) (ρ s) (C s) v ∈ fibre σ.M s :=
      ((fibre_timeChangeSimplex σ hσ ρ C J h s).subset hv).1
    have hp : fibreTimeChange r (e + n) (ρ s) (C s) v =
        inclTime r (e + n) (adjoint (inclTime r (e + n)).toContinuousLinearMap v) +
          C s • lastVec r (e + n) := by
      rw [hρ, adjoint_inclTime]
      exact fibreTimeChange_zero _ v
    rw [timeChangeTang_framing σ hσ ρ C J h s v hv hv₁]
    refine (congrArg (fun u => straightPath _ _ ((u, regularPaths σ hσ ⟨(_, s), hv₁⟩), t))
      (show unitInterval.symm (ρ s) = 1 by rw [hρ s, unitInterval.symm_zero])).trans ?_
    refine ((hlabel (dropPoint τ _ ⟨(v, s), hv'⟩) (hp ▸ hv₁) t).trans ?_).symm
    refine congrArg (fun z => straightPath _ _ ((1, regularPaths σ hσ z), t)) (Subtype.ext ?_)
    exact Prod.ext hp.symm rfl

/-- **The last stage of straightening is the product with the middle level**, labelled by the
straightened paths. -/
theorem straightStage_one {k : Fin (e + n + 1) → ℕ} (σ : TangSimplex r e (n + 1) k l)
    (hσ : IsRegular σ.toPBordSimplex)
    (τ : Labels.LabelledSimplex (labelPlane r e n) (fun i => k i.castSucc) l)
    (hI : ∀ i : Fin (e + n), τ.I i = σ.I i.castSucc)
    (hM : ∀ x : Total r (e + n) l, x ∈ τ.M ↔
      ((x.1, Fin.snoc x.2.1 (spanMiddle (σ.I (lastBox (e + n))) x.2.2), x.2.2) :
        Total r (e + n + 1) l) ∈ σ.M)
    (hlabel : ∀ (q : Labels.points τ.M)
      (hq : inclTime r (e + n) q.1.1 +
        spanMiddle (σ.I (lastBox (e + n))) q.1.2 • lastVec r (e + n) ∈ fibre σ.M q.1.2)
      (t : unitInterval), (τ.label q).1.2 t = straightPath (lastVec r (e + n))
        (basePoint r e (n + 1)) ((1, regularPaths σ hσ ⟨(_, q.1.2), hq⟩), t)) :
    straightStage σ hσ (fun _ => 1) =
      suspLabelledSimplex (labelPath (inclTime r (e + n)) (basePoint r e (n + 1))) labelPath_start
        labelPath_end τ (pointTime _ l) := by
  have hC : stageOffset (σ.I (lastBox (e + n))) (fun _ => 1) =
      spanMiddle (σ.I (lastBox (e + n))) := funext (stageOffset_one _)
  refine (timeChangeTang_eq_susp σ hσ _ _ _ (isTimeChangeInto_stage σ.I _) (stageFactor_one σ.I)
    (labelPath (inclTime r (e + n)) (basePoint r e (n + 1))) labelPath_start labelPath_end τ
    (fun i => ?_) (by simpa [hC] using hM) ?_).trans ?_
  · rw [stageIntervals_one, Function.update_of_ne (Fin.castSucc_ne_last i), hI]
  · rw [hC]
    exact hlabel
  · rw [stageIntervals_one, Function.update_self]

end TangleGeneral.Slices
