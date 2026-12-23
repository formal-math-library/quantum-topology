import Canon.TangleGeneral.Generation.Proofs.Arc.Segment
import Canon.TangleGeneral.Slices.Proofs.Slice

/-!
# Framings which wait

The framing paths of a family of framed tangles may wait at the normal planes for a share of the
time depending on the parameter: this changes no bordism and commutes with the structure maps.  A
product framed by the paths of its labels becomes, after waiting for half of the time, the product
with the waiting labels.

## Main definitions

* `TangleGeneral.Slices.waitFraming`: the family with waiting framing paths.

## Main results

* `TangleGeneral.Slices.waitFraming_suspLabelledSimplex`: waiting products.
* `TangleGeneral.Slices.timeChangeTang_reindex`: changes of the last time commute with selecting
  intervals.
-/

open ContinuousLinearMap HigherBord HigherTangle Set
open TangleGeneral.Generation (waitTime continuous_waitTime waitTime_zero waitTime_one
  waitTime_of_zero)

noncomputable section

namespace TangleGeneral.Slices

variable {r e n l m : ℕ}

section Wait

variable {k k' : Fin (e + n) → ℕ} (σ : TangSimplex r e n k l) (v : C(ExtSimplex l, unitInterval))

/-- **A family whose framing paths wait** for shares of the time given over the parameters. -/
def waitFraming : TangSimplex r e n k l where
  toPBordSimplex := σ.toPBordSimplex
  framing s := Framing.ofEuclidean (σ.framing s).exists_isLocalEquation
    (fun x t => (σ.framing s).toFun x (waitTime (v s) t))
    ((σ.framing s).continuous_toFun.comp (continuous_fst.prodMk (continuous_waitTime.comp
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))))
    (fun x => by
      rw [Icc.coe_zero, waitTime_zero (v s).2.1]
      exact (σ.framing s).map_zero_eq x)
    fun x => by
      rw [Icc.coe_one, waitTime_one]
      exact (σ.framing s).map_one x
  continuous_framing := σ.continuous_framing.comp (continuous_fst.prodMk
    (continuous_waitTime.comp (((continuous_subtype_val.comp v.continuous).comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))))

/-- Without waiting nothing changes. -/
theorem waitFraming_zero : waitFraming σ (ContinuousMap.const _ 0) = σ :=
  TangSimplex.ext_framing rfl fun s x hx _ t =>
    congrArg ((σ.framing s).toFun ⟨x, hx⟩) (waitTime_of_zero t)

/-- Waiting commutes with maps of parameters. -/
theorem waitFraming_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (waitFraming σ v).spatial f =
      waitFraming (σ.spatial f) (v.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) :=
  TangSimplex.ext_framing rfl fun _ _ _ _ _ => rfl

/-- Waiting commutes with selecting intervals. -/
theorem waitFraming_reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (waitFraming σ v).reindex g = waitFraming (σ.reindex g) v :=
  TangSimplex.ext_framing rfl fun _ _ _ _ _ => rfl

end Wait

section Regular

variable {k k' : Fin (e + n + 1) → ℕ} (σ : TangSimplex r e (n + 1) k l)

/-- Waiting keeps the absence of critical points of the last time. -/
theorem isRegular_waitFraming (hσ : IsRegular σ.toPBordSimplex)
    (v : C(ExtSimplex l, unitInterval)) :
    IsRegular (waitFraming (e := e) (n := n + 1) σ v).toPBordSimplex :=
  hσ

/-- A path waiting for half of the time is the path of the waiting label. -/
theorem labelPath_waitLabel (z : SlicedLabel r e n) (t : unitInterval) :
    labelPath (inclTime r (e + n)) (basePoint r e (n + 1))
        (delayLabel _ _ (0, z), t) =
      labelPath (inclTime r (e + n)) (basePoint r e (n + 1))
        (z, waitTime (1 : unitInterval) t) := by
  change prependTrack (labelPath _ _) (waitTrack _ _) (waitTrack_one _ _)
      ((unitInterval.symm 0, z), t) = _
  rw [unitInterval.symm_zero]
  change (if _ then _ else _) = _
  simp only [Icc.coe_one]
  split_ifs with ht
  · refine congrArg (fun u => labelPath _ _ (z, u)) (Eq.symm ?_)
    exact Generation.waitTime_one_of_le (by linarith)
  · refine congrArg (fun u => labelPath _ _ (z, u)) ?_
    simp only [waitTime]
    congr 1
    ring

/-- **A waiting product is the product with the waiting labels.** -/
theorem waitFraming_suspLabelledSimplex
    (τ : Labels.LabelledSimplex (labelPlane r e n) (fun i => k i.castSucc) l)
    (J : IntSimplex (k (Fin.last (e + n))) l) :
    waitFraming (e := e) (n := n + 1)
        (suspLabelledSimplex (labelPath (inclTime r (e + n)) (basePoint r e (n + 1)))
          labelPath_start labelPath_end τ J) (ContinuousMap.const _ 1) =
      suspLabelledSimplex (labelPath (inclTime r (e + n)) (basePoint r e (n + 1)))
        labelPath_start labelPath_end
        (Labels.LabelledSimplex.move ((delayLabel _ _).comp
          (ContinuousMap.prodMk (ContinuousMap.const _ 0) ContinuousMap.snd))
          (fun _ _ => rfl) (ContinuousMap.const _ (0 : unitInterval)) τ) J :=
  TangSimplex.ext_framing rfl fun _ _ _ _ t => (labelPath_waitLabel _ t).symm

variable (hσ : IsRegular σ.toPBordSimplex) (ρ : ExtSimplex l → unitInterval) (C : ExtSimplex l → ℝ)
  (J : ∀ i, IntSimplex (k i) l) (h : IsTimeChangeInto (d := e + n) (fun s => (ρ s : ℝ)) C σ.I J)

/-- **Changes of the last time commute with selecting intervals.** -/
theorem timeChangeTang_reindex (g : ∀ i : Fin (e + n + 1), Fin (k' i + 1) →o Fin (k i + 1))
    (h' : IsTimeChangeInto (d := e + n) (fun s => (ρ s : ℝ)) C
      (TangSimplex.reindex (e := e) (n := n + 1) g σ).I fun i => (J i).reindex (g i)) :
    TangSimplex.reindex (e := e) (n := n + 1) g (timeChangeTang σ hσ ρ C J h) =
      timeChangeTang (TangSimplex.reindex (e := e) (n := n + 1) g σ) (hσ.reindex g) ρ C
        (fun i => (J i).reindex (g i)) h' := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext fun x => ?_))
    fun _ _ _ _ _ => rfl
  change (Total.timeChange _ C x ∈ σ.M ∧ x.2 ∈ boxFamily J) ∧
      x.2 ∈ boxFamily (fun i => (J i).reindex (g i)) ↔
    (Total.timeChange _ C x ∈ σ.M ∧ (Total.timeChange _ C x).2 ∈ boxFamily _) ∧
      x.2 ∈ boxFamily (fun i => (J i).reindex (g i))
  exact ⟨fun hx => ⟨⟨hx.1.1, h'.mem_boxFamily hx.2⟩, hx.2⟩,
    fun hx => ⟨⟨hx.1.1, boxFamily_reindex_subset J g hx.2⟩, hx.2⟩⟩

/-- A change of the last time of an empty family is empty. -/
theorem timeChangeTang_M_eq_empty (hM : σ.M = ∅) : (timeChangeTang σ hσ ρ C J h).M = ∅ := by
  change Total.timeChange _ C ⁻¹' σ.M ∩ _ = ∅
  rw [hM, preimage_empty, empty_inter]

end Regular

end TangleGeneral.Slices
