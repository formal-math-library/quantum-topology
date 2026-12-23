import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Generation.Proofs.Parameters

/-!
# The sign of a mark at an allowed maximum

The pairing of the mark with the oriented unit tangent of a framed curve is continuous in the
point and the parameter and commutes with pullbacks and selections of intervals. At a marked
maximum it does not vanish, so chosen maxima read continuously a turn with a sign, the sign being
positive when the mark is positive on the direction in which the turn starts.

## Main definitions

* `TangleGeneral.Generation.markPairing`: the pairing of the mark with the oriented tangent.
* `TangleGeneral.Generation.markSign`: its sign along chosen points where it does not vanish.

## Main results

* `TangleGeneral.Generation.IsMaximum.markPairing_ne_zero`: it does not vanish at a maximum.
-/

open Metric HigherBord HigherTangle
open scoped Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk kk' : Fin (k + 1) → ℕ} (σ : MarkedSimplex kk l)

/-- The mark paired with the oriented unit tangent at a point. -/
def markPairing : C(MemberPoint σ.toTangSimplex, ℝ) :=
  ⟨fun q ↦ σ.mark q ⬝ᵥ fun i ↦
      (tangentLift σ.toTangSimplex (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i),
    σ.mark.continuous.dotProduct (continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ _).comp
      (continuous_subtype_val.comp ((tangentLift σ.toTangSimplex).continuous.comp
        (continuous_id.prodMk continuous_const))))⟩

/-- The pairings of a pullback are those of the family. -/
theorem markPairing_spatial (f : Fin m.succ → Fin l.succ)
    (q : MemberPoint (σ.spatial f).toTangSimplex) :
    markPairing (σ.spatial f) q = markPairing σ (spatialPoint f q) :=
  congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1 ↦
    σ.mark (spatialPoint f q) ⬝ᵥ fun i ↦ (u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i))
      (tangentLift_spatial σ.toTangSimplex f q 0)

/-- The pairings in selected intervals are those of the family. -/
theorem markPairing_reindex (g : ∀ i : Fin (k + 1), Fin (kk' i).succ →o Fin (kk i).succ)
    (q : MemberPoint (σ.reindex g).toTangSimplex) :
    markPairing (σ.reindex g) q = markPairing σ (reindexPoint g q) :=
  congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1 ↦
    σ.mark (reindexPoint g q) ⬝ᵥ fun i ↦ (u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i))
      (tangentLift_reindex σ.toTangSimplex g q 0)

variable {σ}

/-- **At a marked maximum the pairing does not vanish.** -/
theorem IsMaximum.markPairing_ne_zero {x : Total 0 (k + 1) l} (hx : x ∈ σ.M)
    (h : IsMaximum σ.M x (σ.markAt hx)) :
    markPairing σ ⟨(euclid 0 (k + 1) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩ ≠ 0 := by
  obtain ⟨-, c, hc, -, hw⟩ := h
  set q : MemberPoint σ.toTangSimplex :=
    ⟨(euclid 0 (k + 1) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩
  have hv : euclid 0 (k + 1) (0, deriv c 0) ∈ tangentSpace (fibre σ.M q.1.2) q.1.1 :=
    (σ.toTangSimplex.tangentSpace_fibre_eq hx).ge ⟨_, hc.mem_verticalSpace, rfl⟩
  rw [tangentSpace_eq_span_tangentLift] at hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hv
  intro hzero
  refine hw ?_
  have hd : deriv c 0 = a • fun i ↦
      (tangentLift σ.toTangSimplex (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) :=
    funext fun i ↦
      (congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ v (Sum.inr i)) ha).symm
  rw [hd, dotProduct_smul]
  change a • markPairing σ q = 0
  rw [hzero, smul_zero]

/-- The sign of the pairing along chosen points where it does not vanish: true when positive. -/
def markSign (p : C(ExtSimplex l, MemberPoint σ.toTangSimplex))
    (h : ∀ s, markPairing σ (p s) ≠ 0) : C(ExtSimplex l, Bool) :=
  haveI : DecidablePred fun s ↦ 0 < markPairing σ (p s) := Classical.decPred _
  ⟨fun s ↦ decide (0 < markPairing σ (p s)), by
    have hc : Continuous fun s ↦ markPairing σ (p s) :=
      (markPairing σ).continuous.comp p.continuous
    refine (IsLocallyConstant.iff_isOpen_fiber.2 fun b ↦ ?_).continuous
    cases b
    · convert isOpen_lt hc (continuous_const (y := (0 : ℝ))) using 1
      ext s
      simpa using (h s).le_iff_lt
    · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hc using 1
      ext s
      simp⟩

/-- The sign is true exactly where the pairing is positive. -/
theorem markSign_eq_true_iff (p : C(ExtSimplex l, MemberPoint σ.toTangSimplex))
    (h : ∀ s, markPairing σ (p s) ≠ 0) (s : ExtSimplex l) :
    markSign p h s = true ↔ 0 < markPairing σ (p s) := by
  simp [markSign]

/-- Signs of chosen points with equal pairings agree. -/
theorem markSign_congr {σ' : MarkedSimplex kk' m} (p : C(ExtSimplex l, MemberPoint σ.toTangSimplex))
    (h : ∀ s, markPairing σ (p s) ≠ 0) (p' : C(ExtSimplex m, MemberPoint σ'.toTangSimplex))
    (h' : ∀ s, markPairing σ' (p' s) ≠ 0) {s : ExtSimplex l} {s' : ExtSimplex m}
    (he : markPairing σ' (p' s') = markPairing σ (p s)) : markSign p' h' s' = markSign p h s :=
  Bool.eq_iff_iff.2 <| by rw [markSign_eq_true_iff, markSign_eq_true_iff, he]

end TangleGeneral.Generation
