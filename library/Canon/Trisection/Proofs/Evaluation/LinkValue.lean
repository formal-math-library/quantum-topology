/-
The weighted value of a link in general position as a bead value.
-/
import Canon.Bridge.Proofs.Hennings.HeightTraced
import Canon.Bridge.Proofs.SpinModular.Link.WeightedValue
import Canon.Trisection.Proofs.Evaluation.GaussSweep
import Canon.Trisection.Proofs.Evaluation.ModuleTransfer
import Canon.Trisection.Proofs.Evaluation.SweepNumbered

/-!
# The weighted value of a link in general position

For a ribbon Hopf algebra with balanced element `1` and an antipode of order two, a link in
general position with the framing of the plane and weighted representations on its components has
as value the bead value of its passages at the double points.  A double point is positive where
the upper velocity followed by the lower one is anticlockwise.

## Main results

* `HandleCalculus.sum_count_passages`: every double point is passed once over and once under.
* `HandleCalculus.weightedValue_eq_gaussValue`: the value.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open scoped TensorProduct

namespace HandleCalculus

open Canon Canon.SlicedTangle Canon.BeadCalculus.Sweep Canon.Link.HeightEvents

universe u v

variable {M : Canon.Link} {N : Fin M.numComponents → ℕ} (E : M.HeightEvents N) {m : ℕ}
  {cr : Fin m → ℝ × ℝ}

/-- The events over a numbered double point are one passage over it and one under it. -/
theorem sum_count_passages (hK : M.IsHeightGeneric) (hinj : Function.Injective cr)
    (hcr : ∀ p, (∃ c, cr c = p) ↔ ∃ e, E.point e = p ∧ M.IsDoublePoint (e.1, E.time e))
    (c : Fin m) (o : Bool) :
    ∑ i, (curvePassages (E.picture cr) i).count (c, o) = 1 := by
  classical
  obtain ⟨e, he, hd⟩ := (hcr (cr c)).1 ⟨c, rfl⟩
  obtain ⟨e', hne, hpe⟩ := (E.isDoublePoint_iff e).1 hd
  have hkind : ∀ p, E.point p = cr c → (E.picture cr).kind p = some (c, E.over p) := by
    intro p hp
    show (if h : ∃ c, cr c = E.point p then some (h.choose, E.over p) else none) = _
    have hc : ∃ c', cr c' = E.point p := ⟨c, hp.symm⟩
    rw [dif_pos hc, hinj (hc.choose_spec.trans hp)]
  obtain ⟨-, hov⟩ := E.over_eq hK hne hpe
  set p₀ : Ev N := if E.over e = o then e else e' with hp₀
  have hiff : ∀ p, (E.picture cr).kind p = some (c, o) ↔ p = p₀ := by
    intro p
    constructor
    · intro hp
      obtain ⟨h1, h2⟩ := E.point_of_kind hp
      rcases E.eq_or_eq_of_point_eq hK hne hpe (h1.symm.trans he.symm) with rfl | rfl
      · simp [hp₀, h2]
      · have : E.over e ≠ o := fun h => by rw [hov, h] at h2; cases o <;> simp at h2
        simp [hp₀, this]
    · rintro rfl
      by_cases h : E.over e = o
      · rw [hp₀, if_pos h, hkind e he, h]
      · rw [hp₀, if_neg h, hkind e' (hpe.trans he), hov]
        cases h' : E.over e <;> cases o <;> simp_all
  have hfe : ∀ i, (curvePassages (E.picture cr) i).count (c, o) =
      if i = p₀.1 then 1 else 0 := fun i => by
    rw [curvePassages, List.count_eq_countP, List.countP_filterMap]
    have hcongr : ∀ q ∈ List.finRange (N i),
        (Option.map (fun x => decide (x = (c, o))) ((E.picture cr).kind ⟨i, q⟩)).getD false =
          true ↔ decide ((⟨i, q⟩ : Ev N) = p₀) = true := fun q _ => by
      rw [decide_eq_true_iff, ← hiff]
      cases (E.picture cr).kind ⟨i, q⟩ <;> simp
    refine (List.countP_congr fun q hq => ?_).trans ?_ (b := (List.finRange (N i)).countP
      fun q => decide ((⟨i, q⟩ : Ev N) = p₀))
    · rw [decide_eq_true_iff, ← hiff]
      cases (E.picture cr).kind ⟨i, q⟩ <;> simp
    · obtain ⟨i₀, q₀⟩ := p₀
      by_cases hi : i = i₀
      · subst hi
        rw [if_pos rfl]
        refine Eq.trans (List.countP_congr (q := fun q => decide (q = q₀)) fun q _ => by simp) ?_
        exact (List.count_eq_countP).symm.trans
          (List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange q₀))
      · rw [if_neg hi, List.countP_eq_zero]
        simp [hi]
  rw [Finset.sum_congr rfl fun i _ => hfe i]
  simp

/-- At a double point the crossing that a sweep sees is positive exactly if the velocity of the
upper branch followed by that of the lower one is anticlockwise. -/
theorem leftOver_beq_eq (hK : M.IsHeightGeneric) {p q : Ev N} {c : Fin m}
    (hp : (E.picture cr).kind p = some (c, true)) (hq : (E.picture cr).kind q = some (c, false)) :
    ((E.picture cr).leftOver c == ((E.picture cr).up p == (E.picture cr).up q)) =
      decide (0 < Canon.Link.planeCross (deriv (M.shadow p.1) (E.time p))
        (deriv (M.shadow q.1) (E.time q))) := by
  obtain ⟨hcp, hop⟩ := E.point_of_kind hp
  obtain ⟨hcq, hoq⟩ := E.point_of_kind hq
  have hne : q ≠ p := fun e => by
    rw [e, hp] at hq
    simp at hq
  have hqp : E.point q = E.point p := hcq.symm.trans hcp
  rw [picture_up]
  rcases lt_or_gt_of_ne (E.slope_ne hK hne hqp) with hlt | hlt
  · rw [E.leftOver_eq hK hcp hne hqp hlt, ← hop]
    have ht := E.turnsLeft_of_slope_lt hK hne hqp hlt p.1 (E.time p) q.1 (E.time q) rfl rfl
    by_cases hpq : E.up p = E.up q
    · rw [if_pos hpq] at ht
      simp [hpq, ht]
    · rw [if_neg hpq] at ht
      rw [decide_eq_false ht.le.not_gt]
      simp [hpq]
  · rw [E.leftOver_eq hK hcq hne.symm hqp.symm hlt, ← hoq]
    have ht := E.turnsLeft_of_slope_lt hK hne.symm hqp.symm hlt q.1 (E.time q) p.1 (E.time p)
      rfl rfl
    have hswap :
        Canon.Link.planeCross (deriv (M.shadow p.1) (E.time p))
            (deriv (M.shadow q.1) (E.time q)) =
          -Canon.Link.planeCross (deriv (M.shadow q.1) (E.time q))
            (deriv (M.shadow p.1) (E.time p)) := by
      simp only [Canon.Link.planeCross]
      ring
    by_cases hpq : E.up p = E.up q
    · rw [if_pos hpq.symm] at ht
      rw [decide_eq_false (by rw [hswap]; linarith)]
      simp [hpq]
    · rw [if_neg (Ne.symm hpq)] at ht
      rw [decide_eq_true (by rw [hswap]; linarith)]
      simp [hpq]

/-- The scalar of an endomorphism of the trivial representation is its value at `1`. -/
theorem endScalar_fdRep_unit {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A]
    [Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k A))]
    (f : 𝟙_ (Hopf.FDRep k A) ⟶ 𝟙_ (Hopf.FDRep k A)) :
    Canon.endScalar k f = (f.1 : k →ₗ[k] k) (1 : k) := by
  conv_rhs => rw [← Canon.endScalar_smul_id (k := k) f, Hopf.FDRep.smul_val]
  exact (mul_one _).symm

/-- The value of a link in general position with weighted representations on its components is
the bead value of its passages, the forms being the weighted characters. -/
theorem weightedValue_eq_gaussValue {k : Type u} [Field k] {A : Type v} [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} {v₀ : A} (hv : Hopf.IsRibbonElement k R v₀)
    (hθ : letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
      TensorCat.IsRibbon (Hopf.FDRep.ribbonCategory hv).1.2)
    (hb : Canon.balancedElement hv.toOther = 1)
    (hS : ∀ x : A, HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x)
    [Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k A))]
    {J : Type*} [Fintype J] (ρ : J → A × A) (hρ : ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 = R)
    (hK : M.IsHeightGeneric) (hinj : Function.Injective cr)
    (hcr : ∀ p, (∃ c, cr c = p) ↔ ∃ e, E.point e = p ∧ M.IsDoublePoint (e.1, E.time e))
    (hN : ∀ i, 0 < N i) (ε : Fin m → Bool)
    (hε : ∀ p q c, (E.picture cr).kind p = some (c, true) →
      (E.picture cr).kind q = some (c, false) →
      ε c = decide (0 < Canon.Link.planeCross (deriv (M.shadow p.1) (E.time p))
        (deriv (M.shadow q.1) (E.time q))))
    {ι : Type*} [Fintype ι] (col : ι → Hopf.FDRep k A) (w : Fin M.numComponents → ι → k) :
    (letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory _ hθ
    RibbonValue.weightedValue k (M.blackboard hK.isGeneric.immersed) col w) =
      gaussValue ρ ε (curvePassages (E.picture cr)) fun i =>
        ∑ a, w i a • (LinearMap.trace k (col a).V ∘ₗ (col a).ρ.toLinearMap) := by
  let : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
  let := TensorCat.toOtherRibbonCategory _ hθ
  classical
  obtain ⟨ws, h⟩ := E.exists_steps hK hinj hcr
  refine (RibbonValue.weightedValue_eq_sum_eval (M.blackboard hK.isGeneric.immersed)
    (isNumberedDiagram_of_steps E hK hinj hcr hN h) col w).trans ?_
  rw [gaussValue_sum_weights]
  refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
  refine (endScalar_fdRep_unit _).trans
    ((evalPath_apply_one_eq_module hv hθ (col ∘ f) h.isPath).trans ?_)
  exact evalPath_sweep_eq_gaussValue hv.toOther hb hS h hN (sum_count_passages E hK hinj hcr) ε
    (fun p q c hp hq => (hε p q c hp hq).trans (leftOver_beq_eq E hK hp hq).symm) ρ hρ
    (fun i => (Hopf.FDRep.toModule k A).obj (col (f i)))

end HandleCalculus

end
