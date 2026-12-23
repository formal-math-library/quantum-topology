import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.TangleGeneral.Continuous.Proofs.Marked.Member
import Canon.TangleGeneral.Continuous.Proofs.SubmanifoldSubspace
import Canon.TangleGeneral.Smoothing.Proofs.GoodPoint

/-!
# The condition of framed heights on marked members

Framed height is a condition on marked points of members of tangles of curves: it only depends on
the member near the point and is kept by increasing affine changes of time that divide the
covector by the scales.  In continuous families of members without heights it is open.

## Main definitions

* `TangleGeneral.Continuous.framedCondition k`: the condition.

## Main results

* `TangleGeneral.Continuous.isOpen_setOf_framedCondition`: it is open in continuous families.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Generation (IsFramedAt heightData heightDeriv framedHeightData)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Continuous

variable {k : ℕ}

/-- Increasing affine changes of the times keep framed data when the covector is divided by the
scales. -/
theorem heightData_mem_of_affine {a b : Fin (k + 1) → ℝ} (ha : ∀ i, 0 < a i)
    {c : ℝ → Fin (k + 1) → ℝ} (hc : ContDiffAt ℝ ∞ c 0) {w : Fin (k + 1) → ℝ}
    (h : heightData c w ∈ framedHeightData) :
    heightData (fun t i ↦ a i * c t i + b i) (w / a) ∈ framedHeightData := by
  have hj : ∀ j, 0 < j → heightDeriv (fun t i ↦ a i * c t i + b i) j =
      a (Fin.last k) * heightDeriv c j := fun j hj ↦ by
    simp only [heightDeriv]
    rw [show (fun t ↦ a (Fin.last k) * c t (Fin.last k) + b (Fin.last k)) =
        fun t ↦ b (Fin.last k) + a (Fin.last k) * c t (Fin.last k) from funext fun t ↦ add_comm _ _,
      iteratedDeriv_const_add hj, iteratedDeriv_const_mul_field]
  have hd : deriv (fun t i ↦ a i * c t i + b i) 0 = fun i ↦ a i * deriv c 0 i :=
    (hasDerivAt_pi.2 fun i ↦ (((hasDerivAt_pi.1
      (hc.differentiableAt (by simp)).hasDerivAt i).const_mul (a i)).add_const (b i))).deriv
  have hw : (w / a) ⬝ᵥ deriv (fun t i ↦ a i * c t i + b i) 0 = w ⬝ᵥ deriv c 0 := by
    rw [hd]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have := (ha i).ne'
      simp only [Pi.div_apply]
      field_simp
  change ((_, _, _, _) : ℝ × ℝ × ℝ × ℝ) ∈ framedHeightData
  rw [hj 1 one_pos, hj 2 two_pos, hj 3 three_pos, hw]
  have hA := ha (Fin.last k)
  rcases h with h | h | ⟨h, h'⟩ | h
  · exact Or.inl (mul_ne_zero hA.ne' h)
  · exact Or.inr (Or.inl (mul_pos hA h))
  · exact Or.inr (Or.inr (Or.inl ⟨mul_neg_of_pos_of_neg hA h, h'⟩))
  · exact Or.inr (Or.inr (Or.inr (lt_of_lt_of_eq (mul_pos hA h) (mul_assoc _ _ _).symm)))

/-- **Framed height as a condition on marked points:** the member has framed height at the point
for the covector.  Changes of scales divide covectors by the scales. -/
def framedCondition (k : ℕ) : MarkCondition k 1 (Fin (k + 1) → ℝ) where
  Good U e w := IsFramedAt {y | ((e.1, y) : Canon.Bordism.Ambient (k + 1)) ∈ U} e.2 w
  scale a w := w / a
  good_congr {U U' e w} hU h := h.congr_nhds <| by
    have hcont : Continuous fun y : Fin (k + 1) → ℝ ↦
        ((e.1, y) : Canon.Bordism.Ambient (k + 1)) := by fun_prop
    exact (hcont.tendsto e.2 |>.eventually hU).mono fun y hy ↦ hy.2
  scale_one w := div_one w
  continuous_scale ha ha' hv := continuous_pi fun i ↦
    ((continuous_apply i).comp hv).div ((continuous_apply i).comp ha) fun q ↦ ha' q i
  good_affine {U e w} a b ha h := fun c hc h0 hd hA ↦ by
    let c' : ℝ → Fin (k + 1) → ℝ := fun t i ↦ (c t i - b i) / a i
    have hc' : ContDiffAt ℝ ∞ c' 0 := contDiffAt_pi.2 fun i ↦
      ((contDiffAt_pi.1 hc i).sub contDiffAt_const).div_const _
    have hcc' : c = fun t i ↦ a i * c' t i + b i := funext fun t ↦ funext fun i ↦ by
      simp only [c']
      field_simp [(ha i).ne']
      ring
    have h0' : c' 0 = e.2 := funext fun i ↦ by
      have hi : c 0 i = a i * e.2 i + b i := congrFun h0 i
      simp only [c', hi, add_sub_cancel_right]
      field_simp [(ha i).ne']
    have hd' : deriv c' 0 ≠ 0 := fun h' ↦ hd <| by
      rw [hcc', (hasDerivAt_pi.2 fun i ↦ (((hasDerivAt_pi.1
        (hc'.differentiableAt (by simp)).hasDerivAt i).const_mul (a i)).add_const (b i))).deriv, h']
      exact funext fun i ↦ mul_zero _
    have hA' : ∀ᶠ t in 𝓝 0, c' t ∈ {y | ((e.1, y) : Canon.Bordism.Ambient (k + 1)) ∈ U} :=
      hA.mono fun t ⟨z, hz, hzc⟩ ↦ by
        have h1 : z.1 = e.1 := (congrArg Prod.fst hzc :)
        have h2 : z.2 = c' t := funext fun i ↦ by
          have hi : a i * z.2 i + b i = c t i := (congrFun (congrArg Prod.snd hzc) i :)
          simp only [c', ← hi, add_sub_cancel_right]
          field_simp [(ha i).ne']
        change (e.1, c' t) ∈ U
        rw [← h1, ← h2]
        exact hz
    rw [hcc']
    exact heightData_mem_of_affine ha hc' (h c' hc' h0' hd' hA')

/-- **Framed height is open in continuous families** of curves without heights, over every space
of parameters. -/
theorem isOpen_setOf_framedCondition (P : Type) [TopologicalSpace P]
    (S : Set (((Fin 0 → ℝ) × (Fin (k + 1) → ℝ)) × P)) (hS : IsFibrewiseSubmanifold 1 S)
    (u : S → Fin (k + 1) → ℝ) (hu : Continuous u) :
    IsOpen {p : S | (framedCondition k).Good (inclLinear (k + 1) 0 '' {e | (e, p.1.2) ∈ S})
      (inclLinear (k + 1) 0 p.1.1) (u p)} := by
  let S' : Set ((Fin (k + 1) → ℝ) × P) := {q | (((0 : Fin 0 → ℝ), q.1), q.2) ∈ S}
  have hι : Prod.map (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) (Fin (k + 1) → ℝ)) (id : P → P) '' S' =
      S := by
    refine Subset.antisymm (by rintro - ⟨q, hq, rfl⟩; exact hq) fun p hp ↦ ?_
    have h0 : p.1.1 = 0 := Subsingleton.elim _ _
    exact ⟨(p.1.2, p.2), show ((0, p.1.2), p.2) ∈ S by rw [← h0]; exact hp,
      Prod.ext (Prod.ext h0.symm rfl) rfl⟩
  have hS' : IsFibrewiseSubmanifold 1 S' :=
    isFibrewiseSubmanifold_of_image _ (ContinuousLinearMap.snd ℝ _ _) (fun _ ↦ rfl)
      (hι.symm ▸ hS)
  let j : S → S' := fun p ↦ ⟨(p.1.1.2, p.1.2),
    show (((0 : Fin 0 → ℝ), p.1.1.2), p.1.2) ∈ S by
      rw [Subsingleton.elim (0 : Fin 0 → ℝ) p.1.1.1]; exact p.2⟩
  let i : S' → S := fun q ↦ ⟨((0, q.1.1), q.1.2), q.2⟩
  have hji : ∀ p, i (j p) = p := fun p ↦
    Subtype.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl)
  have hfib : ∀ p : S, {y : Fin (k + 1) → ℝ | (((inclLinear (k + 1) 0 p.1.1).1, y) :
      Canon.Bordism.Ambient (k + 1)) ∈ inclLinear (k + 1) 0 '' {e | (e, p.1.2) ∈ S}} =
      {y | (y, (j p).1.2) ∈ S'} := fun p ↦ Set.ext fun y ↦ by
    refine ⟨fun ⟨e, he, hey⟩ ↦ ?_, fun hy ↦ ⟨((0 : Fin 0 → ℝ), y), hy, ?_⟩⟩
    · have h1 : e.2 = y := congrArg Prod.snd hey
      change (((0 : Fin 0 → ℝ), y), p.1.2) ∈ S
      rw [← h1, Subsingleton.elim (0 : Fin 0 → ℝ) e.1]
      exact he
    · exact Prod.ext (congrArg (fun f ↦ (inclLinear (k + 1) 0 (f, y)).1)
        (Subsingleton.elim (0 : Fin 0 → ℝ) p.1.1.1)) rfl
  have h := (TangleGeneral.Generation.isOpen_setOf_isFramedAt hS' (w := u ∘ i)
    (hu.comp (((continuous_const.prodMk (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _))).preimage
    (f := j) (((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  convert h using 1
  ext p
  change IsFramedAt _ _ _ ↔ IsFramedAt _ _ (u (i (j p)))
  rw [hfib, hji]
  rfl

end TangleGeneral.Continuous
