import Canon.TangleGeneral.Higher.Proofs.Birth.AlongEnd
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FramePath
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StartWalls

/-!
# The start of a straight move between walls

Where a straight move starts at the end of a contraction along the axis, its first member has the
axis tangent at the centre, the profile of the chart over the span and the form across there: the
cross terms of the height vanish and the form does not degenerate.  So the margins of the
contraction at scale `0` are the bounds of walls: the start is between walls over the intervals of
the contraction, with the sides of the point over the centre.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_startChart`: **the first member in a chart.**
* `TangleGeneral.Higher.IsStraightFrame.centre_avoid`: the point over the centre.
* `TangleGeneral.Higher.IsStraightFrame.exists_isWalled_start`: **it is between walls.**
-/

open Matrix Set Filter Function HigherBord
open CobordismGeneral.Generation (axisCross_single axisCross_eq_self)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The bounds of steep margins are not negative**, as the zero vector has them. -/
theorem IsAlongSteep.bound_nonneg {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
    {J : ∀ b, IntSimplex (K b) l} {s : ExtSimplex l} {c : ℝ}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {W ρ : ℝ} {B : Fin (k + n) → ℝ}
    (hb : IsAlongSteep p J s c dom φ G W ρ B)
    (hc : c ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
    {r : Fin (k + n)} (hr : r.castSucc < axisDir k n) : 0 ≤ B r := by
  have hW : |axisForm p G (c, pointParam) 0 0| ≤ W := by
    obtain ⟨w₁, w₂⟩ := hb.window _ hc
    have h₁ := (J (Fin.last (k + n))).lt 0 s
    have h₂ := (J (Fin.last (k + n))).b_mono 0 (Fin.last _) (Fin.zero_le _) s
    simp only [map_zero, abs_zero]
    linarith
  have hr' : (r : ℕ) + 1 < k + n := by
    have := Fin.lt_def.1 hr
    simp [axisDir] at this
    omega
  by_cases hu : (r : ℕ) < k ∨ (r : ℕ) + ((p : ℕ) + 1) < k + n
  · refine le_trans (abs_nonneg _) (hb.unread _ hc 0 rfl hW (fun a ha ha' ↦ ?_) r hr hu)
    simp only [Pi.zero_apply, abs_zero]
    obtain ⟨n₁, n₂⟩ := hb.narrow _ hc 0 (left_mem_Icc.2 zero_le_one) a ha ha'
    have h₁ := (J (rowOf k p a ha).castSucc).lt 0 s
    have h₂ := (J (rowOf k p a ha).castSucc).b_mono 0 (Fin.last _) (Fin.zero_le _) s
    linarith
  push Not at hu
  obtain ⟨h₁, h₂⟩ := hu
  have ha : (⟨(r : ℕ) + (p + 1) - (k + n), by omega⟩ : Fin (n + 1)) < p :=
    Fin.lt_def.2 (by simp only []; omega)
  have := hb.rows _ hc 0 rfl hW (fun u _ ↦ by simp) _ ha (by simp only []; omega)
  rw [show rowOf k p _ ha = r from Fin.ext (by simp only [rowOf]; omega)] at this
  exact (abs_nonneg _).trans this

variable {k n i l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i) {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ b, IntSimplex (K' b) l}
  {ζ : (Fin (l + 1) → ℝ) → ℝ}
  (he : IsAlongEnd p σ ζ F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J) {s : ExtSimplex l}
  (hc : ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))

include h hax hn hR hp he hc

/-- **The first member in a chart of the member**: the profile over the span, the point of the
centre, the velocity of the axis, the vectors across and the form on them. -/
theorem IsStraightFrame.exists_startChart :
    ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
      let E := fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam))) (Pi.single p (ζ s.1))
      (∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        (Pi.single p X, pointParam) ∈ D ∧
          F.profile (X, s.1) = G (Pi.single p X, pointParam)) ∧
      F.centre s.1 ax = ζ s.1 ∧ F.centre s.1 = axisCurve p ψ pointParam (ζ s.1) ∧
      F.unitSpeed ax 0 s.1 = deriv (axisCurve p ψ pointParam) (ζ s.1) ∧
      (∀ z, F.acrossMap ax 0 s.1 z = z ↔ ∃ v, v p = 0 ∧ E v = z) ∧
      ∀ v w, v p = 0 → w p = 0 →
        F.rawForm 0 s.1 (E v) (E w) = axisForm p G (ζ s.1, pointParam) v w := by
  obtain ⟨D, ψ, G, sg, g, hdom, hcs, hP, hh⟩ := he s
  have hax' : ax = (⟨k + n - 1, by omega⟩ : Fin (k + n)) := Fin.ext (by simp only []; omega)
  set E := fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam))) (Pi.single p (ζ s.1)) with hE
  set A := axisForm p G (ζ s.1, pointParam) with hA
  set e : Fin (n + 1) → ℝ := Pi.single p 1 with he₁
  have hc₀ := hdom _ hc
  have hEax : ∀ v, E v ax = v p := fun v ↦ by
    rw [hax']
    exact g.fderiv_horizontal_axisDir hn hc₀ v
  have hcax : F.centre s.1 ax = ζ s.1 := by
    rw [hcs, hax']
    exact (g.part_axisDir hn hc₀).trans (Pi.single_eq_same ..)
  have hval : ∀ v, ζ s.1 + v p ∈
      Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) →
      F.profile (ζ s.1 + v p, s.1) + F.rawForm 0 s.1 (E v) (E v) =
        G (Pi.single p (ζ s.1 + v p), pointParam) + A v v := fun v hv ↦ by
    refine Eq.trans ?_ (hh v hv)
    rw [F.timedHeight_zero, Pi.add_apply, hcax, hEax, add_sub_cancel_left,
      StraightFrame.rawForm_apply]
    simp [StraightFrame.formAt, pieceClock_zero, (straightPath_zero _ _ _ _ _ _).2]
  have hQs : ∀ z z', F.rawForm 0 s.1 z z' = F.rawForm 0 s.1 z' z := h.rawForm_comm 0 s.1
  have hAs : ∀ v w, v p = 0 → w p = 0 → A v w = A w v := fun v w hv hw ↦ by
    have hG : ContDiff ℝ 2 fun y : Fin (n + 1) → ℝ ↦ G (y, pointParam) :=
      (g.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)
    simp only [hA, axisForm, _root_.smul_apply, ContinuousLinearMap.bilinearComp_apply]
    rw [(hG.contDiffAt (x := Pi.single p (ζ s.1))).isSymmSndFDerivAt (by simp)]
  -- the diagonal and the cross terms
  have hdiag : ∀ u : Fin (n + 1) → ℝ, u p = 0 → F.rawForm 0 s.1 (E u) (E u) = A u u := by
    intro u hu
    have h₁ := hval 0 (by simpa using hc)
    have h₂ := hval u (by rw [hu, add_zero]; exact hc)
    simp only [map_zero, Pi.zero_apply, add_zero] at h₁
    rw [hu, add_zero] at h₂
    linarith
  have hcross : ∀ u : Fin (n + 1) → ℝ, u p = 0 → F.rawForm 0 s.1 (E e) (E u) = 0 := by
    intro u hu
    set t := (((J (axisDir k n)).b (Fin.last _) s) - ζ s.1) / 2 with ht
    have ht₀ : 0 < t := div_pos (sub_pos.2 hc.2) two_pos
    have hmem : ζ s.1 + t ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) :=
      ⟨by linarith [hc.1], by linarith [hc.2, ht]⟩
    have h₁ := hval (t • e) (by simpa [he₁] using hmem)
    have h₂ := hval (t • e + u) (by simpa [he₁, hu] using hmem)
    simp only [Pi.add_apply, Pi.smul_apply, he₁, Pi.single_eq_same, smul_eq_mul, mul_one,
      hu, add_zero] at h₁ h₂
    rw [← he₁] at h₁ h₂
    have hAe : A (t • e + u) (t • e + u) = A u u ∧ A (t • e) (t • e) = 0 := by
      simp [hA, he₁, axisForm, axisCross_single, axisCross_eq_self p hu]
    rw [hAe.2] at h₁
    rw [hAe.1] at h₂
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h₁ h₂
    rw [hQs (E u) (E e), hdiag u hu] at h₂
    have h₃ : t * F.rawForm 0 s.1 (E e) (E u) = 0 := by linarith
    exact (mul_eq_zero.1 h₃).resolve_left ht₀.ne'
  have hAcr : ∀ z, F.acrossMap ax 0 s.1 z = z ↔ ∃ v, v p = 0 ∧ E v = z := fun z ↦ by
    rw [h.acrossMap_eq_self_iff hax hn hR 0 s]
    constructor
    · rintro ⟨hz, h0⟩
      obtain ⟨v, rfl⟩ := (hP z).1 hz
      exact ⟨v, (hEax v).symm.trans h0, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(hP _).2 ⟨v, rfl⟩, (hEax v).trans hv⟩
  -- the velocity of the axis
  have hspeed : F.unitSpeed ax 0 s.1 = E e := by
    obtain ⟨v₀, hv₀⟩ := (hP _).1 (h.plane_unitSpeed (ax := ax) 0 s)
    have hv₁ : v₀ p = 1 := by
      rw [← hEax v₀, hv₀, h.unitSpeed_axis hax hn hR]
    set u₀ := v₀ - e with hu₀
    have hu₀p : u₀ p = 0 := by simp [hu₀, hv₁, he₁]
    have horth : ∀ u, u p = 0 → F.rawForm 0 s.1 (E u₀) (E u) = 0 := fun u hu ↦ by
      rw [hu₀, map_sub, map_sub, _root_.sub_apply, hcross u hu, hv₀, hQs,
        h.rawForm_unitSpeed, sub_zero]
    by_contra hne
    have hz : E u₀ ≠ 0 := fun h0 ↦ hne (by
      rw [← hv₀, ← sub_eq_zero, ← map_sub, ← hu₀, h0])
    have hmem := (h.acrossMap_eq_self_iff hax hn hR 0 s (E u₀)).1
      ((hAcr _).2 ⟨u₀, hu₀p, rfl⟩)
    refine (h.neg_of_stationary hax hn hR hp 0 s hmem.1 hmem.2 (fun w ↦ ?_) hz).ne
      (horth u₀ hu₀p)
    obtain ⟨v, hv, hw⟩ := (hAcr _).1 (h.restMap_mem hax hn hR hp 0 s w).1
    rw [← hw]
    exact horth v hv
  have hzero : F.rawForm 0 s.1 (E e) (E e) = 0 := by
    nth_rw 2 [← hspeed]
    exact h.rawForm_unitSpeed 0 s _
  refine ⟨D, ψ, G, sg, g, fun X hX ↦ ⟨hdom X hX, ?_⟩, hcax, hcs, ?_, hAcr, fun v w hv hw ↦ ?_⟩
  · have h₁ := hval ((X - ζ s.1) • e) (by simpa [he₁] using hX)
    have hAe : A ((X - ζ s.1) • e) ((X - ζ s.1) • e) = 0 := by
      simp [hA, he₁, axisForm, axisCross_single]
    rw [hAe] at h₁
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, hzero, mul_zero] at h₁
    simp only [Pi.smul_apply, he₁, Pi.single_eq_same, smul_eq_mul, mul_one, add_sub_cancel,
      add_zero] at h₁
    exact h₁
  · have hd : HasFDerivAt (fun x ↦ horizontal k n (ψ (x, pointParam))) E (Pi.single p (ζ s.1)) :=
      ((horizontal k n).differentiableAt.comp _
        ((g.contDiffAt_slice hc₀).differentiableAt (by simp))).hasFDerivAt
    rw [hspeed]
    exact (HasFDerivAt.comp_hasDerivAt (f := fun Z : ℝ ↦ (Pi.single p Z : Fin (n + 1) → ℝ))
      (ζ s.1) hd (hasDerivAt_single p (ζ s.1))).deriv.symm
  · have h₁ := hdiag (v + w) (by simp [hv, hw])
    simp only [map_add, _root_.add_apply] at h₁
    rw [hdiag v hv, hdiag w hw, hQs (E w) (E v), hAs w v hw hv] at h₁
    linarith

/-- **The point over the centre avoids the intervals before the axis**, where the contraction has
its margins. -/
theorem IsStraightFrame.centre_avoid (hm : HasAlongMargins p σ J ζ s) {r : Fin (k + n)}
    (hr : r.castSucc < axisDir k n) (j : Fin (K' r.castSucc + 1)) :
    F.centre s.1 r < (J r.castSucc).a j s ∨ (J r.castSucc).b j s < F.centre s.1 r := by
  obtain ⟨D, ψ, G, sg, g, hprof, -, hcs, -⟩ := h.exists_startChart hax hn hR hp he hc
  obtain ⟨D', ψ', G', sg', W, ρ, δ, eps, g', -, hb⟩ := hm
  have hmem : ζ s.1 ∈ foldSet σ s := (mem_foldSet_iff hn g).2 (hprof _ hc).1
  obtain ⟨-, h₁⟩ := (mem_foldPoints_iff hn g).1 (foldPoint_mem (z := (ζ s.1, s)) hmem)
  obtain ⟨-, h₂⟩ := (mem_foldPoints_iff hn g').1 (foldPoint_mem (z := (ζ s.1, s)) hmem)
  have e : axisChord (axisCurve p ψ' pointParam) (ζ s.1) 0 (ζ s.1) = F.centre s.1 := by
    rw [axisChord, if_pos rfl, hcs, sub_self, zero_smul, add_zero]
    exact congrArg (horizontal k n) (h₂.trans h₁.symm)
  have hB := hb.bound_nonneg hc hr
  have := hb.gap_zero _ (Ioo_subset_Icc_self hc) r hr j
  rw [e] at this
  exact this.imp (fun e' ↦ by linarith) fun e' ↦ by linarith

variable (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)

/-- **The start is between walls**: over the intervals of a contraction along the axis with its
margins, with the sides of the point over the centre, within the span of the axis. -/
theorem IsStraightFrame.exists_isWalled_start (hm : HasAlongMargins p σ J ζ s)
    {side : ∀ b, Fin (K' b + 1) → Bool}
    (hside : ∀ r : Fin (k + n), r.castSucc < axisDir k n → ∀ j,
      (side r.castSucc j = true → F.centre s.1 r < (J r.castSucc).a j s) ∧
        (side r.castSucc j = false → (J r.castSucc).b j s < F.centre s.1 r)) :
    ∃ B, IsWalled p side B ((h.saddlePath hax hn hR hRc).member (s, (0 : unitInterval))
        (fun b j ↦ (J b).a j s) fun b j ↦ (J b).b j s) ∧
      B.left = (J (axisDir k n)).a 0 s ∧ B.right = (J (axisDir k n)).b (Fin.last _) s := by
  obtain ⟨D, ψ, G, sg, g, hprof, hcax, hcs, hspeed, hacr, hform⟩ :=
    h.exists_startChart hax hn hR hp he hc
  obtain ⟨D', ψ', G', sg', W, ρ, δ, eps, g', hδ, hb⟩ := hm
  set I₀ := Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) with hI₀
  set Q := h.saddlePath hax hn hR hRc with hQdef
  have hQ := h.isSaddle_saddlePath hax hn hR hp hRc
  set q : ExtSimplex l × unitInterval := (s, 0) with hq
  have hax' : (ax.castSucc : Fin (k + (n + 1))) = axisDir k n :=
    Fin.ext (by simp [axisDir]; omega)
  -- both charts have the points of the axis
  have hmem : ∀ X, (Pi.single p X, pointParam) ∈ D → X ∈ foldSet σ s := fun X hX ↦
    (mem_foldSet_iff hn g).2 hX
  have hpt : ∀ X, (Pi.single p X, pointParam) ∈ D → (Pi.single p X, pointParam) ∈ D' ∧
      ψ' (Pi.single p X, pointParam) = ψ (Pi.single p X, pointParam) := fun X hX ↦ by
    obtain ⟨-, h₂⟩ := (mem_foldPoints_iff hn g).1 (foldPoint_mem (z := (X, s)) (hmem X hX))
    obtain ⟨h₃, h₄⟩ := (mem_foldPoints_iff hn g').1 (foldPoint_mem (z := (X, s)) (hmem X hX))
    exact ⟨h₃, h₄.trans h₂.symm⟩
  have hc₀ := (hprof _ hc).1
  obtain ⟨hc₀', L, hL, hLp, hLv, hLH⟩ := g.exists_crossMap_part hn isOpen_univ (W₀ := univ)
    (g₀ := (by simpa using g')) (hmem _ hc₀) (mem_univ _)
  set E := fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam))) (Pi.single p (ζ s.1)) with hE
  have hEL : ∀ v r, E (L v) r =
      fderiv ℝ (fun y ↦ ψ' (y, pointParam)) (Pi.single p (ζ s.1)) v r.castSucc := fun v r ↦ by
    have hh : E = (horizontal k n).comp
        (fderiv ℝ (fun y ↦ ψ (y, pointParam)) (Pi.single p (ζ s.1))) :=
      ((horizontal k n).hasFDerivAt.comp _
        ((g.contDiffAt_slice hc₀).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hh, ← hLv]
    simp [horizontal]
  have hA : ∀ v w, v p = 0 → w p = 0 → F.rawForm 0 s.1 (E (L v)) (E (L w)) =
      axisForm p G' (ζ s.1, pointParam) v w := fun v w hv hw ↦ by
    have hv' := (hLp v).trans hv
    have hw' := (hLp w).trans hw
    rw [hform _ _ hv' hw']
    simp only [axisForm, _root_.smul_apply, ContinuousLinearMap.bilinearComp_apply,
      axisCross_eq_self p hv, axisCross_eq_self p hw, axisCross_eq_self p hv',
      axisCross_eq_self p hw', hLH]
  have hbase : ∀ X r, Q.centre q r + X * Q.speed q r =
      axisChord (axisCurve p ψ' pointParam) (ζ s.1) 0 X r := fun X r ↦ by
    have hev : axisCurve p ψ pointParam =ᶠ[𝓝 (ζ s.1)] axisCurve p ψ' pointParam :=
      ((g.isOpen.preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk
        continuous_const)).eventually_mem hc₀).mono
          fun Y hY ↦ congrArg (horizontal k n) (hpt Y hY).2.symm
    show (F.centre s.1 - F.centre s.1 ax • F.unitSpeed ax 0 s.1) r +
      X * F.unitSpeed ax 0 s.1 r = _
    rw [axisChord, if_pos rfl, ← hev.eq_of_nhds, ← hev.deriv_eq, ← hspeed, ← hcs, hcax]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hbζ : ∀ r, Q.centre q r + ζ s.1 * Q.speed q r = F.centre s.1 r := fun r ↦ by
    show (F.centre s.1 - F.centre s.1 ax • F.unitSpeed ax 0 s.1) r +
      ζ s.1 * F.unitSpeed ax 0 s.1 r = _
    rw [hcax]
    simp
  have hprofile : ∀ X, Q.profile (X, q) = F.profile (X, s.1) := fun X ↦ by
    show F.profileAt ((0 : unitInterval) : ℝ) X s.1 = _
    simp [StraightFrame.profileAt, pieceClock_zero]
  have hQform : ∀ z z', Q.form q z z' = F.rawForm 0 s.1 z z' := fun _ _ ↦ rfl
  have hQacr : ∀ z, Q.acrossProj q z = z ↔ ∃ v, v p = 0 ∧ E (L v) = z := fun z ↦ by
    refine (hacr z).trans ⟨fun ⟨v, hv, e⟩ ↦ ?_, fun ⟨v, hv, e⟩ ↦ ⟨L v, (hLp v).trans hv, e⟩⟩
    obtain ⟨v, rfl⟩ := hL.2 v
    exact ⟨v, (hLp v).symm.trans hv, e⟩
  -- the rows read the coordinates before the axis
  have hrowN : ∀ r : Fin (k + n), IsLowerRow p r → IsNarrowRow k n p r.castSucc ∧
      r.castSucc < axisDir k n ∧
      ∃ a : Fin (n + 1), ∃ ha : a < p, (p : ℕ) + 1 ≤ n + a ∧ r = rowOf k p a ha := by
    rintro r ⟨h₁, h₂, h₃⟩
    refine ⟨⟨by simpa using h₁, by simpa using h₃, by simp; omega⟩,
      Fin.lt_def.2 (by simp [axisDir]; omega),
      ⟨(r : ℕ) + (p + 1) - (k + n), by omega⟩, Fin.lt_def.2 (by simp only []; omega),
      by simp only []; omega, Fin.ext (by simp only [rowOf]; omega)⟩
  have hfree : ∀ r : Fin (k + n), IsUnread p r →
      ¬ IsNarrowRow k n p r.castSucc ∧ r.castSucc < axisDir k n := by
    intro r hr
    refine ⟨fun ⟨h₁, _, h₃⟩ ↦ ?_, Fin.lt_def.2 ?_⟩
    · simp only [Fin.val_castSucc] at h₁ h₃
      rcases hr with hr | hr <;> omega
    · simp [axisDir]
      rcases hr with hr | hr <;> omega
  have hread : ∀ v, v p = 0 → ∀ a (ha : a < p), (p : ℕ) + 1 ≤ n + a →
      E (L v) (rowOf k p a ha) = v a := fun v hv a ha ha' ↦ by
    rw [hEL, g'.fderiv_rowOf hc₀' ha ha' hv]
  -- the window about the profile
  have hwin : ∀ X ∈ Icc ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      (J (Fin.last (k + n))).b (Fin.last _) s - Q.profile (X, q) ≤ W ∧
        Q.profile (X, q) - (J (Fin.last (k + n))).a 0 s ≤ W := by
    have hcl : IsClosed {X : ℝ | (J (Fin.last (k + n))).b (Fin.last _) s - Q.profile (X, q) ≤ W ∧
        Q.profile (X, q) - (J (Fin.last (k + n))).a 0 s ≤ W} := by
      have := Q.profile.continuous
      rw [Set.ofPred_and]
      exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
        (isClosed_le (by fun_prop) continuous_const)
    refine fun X hX ↦ closure_minimal (fun Y hY ↦ ?_) hcl
      ((closure_Ioo (hc.1.trans hc.2).ne).symm ▸ hX : X ∈ closure I₀)
    obtain ⟨w₁, w₂⟩ := hb.window Y hY
    obtain ⟨hY₁, hY₂⟩ := hprof Y hY
    obtain ⟨hY₃, hY₄⟩ := hpt Y hY₁
    have e : G' (Pi.single p Y, pointParam) = Q.profile (Y, q) := by
      rw [hprofile, hY₂, ← g'.last_eq _ hY₃, hY₄, g.last_eq _ hY₁]
    rw [e] at w₁ w₂
    exact ⟨by linarith, by linarith⟩
  have hW : 0 < W := by
    obtain ⟨w₁, w₂⟩ := hb.window _ hc
    have h₁ := (J (Fin.last (k + n))).lt 0 s
    have h₂ := (J (Fin.last (k + n))).b_mono 0 (Fin.last _) (Fin.zero_le _) s
    linarith
  have hnar : ∀ r, IsLowerRow p r →
      ∀ X ∈ Icc ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      -ρ ≤ (J r.castSucc).a 0 s - (Q.centre q r + X * Q.speed q r) ∧
        (J r.castSucc).b (Fin.last _) s - (Q.centre q r + X * Q.speed q r) ≤ ρ := by
    intro r hr X hX
    obtain ⟨-, -, a, ha, ha', rfl⟩ := hrowN r hr
    have hcl : IsClosed {Y : ℝ |
        -ρ ≤ (J (rowOf k p a ha).castSucc).a 0 s -
            (Q.centre q (rowOf k p a ha) + Y * Q.speed q (rowOf k p a ha)) ∧
          (J (rowOf k p a ha).castSucc).b (Fin.last _) s -
            (Q.centre q (rowOf k p a ha) + Y * Q.speed q (rowOf k p a ha)) ≤ ρ} := by
      rw [Set.ofPred_and]
      exact IsClosed.inter (isClosed_le continuous_const (by fun_prop))
        (isClosed_le (by fun_prop) continuous_const)
    refine closure_minimal (fun Y hY ↦ ?_) hcl
      ((closure_Ioo (hc.1.trans hc.2).ne).symm ▸ hX : X ∈ closure I₀)
    obtain ⟨n₁, n₂⟩ := hb.narrow Y hY 0 (left_mem_Icc.2 zero_le_one) a ha ha'
    show _ ∧ _
    rw [hbase]
    exact ⟨by linarith, by linarith⟩
  -- one side along the axis
  have hgap : ∀ r : Fin (k + n), r.castSucc < axisDir k n → ∀ B₀,
      (if IsNarrowRow k n p r.castSucc then δ else eps) = B₀ → 0 ≤ B₀ → ∀ j,
      ∀ X ∈ Icc ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        (side r.castSucc j = true →
          B₀ < (J r.castSucc).a j s - (Q.centre q r + X * Q.speed q r)) ∧
        (side r.castSucc j = false →
          (J r.castSucc).b j s - (Q.centre q r + X * Q.speed q r) < -B₀) := by
    intro r hr B₀ hB hB₀ j X hX
    have := side_of_avoids (c := Q.centre q r) (v := Q.speed q r) (convex_Icc _ _)
      (Ioo_subset_Icc_self hc) hX ((J r.castSucc).lt j s).le hB₀ fun Y hY ↦ by
        rw [hbase, ← hB]
        exact hb.gap_zero Y hY r hr j
    rw [hbζ] at this
    exact ⟨fun e ↦ this.1 ((hside r hr j).1 e), fun e ↦ this.2 ((hside r hr j).2 e)⟩
  have heps : ∀ r, IsUnread p r → 0 ≤ eps := fun r hr ↦ by
    obtain ⟨hn', hlt⟩ := hfree r hr
    simpa [if_neg hn'] using hb.bound_nonneg hc hlt
  refine ⟨_, hQ.isWalled_of_bounds q (left := (J (axisDir k n)).a 0 s)
    (right := (J (axisDir k n)).b (Fin.last _) s) (w := ρ) (room := eps) hW hδ
    (fun r hr ↦ ?_) hwin hnar (fun r hr j X hX ↦ ?_) (fun r hr j X hX ↦ ?_)
    (fun z hz hst hle r hr ↦ ?_) (fun z hz hsmall hle r hr ↦ ?_), rfl, rfl⟩
  · obtain rfl : r = ax := Fin.ext (by omega)
    rw [hax']
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hN, hlt, -⟩ := hrowN r hr
    have := hgap r hlt δ (if_pos hN) hδ.le j X hX
    exact ⟨fun e ↦ (this.1 e).le, fun e ↦ (this.2 e).le⟩
  · obtain ⟨hN, hlt⟩ := hfree r hr
    exact hgap r hlt eps (if_neg hN) (heps r hr) j X hX
  · obtain ⟨v, hv, rfl⟩ := (hQacr z).1 hz
    obtain ⟨hN, -, a, ha, ha', rfl⟩ := hrowN r hr
    rw [hread v hv a ha ha']
    rw [hQform, hA v v hv hv] at hle
    have := hb.rows _ hc v hv hle (fun u hu ↦ ?_) a ha ha'
    · simpa [if_pos hN] using this
    have hu₀ : u p = 0 := hu p le_rfl
    have hrest : Q.restProj q (E (L u)) = E (L u) :=
      hQ.rest_fix q _ ((hQacr _).2 ⟨u, hu₀, rfl⟩) fun r' hr' ↦ by
        obtain ⟨-, -, b, hb', hb'', rfl⟩ := hrowN r' hr'
        rw [hread u hu₀ b hb' hb'', hu b hb'.le]
    have := hst (E (L u))
    rw [hrest, hQform, hA v u hv hu₀] at this
    simpa [axisForm, axisCross_eq_self p hv, axisCross_eq_self p hu₀] using this
  · obtain ⟨v, hv, rfl⟩ := (hQacr z).1 hz
    obtain ⟨hN, hlt⟩ := hfree r hr
    rw [hQform, hA v v hv hv] at hle
    have := hb.unread _ hc v hv hle (fun a ha ha' ↦ ?_) r hlt hr
    · simpa [if_neg hN, hEL] using this
    have hrow : IsLowerRow p (rowOf k p a ha) := by
      have := Fin.lt_def.1 ha
      refine ⟨?_, ?_, ?_⟩ <;> simp only [rowOf] <;> omega
    simpa [hread v hv a ha ha'] using hsmall _ hrow

end TangleGeneral.Higher
