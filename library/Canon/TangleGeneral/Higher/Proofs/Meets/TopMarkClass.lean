import Canon.CobordismGeneral.Generation.Proofs.Classes.NegativeSubspace
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkSlot
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthAxisData

/-!
# Marks in the class of the births at the top axis

At the top axis the negative directions and the kernel of a birth fill the plane, so the class of
the pairs sees nothing of the form but its kernel, which is the axis.  A mark at a point of the
axis gives data in the class exactly when it is one of the top index in the meet on the
velocities, the product pairs the axis positively with the last dual vector of the covectors and
the last rows rise along the axis.

## Main definitions

* `TangleGeneral.Higher.IsTopBirthMark g V w`: the three conditions.

## Main results

* `TangleGeneral.Higher.IsTopBirthMark.hasAxisValueAt`: **they give the class.**
-/

open Set Matrix Function Canon.Bordism CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet rowDir val_rowDir)
open scoped ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The marks of births at the top axis of a meet**: on the velocities at a point of the axis
they are marks of the top index, the product pairs the axis with the last dual of the covectors
positively and the last rows rise along the axis. -/
structure IsTopBirthMark {ι : Type*}
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) (w : Mark k (n + 1)) : Prop where
  /-- It is a mark of the top index in the meet. -/
  isTopMark : IsTopMark g w V
  /-- The product pairs the axis with the last dual vector positively. -/
  product_pos : 0 < weightedDot w.2.1 (V (Pi.single (Fin.last (n + 1)) 1))
    (V ((covectorValues w V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1))
  /-- The last rows rise along the axis. -/
  rise_pos : ∀ i, 0 < (g i *ᵥ markFrame w V (Pi.single (Fin.last (n + 1)) 1))
    (Fin.natAdd k (Fin.last n))

/-- The covectors of such a mark are independent on the plane. -/
theorem IsTopBirthMark.isUnit_det {ι : Type*}
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} {w : Mark k (n + 1)}
    (h : IsTopBirthMark g V w) : IsUnit (covectorValues w V).det :=
  h.isTopMark.det_ne_zero.isUnit

section Frame

variable {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} {w : Mark k (n + 1)}
  {f : Coord (n + 2) → ℝ} {X : ℝ} {M : Fin (n + 2) → Coord (n + 2)}

/-- The data of a mark in a frame of velocities at a birth. -/
private abbrev frameData (V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) (w : Mark k (n + 1))
    (f : Coord (n + 2) → ℝ) (X : ℝ) (M : Fin (n + 2) → Coord (n + 2)) :
    CriticalData (n + 1 + 1) (FramedLabel (k + (n + 1)) (n + 1)) :=
  ofJet (axisJet f (Fin.last (n + 1)) X (velocityTimes V) M
    (slopeLabels w (velocityFrame V M)) 0)

/-- The values of the covectors in the frame. -/
private theorem label_dotProduct (u : Coord (n + 2)) (a : Fin (n + 2)) :
    (frameData V w f X M).label.1 a ⬝ᵥ u = (covectorValues w V *ᵥ frameMap M u) a := by
  rw [covectorValues_mulVec, frameMap_apply, map_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  show (w.1 a ⬝ᵥ coordVector (velocityFrame V M b)) * u b = _
  rw [coordVector_velocityFrame, map_smul, dotProduct_smul, smul_eq_mul, mul_comm]

/-- The recorded vectors are the scaled velocities of the frame. -/
private theorem frameMap_recorded (u : Coord (n + 2)) :
    frameMap (frameData V w f X M).label.2 u = markFrame w V (frameMap M u) := by
  rw [frameMap_apply, frameMap_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul]
  refine congrArg (u b • ·) (funext fun r ↦ ?_)
  show horizontal k (n + 1) (fun a ↦ Real.exp (w.2.2 a / 2) *
    coordVector (velocityFrame V M b) a) r = _
  simp [markFrame, coordVector_velocityFrame, horizontal]

/-- The slopes at the rows with times. -/
private theorem slope_rowDir (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (u : Coord (n + 2)) (i : Fin (n + 1)) :
    (slopeData g (frameData V w f X M)).slope u (rowDir (i.succ : Fin (n + 2))) =
      (g *ᵥ markFrame w V (frameMap M u)) (Fin.natAdd k i) := by
  have h := slope_eq_readingMeetRows (p := Fin.last (n + 1)) (J := frameData V w f X M) g u
    (Fin.cast (by simp [rowCount]) i)
  rw [readingMeetRows_mulVec, frameMap_recorded] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg _ (Fin.ext ?_)
    simp [val_rowDir, rowCount]
    omega
  · refine congrArg _ (Fin.ext ?_)
    simp [slopeRow, rowCount]

variable (hM : IsOrthoFrame w.2.1 (velocityFrame V M))
include hM

/-- An orthonormal frame of velocities is one of the coordinates, and the product is standard in
it. -/
private theorem bijective_frame : Bijective (frameMap M) ∧
    ∀ u u', weightedDot w.2.1 (V (frameMap M u)) (V (frameMap M u')) = u ⬝ᵥ u' := by
  have key : ∀ u u', weightedDot w.2.1 (V (frameMap M u)) (V (frameMap M u')) = u ⬝ᵥ u' :=
    fun u u' ↦ by
      rw [← Member.weightedDot_combination hM u u']
      simp [frameMap_apply, coordVector_velocityFrame, map_sum]
  have hinj : Injective (frameMap M : Coord (n + 2) →ₗ[ℝ] Coord (n + 2)) :=
    (injective_iff_map_eq_zero _).2 fun u hu ↦ dotProduct_self_eq_zero.1 <| by
      rw [← key, show frameMap M u = 0 from hu]
      simp [weightedDot]
  exact ⟨⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, key⟩

variable (hf : ContDiff ℝ 2 f) (hfold : IsAxisFunction f (Fin.last (n + 1)))
include hf hfold

omit hM in
/-- The form of the data: negative off the axis, where it vanishes, and rising along it. -/
private theorem form_frameData :
    (∀ g, (slopeData g (frameData V w f X M)).IsRegular) ∧
      (∀ u, (frameData V w f X M).hessian u u ≤ 0) ∧
      (∀ u, (frameData V w f X M).hessian u u = 0 →
        ∃ c : ℝ, frameMap M u = c • Pi.single (Fin.last (n + 1)) 1) ∧
      (∀ u, (∃ c : ℝ, frameMap M u = c • Pi.single (Fin.last (n + 1)) 1) →
        ∀ u', (frameData V w f X M).hessian u u' = 0 ∧
          (frameData V w f X M).hessian u' u = 0) ∧
      ∀ u, (frameData V w f X M).cubic u =
        iteratedDeriv 3 (axisRestriction f (Fin.last (n + 1))) X *
          frameMap M u (Fin.last (n + 1)) ^ 3 := by
  set p := Fin.last (n + 1)
  set D := fderiv ℝ (fderiv ℝ f) (Pi.single p X)
  have hH : ∀ u u', (frameData V w f X M).hessian u u' =
      D (update (frameMap M u) p 0) (update (frameMap M u') p 0) := fun u u' ↦ by
    show (axisJet f p X (velocityTimes V) M (slopeLabels w (velocityFrame V M)) 0).1 u u' = _
    rw [Generation.axisJet_hessian, hfold.hessian_eq hf]
    ring
  have hsymm : ∀ a b, D a b = D b a := fun a b ↦
    ((hf.contDiffAt (x := Pi.single p X)).isSymmSndFDerivAt (by simp)).eq a b
  have hneg : ∀ x : Coord (n + 2), update x p 0 ≠ 0 →
      D (update x p 0) (update x p 0) < 0 := fun x hx ↦
    hfold.neg _ _ hx fun i hi ↦ by
      obtain rfl : i = p := le_antisymm (Fin.le_last i) hi
      simp
  refine ⟨fun g ↦ Generation.isRegular_ofJet (⟨slopeJet g (axisJet f p X (velocityTimes V) M
    (slopeLabels w (velocityFrame V M)) 0), fun u u' ↦ show (frameData V w f X M).hessian u u' =
      (frameData V w f X M).hessian u' u by rw [hH, hH, hsymm]⟩ : SymmetricJet (n + 1 + 1)),
    fun u ↦ ?_, fun u hu ↦ ?_, fun u ⟨c, hc⟩ u' ↦ ?_, fun u ↦ ?_⟩
  · rw [hH]
    rcases eq_or_ne (update (frameMap M u) p 0) 0 with h | h
    · simp [h]
    · exact (hneg _ h).le
  · rw [hH] at hu
    by_contra hne
    refine (hneg (frameMap M u) fun h ↦ hne ⟨frameMap M u p, funext fun i ↦ ?_⟩).ne hu
    rcases eq_or_ne i p with rfl | hi
    · simp
    · simpa [hi] using congrFun h i
  · have h0 : update (frameMap M u) p 0 = 0 := by
      rw [hc]
      funext i
      rcases eq_or_ne i p with rfl | hi <;> simp [*]
    simp [hH, h0]
  · exact Generation.axisJet_cubic u

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- **The marks give data in the class in each frame.** -/
private theorem isPairClass_frameData (h : IsTopBirthMark g V w) :
    IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) (frameData V w f X M) := by
  obtain ⟨hbij, hprod⟩ := bijective_frame hM
  obtain ⟨hreg, hle, hzero, hker, hcub⟩ :=
    form_frameData (V := V) (w := w) (X := X) (M := M) hf hfold
  set J := frameData V w f X M
  set Γ := covectorValues w V
  set p := Fin.last (n + 1) with hp
  have hlab : ∀ u a, J.label.1 a ⬝ᵥ u = (Γ *ᵥ frameMap M u) a := label_dotProduct
  obtain ⟨v, hv⟩ := hbij.2 (Pi.single p 1)
  obtain ⟨z, hz⟩ := hbij.2 (Γ⁻¹ *ᵥ Pi.single p 1)
  have hΓz : Γ *ᵥ frameMap M z = Pi.single p 1 := by
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ h.isUnit_det, one_mulVec]
  have hzv : 0 < z ⬝ᵥ v := by
    rw [← hprod, hz, hv, weightedDot_comm]
    exact h.product_pos
  have hthird := hfold.third X
  have hvv : (0 : ℝ) < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun e ↦ ?_
    rw [dotProduct_self_eq_zero.1 e.symm, map_zero] at hv
    simpa [p] using congrFun hv p
  refine ⟨Or.inr ⟨n + 1, Nat.lt_succ_self _, ?_⟩, fun i ↦
    ⟨fun hk ↦ absurd hk (by simp [p]), fun j hj hjn hn P hP ↦ ?_⟩⟩
  · -- the birth
    let P : Coord (n + 2) →ₗ[ℝ] Coord (n + 2) :=
      { toFun := fun u ↦ u - ((u ⬝ᵥ v) / (v ⬝ᵥ v)) • v
        map_add' := fun u u' ↦ by rw [add_dotProduct, add_div, add_smul]; abel
        map_smul' := fun c u ↦ by
          rw [smul_dotProduct, smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply, smul_sub] }
    have hP : ∀ u, P u = u - ((u ⬝ᵥ v) / (v ⬝ᵥ v)) • v := fun _ ↦ rfl
    have hPv : ∀ u, P u ⬝ᵥ v = 0 := fun u ↦ by
      rw [hP, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hvv.ne', sub_self]
    have hPfix : ∀ u, u ⬝ᵥ v = 0 → P u = u := fun u hu ↦ by simp [hP, hu]
    have hPv0 : P v = 0 := by simp [hP, div_self hvv.ne']
    have hline : ∀ u, frameMap M (((u ⬝ᵥ v) / (v ⬝ᵥ v)) • v) =
        ((u ⬝ᵥ v) / (v ⬝ᵥ v)) • Pi.single p 1 := fun u ↦ by rw [map_smul, hv]
    refine ⟨Nat.lt_succ_self _, P, v, z, ⟨fun u ↦ hPfix _ (hPv u), fun u u' ↦ ?_, ?_,
      fun u u' ↦ ?_, fun u hu ↦ ?_⟩, hPv0, fun e ↦ by simp [e] at hvv,
      fun u' ↦ (hker v ⟨1, by rw [hv, one_smul]⟩ u').1, fun u hu hu' hne ↦ ?_, ?_,
      ⟨(z ⬝ᵥ v) / (v ⬝ᵥ v), by rw [hP, sub_sub_cancel]⟩, fun a ↦ ?_, ?_, ?_⟩
    · simp only [hP, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm v u']
      ring
    · have hk : LinearMap.ker P = Submodule.span ℝ {v} := by
        refine le_antisymm (fun u hu ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hPv0)
        exact Submodule.mem_span_singleton.2 ⟨_, (sub_eq_zero.1 (LinearMap.mem_ker.1 hu)).symm⟩
      have := LinearMap.finrank_range_add_finrank_ker P
      rw [hk, finrank_span_singleton fun e ↦ by simp [e] at hvv, Module.finrank_fin_fun] at this
      show Module.finrank ℝ (LinearMap.range P) = n + 1
      omega
    · have : u' - P u' = ((u' ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by rw [hP, sub_sub_cancel]
      exact ⟨(hker _ ⟨_, this ▸ hline u'⟩ _).2, (hker _ ⟨_, this ▸ hline u'⟩ _).1⟩
    · refine (hle _).lt_of_ne fun e ↦ hu ?_
      obtain ⟨c, hc⟩ := hzero _ e
      have he : P u = c • v := hbij.1 (by rw [hc, map_smul, hv])
      have hc0 := hPv u
      rw [he, smul_dotProduct, smul_eq_mul, mul_eq_zero] at hc0
      rw [he, hc0.resolve_right hvv.ne', zero_smul]
    · exact absurd (by rw [← hu, hPfix u hu']) hne
    · refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
      have hsum : P (∑ i : Fin (n + 1), c i • J.label.1 i.castSucc) = 0 := by
        rw [map_sum, ← hc]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul P _ _
      have e := sub_eq_zero.1 ((hP _).symm.trans hsum)
      have hcz : (∑ i : Fin (n + 1), c i • J.label.1 i.castSucc) ⬝ᵥ z = 0 := by
        rw [sum_dotProduct]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [smul_dotProduct, hlab, hΓz,
          Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, smul_zero]
      rw [e, smul_dotProduct, smul_eq_mul, mul_eq_zero,
        dotProduct_comm v z] at hcz
      rw [hcz.resolve_right hzv.ne', zero_smul] at e
      intro i
      obtain ⟨u, hu⟩ := hbij.2 (Γ⁻¹ *ᵥ Pi.single i.castSucc 1)
      have := congrArg (· ⬝ᵥ u) e
      simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, hlab, smul_eq_mul,
        hu, mulVec_mulVec] at this
      have hΓΓ : Γ * Γ⁻¹ = 1 := mul_nonsing_inv _ h.isUnit_det
      simpa [hΓΓ, Matrix.one_apply] using this
    · show J.label.1 (a.castLE _) ⬝ᵥ z = 0
      rw [hlab, hΓz, Pi.single_eq_of_ne fun e ↦ ?_]
      have := congrArg Fin.val e
      simp [p] at this
      omega
    · show J.label.1 ⟨n + 1, _⟩ ⬝ᵥ z = 1
      rw [hlab, hΓz]
      exact Pi.single_eq_same (M := fun _ : Fin (n + 2) ↦ ℝ) p 1
    · refine mul_pos hzv ?_
      show 0 < J.cubic v
      rw [hcub, hv]
      simpa [p] using hthird
  -- the slopes
  obtain rfl : j = n + 1 := by simpa [p] using hj
  obtain rfl : P = 1 := by
    refine IsNegativeProjection.eq_of_isPositiveOff ⟨transpose_one, one_mul _, by simp, by simp,
      fun u ↦ ?_, fun u ↦ by simp⟩ hP fun u hu hne ↦
        absurd ((one_mulVec u).symm.trans hu) hne
    rw [one_mulVec, ← (hreg (g i)).hessian_eq]
    exact hle u
  refine ⟨fun u hu _ ht ↦ ?_, fun v' _ hv' hker' ↦ ?_⟩
  · have h₀ : (Γ *ᵥ frameMap M u) 0 = 0 := by
      have := ht 0 (by simp)
      rw [one_mulVec] at this
      rw [← hlab]
      exact this
    refine (h.isTopMark.pairing_pos i (frameMap M u) (fun e ↦ hu (hbij.1 (e.trans
      (map_zero _).symm))) h₀).trans_eq ?_
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    rw [one_mulVec, show (slopeData (g i) J).label ((0 : Fin (n + 2)).castLE le_rfl) ⬝ᵥ u = 0 from
      (hlab u 0).trans h₀, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [slope_rowDir, one_mulVec]
    exact congrArg _ (hlab u _).symm
  · obtain ⟨c, hc⟩ := hzero v' ((hker' v').trans rfl)
    have hc0 : c ≠ 0 := fun e ↦ by
      rw [e, zero_smul] at hc
      rw [hbij.1 (hc.trans (map_zero _).symm)] at hv'
      simp at hv'
    have hcv : J.cubic v' = iteratedDeriv 3 (axisRestriction f p) X * c ^ 3 := by
      rw [hcub, hc]
      simp [p]
    rw [show Fin.last (n + 1) = (Fin.last n).succ from (Fin.succ_last n).symm, slope_rowDir, hc,
      map_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul,
      show (slopeData (g i) J).cubic v' = _ from hcv]
    have h4 : 0 < c ^ 4 := by positivity
    exact (mul_pos (mul_pos h4 (h.rise_pos i)) hthird).trans_eq (by ring)

/-- **Data in the class in one frame give the conditions.** -/
private theorem isTopBirthMark_frameData
    (h : IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) (frameData V w f X M)) :
    IsTopBirthMark g V w := by
  obtain ⟨hbij, hprod⟩ := bijective_frame hM
  obtain ⟨hreg, hle, hzero, hker, hcub⟩ :=
    form_frameData (V := V) (w := w) (X := X) (M := M) hf hfold
  set J := frameData V w f X M
  set Γ := covectorValues w V
  set p := Fin.last (n + 1) with hp
  have hlab : ∀ u a, J.label.1 a ⬝ᵥ u = (Γ *ᵥ frameMap M u) a := label_dotProduct
  obtain ⟨v, hv⟩ := hbij.2 (Pi.single p 1)
  have hv0 : v ≠ 0 := fun e ↦ by
    rw [e, map_zero] at hv
    simpa [p] using congrFun hv p
  rcases h.1 with ⟨j, -, hm⟩ | ⟨j, hj, hb⟩
  · obtain ⟨u, hu⟩ := hm.exists_hessian_ne_zero (hreg 1) hv0
    exact absurd ((hker v ⟨1, by rw [hv, one_smul]⟩ u).1) hu
  have hjle :=
    CriticalData.IsBirth.le_succ_of_nonpos hb (f := LinearMap.id) Function.injective_id hle
  obtain rfl : j = n + 1 := by simp [p] at hj; omega
  obtain ⟨_, P, v', z, -, hPv', hv'0, hker', -, hlin, ⟨c, hc⟩, hz₀, hz₁, hpos⟩ := hb
  obtain ⟨d, hd⟩ := hzero v' (hker' v')
  have hd' : v' = d • v := hbij.1 (by rw [hd, map_smul, hv])
  have hz : Γ *ᵥ frameMap M z = Pi.single p 1 := funext fun a ↦ by
    rw [← hlab]
    cases a using Fin.lastCases with
    | last => rw [Pi.single_eq_same]; exact hz₁
    | cast a => rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last a).ne]; exact hz₀ a
  have hΓ : IsUnit Γ.det := by
    rw [← isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.vecMulLinear Γ)).2 fun x hx ↦ ?_
    have hx' : x ᵥ* Γ = 0 := hx
    have hlast : x p = 0 := by
      have : x ⬝ᵥ Γ *ᵥ frameMap M z = 0 := by rw [dotProduct_mulVec, hx', zero_dotProduct]
      simpa [hz] using this
    have hsum : (∑ a : Fin (n + 1), x a.castSucc • J.label.1 a.castSucc) = 0 :=
      dotProduct_eq_zero _ fun u ↦ by
        rw [sum_dotProduct]
        simp only [smul_dotProduct, hlab, smul_eq_mul]
        have : x ⬝ᵥ Γ *ᵥ frameMap M u = 0 := by rw [dotProduct_mulVec, hx', zero_dotProduct]
        rw [dotProduct, Fin.sum_univ_castSucc, show x (Fin.last (n + 1)) = 0 from hlast, zero_mul,
          add_zero] at this
        exact this
    have hx0 := Fintype.linearIndependent_iff.1 hlin (fun a ↦ x a.castSucc) (by
      refine Eq.trans ?_ ((congrArg P hsum).trans (map_zero P))
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (map_smul P _ _).symm)
    funext a
    cases a using Fin.lastCases with
    | last => exact hlast
    | cast a => exact hx0 a
  have hslope : ∀ i, (slopeData (g i) J).IsFoldSlope (n + 1) := fun i ↦ (h.2 i).2 _ (by simp [p])
  have hP1 : ∀ i, IsNegativeProjection (slopeData (g i) J).hessianMatrix (n + 1 + 1)
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) := fun i ↦ by
    refine ⟨transpose_one, one_mul _, by simp, by simp, fun u ↦ ?_, fun u ↦ by simp⟩
    rw [one_mulVec, ← (hreg (g i)).hessian_eq]
    exact hle u
  have hthird := hfold.third X
  refine ⟨⟨hΓ.ne_zero, fun i τ hτ hτ₀ ↦ ?_⟩, ?_, fun i ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hbij.2 τ
    have hu0 : u ≠ 0 := fun e ↦ hτ (by rw [e, map_zero])
    have h0' : J.label.1 0 ⬝ᵥ u = 0 := by rw [hlab, hτ₀]
    have ht : (slopeData (g i) J).IsTimed le_rfl 1 u := fun r hr ↦ by
      obtain rfl : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [one_mulVec]
      exact h0'
    have hpair := ((hslope i) le_rfl n.succ_pos 1 (hP1 i)).1 u hu0 (hle u) ht
    refine hpair.trans_eq ((Fin.sum_univ_succ _).trans ?_)
    rw [one_mulVec, show (slopeData (g i) J).label ((0 : Fin (n + 2)).castLE le_rfl) ⬝ᵥ u = 0 from
      h0', mul_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [slope_rowDir, one_mulVec]
    exact congrArg _ (hlab u _)
  · have hz' : frameMap M z = Γ⁻¹ *ᵥ Pi.single p 1 := by
      rw [← hz, mulVec_mulVec, nonsing_inv_mul _ hΓ, one_mulVec]
    rw [weightedDot_comm, ← hz', ← hv, hprod]
    have hcube : J.cubic v' = d ^ 3 * iteratedDeriv 3 (axisRestriction f p) X := by
      rw [hcub, hd]
      simp [p]
      ring
    have hpos' : 0 < (z ⬝ᵥ v) * (d ^ 4 * iteratedDeriv 3 (axisRestriction f p) X) := by
      have e : (slopeData 1 J).cubic v' = J.cubic v' := rfl
      rw [e, hcube, hd', dotProduct_smul, smul_eq_mul] at hpos
      exact hpos.trans_eq (by ring)
    exact pos_of_mul_pos_left hpos' (mul_nonneg (by positivity) hthird.le)
  · obtain ⟨e, he, he1⟩ : ∃ e : ℝ, e ≠ 0 ∧ (e • v) ⬝ᵥ (e • v) = 1 := by
      have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        fun e ↦ hv0 (dotProduct_self_eq_zero.1 e.symm)
      refine ⟨(√(v ⬝ᵥ v))⁻¹, (inv_pos.2 (Real.sqrt_pos.2 hpos)).ne', ?_⟩
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hrise := ((hslope i) le_rfl n.succ_pos 1 (hP1 i)).2 (e • v) (one_mulVec _) he1
      fun u' ↦ (hker _ ⟨e, by rw [map_smul, hv]⟩ u').1
    rw [show Fin.last (n + 1) = (Fin.last n).succ from (Fin.succ_last n).symm, slope_rowDir,
      map_smul, hv, map_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul,
      show (slopeData (g i) J).cubic (e • v) = J.cubic (e • v) from rfl, hcub, map_smul, hv]
      at hrise
    have h4 : 0 ≤ e ^ 4 * iteratedDeriv 3 (axisRestriction f p) X :=
      mul_nonneg (by positivity) hthird.le
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hrise
    refine pos_of_mul_pos_left ?_ h4
    exact hrise.trans_eq (by ring)

end Frame

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} {w : Mark k (n + 1)}
  {f : Coord (n + 2) → ℝ} {X : ℝ} (hf : ContDiff ℝ 2 f)
  (hfold : IsAxisFunction f (Fin.last (n + 1)))
include hf hfold

/-- **The marks give the class at a degenerate point of the axis.** -/
theorem IsTopBirthMark.hasAxisValueAt (h : IsTopBirthMark g V w) :
    HasAxisValueAt (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) w V f X 0 :=
  fun _ hM ↦ isPairClass_frameData hM hf hfold h

end TangleGeneral.Higher

end
