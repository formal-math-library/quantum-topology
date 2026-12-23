import Canon.TangleGeneral.Higher.Proofs.Birth.Class
import Canon.TangleGeneral.Higher.Proofs.Meets.Param
import Canon.TangleGeneral.Higher.Proofs.Pairs.Flattened

/-!
# A shear of the last framing covector

Below the top index the data of the pairs do not see multiples of the earlier framing covectors
added to the last one: the negative directions, their kernel and its orientation are the same,
and the pairing is that of the slopes whose earlier rows get the same multiples of the last one.

## Main results

* `TangleGeneral.Higher.isMorse_of_shearLabel`, `isBirth_of_shearLabel`,
  `isAllowed_of_shearLabel`: the classes after the shear.
* `TangleGeneral.Higher.IsPairClass.of_shearLabel`: the class of the pairs after the shear.
-/

open Matrix CobordismGeneral CobordismGeneral.Generation

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {p : Fin (n + 2)}

/-- The slopes of recorded vectors in the rows of the step with a time are the rows of their
image. -/
theorem slopeData_slope_rowDir (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (J : CriticalData (n + 2) (FramedLabel (k + (n + 1)) (n + 1))) (u : Fin (n + 2) → ℝ)
    (a : Fin ((p : ℕ) + 1)) (ha : HasRow p (a.castLE p.isLt : Fin (n + 2))) :
    (slopeData g J).slope u (rowDir a) =
      (g *ᵥ ∑ i, u i • J.label.2 i) (coordRow p _ ha.1) := by
  have h₁ : (p : ℕ) + 1 ≤ n + 1 + a := ha.2
  have e : (rowDir a : Fin (n + 2)) = Fin.castSucc (⟨n + 1 + a - ((p : ℕ) + 1), by
      have := a.isLt; omega⟩ : Fin (n + 1)) := Fin.ext (by simp [rowDir])
  show frameMap (rowVectors g J.label.2) u (rowDir a) = _
  rw [e, frameMap_apply, mulVec_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowVectors, mulVec_smul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [Fin.snoc_castSucc]
  exact congrArg _ (Fin.ext (by simp; omega))

/-- Shearing the last vector keeps independence. -/
theorem linearIndependent_shearLast {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v v' : Fin (j + 1) → V} (h : LinearIndependent ℝ v) (c : Fin j → ℝ)
    (h₁ : ∀ a : Fin j, v' a.castSucc = v a.castSucc)
    (h₂ : v' (Fin.last j) = v (Fin.last j) + ∑ a : Fin j, c a • v a.castSucc) :
    LinearIndependent ℝ v' := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro b hb
  have h0 := h (Fin.snoc (fun a ↦ b a.castSucc + b (Fin.last j) * c a) (b (Fin.last j))) <| by
    rw [← hb, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, h₁, h₂, add_smul, mul_smul, smul_add,
      Finset.smul_sum, Finset.sum_add_distrib]
    abel
  have hl : b (Fin.last j) = 0 := by simpa using h0 (Fin.last j)
  exact Fin.lastCases hl fun a ↦ by simpa [hl] using h0 a.castSucc

section

variable {D D' : CriticalData (n + 1)} {i : ℕ} (hj : j ≤ n) (c : Fin j → ℝ)
  (hh : D'.hessian = D.hessian) (hlow : ∀ a : Fin (n + 1), (a : ℕ) < j → D'.label a = D.label a)
  (htop : D'.label ⟨j, Nat.lt_succ_of_le hj⟩ = D.label ⟨j, Nat.lt_succ_of_le hj⟩ +
    ∑ a : Fin j, c a • D.label (a.castLE (hj.trans n.le_succ)))

include hh in
/-- Splittings read only the Hessian. -/
theorem isSplitting_of_hessian_eq {P : Coord (n + 1) →ₗ[ℝ] Coord (n + 1)}
    (hs : D.IsSplitting i P) : D'.IsSplitting i P where
  idempotent := hs.idempotent
  symm := hs.symm
  finrank_range := hs.finrank_range
  orth u w := by rw [hh]; exact hs.orth u w
  neg u hu := by rw [hh]; exact hs.neg u hu

include hh hlow htop

/-- **Morse points after a shear of the covector of index `j`**, up to the index `j + 1`. -/
theorem isMorse_of_shearLabel (hi : i ≤ j + 1) (h : D.IsMorse i) : D'.IsMorse i := by
  obtain ⟨hi', P, hs, hpos, hli⟩ := h
  refine ⟨hi', P, isSplitting_of_hessian_eq hh hs,
    fun u hu hne ↦ by rw [hh]; exact hpos u hu hne, ?_⟩
  rcases hi.lt_or_eq with hlt | rfl
  · convert hli using 2 with a
    exact congrArg P (hlow _ (by have := a.isLt; simp only [Fin.val_castLE]; omega))
  · refine linearIndependent_shearLast hli c
      (fun a ↦ congrArg P (hlow _ (by simp))) ?_
    exact (congrArg P htop).trans (by simp [map_add, map_sum, map_smul]; rfl)

/-- **Births after a shear of the covector of index `j`**, up to the index `j`. -/
theorem isBirth_of_shearLabel (hcub : D'.cubic = D.cubic) (hi : i ≤ j) (h : D.IsBirth i) :
    D'.IsBirth i := by
  obtain ⟨hi', P, v, z, hs, hv, hv0, hker, hpos, hli, hz, hlab, hone, hc⟩ := h
  refine ⟨hi', P, v, z, isSplitting_of_hessian_eq hh hs, hv, hv0,
    fun w ↦ by rw [hh]; exact hker w,
    fun u hu ho hne ↦ by rw [hh]; exact hpos u hu ho hne, ?_, hz, fun a ↦ ?_, ?_,
    by rw [hcub]; exact hc⟩
  · convert hli using 2 with a
    exact congrArg P (hlow _ (by have := a.isLt; simp only [Fin.val_castLE]; omega))
  · rw [hlow _ (by have := a.isLt; simp only [Fin.val_castLE]; omega)]
    exact hlab a
  · rcases hi.lt_or_eq with hlt | rfl
    · rw [hlow _ hlt]
      exact hone
    · rw [htop, add_dotProduct, sum_dotProduct, Finset.sum_eq_zero fun a _ ↦ by
        rw [smul_dotProduct, show D.label (a.castLE _) ⬝ᵥ z = 0 from hlab a, smul_zero], add_zero]
      exact hone

/-- **The data allowed at the step after a shear of the covector of index `j`.** -/
theorem isAllowed_of_shearLabel (hcub : D'.cubic = D.cubic) (h : D.IsAllowed (j + 1)) :
    D'.IsAllowed (j + 1) :=
  h.imp (fun ⟨i, hi, hm⟩ ↦ ⟨i, hi, isMorse_of_shearLabel hj c hh hlow htop hi hm⟩)
    fun ⟨i, hi, hb⟩ ↦
      ⟨i, hi, isBirth_of_shearLabel hj c hh hlow htop hcub (Nat.le_of_lt_succ hi) hb⟩

end

variable {ι : Type*} {g g' : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {J J' : CriticalData (n + 2) (FramedLabel (k + (n + 1)) (n + 1))}

/-- **The class of the pairs after a shear of the last framing covector** by the covectors of the
rows with times, for matrices whose earlier rows are sheared in the same way. -/
theorem IsPairClass.of_shearLabel (c : Fin (p : ℕ) → ℝ)
    (hc : ∀ a, ¬ HasRow p (a.castLE p.isLt.le : Fin (n + 2)) → c a = 0)
    (hlast : ∀ i v, (g' i *ᵥ v) (Fin.last (k + n)) = (g i *ᵥ v) (Fin.last (k + n)))
    (hrow : ∀ i v (a : Fin (p : ℕ)) (ha : HasRow p (a.castLE p.isLt.le : Fin (n + 2))),
      (g' i *ᵥ v) (coordRow p _ ha.1) =
        (g i *ᵥ v) (coordRow p _ ha.1) + c a * (g i *ᵥ v) (Fin.last (k + n)))
    (hh : J'.hessian = J.hessian) (hcub : J'.cubic = J.cubic) (hvec : J'.label.2 = J.label.2)
    (hlow : ∀ a : Fin (n + 2), a < p → J'.label.1 a = J.label.1 a)
    (htop : J'.label.1 p = J.label.1 p +
      ∑ a : Fin (p : ℕ), c a • J.label.1 (a.castLE p.isLt.le))
    (h : IsPairClass g' p J) : IsPairClass g p J' := by
  have hle : (p : ℕ) + 1 ≤ n + 2 := p.isLt
  have hl₁ : ∀ a : Fin (p : ℕ), J'.label.1 ((a.castSucc).castLE hle) =
      J.label.1 ((a.castSucc).castLE hle) := fun a ↦ hlow _ a.isLt
  have hl₂ : J'.label.1 ((Fin.last (p : ℕ)).castLE hle) =
      J.label.1 ((Fin.last (p : ℕ)).castLE hle) + ∑ a : Fin (p : ℕ),
        c a • J.label.1 ((a.castSucc).castLE hle) := htop
  refine ⟨isAllowed_of_shearLabel (D := slopeData 1 J) (D' := slopeData 1 J') (j := (p : ℕ))
    (Nat.le_of_lt_succ p.isLt) c hh (fun a ha ↦ hlow a ha) htop hcub h.1, fun i ↦ ?_⟩
  obtain ⟨hm, hf⟩ := h.2 i
  have hp : HasRow p ((Fin.last (p : ℕ)).castLE hle : Fin (n + 2)) :=
    ⟨le_rfl, by simp⟩
  have hrowp : (coordRow p _ hp.1 : Fin (k + (n + 1))) = Fin.last (k + n) :=
    Fin.ext (by simp; omega)
  have hpair : ∀ (hk : (p : ℕ) + 1 ≤ n + 2) P u, (∀ a : Fin (p : ℕ),
        ¬ HasRow p (a.castLE p.isLt.le : Fin (n + 2)) →
          P *ᵥ J.label.1 (a.castSucc.castLE hle) ⬝ᵥ u = 0) →
      (slopeData (g i) J').morsePairing hk P u = (slopeData (g' i) J).morsePairing hk P u := by
    intro hk P u ht
    simp only [CriticalData.morsePairing]
    show (∑ a, _ * (P *ᵥ J'.label.1 _ ⬝ᵥ u)) = ∑ a, _ * (P *ᵥ J.label.1 _ ⬝ᵥ u)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, slopeData_slope_rowDir _ _ _ _ hp,
      slopeData_slope_rowDir _ _ _ _ hp, hvec, hrowp, hlast, hl₂]
    set w := ∑ b, u b • J.label.2 b with hw
    simp only [hl₁, mulVec_add, mulVec_sum, mulVec_smul, add_dotProduct, sum_dotProduct,
      smul_dotProduct, smul_eq_mul, mul_add, Finset.mul_sum]
    rw [add_comm ((g i *ᵥ _) _ * _), ← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ _ (Finset.sum_congr rfl fun a _ ↦ ?_) rfl
    by_cases ha : HasRow p (a.castLE p.isLt.le : Fin (n + 2))
    · rw [slopeData_slope_rowDir _ _ _ a.castSucc ha, slopeData_slope_rowDir _ _ _ a.castSucc ha,
        hvec, ← hw]
      refine Eq.trans ?_ (congrArg (· * _) (hrow i w a ha).symm)
      change (g i *ᵥ w) (coordRow p (a.castLE p.isLt.le : Fin (n + 2)) ha.1) * _ + _ = _
      ring
    · rw [ht a ha, hc a ha]
      ring
  have hmat : (slopeData (g i) J').hessianMatrix = (slopeData (g' i) J).hessianMatrix := by
    simp only [CriticalData.hessianMatrix, slopeData, hh]
  refine ⟨fun hk P hP u hu hneg ↦ ?_, fun b hb hbn hn P hP ↦ ?_⟩
  · refine (hm hk P (hmat ▸ hP) u hu (hh ▸ hneg : J.hessian u u ≤ 0)).trans_eq
      (hpair _ P u fun a ha ↦ absurd ⟨Fin.le_def.2 a.isLt.le, ?_⟩ ha).symm
    show (p : ℕ) + 1 ≤ n + 1 + a
    omega
  · obtain rfl : b = p := Nat.succ_injective hb
    obtain ⟨h₁, h₂⟩ := hf (p : ℕ) hb hbn hn P (hmat ▸ hP)
    refine ⟨fun u hu hneg ht ↦ ?_, fun v hv hvv hker ↦ ?_⟩
    · have ht' : (slopeData (g' i) J).IsTimed hbn P u := fun a ha ↦ by
        have := ht a ha
        simp only [slopeData] at this ⊢
        rwa [hlow _ (Fin.lt_def.2 (by simp; omega))] at this
      exact (h₁ u hu (hh ▸ hneg : J.hessian u u ≤ 0) ht').trans_eq
        (hpair _ P u fun a ha ↦ ht' a.castSucc (by
          by_contra hlt
          exact ha ⟨Fin.le_def.2 a.isLt.le, by simp at hlt ⊢; omega⟩)).symm
    · refine (h₂ v hv hvv fun w ↦ (congrFun (congrFun hh v) w).symm.trans (hker w)).trans_eq ?_
      rw [slopeData_slope_rowDir _ _ _ _ hp, slopeData_slope_rowDir _ _ _ _ hp, hvec, hrowp, hlast]
      exact congrArg _ (congrFun hcub v).symm

end TangleGeneral.Higher
