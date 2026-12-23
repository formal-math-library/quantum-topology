import Canon.TangleGeneral.Excision.Proofs.Margins.TrimOpen
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentMargin
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairPersist
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairUpTo

/-!
# Pair members up to trimming form open sets

A pair member trimmed by some factor stays one, trimmed by a smaller factor, in the nearby
members of a family.  So the pair members up to trimming form open sets of parameters of all
families.

## Main results

* `TangleGeneral.Generation.isOpenMemberCondition_isPairUpTo`: openness.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (regridMember trimLo trimHi timesInside)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

open TangleGeneral.Excision (trimLo_lt_trimLo trimHi_lt_trimHi)

variable {k : ℕ} {K : Fin (k + 1) → ℕ}

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)}

/-- **Pair members up to trimming form open sets** of parameters of families of marked members. -/
theorem isOpenMemberCondition_isPairUpTo (G : MarkCondition k 1 (Fin (k + 1) → ℝ)) :
    IsOpenMemberCondition G π (IsPairUpTo (K := K)) := by
  intro P _ _ _ _ v hv
  refine isOpen_iff_mem_nhds.2 fun x ⟨r₁, hr₁, hx⟩ ↦ ?_
  have hf : IsMemberFamily 1 fun q ↦ (v q).base := hv.isTangFamily.isMemberFamily
  obtain ⟨F, hF⟩ := hf
  obtain ⟨N, hN⟩ := F.isFamily 0
  have hmem : ∀ q, (v q).base = F.member q := fun q ↦ (congrFun hF q).symm
  have h0 : ∀ q, ∀ e ∈ (v q).base.part 0, e.1 = 0 := fun q e he ↦
    hv.isTangFamily.fst_eq_zero q e (mem_iUnion.2 ⟨0, he⟩)
  set S := memberTimes fun q ↦ (v q).base
  set W : (Fin (k + 1) → ℝ) × P → Fin (k + 1) → ℝ :=
    fun p ↦ (markValue (v p.2) (0, p.1)).getD 0
  have hW : ContinuousOn W S := by
    obtain ⟨w, hw, hwl⟩ := exists_continuous_covector hv.isTangFamily
    refine continuousOn_iff_continuous_domRestrict.2 (hw.congr fun p ↦ ?_)
    obtain ⟨z, hz, hzw⟩ := hwl p
    change w p = (markValue (v p.1.2) (0, p.1.1)).getD 0
    simp [markValue, hz, hzw]
  -- the box of the family, over which it is closed
  set B : Set ((Fin (k + 1) → ℝ) × P) :=
    {p | ∀ i, p.1 i ∈ Ioo ((F.member p.2).lo i 0) ((F.member p.2).hi i (Fin.last _))} with hBdef
  have hB : IsOpen B := by
    simp only [hBdef, ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    exact (isOpen_lt ((F.grid.lo i 0).continuous.comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply i).comp continuous_fst)
        ((F.grid.hi i _).continuous.comp continuous_snd))
  have hcl : closure S ∩ B ⊆ S := by
    rintro ⟨y, q⟩ ⟨hy, hyB⟩
    change ((0 : ℕ → ℝ), y) ∈ (v q).base.part 0
    rw [hmem]
    refine hN.isClosed (((0 : ℕ → ℝ), y), q) ?_ hyB
    exact map_mem_closure (f := fun p : (Fin (k + 1) → ℝ) × P ↦
      ((((0 : ℕ → ℝ), p.1) : Canon.Bordism.Ambient (k + 1)), p.2)) (by fun_prop) hy
      fun p (hp : ((0 : ℕ → ℝ), p.1) ∈ (v p.2).base.part 0) ↦ by rwa [hmem] at hp
  obtain ⟨r₂, hr₂, hr₂₁⟩ := exists_between hr₁.1
  obtain ⟨r₃, hr₂₃, hr₃₁⟩ := exists_between hr₂₁
  have hr₁' : r₁ ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hr₁.1, hr₁.2.le⟩
  have hr₂' : r₂ ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hr₂, (hr₂₁.trans hr₁.2).le⟩
  have hr₃' : r₃ ∈ Ioc (0 : ℝ) 1 := ⟨hr₂'.1.trans hr₂₃, (hr₃₁.trans hr₁.2).le⟩
  have hlt : ∀ q i j, (F.member q).lo i j < (F.member q).hi i j := fun q i j ↦
    F.grid.lo_lt_hi i j q
  have hmlo : ∀ q i, Monotone ((F.member q).lo i) := fun q i ↦ F.grid.monotone_lo i q
  have hmhi : ∀ q i, Monotone ((F.member q).hi i) := fun q i ↦ F.grid.monotone_hi i q
  let A : ℝ → P → ∀ i, Fin (K i + 1) → ℝ := fun r q ↦ trimLo r (F.member q).lo (F.member q).hi
  let Z : ℝ → P → ∀ i, Fin (K i + 1) → ℝ := fun r q ↦ trimHi r (F.member q).lo (F.member q).hi
  rw [hmem] at hx
  have hslice : ∀ r q, memberSlice (regridMember (A r q) (Z r q) (F.member q)) =
      fibreSet S q ∩ {y | ∀ i, y i ∈ Ioo (A r q i 0) (Z r q i (Fin.last _))} := fun r q ↦ by
    ext y
    change _ ↔ ((0 : ℕ → ℝ), y) ∈ (v q).base.part 0 ∧ _
    rw [hmem]
    rfl
  have hxB : ∀ y : Fin (k + 1) → ℝ, (∀ i, y i ∈ Ioo (A r₁ x i 0) (Z r₁ x i (Fin.last _))) →
      (y, x) ∈ B := fun y hy i ↦
    ⟨(Excision.le_trimLo hr₁'.2 (hlt x i _).le).trans_lt (hy i).1,
      (hy i).2.trans_le (Excision.trimHi_le hr₁'.2 (hlt x i _).le)⟩
  have hnear := eventually_isPairMember_inter_box (W := W) (a := A r₁ x) (b := Z r₁ x)
    (a₀ := A r₃ x) (b₀ := Z r₃ x)
    (isFibrewiseSubmanifold_memberTimes hv.isTangFamily.isMemberFamily h0) hW hB hcl hxB
    (fun i j ↦ Excision.trimLo_lt_trimHi hr₃'.1 (hlt x i j))
    (fun i ↦ Excision.monotone_trimLo hr₃' (hmlo x i) (hmhi x i))
    (fun i ↦ Excision.monotone_trimHi hr₃' (hmlo x i) (hmhi x i))
    (fun i j ↦ trimLo_lt_trimLo hr₃₁ (hlt x i j)) (fun i j ↦ trimHi_lt_trimHi hr₃₁ (hlt x i j))
    (by rw [← hslice]; exact hx)
  have hcA : ∀ r i j, Continuous fun q ↦ A r q i j := fun r i j ↦
    (continuous_const.mul (F.grid.lo i j).continuous).add
      (continuous_const.mul (F.grid.hi i j).continuous)
  have hcZ : ∀ r i j, Continuous fun q ↦ Z r q i j := fun r i j ↦
    (continuous_const.mul (F.grid.lo i j).continuous).add
      (continuous_const.mul (F.grid.hi i j).continuous)
  have hle : ∀ᶠ q in 𝓝 x, ∀ i j, A r₃ x i j ≤ A r₂ q i j ∧ Z r₂ q i j ≤ Z r₃ x i j :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      (((hcA r₂ i j).continuousAt.eventually_const_lt (trimLo_lt_trimLo hr₂₃ (hlt x i j))).and
        ((hcZ r₂ i j).continuousAt.eventually_lt_const
          (trimHi_lt_trimHi hr₂₃ (hlt x i j)))).mono fun q h ↦ ⟨h.1.le, h.2.le⟩
  filter_upwards [hnear, hle] with q hq hle
  refine ⟨r₂, ⟨hr₂, hr₂₁.trans hr₁.2⟩, ?_⟩
  rw [hmem]
  change IsPairMember (A r₂ q) (Z r₂ q) (memberSlice (regridMember (A r₂ q) (Z r₂ q) (F.member q)))
    fun y ↦ W (y, q)
  have := hq.narrower (fun i j ↦ Excision.trimLo_lt_trimHi hr₂'.1 (hlt q i j))
    (fun i ↦ Excision.monotone_trimLo hr₂' (hmlo q i) (hmhi q i))
    (fun i ↦ Excision.monotone_trimHi hr₂' (hmlo q i) (hmhi q i))
    (fun i j ↦ (hle i j).1) (fun i j ↦ (hle i j).2)
  rw [hslice]
  convert this using 1
  ext y
  exact ⟨fun h ↦ ⟨⟨h.1, fun i ↦ ⟨(hle i 0).1.trans_lt (h.2 i).1,
    (h.2 i).2.trans_le (hle i _).2⟩⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

end TangleGeneral.Generation
