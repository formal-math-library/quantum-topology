import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Excision.Proofs.CutTrim

/-!
# Shrinking by a variable rate

A family shrunk along a continuous positive parameter is roomy: the shrunk intervals are mixtures
of the old ones, over which it is cut, and of the fully shrunk ones, over whose enlargements it is
cut too.  A smooth family whose intervals move smoothly into themselves is smooth, so one shrunk
along a smooth parameter is.

## Main results

* `TangleGeneral.Continuous.isRoomyFamily_shrink_of_pos`
* `TangleGeneral.Continuous.exists_regrid`, `exists_shrink_of_isSmooth`
* `TangleGeneral.Continuous.TangMember.shrink_of_nonpos`
-/

open Set Filter
open Canon.Bordism
open TangleGeneral.Excision (regridMember timesInside)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

open HigherBord HigherBord.FamilyMember

section Family

variable {n d m l : ℕ} {k : Fin d → ℕ} {P : Type} [TopologicalSpace P]

/-- **A family shrunk along a positive parameter is roomy.** -/
theorem isRoomyFamily_shrink_of_pos {v : P → FamilyMember d m k}
    (hv : IsMemberFamily n v) (θ : C(P, ℝ)) (hθ : ∀ s, 0 < θ s) :
    IsRoomyFamily fun s ↦ (v s).shrink (θ s) := by
  obtain ⟨F, rfl⟩ := hv
  have h₁ := IsMemberFamily.isRoomyFamily_shrink_one (v := F.member) ⟨F, rfl⟩
  have hlt : ∀ s i j, (F.member s).lo i j < (F.member s).hi i j := fun s i j ↦
    F.grid.lo_lt_hi i j s
  let ψ : P → ℝ := fun s ↦ Real.smoothTransition (θ s)
  have hψ : ∀ s, 0 < ψ s ∧ ψ s ≤ 1 := fun s ↦
    ⟨Real.smoothTransition.pos_of_pos (hθ s), Real.smoothTransition.le_one _⟩
  have hlo : ∀ s i j, ((F.member s).shrink (θ s)).lo i j =
      (1 - ψ s) * (F.member s).lo i j + ψ s * ((F.member s).shrink 1).lo i j := fun s i j ↦ by
    simp only [FamilyMember.shrink, Real.smoothTransition.one, ψ]
    ring
  have hhi : ∀ s i j, ((F.member s).shrink (θ s)).hi i j =
      (1 - ψ s) * (F.member s).hi i j + ψ s * ((F.member s).shrink 1).hi i j := fun s i j ↦ by
    simp only [FamilyMember.shrink, Real.smoothTransition.one, ψ]
    ring
  refine ⟨fun s i ↦ ⟨fun j j' hj ↦ ?_, fun j j' hj ↦ ?_⟩, fun s₀ ↦ ?_⟩
  · rw [hlo, hlo]
    exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (F.grid.monotone_lo i s hj.le) (sub_nonneg.2 (hψ s).2))
      (mul_lt_mul_of_pos_left ((h₁.1 s i).1 hj) (hψ s).1)
  · rw [hhi, hhi]
    exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (F.grid.monotone_hi i s hj.le) (sub_nonneg.2 (hψ s).2))
      (mul_lt_mul_of_pos_left ((h₁.1 s i).2 hj) (hψ s).1)
  obtain ⟨δ, hδ, hev⟩ := h₁.2 s₀
  have hψc : ∀ᶠ s in 𝓝 s₀, ψ s₀ / 2 < ψ s :=
    (Real.smoothTransition.continuous.comp θ.continuous).continuousAt.eventually_const_lt
      (half_lt_self (hψ s₀).1)
  refine ⟨ψ s₀ / 2 * δ, mul_pos (half_pos (hψ s₀).1) hδ, ?_⟩
  filter_upwards [hev, hψc] with s hs hψs
  intro β e he i j hj
  rw [hlo, hhi] at hj
  have hδ' : ψ s₀ / 2 * δ ≤ ψ s * δ := mul_le_mul_of_nonneg_right hψs.le hδ.le
  have hin := shrink_lo_lt_hi (hlt s) 1 i j
  have hl := lo_le_shrink_lo (hlt s) 1 i j
  have hh := shrink_hi_le_hi (hlt s) 1 i j
  obtain ⟨N, hN⟩ := F.isFamily β
  rcases lt_or_ge (e.2 i) ((F.member s).lo i j) with h | h
  · refine hs β e he i j ⟨?_, by linarith⟩
    by_contra! hc
    have a₁ := mul_lt_mul_of_pos_left hc (hψ s).1
    have a₂ := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 (hψ s).2)
    nlinarith [hj.1]
  rcases lt_or_ge ((F.member s).hi i j) (e.2 i) with h' | h'
  · refine hs β e he i j ⟨by linarith, ?_⟩
    by_contra! hc
    have a₁ := mul_lt_mul_of_pos_left hc (hψ s).1
    have a₂ := mul_le_mul_of_nonneg_left h'.le (sub_nonneg.2 (hψ s).2)
    nlinarith [hj.2]
  · exact hN.submersive (e, s) he i j ⟨h, h'⟩

/-- **A smooth family whose intervals move smoothly into themselves is smooth**, its parts cut
down to the new box. -/
theorem exists_regrid (p : StablePBordTuple n d m k l)
    (J : ∀ i, IntSimplex (k i) l)
    (hle : ∀ i j s, (p.1.1 i).a j s ≤ (J i).a j s ∧ (J i).b j s ≤ (p.1.1 i).b j s) :
    ∃ q : StablePBordTuple n d m k l, q.toFamily.member = fun s ↦
      regridMember (fun i j ↦ (J i).a j s) (fun i j ↦ (J i).b j s) (p.toFamily.member s) := by
  obtain ⟨N, h⟩ := p.2.1
  choose σ hσI hσM using h
  have hJ : boxFamily J ⊆ boxFamily p.1.1 := fun q hq i ↦
    ⟨(hle i 0 q.2).1.trans_lt (hq i).1, (hq i).2.trans_le (hle i _ q.2).2⟩
  refine ⟨⟨(J, fun β ↦ p.1.2 β ∩ Prod.snd ⁻¹' boxFamily J), ⟨N, fun β ↦ ⟨
    { I := J
      M := (σ β).M ∩ Prod.snd ⁻¹' boxFamily J
      subset_box := fun x hx ↦ hx.2
      isBounded := (σ β).simplicial_isBounded _
      isClosed := fun x hx hb ↦
        ⟨(σ β).isClosed x (closure_mono inter_subset_left hx) (hσI β ▸ hJ hb), hb⟩
      proper := fun C hC hCc ↦ by
        rw [inter_assoc, show Prod.snd ⁻¹' boxFamily J ∩ Prod.snd ⁻¹' C =
            (Prod.snd ⁻¹' C : Set (Total N d l)) from inter_eq_right.2 (preimage_mono hC)]
        exact (σ β).proper C (hσI β ▸ hC.trans hJ) hCc
      submersion := fun x hx ↦ (σ β).simplicial_submersion J x hx.1 hx.2
      cut_submersive := fun i j x hx h₁ h₂ ↦ by
        obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box N J
        rw [Total.image_inter_box (σ β).M J hW]
        exact ((σ β).cut_submersive i j x hx.1 (hσI β ▸ (hle i j x.2.2).1.trans h₁)
          (hσI β ▸ h₂.trans (hle i j x.2.2).2)).inter_open hWo ((hW x).2 hx.2) },
    rfl, (Total.toInf_image_inter (σ β).M _).trans (by rw [hσM β])⟩⟩,
    fun β β' hne ↦ (p.2.2 hne).mono inter_subset_left inter_subset_left⟩, ?_⟩
  rfl

/-- **A smooth family shrunk along a smooth parameter is smooth.** -/
theorem exists_shrink_of_isSmooth (p : StablePBordTuple n d m k l)
    {θ : ExtSimplex l → ℝ} (hθ : ExtSimplex.IsSmooth θ) :
    ∃ q : StablePBordTuple n d m k l,
      q.toFamily.member = fun s ↦ (p.toFamily.member s).shrink (θ s) := by
  let μ := p.toFamily.member
  have hlt : ∀ s i j, (μ s).lo i j < (μ s).hi i j := fun s i j ↦ (p.1.1 i).lt j s
  obtain ⟨F, hF⟩ := IsMemberFamily.shrink ⟨p.toFamily, rfl⟩
    ⟨θ, continuous_of_isSmooth hθ⟩
  have hψ : ExtSimplex.IsSmooth fun s ↦ Real.smoothTransition (θ s) :=
    hθ.comp_contDiff Real.smoothTransition.contDiff
  let J : ∀ i, IntSimplex (k i) l := fun i ↦
    { a := fun j s ↦ ((μ s).shrink (θ s)).lo i j
      b := fun j s ↦ ((μ s).shrink (θ s)).hi i j
      smooth_a := fun j ↦ ((p.1.1 i).smooth_a j).add
        (hψ.mul ((ExtSimplex.isSmooth_const _).mul (p.isSmooth_gap i)))
      smooth_b := fun j ↦ ((p.1.1 i).smooth_b j).sub
        (hψ.mul ((ExtSimplex.isSmooth_const _).mul (p.isSmooth_gap i)))
      lt := fun j s ↦ shrink_lo_lt_hi (hlt s) _ i j
      a_mono := fun j j' h s ↦ by
        have h' := F.grid.monotone_lo i s h
        rwa [show (fun j ↦ F.grid.lo i j s) = fun j ↦ (F.member s).lo i j from rfl, hF] at h'
      b_mono := fun j j' h s ↦ by
        have h' := F.grid.monotone_hi i s h
        rwa [show (fun j ↦ F.grid.hi i j s) = fun j ↦ (F.member s).hi i j from rfl, hF] at h' }
  obtain ⟨q, hq⟩ := exists_regrid p J fun i j s ↦
    ⟨lo_le_shrink_lo (hlt s) _ i j, shrink_hi_le_hi (hlt s) _ i j⟩
  refine ⟨q, hq.trans (funext fun s ↦ FamilyMember.ext rfl rfl (funext fun β ↦ ?_))⟩
  refine inter_eq_left.2 fun e he i ↦ ?_
  obtain ⟨N, hN⟩ := p.toFamily.isFamily β
  have h := hN.mem_box (e, s) he i
  change ((μ s).shrink (θ s)).lo i 0 < e.2 i ∧
    e.2 i < ((μ s).shrink (θ s)).hi i (Fin.last (k i))
  simp only [FamilyMember.shrink, Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    Fin.val_last, sub_self, sub_zero]
  exact h

end Family

variable {k n : ℕ} {K : Fin (k + n) → ℕ}

/-- Shrinking by a parameter which is not positive changes nothing. -/
theorem TangMember.shrink_of_nonpos {Y : Type} [TopologicalSpace Y] {ρ : C(Y, Plane k n)}
    {t : ℝ} (ht : t ≤ 0) (μ : TangMember ρ K) : μ.shrink t = μ := by
  refine TangMember.ext (FamilyMember.ext ?_ ?_ rfl) rfl <;> funext i j <;>
    simp [TangMember.shrink, FamilyMember.shrink, Real.smoothTransition.zero_of_nonpos ht]

end TangleGeneral.Continuous
