/-
Connected closed parts of a circle.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.ArcCell

/-!
# Connected closed parts of a circle

A closed connected part of a piecewise-linear circle with more than one point which is not the
whole circle is a cell of dimension one.

## Main results

* `HandleCalculus.exists_isPLCell_of_isPreconnected`: the arc.
* `HandleCalculus.isPreconnected_of_isPLCell`, `HandleCalculus.nontrivial_of_isPLCell`: cells.
-/

noncomputable section

open Set Canon Canon.Ends

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {A B R : Set E}

/-- A cell is connected. -/
theorem isPreconnected_of_isPLCell (h : IsPLCell n A B) : IsPreconnected A := by
  obtain ⟨j, hj, -⟩ := h
  rw [← hj.bijOn.image_eq]
  exact (convex_plBall _).isPreconnected.image _ hj.isPiecewiseAffineOn.1

/-- A cell has more than one point. -/
theorem nontrivial_of_isPLCell (h : IsPLCell n A B) : A.Nontrivial := by
  obtain ⟨j, hj, -⟩ := h
  have h1 : ∀ b : ℝ, |b| = 1 → (fun _ ↦ b : Fin (n + 1) → ℝ) ∈ plBall (n + 1) :=
    fun b hb _ ↦ hb.le
  have hp := h1 1 abs_one
  have hq := h1 (-1) (by simp)
  refine ⟨_, hj.bijOn.mapsTo hp, _, hj.bijOn.mapsTo hq, fun he ↦ ?_⟩
  have := congrFun (hj.bijOn.injOn hp hq he) 0
  norm_num at this

/-- A closed connected part of a circle with more than one point, not all of it, is a cell. -/
theorem exists_isPLCell_of_isPreconnected {ψ : (Fin 2 → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere 1) R) (hA : IsClosed A) (hAR : A ⊆ R)
    (hconn : IsPreconnected A) (hne : A.Nontrivial) (hout : ¬R ⊆ A) :
    ∃ B, IsPLCell 0 A B := by
  obtain ⟨z, hzR, hzA⟩ := not_subset.1 hout
  obtain ⟨u, hu, rfl⟩ := hψ.bijOn.surjOn hzR
  obtain ⟨γ, hγ, hinj, himg, h0, h4⟩ := exists_loop_plSphere hu
  set ρ : ℝ → E := fun t ↦ ψ (γ t)
  have hmaps : MapsTo γ (Icc 0 4) (plSphere 1) := fun t ht ↦ himg.subset (mem_image_of_mem _ ht)
  have hρ : IsPiecewiseAffineOn ρ (Icc 0 4) := hψ.isPiecewiseAffineOn.comp hγ hmaps
  have hρim : ρ '' Icc 0 4 = R := by
    rw [← image_image ψ γ, himg, hψ.bijOn.image_eq]
  have hρinj : InjOn ρ (Ico 0 4) := fun a ha b hb he ↦ hinj ha hb
    (hψ.bijOn.injOn (hmaps (Ico_subset_Icc_self ha)) (hmaps (Ico_subset_Icc_self hb)) he)
  set I := Icc (0 : ℝ) 4 ∩ ρ ⁻¹' A
  have hIc : IsCompact I := isCompact_Icc.of_isClosed_subset
    (hρ.1.preimage_isClosed_of_isClosed isClosed_Icc hA) inter_subset_left
  have hIsub : I ⊆ Ioo 0 4 := fun t ⟨ht, htA⟩ ↦ ⟨ht.1.lt_of_ne fun he ↦ hzA (by
    simpa [ρ, ← he, h0] using htA), ht.2.lt_of_ne fun he ↦ hzA (by simpa [ρ, he, h4] using htA)⟩
  have hIim : ρ '' I = A := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht ↦ ht.2) fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hρim.superset (hAR hx)
    exact ⟨t, ⟨ht, hx⟩, rfl⟩
  have hIinj : InjOn ρ I := hρinj.mono (hIsub.trans Ioo_subset_Ico_self)
  have hIconn : IsPreconnected I := by
    have hinvc : ContinuousOn (Function.invFunOn ρ I) A := hIim ▸
      continuousOn_of_leftInvOn hIc (hρ.1.mono inter_subset_left) hIinj.leftInvOn_invFunOn
    have := hconn.image _ hinvc
    rwa [show Function.invFunOn ρ I '' A = I by
      conv_lhs => rw [← hIim]
      exact hIinj.leftInvOn_invFunOn.image_image] at this
  obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := hne
  have hne' : I.Nonempty := (hIim.symm.subset hx₁).imp fun t ht ↦ ht.1
  set α := sInf I
  set β := sSup I
  have hI : I = Icc α β := Subset.antisymm
    (fun t ht ↦ ⟨csInf_le hIc.bddBelow ht, le_csSup hIc.bddAbove ht⟩)
    (hIconn.Icc_subset (hIc.sInf_mem hne') (hIc.sSup_mem hne'))
  have hαβ : α < β := by
    refine (hI.subset (hIc.sInf_mem hne')).2.lt_of_ne fun he ↦ h12 ?_
    obtain ⟨t, ht, rfl⟩ := hIim.symm.subset hx₁
    obtain ⟨t', ht', rfl⟩ := hIim.symm.subset hx₂
    obtain ⟨h1, h2⟩ := hI.subset ht
    obtain ⟨h1', h2'⟩ := hI.subset ht'
    rw [show t = t' by linarith]
  let a : (Fin 1 → ℝ) →ᴬ[ℝ] ℝ := (affineLine ((α + β) / 2) ((β - α) / 2)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).toContinuousAffineMap
  have ha : ∀ x, a x = x 0 * ((β - α) / 2) + (α + β) / 2 := fun x ↦ by
    simp [a, affineLine_apply]
  have habij : IsPiecewiseAffineBijOn a (plBall 1) I := by
    refine .of_affine a ⟨fun x hx ↦ ?_, fun x _ y _ he ↦ funext fun i ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hI, ha]
      have := abs_le.1 (hx 0)
      constructor <;> nlinarith
    · rw [ha, ha, add_left_inj, mul_left_inj' (by linarith)] at he
      rwa [Fin.fin_one_eq_zero i]
    · rw [hI] at ht
      refine ⟨fun _ ↦ (2 * t - α - β) / (β - α), fun _ ↦ ?_, ?_⟩
      · rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
        constructor <;> linarith [ht.1, ht.2]
      · rw [ha]
        field_simp [(sub_pos.2 hαβ).ne']
        ring
  exact ⟨_, ρ ∘ a, (IsPiecewiseAffineBijOn.mk (hρ.mono inter_subset_left)
    (by simpa only [hIim] using hIinj.bijOn_image)).comp habij, rfl⟩

end HandleCalculus
