import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarRoots
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A sign of the points off finitely many paths with an even number of ends

If the ends of finitely many paths in the plane come in pairs, the product of the values of the
paths, divided by the product over the pairs, is `1` or `-1`, is constant on connected sets off the
paths and changes across every piece of an arc among them that is met by no other path.

## Main results

* `Canon.StringNet.PlanarWords.exists_pathSign`: the sign, as a Boolean.
-/

open Set Filter Topology Metric Complex

noncomputable section

namespace Canon.StringNet.PlanarWords

/-- A map of the plane with an invertible derivative preserves orientation exactly when the
determinant is positive. -/
theorem isPlaneOrientationPreservingAt_iff_det_pos {g : ℂ → ℂ} {p : ℂ} {A : ℂ ≃L[ℝ] ℂ}
    (hA : HasFDerivAt g (A : ℂ →L[ℝ] ℂ) p) (hc : ∀ᶠ z in 𝓝 p, ContinuousAt g z) :
    IsPlaneOrientationPreservingAt g p ↔ 0 < LinearMap.det (A.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.trans
      (A.trans Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv)
  have hL : HasFDerivAt (Complex.orthonormalBasisOneI.repr ∘ g ∘
      Complex.orthonormalBasisOneI.repr.symm)
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Complex.orthonormalBasisOneI.repr p) := by
    have h2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.comp p hA
    exact HasFDerivAt.comp (Complex.orthonormalBasisOneI.repr p)
      (f := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv)
      (by simpa using h2)
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.hasFDerivAt
  have hLc : ∀ᶠ y in 𝓝 (Complex.orthonormalBasisOneI.repr p), ContinuousAt
      (Complex.orthonormalBasisOneI.repr ∘ g ∘ Complex.orthonormalBasisOneI.repr.symm) y :=
    ((LinearIsometryEquiv.continuous (Complex.orthonormalBasisOneI.repr.symm)).tendsto'
      (Complex.orthonormalBasisOneI.repr p) p
      (LinearIsometryEquiv.symm_apply_apply _ p)).eventually hc |>.mono fun y hy =>
      (LinearIsometryEquiv.continuous _).continuousAt.comp
        (hy.comp (LinearIsometryEquiv.continuous _).continuousAt)
  refine (isOrientationPreservingAt_iff_det_pos hL hLc).trans (iff_of_eq (congrArg (0 < ·) ?_))
  exact LinearMap.det_conj (A.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
    Complex.orthonormalBasisOneI.repr.toLinearEquiv

variable {P : Type*} [Fintype P]

/-- For paths whose ends have the square root `N` of the product of their distances: a Boolean of
the points that is constant on connected sets off the paths and changes across each piece of an
arc met by no other path. -/
theorem exists_pathSign (γ : P → ℝ → ℂ) (hγ : ∀ p, ContinuousOn (γ p) (Icc 0 1)) {N : ℂ → ℂ}
    (hN : Continuous N) (hsq : ∀ z, N z ^ 2 = ∏ p, ((γ p 0 - z) * (γ p 1 - z))) :
    ∃ χ : ℂ → Bool,
      (∀ K : Set ℂ, IsPreconnected K → (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, γ p t ∉ K) →
        ∀ x ∈ K, ∀ y ∈ K, χ x = χ y) ∧
      ∀ p₀, IsArc (γ p₀) → ∀ (g : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ) (θ : ℝ → ℝ) (R : ℝ), 0 < R →
        ContinuousOn g (closedBall 0 R) → InjOn g (closedBall 0 R) →
        HasFDerivAt g (A : ℂ →L[ℝ] ℂ) 0 → ContinuousOn θ (Icc (-R) R) →
        StrictMonoOn θ (Icc (-R) R) → MapsTo θ (Icc (-R) R) (Icc 0 1) →
        (∀ x ∈ Icc (-R) R, γ p₀ (θ x) = g x) →
        (∀ z ∈ closedBall (0 : ℂ) R, ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, γ p t = g z →
          p = p₀ ∧ z.im = 0) →
        ∀ᶠ η : ℝ in 𝓝[>] 0, χ (g (η * I)) ≠ χ (g (-(η * I))) := by
  classical
  let f : ℂ → ℂ := fun z => (∏ p, rootProduct (γ p) 0 1 z) / N z
  have hN0 : ∀ {z}, (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, γ p t ≠ z) → N z ≠ 0 := fun {z} hz e => by
    have := hsq z
    rw [e, zero_pow two_ne_zero] at this
    obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.1 this.symm
    rcases mul_eq_zero.1 hp with h | h
    exacts [hz p 0 (by simp) (sub_eq_zero.1 h), hz p 1 (by simp) (sub_eq_zero.1 h)]
  have hf2 : ∀ {z}, (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, γ p t ≠ z) → f z ^ 2 = 1 := fun {z} hz => by
    simp only [f, div_pow, ← Finset.prod_pow, rootProduct_sq zero_le_one (hγ _) (hz _)]
    rw [← hsq z]
    exact div_self (pow_ne_zero _ (hN0 hz))
  refine ⟨fun z => decide (f z = 1), fun K hK hoff x hx y hy => ?_,
    fun p₀ harc g A θ R hR hgc hgi hA hθc hθm hθ he honly => ?_⟩
  · have hz : ∀ z ∈ K, ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, γ p t ≠ z := fun z hz p t ht e =>
      hoff p t ht (e ▸ hz)
    have hc : ContinuousOn f K := fun z hzK => ContinuousAt.continuousWithinAt <|
      (tendsto_finsetProd _ fun p _ =>
        continuousAt_rootProduct zero_le_one (hγ p) (hz z hzK p)).div hN.continuousAt
        (hN0 (hz z hzK))
    have e : f x = f y := by
      rcases hK.eq_or_eq_neg_of_sq_eq (g := fun _ => (1 : ℂ)) hc continuousOn_const
          (fun z hzK => by simp [hf2 (hz z hzK)]) (fun {_} _ => one_ne_zero) with e | e
      · rw [e hx, e hy]
      · simp only [e hx, e hy, Pi.neg_apply]
    simp [e]
  · have m0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
    have hs : θ 0 ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hθ ⟨le_rfl, by linarith⟩).1.trans_lt (hθm ⟨le_rfl, by linarith⟩ m0 (by linarith)),
        (hθm m0 ⟨by linarith, le_rfl⟩ hR).trans_le (hθ ⟨by linarith, le_rfl⟩).2⟩
    have hg0 : γ p₀ (θ 0) = g 0 := by simpa using he 0 m0
    -- the ends and the other paths miss the point
    have hmiss : ∀ p, p ≠ p₀ → ∀ t ∈ Icc (0 : ℝ) 1, γ p t ≠ g 0 := fun p hp t ht e =>
      hp (honly 0 (mem_closedBall_self hR.le) p t ht e).1
    have hNg : N (g 0) ≠ 0 := fun e => by
      have := hsq (g 0)
      rw [e, zero_pow two_ne_zero] at this
      obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.1 this.symm
      rcases mul_eq_zero.1 hp with h | h <;> replace h := sub_eq_zero.1 h <;>
        obtain rfl := (honly 0 (mem_closedBall_self hR.le) p _ (by simp) h).1
      · exact harc.ne 0 (θ 0) le_rfl hs.1 hs.2.le (.inr hs.2) (h.trans hg0.symm)
      · exact harc.ne (θ 0) 1 hs.1.le hs.2 le_rfl (.inl hs.1) (hg0.trans h.symm)
    let rest : ℂ → ℂ := fun z => (∏ p ∈ Finset.univ.erase p₀, rootProduct (γ p) 0 1 z) / N z
    have hrest : ContinuousAt rest (g 0) :=
      (tendsto_finsetProd _ fun p hp => continuousAt_rootProduct zero_le_one (hγ p)
        (hmiss p (Finset.ne_of_mem_erase hp))).div hN.continuousAt hNg
    have hrest0 : rest (g 0) ≠ 0 := by
      refine div_ne_zero (Finset.prod_ne_zero_iff.2 fun p hp e => ?_) hNg
      have := rootProduct_sq zero_le_one (hγ p) (hmiss p (Finset.ne_of_mem_erase hp))
      rw [e, zero_pow two_ne_zero] at this
      rcases mul_eq_zero.1 this.symm with h | h
      exacts [hmiss p (Finset.ne_of_mem_erase hp) 0 (by simp) (sub_eq_zero.1 h),
        hmiss p (Finset.ne_of_mem_erase hp) 1 (by simp) (sub_eq_zero.1 h)]
    have hfsplit : ∀ z, f z = rootProduct (γ p₀) 0 1 z * rest z := fun z => by
      simp only [f, rest]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀), mul_div_assoc]
    have hI : ∀ η : ℝ, 0 < η → η ≤ R → (η : ℂ) * I ∈ closedBall (0 : ℂ) R := fun η h₁ h₂ => by
      simp [abs_of_pos h₁, h₂]
    have hgIc : ∀ {h : ℂ → ℂ}, ContinuousOn h (closedBall 0 R) →
        Tendsto (fun η : ℝ => h (η * I)) (𝓝[>] 0) (𝓝 (h 0)) := fun {h} hc => by
      refine (hc.continuousAt (closedBall_mem_nhds _ hR)).tendsto.comp ?_
      have : Continuous fun η : ℝ => (η : ℂ) * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    -- the two limits, seen from a positive parametrisation `h`
    have key : ∀ (h : ℂ → ℂ), ContinuousOn h (closedBall 0 R) → InjOn h (closedBall 0 R) →
        IsPlaneOrientationPreservingAt h 0 → h 0 = g 0 →
        (∀ x ∈ Icc (-R) R, γ p₀ (θ x) = h x) →
        (∀ z ∈ closedBall (0 : ℂ) R, ∀ t ∈ Icc (0 : ℝ) 1, γ p₀ t = h z → z.im = 0) →
        Tendsto (fun η : ℝ => f (h (η * I))) (𝓝[>] 0)
          (𝓝 (sideValue (γ p₀) (θ 0) * rest (g 0))) := by
      intro h hc hi ho h0 hhe hoff
      refine ((harc.tendsto_rootProduct_left hR hc hi ho hθc hθm hθ hhe
        fun t ht η h₁ h₂ e => ?_).mul
        (hrest.tendsto.comp (h0 ▸ hgIc hc))).congr fun η => (hfsplit _).symm
      have := hoff _ (hI η h₁ h₂) t ht e
      simp at this
      exact h₁.ne' this
    have key' : ∀ (h : ℂ → ℂ), ContinuousOn h (closedBall 0 R) → InjOn h (closedBall 0 R) →
        IsPlaneOrientationPreservingAt (fun z => h (-z)) 0 → h 0 = g 0 →
        (∀ x ∈ Icc (-R) R, γ p₀ (θ x) = h x) →
        (∀ z ∈ closedBall (0 : ℂ) R, ∀ t ∈ Icc (0 : ℝ) 1, γ p₀ t = h z → z.im = 0) →
        Tendsto (fun η : ℝ => f (h (-(η * I)))) (𝓝[>] 0)
          (𝓝 (-(sideValue (γ p₀) (θ 0) * rest (g 0)))) := by
      intro h hc hi ho h0 hhe hoff
      have hm : MapsTo (fun z : ℂ => -z) (closedBall 0 R) (closedBall 0 R) := fun z hz => by
        simpa using hz
      have hneg : ∀ x ∈ Icc (-R) R, -x ∈ Icc (-R) R := fun x hx =>
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hlim := harc.reverse.tendsto_rootProduct_left (g := fun z => h (-z))
        (φ := fun x => 1 - θ (-x)) hR (hc.comp continuous_neg.continuousOn hm)
        (fun a ha b hb e => neg_injective (hi (hm ha) (hm hb) e)) ho
        (continuousOn_const.sub (hθc.comp continuous_neg.continuousOn hneg))
        (fun a ha b hb hab => by
          have := hθm (hneg b hb) (hneg a ha) (by linarith)
          simp only
          linarith)
        (fun x hx => ⟨by linarith [(hθ (hneg x hx)).2], by linarith [(hθ (hneg x hx)).1]⟩)
        (fun x hx => by simpa using hhe (-x) (hneg x hx))
        (fun t ht η h₁ h₂ e => by
          have := hoff _ (hm (hI η h₁ h₂)) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ e
          simp at this
          exact h₁.ne' this)
      simp only [neg_zero] at hlim
      rw [harc.sideValue_reverse hs] at hlim
      rw [show -(sideValue (γ p₀) (θ 0) * rest (g 0)) =
        -sideValue (γ p₀) (θ 0) * rest (g 0) by ring]
      refine (hlim.mul (hrest.tendsto.comp (?_ : Tendsto (fun η : ℝ => h (-(η * I))) _ _))).congr'
        ?_
      · have := hgIc (h := fun z => h (-z)) (hc.comp continuous_neg.continuousOn hm)
        simpa [h0] using this
      · filter_upwards [Ioc_mem_nhdsGT hR] with η hη
        simp only [Function.comp_apply, hfsplit]
        rw [rootProduct_reverse (hγ p₀) fun t ht e => ?_]
        have := hoff _ (hm (hI η hη.1 hη.2)) t ht e
        simp at this
        exact hη.1.ne' this
    set S := sideValue (γ p₀) (θ 0) * rest (g 0)
    have hS : S ≠ 0 := mul_ne_zero (fun e => by
      have := harc.sideValue_sq hs
      rw [e, zero_pow two_ne_zero] at this
      rcases mul_eq_zero.1 this.symm with h | h
      exacts [harc.ne 0 (θ 0) le_rfl hs.1 hs.2.le (.inr hs.2) (sub_eq_zero.1 h),
        harc.ne (θ 0) 1 hs.1.le hs.2 le_rfl (.inl hs.1) (sub_eq_zero.1 h).symm]) hrest0
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt g z :=
      Filter.mem_of_superset (ball_mem_nhds 0 hR) fun z hz =>
        hgc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have hoff₀ : ∀ z ∈ closedBall (0 : ℂ) R, ∀ t ∈ Icc (0 : ℝ) 1, γ p₀ t = g z → z.im = 0 :=
      fun z hz t ht e => (honly z hz p₀ t ht e).2
    have hdet0 : LinearMap.det (A.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ≠ 0 :=
      A.toLinearEquiv.isUnit_det'.ne_zero
    let N₁ : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.neg ℝ
    have hcomp : ∀ (T : ℂ ≃L[ℝ] ℂ), HasFDerivAt (fun z => g (T z))
        ((T.trans A : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) 0 := fun T => by
      have := HasFDerivAt.comp (0 : ℂ) (f := ⇑T) (by simpa using hA) T.hasFDerivAt
      exact this
    have hdet : ∀ (T : ℂ ≃L[ℝ] ℂ),
        LinearMap.det ((T.trans A).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
          LinearMap.det (A.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) *
            LinearMap.det (T.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := fun T => by
      rw [← LinearMap.det_comp]; rfl
    have hevT : ∀ (T : ℂ ≃L[ℝ] ℂ), ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (fun w => g (T w)) z := fun T =>
      ((T.continuous.tendsto' 0 0 (map_zero T)).eventually hev).mono fun z hz =>
        hz.comp T.continuous.continuousAt
    have hdetN : LinearMap.det (N₁.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = 1 := by
      rw [show (N₁.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = (-1 : ℝ) • LinearMap.id by ext; simp [N₁],
        LinearMap.det_smul, Complex.finrank_real_complex, LinearMap.det_id]
      norm_num
    -- the two sides have opposite limits
    obtain ⟨σ, hσ, hleft, hright⟩ : ∃ σ : ℂ, σ ≠ 0 ∧
        Tendsto (fun η : ℝ => f (g (η * I))) (𝓝[>] 0) (𝓝 σ) ∧
        Tendsto (fun η : ℝ => f (g (-(η * I)))) (𝓝[>] 0) (𝓝 (-σ)) := by
      rcases hdet0.lt_or_gt with hneg | hpos
      · -- the conjugate parametrisation is the positive one
        let C : ℂ ≃L[ℝ] ℂ := Complex.conjCLE
        have hdetC : LinearMap.det (C.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 := Complex.det_conjAe
        have hm : MapsTo (fun z : ℂ => C z) (closedBall 0 R) (closedBall 0 R) := fun z hz => by
          simpa [C] using hz
        have hpc : IsPlaneOrientationPreservingAt (fun z => g (C z)) 0 :=
          (isPlaneOrientationPreservingAt_iff_det_pos (hcomp C) (hevT C)).2 (by
            rw [hdet, hdetC]; linarith)
        have hpn : IsPlaneOrientationPreservingAt (fun z => g (C (-z))) 0 := by
          have := (isPlaneOrientationPreservingAt_iff_det_pos (hcomp (N₁.trans C))
            (hevT (N₁.trans C))).2 (by
              rw [hdet, show LinearMap.det ((N₁.trans C).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
                LinearMap.det (C.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) *
                  LinearMap.det (N₁.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) by rw [← LinearMap.det_comp]; rfl,
                hdetC, hdetN]
              linarith)
          exact this
        have hCx : ∀ x ∈ Icc (-R) R, γ p₀ (θ x) = g (C x) := fun x hx => by
          simpa [C] using he x hx
        have hCoff : ∀ z ∈ closedBall (0 : ℂ) R, ∀ t ∈ Icc (0 : ℝ) 1,
            γ p₀ t = g (C z) → z.im = 0 := fun z hz t ht e => by
          simpa [C] using hoff₀ _ (hm hz) t ht e
        have h₁ := key _ (hgc.comp C.continuous.continuousOn hm)
          (fun a ha b hb e => C.injective (hgi (hm ha) (hm hb) e)) hpc (by simp) hCx hCoff
        have h₂ := key' _ (hgc.comp C.continuous.continuousOn hm)
          (fun a ha b hb e => C.injective (hgi (hm ha) (hm hb) e)) hpn (by simp) hCx hCoff
        refine ⟨-S, neg_ne_zero.2 hS, ?_, ?_⟩
        · simpa [C] using h₂
        · rw [neg_neg]
          simpa [C] using h₁
      · exact ⟨S, hS, key g hgc hgi
            ((isPlaneOrientationPreservingAt_iff_det_pos hA hev).2 hpos) rfl he hoff₀,
          key' g hgc hgi ((isPlaneOrientationPreservingAt_iff_det_pos (hcomp N₁) (hevT N₁)).2
            (by rw [hdet, hdetN, mul_one]; exact hpos)) rfl he hoff₀⟩
    filter_upwards [(hleft.sub hright).eventually_ne (show σ - -σ ≠ 0 by
      rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero two_ne_zero hσ),
      Ioc_mem_nhdsGT hR] with η hne hη
    have hz : ∀ z ∈ closedBall (0 : ℂ) R, z.im ≠ 0 → f (g z) = 1 ∨ f (g z) = -1 :=
      fun z hz him => sq_eq_one_iff.1 (hf2 fun p t ht e => him (honly z hz p t ht e).2)
    rcases hz _ (hI η hη.1 hη.2) (by simp [hη.1.ne']) with e | e <;>
      rcases hz _ (show -((η : ℂ) * I) ∈ closedBall (0 : ℂ) R by simpa using hI η hη.1 hη.2)
        (by simp [hη.1.ne']) with e' | e' <;>
      simp [e, e'] at hne ⊢ <;> norm_num

end Canon.StringNet.PlanarWords
