/-
The coloured longitude on the skeins beside the torus of the knot, seen in the sphere.
-/
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Skein.CoreTwistChebyshev
import Canon.Lemmas.Skein.PeripheralAction.Existence
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Skeins

/-!
# The values of the coloured longitude

Seen in the sphere, the `n`-th colour of the longitude acting on `i` and `l` parallel copies of
the bands beside the torus of the knot is the threading of three nested slope bands of the
Clifford torus, up to a power of the eigenvalue of the full twist of that colour.

## Main results

* `ConjectureProofs.DAHA.inclusion_longitude_torusKnotSkein`.
-/

open Set Function Metric Skein Skein.QuantumTorus Skein.LaurentModel Polynomial Knot.SphereTube
open scoped Manifold ContDiff Real

noncomputable section

namespace ConjectureProofs.DAHA

/-- The eigenvalue of `k` full twists on the colour `n`. -/
def twistFactor (A : ℂˣ) (k : ℤ) (n : ℕ) : ℂˣ :=
  ((-1) ^ ((n : ℤ) - 1) * A ^ ((n : ℤ) ^ 2 - 1)) ^ k

section Union

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] {o' : Manifold.Orientation I' M'} {R : Type} [CommRing R]

/-- The union with parallel copies of spectator bands, applied to a threading along one band. -/
theorem unionRight_thread (A : Rˣ) {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {β : ℝ × ℝ → M}
    (hβ : IsBandFamily I fun _ : Fin 1 => β) (μ : Fin m → ℕ) (P : R[X]) :
    SkeinModule.unionRight o o' R A j (cable I' c μ)
        (threadFamily o A (fun _ : Fin 1 => P) fun _ => β) =
      threadFamily o' A (Fin.append (fun _ : Fin 1 => P) fun i => X ^ μ i)
        (Fin.append (fun (_ : Fin 1) p => j (β p)) c) := by
  obtain ⟨Λ, hΛ⟩ := KCF.exists_linearMap_thread_append (R := R) (A := A) (o := o) (o' := o')
    hj hinj ho hc hdisj fun i => X ^ μ i
  rw [← hΛ 1 (fun _ => β) _ hβ]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [thread_knot_add, map_add, map_add, hp, hq]
  | monomial k r =>
    rw [← smul_X_eq_monomial, thread_knot_smul, map_smul, map_smul,
      hΛ 1 (fun _ => β) _ hβ, thread_knot_X_pow, KCF.unionRight_mk_cable hj hinj ho hc hdisj hβ]
    congr 1
    rw [← thread_X_pow o' A (Fin.append (fun _ : Fin 1 => k) μ)]
    congr 1
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]
    | right i => rw [Fin.append_right, Fin.append_right]

end Union

/-- The band through the core of the open solid torus. -/
def coreBand (p : ℝ × ℝ) : (Circle × ℝ) × ℝ := ((Circle.exp (2 * π * p.1), p.2), 0)

/-- The band of slope `(1, 0)` on the shell of the solid torus moves onto the band through the
core. -/
theorem thread_coreBand (A : ℂˣ) (P : ℂ[X]) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => coreBand) ∧
      solidTorusPush ℂ A (aeval (torusThreaded ℂ A (1, 0)) P) =
        threadFamily (thickenedOrientation annulusOrientation) A (fun _ : Fin 1 => P)
          fun _ => coreBand := by
  set a : ℝ → ℝ → ℝ := fun u t => (1 - u) * Real.exp t + u * t
  set γ : ℝ → Circle := fun s => Circle.exp (2 * π * s)
  have hγsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hγ : IsCurveSystem (𝓡 1) fun _ : Fin 1 => γ := by
    refine ⟨fun _ => hγsm, fun _ s => ?_, fun _ s => ?_, fun _ s s' e => ?_,
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    · simp only [γ, mul_add, mul_one, Circle.exp_add_two_pi]
    · intro h0
      have h1 := mfderiv_comp s (g := Circle.exp) (f := fun s : ℝ => 2 * π * s)
        (contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero)
        ((contDiff_const.mul contDiff_id).contMDiff.mdifferentiableAt (n := 1) one_ne_zero)
      have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun s : ℝ => 2 * π * s) s = 0 := h0
      rw [h1, mfderiv_eq_fderiv] at h2
      have h3 := DFunLike.congr_fun h2 (1 : ℝ)
      have h4 : fderiv ℝ (fun s : ℝ => 2 * π * s) s (1 : ℝ) = 2 * π := by
        rw [fderiv_apply_one_eq_deriv]; simp
      refine smul_ne_zero Real.two_pi_pos.ne' (Manifold.circleExpVelocity_ne_zero (2 * π * s))
        ((Manifold.mfderiv_circleExp_apply (2 * π * s) (2 * π)).symm.trans ?_)
      exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * s)) h4).symm.trans h3
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e.symm
      exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)⟩
  have ha : ∀ u ∈ Icc (0 : ℝ) 1, IsLevelSystem fun _ : Fin 1 => a u := fun u hu =>
    ⟨fun _ => by fun_prop, fun _ t => by
      have h : HasDerivAt (a u) ((1 - u) * Real.exp t + u * 1) t :=
        ((Real.hasDerivAt_exp t).const_mul _).add ((hasDerivAt_id t).const_mul u)
      rw [h.deriv]
      rcases hu.2.eq_or_lt with rfl | h1
      · simp
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (Real.exp_pos t))
          (by linarith [hu.1]),
      fun i j hij => absurd (Subsingleton.elim i j) hij.ne⟩
  let B : ℝ → Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ := fun u _ p => (levelBand γ (a u) p, 0)
  have hB : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (B u) :=
    fun u hu => (isBandFamily_levelBand hγ (ha u hu)).comp_of_injOn (f := fun x => (x, (0 : ℝ)))
      (contMDiff_id.prodMk contMDiff_const) (fun x _ y _ h => congrArg Prod.fst h)
      (fun x _ => by
        refine LeftInverse.injective
          (g := mfderiv (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) Prod.fst (x, 0))
          fun v => ?_
        rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp x
          (g := (Prod.fst : (Circle × ℝ) × ℝ → Circle × ℝ)) (f := fun x => (x, (0 : ℝ)))
          mdifferentiableAt_fst (mdifferentiableAt_id.prodMk mdifferentiableAt_const)]
        exact DFunLike.congr_fun mfderiv_id v)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have hBsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => B p.1 0 p.2 :=
    ((hγsm.comp (contDiff_fst.comp contDiff_snd).contMDiff).prodMk
      (ContDiff.contMDiff (f := fun p : ℝ × ℝ × ℝ => a p.1 p.2.2) (by fun_prop))).prodMk
      contMDiff_const
  have e1 : B 1 = fun _ : Fin 1 => coreBand := by
    funext _ p
    simp [B, a, γ, levelBand, coreBand]
  have h0 : B 0 = fun _ : Fin 1 => Lens.shell ∘ torusSlopeBand 1 0 := by
    funext _ ⟨s, t⟩
    simp [B, a, γ, levelBand, torusSlopeBand, Lens.shell]
  refine ⟨e1 ▸ hB 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [← e1, ← thread_eq_of_family _ A (fun i => by
      obtain rfl := Subsingleton.elim i 0; exact hBsm) hB fun _ : Fin 1 => P, h0,
    ← thread_torusSlopeBand_eq_aeval A isCoprime_one_left P]
  exact SkeinModule.map_thread_comp Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell
    _ (isBandFamily_torusSlopeBand isCoprime_one_left)

/-- The threading along the three levels is the product of the threadings along their curves. -/
theorem thread_levelProfiles (A : ℂˣ) (i l : ℕ) (P : ℂ[X]) :
    threadFamily (thickenedOrientation Surface.torusOrientation) A ![X ^ i, P, X ^ l]
        (fun a => levelBand (levelCurves a) (levelProfiles a)) =
      torusThreaded ℂ A (1, -1) ^ i *
        (aeval (torusThreaded ℂ A (3, -4)) P * torusThreaded ℂ A (1, -1) ^ l) := by
  set b : Fin 3 → ℝ → ℝ :=
    ![Height.up, fun t => Height.down (Height.up t), fun t => Height.down (Height.down t)]
  have hb : IsLevelSystem b := by
    refine ⟨fun a => ?_, fun a t => ?_, fun a a' hlt t t' _ _ => ?_⟩
    · fin_cases a
      · exact Height.contDiff_up
      · exact Height.contDiff_down.comp Height.contDiff_up
      · exact Height.contDiff_down.comp Height.contDiff_down
    · fin_cases a
      exacts [Height.deriv_up_pos t, Height.deriv_down_comp_up_pos t,
        Height.deriv_down_comp_down_pos t]
    · have h₀ := Height.up_pos t
      have h₁ := Height.down_up_neg t
      have h₂ : Height.down (Height.up t') < 0 := Height.down_up_neg t'
      have h₃ := Height.down_down_lt_neg_one t'
      have h₄ := Height.neg_one_lt_down_up t
      fin_cases a <;> fin_cases a' <;> simp [b] at hlt ⊢ <;> linarith
  rw [thread_levelBand_eq Surface.torusOrientation A isCurveSystem_levelCurves
    isLevelSystem_levelProfiles hb]
  have h₁ : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  have h₃ : IsCoprime (3 : ℤ) (-4) := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have hu := isBandFamily_torusSlopeBand h₁
  have hK := isBandFamily_torusSlopeBand h₃
  set inner : Fin (1 + 1) → ℝ × ℝ → (Circle × Circle) × ℝ := Fin.append
    (fun (_ : Fin 1) p => ((torusSlopeBand 3 (-4) p).1, Height.up (torusSlopeBand 3 (-4) p).2))
    fun (_ : Fin 1) p => ((torusSlopeBand 1 (-1) p).1, Height.down (torusSlopeBand 1 (-1) p).2)
  have hin : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) inner := by
    have h := isBandFamily_levelBand
      (γ := fun a : Fin 2 => levelCurves a.succ) (a := ![Height.up, Height.down])
      ⟨fun a => isCurveSystem_levelCurves.1 _, fun a => isCurveSystem_levelCurves.2 _,
        fun a => isCurveSystem_levelCurves.3 _, fun a => isCurveSystem_levelCurves.4 _,
        fun a => isCurveSystem_levelCurves.5 _⟩
      ⟨fun a => by fin_cases a; exacts [Height.contDiff_up, Height.contDiff_down],
        fun a t => by fin_cases a; exacts [Height.deriv_up_pos t, Height.deriv_down_pos t],
        fun a a' hlt t t' _ _ => by
          have := Height.up_pos t
          have := Height.down_neg t'
          fin_cases a <;> fin_cases a' <;> simp at hlt ⊢; linarith⟩
    convert h using 1
    funext a p
    fin_cases a <;> rfl
  have e := thread_stack Surface.torusOrientation A hu hin (fun _ : Fin 1 => X ^ i)
    (Fin.append (fun _ : Fin 1 => P) fun _ : Fin 1 => (X : ℂ[X]) ^ l)
  rw [thread_stack Surface.torusOrientation A hK hu, thread_torusSlopeBand_eq_aeval A h₁,
    thread_torusSlopeBand_eq_aeval A h₁, thread_torusSlopeBand_eq_aeval A h₃, map_pow, map_pow,
    aeval_X] at e
  rw [← e]
  congr 1 <;> funext a
  · fin_cases a <;> rfl
  · funext p
    fin_cases a <;> rfl

/-- **The values.** The `n`-th colour of the longitude on the skein of `i` and `l` copies of the
side bands has in the sphere, up to the eigenvalue of some full twists, the value of a stack of
three slope bands of the Clifford torus. -/
theorem inclusion_longitude_torusKnotSkein (A : ℂˣ)
    (hA : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0)
    {ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule knot43 ℂ A)}
    (hρ : IsKnotPeripheralAction knot43 A ρ) :
    ∃ k : ℤ, ∀ i l n : ℕ,
      inclusionToSphere knot43 ℂ A
          (ρ (aeval (threaded A detForm (0, 1)) (Chebyshev.S ℂ ((n : ℤ) - 1)))
            (torusKnotSkein A i l)) =
        (((twistFactor A k n : ℂˣ) : ℂ) * torusKnotValue A
          ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ i)
          ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ l) n) •
          SkeinModule.mk (Manifold.sphereOrientation 3) ℂ A ∅ := by
  -- a tube of the knot away from the side bands
  set d : Fin 2 → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i p => levelBands (sideIndex i) p with hd_def
  have hd : IsBandFamily (𝓡 3) d :=
    isBandFamily_levelBands.reindex fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all [sideIndex]
  have hclosed : IsClosed (bandSet d) :=
    (⟨bandSet d, 2, d, hd, rfl⟩ :
      FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).isClosed_coe
  obtain ⟨T₀, hT₀, hpos, hsub⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    knot43 hclosed.isOpen_compl fun x hx => fun ⟨i, s, t, _, h⟩ =>
      levelBands_sideIndex_mem i (s, t) (by subst h; exact hx)
  set T := T₀.conj with hT_def
  have hT : T.IsZeroFramed := (Knot.Tube.isZeroFramed_conj_iff _).2 hT₀
  have h := T₀.isCollarOfEnd_tubeCollar_conj hpos
  obtain rfl : ρ = peripheralAction h ℂ A := hρ.unique ⟨T, hT, h, rfl⟩
  have hout : ∀ s w, ‖w‖ ≤ 1 → T 0 (s, w) ∉ bandSet d := fun s w hw hmem => by
    refine hsub (mem_iUnion.2 ⟨0, (s, starRingEnd ℂ w), ⟨trivial, ?_⟩, ?_⟩) hmem
    · simpa [mem_closedBall_zero_iff] using hw
    · exact (Knot.Tube.conj_apply T₀ 0 s w).symm
  -- the band of the longitude
  set j := tubeFill T (Real.exp (-(1 : ℝ)))
  have hjs := contMDiff_tubeFill T (Real.exp (-(1 : ℝ)))
  have hji := injective_tubeFill T (Real.exp_pos (-(1 : ℝ)))
  have hjp := preserves_tubeFill T h 1
  have hdisj : Disjoint (range j) (bandSet d) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := range_tubeFill_subset T (Real.exp_pos _) hx
    exact hout s w ((mem_ball_zero_iff.1 hw).le.trans (Real.exp_le_one_iff.2 (by norm_num))) hx'
  have hcb := (thread_coreBand A 1).1
  set c : Fin (1 + 2) → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Fin.append (fun (_ : Fin 1) p => levelBands 1 p) d
  set c' : Fin (1 + 2) → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Fin.append (fun (_ : Fin 1) p => j (coreBand p)) d
  let σ : Fin (1 + 2) ≃ Fin 3 := Equiv.swap 0 1
  have hcσ : c = fun i => levelBands (σ i) := by
    funext i p
    fin_cases i <;> rfl
  have hc : IsBandFamily (𝓡 3) c := by
    rw [hcσ]
    exact isBandFamily_levelBands.reindex σ.injective
  have hc' : IsBandFamily (𝓡 3) c' := (hcb.comp_append hjs hji hjp hd hdisj).1
  obtain ⟨k, hk⟩ := exists_zpow_smul_thread_update_chebyshevS (R := ℂ)
    (Manifold.sphereOrientation 3) finrank_euclideanSpace_fin A hc hc' (Fin.castAdd 2 0)
    (fun i hi => by
      induction i using Fin.addCases with
      | left i => exact absurd (congrArg _ (Subsingleton.elim i 0)) hi
      | right i => simp [c, c']) fun s => by
    simp only [c, c', Fin.append_left, coreBand, j, levelBands, levelBand, tubeFill_exp]
    rw [show discPoint (Real.exp (-(1 : ℝ))) 0 0 = 0 by
      apply Complex.ext <;> simp [discPoint], T.core, knot43_apply]
    simp only [levelCurves, levelProfiles, Matrix.cons_val_one, Matrix.cons_val_zero, zero_div,
      Torus.slopeParam]
    congr 3 <;> push_cast <;> ring_nf
  refine ⟨k, fun i l n => ?_⟩
  rcases n with _ | e
  · simp [torusKnotValue, Chebyshev.S_neg_one]
  rw [show ((e + 1 : ℕ) : ℤ) - 1 = (e : ℤ) by push_cast; ring]
  set P : ℂ[X] := Chebyshev.S ℂ (e : ℤ)
  set μ : Fin 2 → ℕ := ![i, l]
  -- through the thin solid torus of the tube
  have hmap : (cable (𝓡 3) sideBands μ).map
      ((Subtype.val : knot43.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∘
        Collar.shrink (tubeCollar T)) = cable (𝓡 3) d μ := by
    have hs := Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2
    have hsi := Collar.injective_shrink (e := tubeCollar T) h.2.1
    have hso := Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2
    refine SetLike.coe_injective ?_
    rw [FramedLink.coe_map ((contMDiff_subtype_val (n := ∞)).comp hs)
      (Subtype.val_injective.comp hsi) fun w =>
        ((Manifold.sphereOrientation 3).restrictOpens_preserves knot43.complement _).comp (hso w)
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp)), coe_cable_eq_bandSet_cableBands hd,
      show d = fun i p => Subtype.val (sideBands i p) from rfl, bandSet_cableBands_comp,
      ← coe_cable_eq_bandSet_cableBands isBandFamily_sideBands, image_comp]
    refine congrArg (image Subtype.val) ((image_congr fun x hx => ?_).trans (image_id _))
    rw [id_eq, Collar.shrink]
    by_cases hr : x ∈ range (tubeCollar T)
    · obtain ⟨p, rfl⟩ := hr
      rw [Collar.push_apply h.2.1, Collar.squeeze_of_nonpos]
      by_contra hp
      obtain ⟨i', s, t, ht, hx'⟩ := coe_cable_subset sideBands μ hx
      refine hout (Complex.arg (p.1.2 : ℂ)) ((Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ)) ?_
        ⟨i', s, t, ht, (congrArg Subtype.val hx').trans (coe_tubeCollar T p)⟩
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [not_le.1 hp]
    · exact Collar.push_of_notMem_range hr _
  rw [peripheralAction_aeval_longitude, torusKnotSkein, inclusion_collarAction_mk h ℂ A le_rfl,
    hmap, map_gluing_aeval_longitude]
  change SkeinModule.unionRight _ _ ℂ A j _ (solidTorusPush ℂ A _) = _
  rw [(thread_coreBand A P).2, unionRight_thread A hjs hji hjp hd hdisj hcb]
  -- the framing
  set Q : Fin (1 + 2) → ℂ[X] := Fin.append (fun _ : Fin 1 => 1) fun i => X ^ μ i
  have hQ : Fin.append (fun _ : Fin 1 => P) (fun i => X ^ μ i) =
      update Q (Fin.castAdd 2 0) P := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Subsingleton.elim i 0, Fin.append_left, update_self]
    | right i =>
      rw [update_of_ne fun h => (Nat.succ_ne_zero _) ((add_comm _ 1).trans (congrArg Fin.val h)),
        Fin.append_right]
      simp [Q]
  rw [hQ, show threadFamily (Manifold.sphereOrientation 3) A (update Q (Fin.castAdd 2 0) P) c' = _
    from hk Q e, ← hQ]
  -- the three levels of the Clifford torus
  set F : Fin 3 → ℂ[X] := ![X ^ i, P, X ^ l]
  have hF : Fin.append (fun _ : Fin 1 => P) (fun i => X ^ μ i) = fun i => F (σ i) := by
    funext i
    fin_cases i <;> rfl
  rw [hF, hcσ, KCF.thread_comp_equiv σ F levelBands]
  have hL := isBandFamily_levelBand isCurveSystem_levelCurves isLevelSystem_levelProfiles
  rw [show levelBands = fun i p => cliffordMap (levelBand (levelCurves i) (levelProfiles i) p)
      from rfl,
    ← SkeinModule.map_thread_comp contMDiff_cliffordMap injective_cliffordMap preserves_cliffordMap
      F hL, map_cliffordMap A hA, smul_smul, thread_levelProfiles]
  congr 2
  · rw [twistFactor]
    congr 2
    push_cast
    rw [show ((e : ℤ) + 1) - 1 = (e : ℤ) by ring, zpow_natCast, ← zpow_natCast A]
    congr 2
    push_cast
    ring
  · rw [torusKnotValue, LaurentModel.toLaurent_apply, map_mul, map_mul, map_pow, map_pow,
      ← AlgEquiv.coe_toAlgHom, ← aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
      torusIdentification_torusThreaded, torusIdentification_torusThreaded,
      Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow, mul_assoc]
    rw [show ((e + 1 : ℕ) : ℤ) - 1 = (e : ℤ) by push_cast; ring]

end ConjectureProofs.DAHA

end
