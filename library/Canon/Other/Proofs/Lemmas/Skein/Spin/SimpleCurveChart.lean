import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.PositiveNormal
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Spin.DetourLoop
import Canon.Other.Proofs.Lemmas.Skein.VerticalShadow.Lift
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.Thickening
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A transverse field and an adapted chart of an immersed closed curve

An immersed closed curve of an oriented surface carries a field of vectors transverse to it. If
its point of parameter zero is simple there is a chart there whose first axis follows the curve
with its parameter near the centre and has that field along it, and which meets the curve there
only on the axis. So the field is the right loop of a splice pair with the resting loop at its
value at zero.
-/

noncomputable section

open Set Function Filter Topology Metric Module Bundle
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- An immersed closed curve of an oriented surface carries a periodic field transverse to it. -/
theorem exists_transverse_field (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγper : Periodic γ 1)
    (himm : ∀ t, curveVelocity I γ t ≠ 0) :
    ∃ W : ℝ → TangentBundle I F, ContMDiff 𝓘(ℝ) I.tangent ∞ W ∧ Periodic W 1 ∧
      (∀ t, (W t).proj = γ t) ∧ ∀ t, LinearIndependent ℝ ![curveVelocity I γ t, (W t).2] := by
  have hE3 : finrank ℝ (E × ℝ) = 3 := by simp [hE]
  set b := fun t => liftPoint I (γ t) middleHeight 1
  have hv : ∀ t, curveVelocity (I.prod 𝓘(ℝ)) (fun u => (b u).proj) t =
      ((curveVelocity I γ t, (0 : ℝ)) : E × ℝ) := fun t => by
    show mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun u => (γ u, middleHeight)) t (1 : ℝ) = _
    rw [mfderiv_prodMk (hγ.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
    rfl
  obtain ⟨q, hq, hqper, hqp, hpos⟩ := exists_positive_normal hE3 (thickeningOrientation o)
    (b := b) (contMDiff_liftPoint hγ contDiff_const 1) (fun t => by simp only [b, hγper t])
    fun t => by
      rw [hv]
      refine LinearIndependent.pair_iff.2 fun x y h => ?_
      let V : E := curveVelocity I γ t
      have h' : x • (V, (0 : ℝ)) + y • ((0 : E), (1 : ℝ)) = 0 := h
      obtain ⟨h1, h2⟩ : x • V = 0 ∧ y = 0 := by simpa using h'
      exact ⟨(smul_eq_zero.1 h1).resolve_right (himm t), h2⟩
  refine ⟨fun t => (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval (q t)).1,
    contMDiff_fst.comp (contMDiff_equivTangentBundleProd.comp hq),
    fun t => by simp only [hqper t], fun t => congrArg Prod.fst (hqp t), fun t => ?_⟩
  obtain ⟨f, hf, -, hfpos⟩ := hpos t
  have hli : LinearIndependent ℝ (triple hE3
      (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (b u).proj) t : E × ℝ)
      ((b t).2 : E × ℝ) ((q t).2 : E × ℝ)) := by
    by_contra hn
    exact hfpos.ne' (f.map_linearDependent _ hn)
  have hli' := (linearIndependent_triple_iff hE3).1 hli
  rw [hv] at hli'
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h := Fintype.linearIndependent_iff.1 hli' ![x, -y * ((q t).2 : E × ℝ).2, y] ?_
  · exact ⟨h 0, h 2⟩
  · refine Prod.ext ?_ ?_
    · simp only [Fin.sum_univ_three, Prod.fst_add, Prod.smul_fst, Prod.fst_zero]
      show x • @id E (curveVelocity I γ t) + (-y * _) • (0 : E) + y • ((q t).2 : E × ℝ).1 = 0
      rw [smul_zero, add_zero]
      exact hxy
    · simp only [Fin.sum_univ_three, Prod.snd_add, Prod.smul_snd, Prod.snd_zero]
      simp [b]

variable [BoundarylessManifold I F] [T2Space F]

/-- A field transverse to an immersed closed curve whose point of parameter zero is simple is
the right loop of a splice pair. -/
theorem exists_splicePair_transverse (hE : finrank ℝ E = 2) {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγper : Periodic γ 1)
    (hsimple : ∀ t, γ t = γ 0 → ∃ k : ℤ, t = k)
    {W : ℝ → TangentBundle I F} (hW : ContMDiff 𝓘(ℝ) I.tangent ∞ W) (hper : Periodic W 1)
    (hproj : ∀ t, (W t).proj = γ t)
    (hind : ∀ t, LinearIndependent ℝ ![curveVelocity I γ t, (W t).2]) :
    ∃ (ψ : ℝ × ℝ → F) (c : ℝ), IsSplicePair ψ c (fun _ => W 0) W := by
  obtain ⟨χ, hχe, hχ, hχb, hχ0, -⟩ := exists_plane (I := I) hE (γ 0)
  set f := invFun χ
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ f (range χ) := by
    rintro _ ⟨z, rfl⟩
    exact (contMDiffAt_invFun hχ hχe (hχb z)).contMDiffWithinAt
  have hfχ : ∀ z, f (χ z) = z := leftInverse_invFun hχe.injective
  set T : Set ℝ := γ ⁻¹' range χ
  have hT : IsOpen T := hχe.isOpen_range.preimage hγ.continuous
  have h0T : (0 : ℝ) ∈ T := ⟨0, hχ0⟩
  set a : ℝ → ℝ × ℝ := fun t => f (γ t)
  set v : ℝ → ℝ × ℝ := fun t => mfderiv I 𝓘(ℝ, ℝ × ℝ) f (W t).proj (W t).2
  have ha : ContDiffOn ℝ ∞ a T :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp hγ.contMDiffOn fun t ht => ht)
  have hv : ContDiffOn ℝ ∞ v T := by
    have hms : ∀ t ∈ T, (W t).proj ∈ range χ := fun t ht => by rw [hproj]; exact ht
    have h := ((contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)
      ).comp_contMDiffOn ((hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        hχe.isOpen_range.uniqueMDiffOn).comp hW.contMDiffOn hms))
    refine ((contDiff_snd.contMDiff.comp_contMDiffOn h).congr fun t ht => ?_).contDiffOn
    show v t = mfderivWithin I 𝓘(ℝ, ℝ × ℝ) f (range χ) (W t).proj (W t).2
    rw [mfderivWithin_of_isOpen hχe.isOpen_range (hms t ht)]
  have hχa : ∀ t ∈ T, χ (a t) = γ t := fun t ht => invFun_eq ht
  have hχv : ∀ t ∈ T, tangentMap 𝓘(ℝ, ℝ × ℝ) I χ ⟨a t, v t⟩ = W t := by
    intro t ht
    have hmem : (W t).proj ∈ range χ := by rw [hproj]; exact ht
    have hev : (χ ∘ f) =ᶠ[𝓝 (W t).proj] id :=
      eventuallyEq_of_mem (hχe.isOpen_range.mem_nhds hmem) fun x hx => invFun_eq hx
    have hd := mfderiv_comp (g := χ) (f := f) (W t).proj (hχ.mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hχe.isOpen_range.mem_nhds hmem)).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq, mfderiv_id] at hd
    refine TotalSpace.ext ((hχa t ht).trans (hproj t).symm) (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) I χ (a t) (v t) = (W t).2
    rw [show a t = f (W t).proj by rw [hproj]]
    exact (DFunLike.congr_fun hd (W t).2).symm
  have had : DifferentiableAt ℝ a 0 :=
    (ha.differentiableOn (by simp) 0 h0T).differentiableAt (hT.mem_nhds h0T)
  have hvd : DifferentiableAt ℝ v 0 :=
    (hv.differentiableOn (by simp) 0 h0T).differentiableAt (hT.mem_nhds h0T)
  have hvel : curveVelocity I γ 0 = mfderiv 𝓘(ℝ, ℝ × ℝ) I χ (a 0) (deriv a 0) := by
    have he : γ =ᶠ[𝓝 0] χ ∘ a :=
      eventuallyEq_of_mem (hT.mem_nhds h0T) fun t ht => (hχa t ht).symm
    show mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = _
    rw [he.mfderiv_eq, mfderiv_comp 0 (hχ.mdifferentiableAt (by simp)) had.mdifferentiableAt,
      mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I χ (a 0))
      (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := a) (x := 0))
  -- straight coordinates near the point of parameter zero
  set G : ℝ × ℝ → ℝ × ℝ := fun z => a z.1 + z.2 • v z.1 with hG
  have hTo : IsOpen (Prod.fst ⁻¹' T : Set (ℝ × ℝ)) := hT.preimage continuous_fst
  have hGs : ContDiffOn ℝ ∞ G (Prod.fst ⁻¹' T) :=
    (ha.comp contDiff_fst.contDiffOn fun z hz => hz).add
      (contDiff_snd.contDiffOn.smul (hv.comp contDiff_fst.contDiffOn fun z hz => hz))
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv a 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v 0)
  have hGd : HasFDerivAt G M 0 := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => a z.1) _ (0 : ℝ × ℝ) :=
      HasFDerivAt.comp (g := a) (0 : ℝ × ℝ)
        (by simpa using had.hasDerivAt.hasFDerivAt) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => v z.1) _ (0 : ℝ × ℝ) :=
      HasFDerivAt.comp (g := v) (0 : ℝ × ℝ)
        (by simpa using hvd.hasDerivAt.hasFDerivAt) hasFDerivAt_fst
    have h3 : HasFDerivAt G _ (0 : ℝ × ℝ) := h1.add (hasFDerivAt_snd.smul h2)
    exact h3.congr_fderiv (ContinuousLinearMap.ext fun z => by simp [M])
  have hMi : Injective M := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have hW0 : mfderiv 𝓘(ℝ, ℝ × ℝ) I χ (a 0) (v 0) = (W 0).2 :=
      congrArg (fun p : TangentBundle I F => (p.2 : E)) (hχv 0 h0T)
    let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I χ (a 0)
    have h : D (z.1 • deriv a 0 + z.2 • v 0) = 0 := by
      rw [show z.1 • deriv a 0 + z.2 • v 0 = 0 from hz, map_zero]
    rw [map_add, map_smul, map_smul] at h
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hind 0) z.1 z.2 (by
      rw [hvel, ← hW0]
      exact h)
    exact Prod.ext h1 h2
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective M.toLinearMap
    ⟨hMi, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1 hMi⟩).toContinuousLinearEquiv
  have hGL : HasFDerivAt G (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 := hGd.congr_fderiv rfl
  have hGa : ContDiffAt ℝ ∞ G 0 := hGs.contDiffAt (hTo.mem_nhds h0T)
  let P := (hGa.hasStrictFDerivAt' hGL (by simp)).toOpenPartialHomeomorph G
  have hlin : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      ∃ L' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, (L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ G z :=
    (hGa.fderiv_right (m := ∞) (by simp)).continuousAt.eventually_mem
      (show range ((↑) : ((ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) → ℝ × ℝ →L[ℝ] ℝ × ℝ) ∈ 𝓝 (fderiv ℝ G 0) by
        rw [hGL.fderiv]; exact ContinuousLinearEquiv.nhds L)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((P.open_source.eventually_mem
      (hGa.hasStrictFDerivAt' hGL (by simp)).mem_toOpenPartialHomeomorph_source)).and
      ((hTo.eventually_mem h0T).and hlin))
  set s := min r (1 / 2) / 2 with hs
  have hs0 : 0 < s := half_pos (lt_min hr one_half_pos)
  have hK : IsClosed (χ ⁻¹' (γ '' Icc s (1 - s))) :=
    (isCompact_Icc.image hγ.continuous).isClosed.preimage hχ.continuous
  have hG0 : G 0 ∉ χ ⁻¹' (γ '' Icc s (1 - s)) := by
    rintro ⟨t, ht, hte⟩
    obtain ⟨n, hn⟩ := hsimple t (hte.trans (by simpa [hG] using hχa 0 h0T))
    have h1 : (0 : ℝ) < n := by linarith [ht.1]
    have h2 : (n : ℝ) < 1 := by linarith [ht.2]
    norm_cast at h1 h2
    omega
  obtain ⟨r', hr', havoid⟩ := Metric.mem_nhds_iff.1
    (hGa.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hG0))
  set ρ := min (min r r' / 4) (1 / 4)
  have hρ : 0 < ρ := lt_min (by linarith [lt_min hr hr']) (by norm_num)
  let θ : ℝ × ℝ → ℝ × ℝ := fun z => (ρ * Torus.squash (z.1 / ρ), thinStrip ρ z.2)
  have hθs : ContDiff ℝ ∞ θ :=
    ((contDiff_const.mul (Torus.contDiff_squash.comp (contDiff_fst.div_const ρ)))).prodMk
      ((contDiff_const.mul (Torus.contDiff_squashTail.comp (contDiff_id.div_const ρ))).comp
        contDiff_snd)
  have hθr : ∀ z, θ z ∈ ball (0 : ℝ × ℝ) r ∧ θ z ∈ ball (0 : ℝ × ℝ) r' := fun z => by
    have h1 : |ρ * Torus.squash (z.1 / ρ)| < 3 * ρ := by
      rw [abs_mul, abs_of_pos hρ]; nlinarith [Torus.squash_abs_lt (z.1 / ρ)]
    have h2 := abs_thinStrip_lt hρ z.2
    have h3 : ρ ≤ min r r' / 4 := min_le_left _ _
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, θ]
    constructor <;> refine max_lt ?_ ?_ <;> linarith [min_le_left r r', min_le_right r r']
  have hθid : ∀ x, |x| ≤ ρ → θ (x, 0) = (x, 0) := fun x hx => by
    refine Prod.ext ?_ (by simp [θ, thinStrip, Torus.squashTail])
    show ρ * Torus.squash (x / ρ) = x
    rw [Torus.squash_eq_self (by rwa [abs_div, abs_of_pos hρ, div_le_one hρ]),
      mul_div_cancel₀ _ hρ.ne']
  set d₁ : ℝ → ℝ := deriv fun x => ρ * Torus.squash (x / ρ)
  set d₂ : ℝ → ℝ := deriv (thinStrip ρ)
  have hd₁ : ∀ x, HasDerivAt (fun x => ρ * Torus.squash (x / ρ)) (d₁ x) x ∧ 0 < d₁ x := fun x => by
    have h : HasDerivAt (fun x => ρ * Torus.squash (x / ρ))
        (ρ * (deriv Torus.squash (x / ρ) * (1 / ρ))) x :=
      ((Torus.contDiff_squash.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id' x).div_const ρ)).const_mul ρ
    refine ⟨h.differentiableAt.hasDerivAt, ?_⟩
    simp only [d₁, h.deriv]
    have := Torus.deriv_squash_pos (x / ρ)
    positivity
  have hd₂ : ∀ y, HasDerivAt (thinStrip ρ) (d₂ y) y ∧ 0 < d₂ y := fun y => by
    have h : HasDerivAt (thinStrip ρ) (ρ / 3 * (deriv Torus.squashTail (y / ρ) * (1 / ρ))) y :=
      ((Torus.contDiff_squashTail.differentiable (by simp) _).hasDerivAt.comp y
        ((hasDerivAt_id' y).div_const ρ)).const_mul (ρ / 3)
    refine ⟨h.differentiableAt.hasDerivAt, ?_⟩
    simp only [d₂, h.deriv]
    have := Torus.deriv_squashTail_pos (y / ρ)
    positivity
  have hθd : ∀ z, HasFDerivAt θ ((d₁ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (d₂ z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := fun z =>
    ((hd₁ z.1).1.comp_hasFDerivAt z hasFDerivAt_fst).prodMk
      ((hd₂ z.2).1.comp_hasFDerivAt z hasFDerivAt_snd)
  have hθi : Injective θ := fun p q e => Prod.ext
    ((strictMono_of_deriv_pos fun x => (hd₁ x).2).injective (congrArg Prod.fst e :))
    ((strictMono_of_deriv_pos fun y => (hd₂ y).2).injective (congrArg Prod.snd e :))
  have hKs : ContDiff ℝ ∞ (G ∘ θ) := contDiff_iff_contDiffAt.2 fun z =>
    (hGs.contDiffAt (hTo.mem_nhds (hball (mem_ball.1 (hθr z).1)).2.1)).comp z hθs.contDiffAt
  have hGinj : InjOn G (ball 0 r) := fun p hp q hq hpq =>
    P.injOn (hball (mem_ball.1 hp)).1 (hball (mem_ball.1 hq)).1 hpq
  have hKi : Injective (G ∘ θ) := fun p q hpq => hθi (hGinj (hθr p).1 (hθr q).1 hpq)
  have hKd : ∀ z, Bijective (fderiv ℝ (G ∘ θ) z) := fun z => by
    obtain ⟨-, hzT, L', hL'⟩ := hball (mem_ball.1 (hθr z).1)
    have hi : Injective (fderiv ℝ (G ∘ θ) z) := by
      rw [fderiv_comp z ((hGs.contDiffAt (hTo.mem_nhds hzT)).differentiableAt (by simp))
        (hθd z).differentiableAt, ← hL', (hθd z).fderiv]
      exact L'.injective.comp fun p q e =>
        Prod.ext (mul_left_cancel₀ (hd₁ _).2.ne' (congrArg Prod.fst e :))
          (mul_left_cancel₀ (hd₂ _).2.ne' (congrArg Prod.snd e :))
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (G ∘ θ) z).toLinearMap)).1 hi⟩
  obtain ⟨hψe, hψ, hψb⟩ := isPlane_comp hχ hχe.injective hχb hKs hKi hKd
  have hmemT : ∀ x, |x| < r → x ∈ T := fun x hx => by
    simpa using (hball (show dist ((x, 0) : ℝ × ℝ) 0 < r by simpa [Prod.norm_def] using hx)).2.1
  have hρr : ρ < r := by
    linarith [min_le_left (min r r' / 4) (1 / 4 : ℝ), min_le_left r r']
  have hperk : ∀ (t : ℝ) (k : ℤ), γ (t - k) = γ t := fun t k => by
    simpa using hγper.sub_int_mul_eq (x := t) k
  have hseg : ∀ x, |x| ≤ ρ → segmentVector I (χ ∘ G ∘ θ) x = W x := by
    intro x hx
    have hxT := hmemT x (lt_of_le_of_lt hx hρr)
    have hGx : DifferentiableAt ℝ G (x, 0) :=
      (hGs.contDiffAt (hTo.mem_nhds hxT)).differentiableAt (by simp)
    have hline : fderiv ℝ G (x, 0) ((0 : ℝ), (1 : ℝ)) = v x := by
      have hl : HasDerivAt (fun y : ℝ => (x, y)) ((0 : ℝ), (1 : ℝ)) 0 :=
        by simpa using ((hasFDerivAt_const x (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasDerivAt
      have h := hGx.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
      refine h.unique ?_
      simpa [hG, comp_def] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v x)).const_add (a x)
    have hK0 : fderiv ℝ (G ∘ θ) (x, 0) ((0 : ℝ), (1 : ℝ)) = v x := by
      rw [fderiv_comp _ (by rwa [hθid x hx]) (hθd _).differentiableAt, hθid x hx, (hθd _).fderiv,
        show d₂ (0 : ℝ) = 1 from (hasDerivAt_thinStrip_zero hρ).deriv]
      simpa using hline
    rw [segmentVector, show χ ∘ G ∘ θ = χ ∘ (G ∘ θ) from rfl,
      tangentMap_comp_at _ (hχ.mdifferentiableAt (by simp))
        (hKs.differentiable (by simp) _).mdifferentiableAt, ← hχv x hxT]
    congr 1
    refine TotalSpace.ext (by simp [hθid x hx, hG]) (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (G ∘ θ) (x, 0) ((0 : ℝ), (1 : ℝ)) = v x
    rw [mfderiv_eq_fderiv]
    exact hK0
  refine ⟨χ ∘ G ∘ θ, ρ, hρ, min_le_right _ _, hψe, hψ, fun p => (hψb p).1, contMDiff_const,
    fun _ => rfl, fun _ => (hind 0).ne_zero 1, hW, hper, fun t => (hind t).ne_zero 1,
    fun t _ => (hseg 0 (by simpa using hρ.le)).symm, fun t ht => (hseg t ht).symm, fun t ht => ?_⟩
  obtain ⟨⟨x, y⟩, ⟨hx, -⟩, hxy⟩ := ht
  rw [hproj] at hxy
  have hxy' : χ (G (θ (x, y))) = γ t := hxy
  set k : ℤ := ⌊t + s⌋
  have hk1 : -s ≤ t - k := by linarith [Int.floor_le (t + s)]
  have hk2 : t - k < 1 - s := by linarith [Int.lt_floor_add_one (t + s)]
  have hk3 : t - k < s := not_le.1 fun hle =>
    havoid (hθr (x, y)).2 ⟨t - k, ⟨hle, hk2.le⟩, (hperk t k).trans hxy'.symm⟩
  have hlt : |t - k| < r := by
    rw [abs_lt]
    constructor <;> linarith [min_le_left r (1 / 2 : ℝ)]
  have hG2 : G (θ (x, y)) = G (t - k, 0) := hχe.injective (by
    rw [hxy', show G (t - k, 0) = a (t - k) by simp [hG], hχa _ (hmemT _ hlt), hperk])
  have h := congrArg Prod.fst
    (hGinj (hθr (x, y)).1 (by simpa [mem_ball_zero_iff, Prod.norm_def] using hlt) hG2)
  have hxρ : |x| ≤ ρ := abs_le.2 hx
  refine ⟨k, ?_⟩
  have e : ρ * Torus.squash (x / ρ) = x := congrArg Prod.fst (hθid x hxρ)
  rw [show t - k = x from h.symm.trans e]
  exact hxρ

end Canon.Skein

end
