import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.Chart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing the points off a closed set in every direction

On a surface a closed set and a compact set, which meets the boundary only inside the closed
set, have a finite dimensional family of diffeomorphisms that fix the closed set and, near the
identity, move every other point of the compact set in every direction.

## Main results

* `Canon.Skein.exists_pushFamily`
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The differentials of the contraction of the plane onto the unit disc are onto. -/
lemma surjective_fderiv_univBall (z : ℂ) :
    Surjective (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) 1) z) := by
  set u := OpenPartialHomeomorph.univBall (0 : ℂ) 1
  have hd : DifferentiableAt ℝ u.symm (u z) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds (by
        rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) one_pos]
        exact u.map_source (by simp [u])))).differentiableAt one_ne_zero
  have h := fderiv_comp z hd
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero z)
  rw [show u.symm ∘ u = id from funext fun w => u.left_inv (by simp [u]), fderiv_id] at h
  exact LinearMap.surjective_of_injective (f := (fderiv ℝ u z).toLinearMap)
    (LeftInverse.injective fun w => (DFunLike.congr_fun h w).symm :
      Injective (fderiv ℝ u z))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- A chart of the plane gives a family of diffeomorphisms that fix the zeros of a given function
and move the other points of the middle of the chart in every direction. -/
theorem exists_pushFamily_chart (hE : finrank ℝ E = 2) {f : F → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {e : ℂ → F} {x : F} (he : IsPlaneChartAt I e x) :
    ∃ T : ℂ → F ≃ₘ^∞⟮I, I⟯ F,
      ContMDiff (𝓘(ℝ, ℂ).prod I) I ∞ (fun p : ℂ × F => T p.1 p.2) ∧
      (∀ y, T 0 y = y) ∧ (∀ w y, f y = 0 → T w y = y) ∧
      ∀ w, ∀ y ∈ e '' ball 0 1, f y ≠ 0 →
        Surjective (mfderiv 𝓘(ℝ, ℂ) I (fun u => T u y) w) := by
  set β : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  set b : ℂ → ℝ := fun p => β p * f (e p) with hb
  have hbs : ContDiff ℝ ∞ b := β.contDiff.mul
    (contMDiff_iff_contDiff.1 (hf.comp he.contMDiff))
  have hbc : HasCompactSupport b := β.hasCompactSupport.mul_right
  obtain ⟨M, hM⟩ := (hbc.fderiv ℝ).exists_bound_of_continuous
    (hbs.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set ε : ℝ := 1 / (2 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  set u := OpenPartialHomeomorph.univBall (0 : ℂ) 1
  have hu : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hu1 : ∀ w, ‖u w‖ ≤ 1 := fun w => by
    have : u w ∈ ball (0 : ℂ) 1 := by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) one_pos]
      exact u.map_source (by simp [u])
    exact (mem_ball_zero_iff.1 this).le
  set v : ℂ × ℂ → ℂ := fun z => b z.2 • ε • u z.1 with hv
  have hvs : ContDiff ℝ ∞ v :=
    (hbs.comp contDiff_snd).smul ((hu.comp contDiff_fst).const_smul ε)
  have hX : ∀ w p, HasFDerivAt (fun p => b p • ε • u w)
      ((fderiv ℝ b p).smulRight (ε • u w)) p := fun w p =>
    ((hbs.differentiable (by simp) p).hasFDerivAt).smul_const _
  have hsmall : ∀ w p d, ‖(fderiv ℝ b p).smulRight (ε • u w) d‖ ≤ 1 / 2 * ‖d‖ := fun w p d => by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_smul, Real.norm_eq_abs ε,
      abs_of_pos hε0]
    calc ‖fderiv ℝ b p d‖ * (ε * ‖u w‖) ≤ M * ‖d‖ * (ε * 1) := by
          gcongr
          · exact ((fderiv ℝ b p).le_opNorm d).trans (by gcongr; exact hM p)
          · exact hu1 w
      _ ≤ (M + 1) * ‖d‖ * (ε * 1) := by gcongr; linarith
      _ = 1 / 2 * ‖d‖ := by rw [hε]; field_simp
  obtain ⟨Θ, hΘ⟩ := exists_diffeomorph_fibre (v := v) hvs fun z d => by
    have h1 := ((hvs.differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2))
    rw [show fderiv ℝ v z (0, d) = (fderiv ℝ b z.2).smulRight (ε • u z.1) d from
      DFunLike.congr_fun (h1.unique (hX z.1 z.2)) d]
    exact hsmall z.1 z.2 d
  set g : ℂ → ℂ → ℂ := fun w p => p + b p • ε • u w with hg
  have hgs : ContDiff ℝ ∞ fun z : ℂ × ℂ => g z.1 z.2 := contDiff_snd.add hvs
  have hgbij : ∀ w, Bijective (g w) := fun w => by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e : Θ (w, p) = Θ (w, q) := by
        rw [hΘ, hΘ]
        exact Prod.ext rfl h
      exact congrArg Prod.snd (Θ.injective e)
    · obtain ⟨⟨w', p⟩, hp⟩ := Θ.surjective (w, q)
      replace hp : (w', p + v (w', p)) = (w, q) := (hΘ _).symm.trans hp
      obtain ⟨rfl, h⟩ := Prod.mk.inj hp
      exact ⟨p, h⟩
  have hgd : ∀ w p, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g w) p) := fun w p => by
    rw [mfderiv_eq_fderiv, show fderiv ℝ (g w) p = _ from ((hasFDerivAt_id p).add (hX w p)).fderiv]
    set L := ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ b p).smulRight (ε • u w)
    have hi : Injective L := (injective_iff_map_eq_zero L).2 fun d hd => by
      have hd' : d = -((fderiv ℝ b p).smulRight (ε • u w) d) := eq_neg_of_add_eq_zero_left hd
      have := hsmall w p d
      rw [← norm_neg, ← hd'] at this
      exact norm_le_zero_iff.1 (by linarith)
    exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩
  obtain ⟨T, hT, hTe, hTid, hTout⟩ := exists_diffeomorph_extend (P := ℂ) he.isOpenEmbedding
    he.contMDiff (fun p => ⟨he.injective_mfderiv p, by
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) I e p).toLinearMap)
        (by rw [Complex.finrank_real_complex, hE])).1 (he.injective_mfderiv p)⟩)
    (g := g) (contMDiff_iff_contDiff.2 hgs |>.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)) hgbij hgd hbc fun w p hp => by
      simp [hg, image_eq_zero_of_notMem_tsupport hp]
  have hu0 : u 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  refine ⟨T, hT, hTid 0 (funext fun p => by simp [hg, hu0]), fun w y hy => ?_, ?_⟩
  · by_cases h : y ∈ e '' tsupport b
    · obtain ⟨p, -, rfl⟩ := h
      rw [hTe]
      simp [hg, hb, hy]
    · exact hTout w y h
  rintro w _ ⟨p, hp, rfl⟩ hne
  rw [show (fun u => T u (e p)) = e ∘ fun z => g z p from funext fun z => hTe z p]
  have hgw : HasFDerivAt (fun z => g z p) (b p • ε • fderiv ℝ u w) w :=
    ((((hu.differentiable (by simp) w).hasFDerivAt).const_smul ε).const_smul (b p)).const_add p
  rw [mfderiv_comp w (he.contMDiff.mdifferentiableAt (by simp))
    hgw.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hgw.fderiv]
  have hb0 : b p ≠ 0 := by
    rw [show b p = β p * f (e p) from rfl,
      show β p = 1 from β.one_of_mem_closedBall (ball_subset_closedBall hp)]
    simpa using hne
  have h2 : Surjective (b p • ε • fderiv ℝ u w) := fun y => by
    obtain ⟨a, ha⟩ := surjective_fderiv_univBall w ((b p * ε)⁻¹ • y)
    refine ⟨a, ?_⟩
    show b p • ε • fderiv ℝ u w a = y
    rw [ha, smul_smul, smul_inv_smul₀ (mul_ne_zero hb0 hε0.ne')]
  exact ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) I e (g w p)).toLinearMap)
    (by rw [Complex.finrank_real_complex, hE])).1 (he.injective_mfderiv _)).comp h2

/-- A finite dimensional family of diffeomorphisms fixes a closed set and, near the identity,
moves the other points of a compact set in every direction, if the set is a neighbourhood of the
boundary points of the compact set. -/
theorem exists_pushFamily (hE : finrank ℝ E = 2) {K Z : Set F} (hK : IsCompact K)
    (hZ : IsClosed Z) (hKZ : ∀ x ∈ K, ¬I.IsInteriorPoint x → x ∈ _root_.interior Z)
    [SigmaCompactSpace F] :
    ∃ (N : ℕ) (Ψ : (Fin N → ℂ) → F ≃ₘ^∞⟮I, I⟯ F),
      ContMDiff (𝓘(ℝ, Fin N → ℂ).prod I) I ∞ (fun p : (Fin N → ℂ) × F => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ v, ∀ x ∈ Z, Ψ v x = x) ∧
      ∀ᶠ v in 𝓝 0, ∀ x ∈ K, x ∉ Z →
        Surjective (mfderiv 𝓘(ℝ, Fin N → ℂ) I (fun u => Ψ u x) v) := by
  classical
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨f, hfs, hf, -⟩ := hZ.isOpen_compl.exists_contMDiff_support_eq (n := (⊤ : ℕ∞)) I
  have hfZ : ∀ x, f x = 0 ↔ x ∈ Z := fun x => by
    rw [← not_iff_not, ← mem_compl_iff, ← hfs, mem_support]
  choose e he using fun x : {x : F // I.IsInteriorPoint x} =>
    exists_isPlaneChartAt (S := F) hE I x.1 x.2 (univ_mem (f := 𝓝 x.1))
  choose T hT hT0 hTZ hTs using fun x => exists_pushFamily_chart hE hf (he x).1
  suffices key : ∀ s : Finset {x : F // I.IsInteriorPoint x},
      ∃ (N : ℕ) (Ψ : (Fin N → ℂ) → F ≃ₘ^∞⟮I, I⟯ F),
        ContMDiff (𝓘(ℝ, Fin N → ℂ).prod I) I ∞ (fun p : (Fin N → ℂ) × F => Ψ p.1 p.2) ∧
        (∀ x, Ψ 0 x = x) ∧ (∀ v, ∀ x ∈ Z, Ψ v x = x) ∧
        ∀ᶠ v in 𝓝 0, ∀ i ∈ s, ∀ x ∈ e i '' closedBall 0 (1 / 2), x ∉ Z →
          Surjective (mfderiv 𝓘(ℝ, Fin N → ℂ) I (fun u => Ψ u x) v) by
    obtain ⟨s, hs⟩ := (hK.diff isOpen_interior).elim_finite_subcover
      (fun i => e i '' ball 0 (1 / 2))
      (fun i => (he i).1.isOpenEmbedding.isOpenMap _ isOpen_ball) fun x hx => mem_iUnion.2
        ⟨⟨x, not_not.1 fun h => hx.2 (hKZ x hx.1 h)⟩, 0, by simp, (he _).1.apply_zero⟩
    obtain ⟨N, Ψ, h1, h2, h3, h4⟩ := key s
    refine ⟨N, Ψ, h1, h2, h3, h4.mono fun v hv x hx hxZ => ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs ⟨hx, fun h => hxZ (interior_subset h)⟩)
    exact hv i hi x (image_mono ball_subset_closedBall hxi) hxZ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ => Diffeomorph.refl I F ∞, contMDiff_snd, fun _ => rfl,
      fun _ _ _ => rfl, .of_forall fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s _ ih =>
    obtain ⟨N, Ψ, hΨ, hΨ0, hΨZ, hΨs⟩ := ih
    set L : (ℂ × (Fin N → ℂ)) ≃L[ℝ] (Fin (N + 1) → ℂ) := Fin.consEquivL ℝ fun _ => ℂ
    refine ⟨N + 1, fun v => (Ψ (L.symm v).2).trans (T a (L.symm v).1), ?_, fun x => ?_,
      fun v x hx => ?_, ?_⟩
    · exact (hT a).comp (((contDiff_fst.comp L.symm.contDiff).contMDiff.comp contMDiff_fst).prodMk
        (hΨ.comp (((contDiff_snd.comp L.symm.contDiff).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)))
    · show T a (L.symm 0).1 (Ψ (L.symm 0).2 x) = x
      rw [map_zero, Prod.fst_zero, Prod.snd_zero, hΨ0, hT0]
    · show T a _ (Ψ _ x) = x
      rw [hΨZ _ x hx, hTZ a _ x ((hfZ x).2 hx)]
    have hbot : Tendsto (fun v : Fin (N + 1) → ℂ => (L.symm v).2) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using ((continuous_snd.comp L.symm.continuous).tendsto 0)
    have hC : IsCompact (e a '' closedBall 0 (1 / 2)) :=
      (isCompact_closedBall _ _).image (he a).1.isOpenEmbedding.continuous
    have hnear : ∀ᶠ v' in 𝓝 (0 : Fin N → ℂ), ∀ x ∈ e a '' closedBall 0 (1 / 2),
        Ψ v' x ∈ e a '' ball 0 1 := by
      refine hC.eventually_forall_of_forall_eventually fun x hx => ?_
      refine (hΨ.continuous.tendsto _).eventually
        (((he a).1.isOpenEmbedding.isOpenMap _ isOpen_ball).mem_nhds ?_)
      show Ψ 0 x ∈ _
      rw [hΨ0]
      exact image_mono (closedBall_subset_ball (by norm_num)) hx
    filter_upwards [hbot.eventually hΨs, hbot.eventually hnear] with v hv hvn i hi x hx hxZ
    set w := (L.symm v).1
    set v' := (L.symm v).2
    set G : ℂ × (Fin N → ℂ) → F := fun z => T a z.1 (Ψ z.2 x)
    have hG : ContMDiff 𝓘(ℝ, ℂ × (Fin N → ℂ)) I ∞ G :=
      (hT a).comp ((contDiff_fst.contMDiff).prodMk
        (hΨ.comp ((contDiff_snd.contMDiff).prodMk contMDiff_const)))
    have hsurj : Surjective (mfderiv 𝓘(ℝ, ℂ × (Fin N → ℂ)) I G (w, v')) := by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have hz : Ψ v' x ∉ Z := fun h => hxZ ((Ψ v').injective (hΨZ v' _ h) ▸ h)
        have hu : HasFDerivAt (fun z : ℂ => (z, v')) (ContinuousLinearMap.inl ℝ ℂ (Fin N → ℂ)) w :=
          hasFDerivAt_prodMk_left w v'
        have h := mfderiv_comp w (g := G) (f := fun z : ℂ => (z, v'))
          (hG.mdifferentiableAt (by simp)) hu.differentiableAt.mdifferentiableAt
        have hs := hTs i w _ (hvn x hx) fun h => hz ((hfZ _).1 h)
        rw [show (fun z => T i z (Ψ v' x)) = G ∘ fun z : ℂ => (z, v') from rfl, h] at hs
        exact fun y => (hs y).elim fun c hc => ⟨_, hc⟩
      · have hu : HasFDerivAt (fun z : Fin N → ℂ => (w, z))
            (ContinuousLinearMap.inr ℝ ℂ (Fin N → ℂ)) v' := hasFDerivAt_prodMk_right w v'
        have h := mfderiv_comp v' (g := G) (f := fun z : Fin N → ℂ => (w, z))
          (hG.mdifferentiableAt (by simp)) hu.differentiableAt.mdifferentiableAt
        have hΨd : MDifferentiableAt 𝓘(ℝ, Fin N → ℂ) I (fun z => Ψ z x) v' :=
          (hΨ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
        have h' := mfderiv_comp v' ((T a w).contMDiff.mdifferentiableAt (by simp)) hΨd
        have hs : Surjective (mfderiv 𝓘(ℝ, Fin N → ℂ) I ((T a w) ∘ fun z => Ψ z x) v') := by
          rw [h']
          exact (((T a w).mfderivToContinuousLinearEquiv (by simp) _).surjective).comp
            (hv i hi x hx hxZ)
        rw [show (T a w : F → F) ∘ (fun z => Ψ z x) = G ∘ fun z : Fin N → ℂ => (w, z) from rfl,
          h] at hs
        exact fun y => (hs y).elim fun c hc => ⟨_, hc⟩
    have h := mfderiv_comp v (g := G) (f := ⇑L.symm) (hG.mdifferentiableAt (by simp))
      L.symm.differentiableAt.mdifferentiableAt
    show Surjective (mfderiv 𝓘(ℝ, Fin (N + 1) → ℂ) I (G ∘ L.symm) v)
    rw [h, mfderiv_eq_fderiv, L.symm.fderiv]
    exact hsurj.comp L.symm.surjective

end Canon.Skein

end
