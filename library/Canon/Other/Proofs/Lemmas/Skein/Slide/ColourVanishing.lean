import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.NormalForm
import Canon.Other.Proofs.Lemmas.Skein.Slide.TurnValue

/-!
# The colour `r - 1` vanishes on every knot

At a `4r`-th root of unity the colour `r - 1` on a small meridian of a component of that colour
gives back a regular multiple of the component. So a linear functional on the skeins of space that
kills the colour `r - 1` on one round circle, threaded by the other components only along its
axis, kills every link with a component of that colour: a meridian of any component straightens to
such a circle.

## Main results

* `Canon.Skein.IsRoundVanishing.eq_zero`
-/

noncomputable section

open Module Real Set Function Canon.SkeinModule
open scoped Manifold ContDiff Topology Polynomial

namespace Canon

variable {R : Type*} [CommRing R] {A : Rˣ}

namespace Skein

/-- The value of `S_n` at `2v` for an involution `v`. -/
lemma chebyshevS_eval_two_mul {v : R} (hv : v * v = 1) (n : ℕ) :
    (Polynomial.Chebyshev.S R (n : ℤ)).eval (v * 2) = v ^ n * (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n h0 h1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; rfl, Polynomial.Chebyshev.S_add_two,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, h1, h0]
    push_cast
    linear_combination (v ^ n * ((n : R) + 1)) * hv

open SolidTorus (coreLink coverPoint windingCurve windingFraming coreMeridian outside)
open SpaceBracket (det_pos_of_isPositiveEmbedding exists_ambientIsotopy_straighten)

/-- The band at `t` of the round circle of centre `(3, 0, 0)` and radius `3/2`, framed by the
vertical vector `c`. -/
def roundBand (c t : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨!₂[3 + 3 / 2 * Real.cos (2 * π * t), 3 / 2 * Real.sin (2 * π * t), 0], c • vertical⟩

/-- A linear functional on the skeins of space kills the colour `n` on the round circle, whatever
is threaded along components that, within distance `8` of its centre, only lie on its axis. -/
def IsRoundVanishing (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R) (n : ℤ) : Prop :=
  ∀ (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (i : Fin L.numComponents)
    (P : Fin L.numComponents → R[X]) (c : ℝ), 0 < c → P i = Polynomial.Chebyshev.S R n →
    (∀ t, L.band i t = roundBand c t) →
    (∀ j, j ≠ i → ∀ t, ‖L.curve j t - !₂[3, 0, 0]‖ < 8 → L.curve j t 0 = 3 ∧ L.curve j t 1 = 0) →
    ε (threadEach (standardOrientation 3) A L P) = 0

/-- A link moved by an ambient isotopy keeps its threaded skein. -/
lemma threadEach_moved (ψ : AmbientIsotopy) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (P : Fin L.numComponents → R[X]) :
    threadEach (standardOrientation 3) A (SpaceBracket.moved ψ L) P =
      threadEach (standardOrientation 3) A L P := by
  have hid : ψ.toFun 0 = id := funext ψ.map_zero
  have h := threadEach_map_family (o' := standardOrientation 3) (A := A) L
    (g := fun s => ψ.toFun s)
    (contMDiff_iff_contDiff.2 ψ.smooth |>.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    ψ.injective_toFun ψ.injective_mfderiv_toFun 1 0 rfl hid.symm
    (ψ.contDiff_toFun 1).contMDiff (ψ.injective_toFun 1) (ψ.injective_mfderiv_toFun 1)
    contMDiff_id injective_id (fun x => by rw [mfderiv_id]; exact injective_id) P
  refine h.trans (threadEach_of_band_eq (K := L) (K' := L.map contMDiff_id injective_id
    fun x => by rw [mfderiv_id]; exact injective_id) (Equiv.refl _) (fun _ => false)
    (fun c t => ?_) P)
  exact congrFun tangentMap_id (L.band c t)

/-- A link in space scaled by a positive factor and translated keeps its threaded skein. -/
lemma threadEach_affine (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {Λ : ℝ} (hΛ : 0 < Λ)
    (p : EuclideanSpace ℝ (Fin 3)) (P : Fin L.numComponents → R[X]) :
    ∃ (h₁ : ContMDiff (𝓡 3) (𝓡 3) ∞ fun q : EuclideanSpace ℝ (Fin 3) => Λ • q + p)
      (h₂ : Injective fun q : EuclideanSpace ℝ (Fin 3) => Λ • q + p)
      (h₃ : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (fun q => Λ • q + p) x)),
      threadEach (standardOrientation 3) A (L.map h₁ h₂ h₃) P =
        threadEach (standardOrientation 3) A L P := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun s q => Real.exp (s * Real.log Λ) • q + s • p
  have hd : ∀ s x, HasFDerivAt (g s)
      (Real.exp (s * Real.log Λ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    fun s x => ((hasFDerivAt_id x).fun_const_smul _).add_const _
  have hinj : ∀ s, Injective (g s) := fun s a b hab =>
    smul_right_injective _ (Real.exp_pos _).ne' (add_right_cancel hab)
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (g s) x) := fun s x => by
    rw [(hd s x).hasMFDerivAt.mfderiv]
    exact fun a b hab => smul_right_injective (EuclideanSpace ℝ (Fin 3)) (Real.exp_pos _).ne' hab
  have hg1 : g 1 = fun q => Λ • q + p := funext fun q => by simp [g, Real.exp_log hΛ]
  have hg0 : g 0 = id := funext fun q => by simp [g]
  have hg : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (g s) := fun s =>
    ((contDiff_id.const_smul _).add contDiff_const).contMDiff
  refine ⟨hg1 ▸ hg 1, hg1 ▸ hinj 1, hg1 ▸ himm 1, ?_⟩
  have hgs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 q.2 := by
    have h : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 q.2 :=
      (((contDiff_fst.mul contDiff_const).exp).smul contDiff_snd).add
        (contDiff_fst.smul contDiff_const)
    exact (contMDiff_iff_contDiff.2 h).comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have h := threadEach_map_family (o' := standardOrientation 3) (A := A) L hgs hinj himm 1 0
    hg1.symm hg0.symm (hg1 ▸ hg 1) (hg1 ▸ hinj 1) (hg1 ▸ himm 1)
    contMDiff_id injective_id (fun x => by rw [mfderiv_id]; exact injective_id) P
  refine h.trans (threadEach_of_band_eq (K := L) (K' := L.map contMDiff_id injective_id
    fun x => by rw [mfderiv_id]; exact injective_id) (Equiv.refl _) (fun _ => false)
    (fun c t => ?_) P)
  exact congrFun tangentMap_id (L.band c t)

/-- Scaling the framing of one component by a positive number keeps the threaded skein. -/
lemma threadEach_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {o : ManifoldOrientation I M} (L : FramedLink I M) (i : Fin L.numComponents)
    {a : ℝ} (ha : 0 < a) (P : Fin L.numComponents → R[X]) :
    ∃ L' : FramedLink I M, ∃ e : Fin L.numComponents ≃ Fin L'.numComponents,
      (∀ t, L'.band (e i) t = ⟨(L.band i t).proj, (a • modelVec (I := I) (L.band i t).2 : E)⟩) ∧
      (∀ j, j ≠ i → L'.band (e j) = L.band j) ∧
      threadEach o A L' (P ∘ e.symm) = threadEach o A L P := by
  set χ := Real.smoothTransition
  have hρ : ∀ s, 0 < 1 - χ s + χ s * a := fun s => by
    rcases (Real.smoothTransition.le_one s).eq_or_lt with h | h
    · rw [show χ s = 1 from h]; linarith
    · nlinarith [Real.smoothTransition.nonneg s, sub_pos.2 h,
        mul_nonneg (Real.smoothTransition.nonneg s) ha.le]
  let G : ℝ × ℝ → TangentBundle I M := fun p =>
    ⟨(L.band i p.2).proj, ((1 - χ p.1 + χ p.1 * a) • modelVec (I := I) (L.band i p.2).2 : E)⟩
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ G :=
    contMDiff_smul_field (F := fun p : ℝ × ℝ => L.band i p.2)
      ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst))).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const))
  have hfam : FramedLink.IsSmoothFamily fun j (p : ℝ × ℝ) =>
      update L.band i (fun t => G (p.1, t)) j p.2 := by
    refine ⟨fun j => ?_, fun s => ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simp only [update_self]; exact hG
      · simp only [update_of_ne hj]
        exact (L.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff
    refine isFramedLinkBand_update
      (hG.comp (f := fun t => (s, t)) (contDiff_const.prodMk contDiff_id).contMDiff) (fun t => ?_)
      (fun _ => rfl) fun t => ?_
    · exact congrArg (fun b : TangentBundle I M =>
        (⟨b.proj, ((1 - χ s + χ s * a) • modelVec (I := I) b.2 : E)⟩ : TangentBundle I M))
        (L.isFramedLinkBand.periodic i t)
    · have h : LinearIndependent ℝ ![modelVec (I := I)
          (curveVelocity I (fun s => (L.band i s).proj) t), modelVec (I := I) (L.band i t).2] :=
        L.isFramedLinkBand.independent i t
      rw [LinearIndependent.pair_iff] at h ⊢
      intro p q hpq
      obtain ⟨h1, h2⟩ := h p (q * (1 - χ s + χ s * a)) (by rw [← hpq, mul_smul]; rfl)
      exact ⟨h1, (mul_eq_zero.1 h2).resolve_right (hρ s).ne'⟩
  refine ⟨hfam.member 1, Equiv.refl _, fun t => ?_, fun j hj => funext fun t => ?_, ?_⟩
  · show update L.band i (fun t => G (1, t)) i t = _
    simp [G, χ, Real.smoothTransition.one]
  · show update L.band i (fun t => G (1, t)) j t = _
    rw [update_of_ne hj]
  · refine (hfam.threadEach_eq (o := o) (A := A) P 1 0).trans ?_
    refine threadEach_of_band_eq (K := L) (K' := hfam.member 0) (Equiv.refl _) (fun _ => false)
      (fun (j : Fin L.numComponents) t => ?_) P
    show update L.band i (fun t => G (0, t)) j t = L.band j t
    rcases eq_or_ne j i with rfl | hj
    · simp [G, χ, Real.smoothTransition.zero]
    · rw [update_of_ne hj]

namespace IsRoundVanishing

variable {ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R}

/-- A functional that vanishes on the colour `r - 1` of the round circle kills every link with a
component of that colour, at a `4r`-th root of unity when `r` is regular. -/
theorem eq_zero {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1)
    (hreg : ∀ x : R, (r : R) * x = 0 → x = 0) (hround : IsRoundVanishing ε ((r : ℤ) - 1))
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (i : Fin L.numComponents)
    (P : Fin L.numComponents → R[X]) (hP : P i = Polynomial.Chebyshev.S R ((r : ℤ) - 1)) :
    ε (threadEach (standardOrientation 3) A L P) = 0 := by
  set S := Polynomial.Chebyshev.S R ((r : ℤ) - 1)
  obtain ⟨τ, a, u₀, ha, hτ, hτi, hτo, hfar, -, -, hτd⟩ :=
    SolidTorus.exists_coreTube finrank_euclideanSpace_fin (standardOrientation 3) L i
  obtain ⟨L', e', he'i, he', hL'⟩ := threadEach_scale (o := standardOrientation 3) (A := A) L i ha P
  obtain ⟨L₀, e, he, hrest⟩ := SolidTorus.exists_outside L' (e' i) (τ := τ) fun j hj t => by
    obtain ⟨j, rfl⟩ := e'.surjective j
    have hne : j ≠ i := fun h => hj (congrArg e' h)
    show (L'.band (e' j) t).proj ∉ _
    rw [he' j hne]
    exact hfar j hne t
  have hcore : ∀ t, L'.band (e' i) t = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
      ((coreLink 0).band (0 : Fin 1) t) := fun t => by
    show _ = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
      (coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 1 t))
    rw [show windingCurve 1 0 0 t = (2 * π * t, 0) by simp [windingCurve],
      show windingFraming 0 0 1 t = (0, (⟨1, 0⟩ : ℂ)) by
        simp [windingFraming, SolidTorus.turn]; exact Complex.ext rfl rfl, hτd, he'i]
    simp
  set y := threadEach ((standardOrientation 3).restrict (outside τ)) A L₀ fun j =>
    (P ∘ e'.symm) (e (Fin.natAdd 1 j)) with hy
  set B := fun x => union₂ R A hτ hτi hτo contMDiff_subtype_val Subtype.val_injective
    ((standardOrientation 3).isOrientationPreserving_restrict (outside τ))
        (SolidTorus.disjoint_range_outside τ) x y
  have hL : threadEach (standardOrientation 3) A L P = B (LensSpace.shellMap R A
      (Polynomial.aeval (SolidTorus.shearedCurve A 0 (1, 0)) S)) := by
    rw [← hL', SolidTorus.threadEach_eq_union₂ hτ hτi hτo he hrest 0 hcore, comp_apply,
      e'.symm_apply_apply, hP]
  -- the colour on a meridian multiplies by a regular scalar
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  set u : R := ((A ^ (2 * (n + 1) : ℤ) : Rˣ) : R) with hu
  have hu2 : u * u = 1 := by
    rw [hu, ProductToSum.val_zpow_mul,
      show 2 * ((n : ℤ) + 1) + 2 * ((n : ℤ) + 1) = ((4 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, hA, Units.val_one]
  have hl : -((A ^ (2 * (((n + 1 : ℕ) : ℤ) - 1) + 2) : Rˣ) : R) -
      ((A ^ (-(2 * (((n + 1 : ℕ) : ℤ) - 1) + 2)) : Rˣ) : R) = (-u) * 2 := by
    have hneg : ((A ^ (-(2 * ((n : ℤ) + 1))) : Rˣ) : R) = u := by
      have h1 : u * ((A ^ (-(2 * ((n : ℤ) + 1))) : Rˣ) : R) = 1 := by
        rw [hu, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      linear_combination u * h1 - ((A ^ (-(2 * ((n : ℤ) + 1))) : Rˣ) : R) * hu2
    rw [show 2 * (((n + 1 : ℕ) : ℤ) - 1) + 2 = 2 * ((n : ℤ) + 1) by push_cast; ring, hneg, ← hu]
    ring
  have hkey : ((-u) ^ n * ((n : R) + 1)) • threadEach (standardOrientation 3) A L P =
      B (LensSpace.shellMap R A (Polynomial.aeval (SolidTorus.shearedCurve A 0 (1, 0)) S *
        Polynomial.aeval (SolidTorus.shearedCurve A 0 (0, 1)) S)) := by
    rw [SolidTorus.shellMap_colour_mul_aeval, hl, hL]
    show _ = (union₂ R A _ _ _ _ _ _ _) _ y
    rw [map_smul, LinearMap.smul_apply]
    congr 1
    rw [show S = Polynomial.Chebyshev.S R (n : ℤ) by simp [S]]
    exact (chebyshevS_eval_two_mul (by linear_combination hu2) n).symm
  suffices h0 : ε
      (B (LensSpace.shellMap R A (Polynomial.aeval (SolidTorus.shearedCurve A 0 (1, 0)) S *
      Polynomial.aeval (SolidTorus.shearedCurve A 0 (0, 1)) S))) = 0 by
    rw [← hkey, map_smul, smul_eq_mul] at h0
    refine hreg _ ?_
    push_cast
    have hsq : (-u) ^ n * (-u) ^ n = 1 := by rw [← mul_pow, neg_mul_neg, hu2, one_pow]
    linear_combination (-u) ^ n * h0 -
      ((n : R) + 1) * ε (threadEach (standardOrientation 3) A L P) * hsq
  -- straighten the meridian
  set φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := τ ∘ SolidTorus.meridianChart
  have hφ : IsPositiveEmbedding (standardOrientation 3) φ :=
    SolidTorus.isPositiveEmbedding_meridianChart.comp hτ hτi hτo
  obtain ⟨ψ, δ, hδ, hψ⟩ := exists_ambientIsotopy_straighten hφ.2.1.contDiff hφ.1
    (fun q => by
      have h := hφ.bijective_mfderiv q
      rw [mfderiv_eq_fderiv] at h
      exact h)
    (det_pos_of_isPositiveEmbedding hφ 0)
  set ρ : ℝ := 3 * δ / 8 with hρ_def
  have hρ : 0 < ρ := by positivity
  set Λ : ℝ := 3 / ρ with hΛ_def
  have hΛ : 0 < Λ := by positivity
  have hΛδ : Λ * δ = 8 := by rw [hΛ_def, hρ_def]; field_simp
  -- the link with the meridian
  have hd : Disjoint ((coreMeridian ρ hρ).map hτ hτi hτo.injective_mfderiv).image
      (L₀.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        ((standardOrientation 3).isOrientationPreserving_restrict
            (outside τ)).injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact (SolidTorus.disjoint_range_outside τ).mono (image_subset_range _ _)
      (image_subset_range _ _)
  set L₁ := ((coreMeridian ρ hρ).map hτ hτi hτo.injective_mfderiv).union
      (L₀.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        ((standardOrientation 3).isOrientationPreserving_restrict (outside τ)).injective_mfderiv) hd
            with hL₁
  set Q : Fin L₁.numComponents → R[X] := Fin.append (m := 2) (n := L₀.numComponents) ![S, S]
    fun j => (P ∘ e'.symm) (e (Fin.natAdd 1 j))
  have hB : B (LensSpace.shellMap R A (Polynomial.aeval (SolidTorus.shearedCurve A 0 (1, 0)) S *
      Polynomial.aeval (SolidTorus.shearedCurve A 0 (0, 1)) S)) = threadEach (standardOrientation 3)
          A L₁ Q := by
    show union₂ R A hτ hτi hτo _ _ _ _ _ y = _
    rw [← SolidTorus.threadEach_coreMeridian hρ, hy]
    exact (threadEach_union_map (coreMeridian ρ hρ) L₀ _ _ hτ hτi hτo contMDiff_subtype_val
      Subtype.val_injective ((standardOrientation 3).isOrientationPreserving_restrict (outside τ))
      (SolidTorus.disjoint_range_outside τ) hd).symm
  rw [hB, ← threadEach_moved ψ L₁ Q]
  obtain ⟨g₁, g₂, g₃, hg⟩ := threadEach_affine (A := A) (SpaceBracket.moved ψ L₁) hΛ !₂[3, 0, 0] Q
  rw [← hg]
  let c₁ : Fin L₁.numComponents := Fin.castAdd L₀.numComponents (1 : Fin 2)
  refine hround ((SpaceBracket.moved ψ L₁).map g₁ g₂ g₃) c₁ Q Λ hΛ (by
    show Fin.append (m := 2) (n := L₀.numComponents) ![S, S] _
      (Fin.castAdd L₀.numComponents (1 : Fin 2)) = S
    rw [Fin.append_left]; rfl) (fun t => ?_) fun j hj t hjt => ?_
  · -- the meridian becomes the round circle
    set q : EuclideanSpace ℝ (Fin 3) :=
      !₂[ρ / 2 * Real.cos (2 * π * t), ρ / 2 * Real.sin (2 * π * t), 0] with hq
    have hqn : ‖q‖ < δ := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
      have h1 := Real.sin_sq_add_cos_sq (2 * π * t)
      have h2 : ρ ^ 2 < 4 * δ ^ 2 := by rw [hρ_def]; nlinarith
      simp [hq, mul_pow, div_pow]
      linear_combination (1 / 4 : ℝ) * h2 + (ρ ^ 2 / 4) * h1
    have hM : (coreMeridian ρ hρ).band (1 : Fin 2) t = tangentMap (𝓡 3)
        ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.meridianChart ⟨q, vertical⟩ := by
      rw [SolidTorus.meridianChart_eq, tangentMap_comp_at _
        (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
        (SolidTorus.contDiff_meridianLift.contMDiff.mdifferentiableAt (by simp))]
      refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover)
        (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
      · show windingCurve 0 1 ρ t = SolidTorus.meridianLift q
        have e1 : SolidTorus.turn 1 t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
          simp [SolidTorus.turn]; ring_nf
        simp only [windingCurve, SolidTorus.meridianLift, hq, e1, Complex.exp_mul_I]
        refine Prod.ext ?_ ?_
        · simp [Torus.squash_eq_self]
        · simp
          ring
      · show windingFraming 1 1 ((0 : ℝ) : ℂ) t = mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) _ q vertical
        rw [mfderiv_eq_fderiv]
        refine (Eq.trans (SolidTorus.fderiv_meridianLift q vertical) ?_).symm
        have hs : deriv Torus.squash (0 : ℝ) = 1 := by
          have : Torus.squash =ᶠ[𝓝 0] id := by
            filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with x hx
            exact Torus.squash_eq_self (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
          rw [this.deriv_eq, deriv_id]
        simp [vertical, windingFraming, hq, hs]
    show tangentMap (𝓡 3) (𝓡 3) (fun x => Λ • x + !₂[3, 0, 0])
      (tangentMap (𝓡 3) (𝓡 3) (ψ.toFun 1)
        (Fin.append (m := 2) (n := L₀.numComponents)
          (fun c t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ ((coreMeridian ρ hρ).band c t))
          (fun c t => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : outside τ → _) (L₀.band c t))
          (Fin.castAdd L₀.numComponents (1 : Fin 2)) t)) = _
    rw [Fin.append_left, hM, ← tangentMap_comp_at _ (hτ.mdifferentiableAt (by simp))
      (SolidTorus.isPositiveEmbedding_meridianChart.2.1.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at _ ((ψ.contDiff_toFun 1).contMDiff.mdifferentiableAt (by simp))
      (hφ.2.1.mdifferentiableAt (by simp))]
    have hev : ψ.toFun 1 ∘ φ =ᶠ[𝓝 q] id := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hqn] with x hx
      exact hψ x (le_of_lt hx)
    have e2 : tangentMap (𝓡 3) (𝓡 3) (ψ.toFun 1 ∘ φ)
        (⟨q, vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨q, vertical⟩ := by
      refine Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) (ψ.toFun 1 ∘ φ) q vertical = vertical
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    rw [e2]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show Λ • q + !₂[3, 0, 0] = (roundBand Λ t).proj
      ext k
      fin_cases k <;> simp [roundBand, hq, hΛ_def] <;> field_simp <;> ring
    · show mfderiv (𝓡 3) (𝓡 3) (fun x => Λ • x + !₂[3, 0, 0]) q vertical = Λ • vertical
      rw [mfderiv_eq_fderiv]
      have h := ((hasFDerivAt_id (𝕜 := ℝ) q).const_smul Λ).add_const !₂[(3 : ℝ), 0, 0]
      exact DFunLike.congr_fun h.fderiv vertical
  · -- near the circle the other components only lie on its axis
    let z : Fin L₁.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) := fun j t => L₁.curve j t
    have hcurve : (((SpaceBracket.moved ψ L₁).map g₁ g₂ g₃).curve j t) =
        Λ • ψ.toFun 1 (z j t) + !₂[3, 0, 0] := rfl
    rw [hcurve] at hjt ⊢
    set w := ψ.toFun 1 (z j t)
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hΛ.le, ← hΛδ,
      mul_lt_mul_iff_right₀ hΛ] at hjt
    have hz : z j t = φ w := ψ.injective_toFun 1 (hψ w hjt.le).symm
    suffices h : w 0 = 0 ∧ w 1 = 0 by simp [h.1, h.2]
    induction j using Fin.addCases (m := 2) (n := L₀.numComponents) with
    | left c =>
      have hc : c = 0 := by
        fin_cases c
        · rfl
        · exact absurd rfl hj
      subst hc
      have hz' : τ (SolidTorus.cover (windingCurve 1 0 0 t)) = φ w := by
        rw [← hz]
        show _ = (Fin.append (m := 2) (n := L₀.numComponents)
          (fun c t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ ((coreMeridian ρ hρ).band c t))
          (fun c t => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : outside τ → _) (L₀.band c t))
          (Fin.castAdd L₀.numComponents (0 : Fin 2)) t).proj
        rw [Fin.append_left]
        rfl
      have h2 := congrArg Prod.snd (hτi hz')
      simp [SolidTorus.cover, windingCurve, SolidTorus.meridianChart, Complex.ext_iff] at h2
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    | right c =>
      exfalso
      have hmem : φ w ∈ range (Subtype.val : outside τ → EuclideanSpace ℝ (Fin 3)) := by
        rw [← hz]
        refine ⟨(L₀.band c t).proj, ?_⟩
        show _ = (Fin.append (m := 2) (n := L₀.numComponents)
          (fun c t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ ((coreMeridian ρ hρ).band c t))
          (fun c t => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : outside τ → _) (L₀.band c t))
          (Fin.natAdd 2 c) t).proj
        rw [Fin.append_right]
        rfl
      exact (SolidTorus.disjoint_range_outside τ).ne_of_mem (mem_range_self _) hmem rfl

end IsRoundVanishing

end Skein

end Canon
