/-
Strips about the curves of a chain, plumbed at the crossings.
-/
import Canon.Surface.Wajnryb.Proofs.ChainsCrossings
import Canon.Surface.Wajnryb.Proofs.ChainsSign
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Plumbed strips along a chain

A chain of curves on an oriented surface has thin strips about its curves, all carrying the
orientation of the plane to that of the surface, each meeting the next in one square in which
the two are turned against one another by a quarter turn, and disjoint otherwise.

## Main definitions

* `Surface.ChainPlumbing`: such strips.

## Main results

* `Surface.IsCurveChain.exists_chainPlumbing`: they exist.
-/

noncomputable section

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

namespace Surface

/-- The local sign of an affine map of the plane is the sign of its determinant. -/
theorem localSign_affine (L : ℂ →L[ℝ] ℂ) (b : ℂ) (hL : L.det ≠ 0) (z : ℂ) :
    Complex.localSign (fun w => L w + b) z = if 0 < L.det then 1 else -1 := by
  have hd : HasFDerivAt (fun w => L w + b) L z := L.hasFDerivAt.add_const b
  split_ifs with h
  · exact Complex.localSign_eq_one_of_hasFDerivAt hd
      (Eventually.of_forall fun y => (L.continuous.add continuous_const).continuousAt) h
  · exact Complex.localSign_eq_neg_one_of_hasFDerivAt hd
      (lt_of_le_of_ne (not_lt.1 h) hL)

/-- The quarter turn of the plane carried to the point `b` has local sign one. -/
theorem localSign_I_mul (b z : ℂ) : Complex.localSign (fun w => b + Complex.I * w) z = 1 := by
  have hdet : (Complex.I • ContinuousLinearMap.id ℝ ℂ).det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have h := localSign_affine (Complex.I • ContinuousLinearMap.id ℝ ℂ) b (by simp [hdet]) z
  rw [hdet, if_pos one_pos] at h
  simpa [add_comm] using h

/-- A translation of the plane has local sign one. -/
theorem localSign_add_right (b z : ℂ) : Complex.localSign (fun w => w + b) z = 1 := by
  have h := localSign_affine (ContinuousLinearMap.id ℝ ℂ) b (by simp [ContinuousLinearMap.det]) z
  simpa [ContinuousLinearMap.det] using h

/-- The conjugation of the plane has local sign minus one. -/
theorem localSign_conj (z : ℂ) : Complex.localSign (fun w => (starRingEnd ℂ) w) z = -1 := by
  have hd : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
  have h := localSign_affine (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 (by simp [hd]) z
  rw [hd, if_neg (by norm_num)] at h
  simpa using h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S]

/-- Strips about the curves `c 1, …, c n` of a chain, positive for the orientation `o`, each
meeting the next in one square where it is turned by a quarter, and disjoint otherwise. -/
structure ChainPlumbing (o : Manifold.Orientation (𝓡 2) S) (c : ℕ → Set S) (n : ℕ) where
  /-- The strips. -/
  strip : ℕ → ℂ → S
  /-- The width up to which they meet only in the squares. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 8
  continuous : ∀ i, Continuous (strip i)
  periodic : ∀ (i : ℕ) (z : ℂ) (k : ℤ), strip i (z + k) = strip i z
  injective_mod : ∀ i, ∀ z w : ℂ, |z.im| ≤ 1 → |w.im| ≤ 1 → strip i z = strip i w →
    ∃ k : ℤ, w = z + k
  range_core : ∀ i, 1 ≤ i → i ≤ n → range (fun x : ℝ => strip i x) = c i
  cross : ∀ i, 1 ≤ i → i + 1 ≤ n → ∀ z : ℂ, |z.re| < width → |z.im| < width →
    strip (i + 1) z = strip i (1 / 2 + Complex.I * z)
  overlap : ∀ i j, 1 ≤ i → i < j → j ≤ n → ∀ p q : ℂ, |p.im| < width → |q.im| < width →
    strip i p = strip j q → j = i + 1 ∧ ∃ (z : ℂ) (a b : ℤ),
      |z.re| < width ∧ |z.im| < width ∧ p = 1 / 2 + Complex.I * z + a ∧ q = z + b
  planeSign_eq_one : ∀ i, 1 ≤ i → i ≤ n → ∀ z : ℂ, |z.im| < 1 → planeSign o (strip i) z = 1

namespace CurveStrip

variable (Θ : Canon.CurveStrip S)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- A strip read on the complex plane is injective near every point of it of height less than
one. -/
theorem exists_injOn (z : ℂ) (hz : |z.im| < 1) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ InjOn (fun w : ℂ => Θ.toFun (w.re, w.im)) U := by
  refine ⟨{w | |w.re - z.re| < 1 / 4 ∧ |w.im| < 1},
    (isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.re - z.re|) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.im|) continuous_const),
    ⟨by simp, hz⟩, fun v hv w hw h => ?_⟩
  obtain ⟨n, hn⟩ := Θ.injective_mod (v.re, v.im) (w.re, w.im) hv.2.le hw.2.le h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
  simp only at h1 h2
  have hlt : |(n : ℝ)| < 1 := by
    rw [show (n : ℝ) = w.re - v.re by linarith]
    exact abs_lt.2 ⟨by linarith [abs_lt.1 hv.1, abs_lt.1 hw.1],
      by linarith [abs_lt.1 hv.1, abs_lt.1 hw.1]⟩
  obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  exact Complex.ext (by simpa using h1.symm) (by simpa using h2.symm)

/-- **A strip in an oriented surface is not twisted.** -/
theorem twist_eq_one (o : Manifold.Orientation (𝓡 2) S) : Θ.twist = 1 := by
  refine Θ.twist_eq.resolve_right fun htw => ?_
  set G : ℂ → S := fun w => Θ.toFun (w.re, w.im)
  have hG : Continuous G := Θ.continuous_toFun.comp (by fun_prop)
  have hconst : planeSign o G 1 = planeSign o G 0 := by
    refine planeSign_eq_of_isPreconnected (T := range fun x : ℝ => (x : ℂ))
      (isPreconnected_range Complex.continuous_ofReal) hG (fun w hw => ?_) ⟨1, by simp⟩
      ⟨0, by simp⟩
    obtain ⟨x, rfl⟩ := hw
    exact exists_injOn Θ _ (by simp)
  have hshift : (G ∘ fun w => w + (1 : ℂ)) = G ∘ fun w => (starRingEnd ℂ) w := by
    funext w
    simp [G, Θ.map_add_one, htw]
  obtain ⟨U, hU, hU1, hUi⟩ := exists_injOn Θ (1 : ℂ) (by simp)
  obtain ⟨V, hV, hV0, hVi⟩ := exists_injOn Θ (0 : ℂ) (by simp)
  have e1 := planeSign_comp (o := o) (z := 0) (A := fun w => w + (1 : ℂ)) (G := G) isOpen_univ
    (continuous_id.add continuous_const).continuousOn ((add_left_injective (1 : ℂ)).injOn)
    (mem_univ _) hU hG.continuousOn hUi (by simpa using hU1)
  have e2 := planeSign_comp (o := o) (z := 0) (A := fun w => (starRingEnd ℂ) w) (G := G) isOpen_univ
    Complex.continuous_conj.continuousOn ((starRingEnd ℂ).injective.injOn)
    (mem_univ _) hV hG.continuousOn hVi (by simpa using hV0)
  rw [hshift, e2] at e1
  rw [localSign_conj, localSign_add_right, map_zero, zero_add, hconst] at e1
  have h := planeSign_mul_self (o := o) (G := G) (z := 0)
  nlinarith

end CurveStrip

/-- The map of the plane scaling the coordinates by given signs has as local sign their product. -/
theorem localSign_scale {e f : ℝ} (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (z : ℂ) :
    Complex.localSign (fun w : ℂ => (⟨e * w.re, f * w.im⟩ : ℂ)) z = e * f := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · simpa [add_zero] using localSign_add_right 0 z
  · simpa [show (fun w : ℂ => (⟨w.re, -w.im⟩ : ℂ)) = fun w => (starRingEnd ℂ) w from
      funext fun w => Complex.ext (by simp) (by simp)] using localSign_conj z
  · have h := localSign_affine (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 (by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]) z
    rw [show (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)).det = -1 by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply], if_neg (by norm_num)] at h
    simpa [show (fun w : ℂ => -(starRingEnd ℂ) w) = fun w : ℂ => (⟨-w.re, w.im⟩ : ℂ) from
      funext fun w => Complex.ext (by simp) (by simp)] using h
  · have h := localSign_affine (-(ContinuousLinearMap.id ℝ ℂ)) 0 (by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]) z
    rw [show (-(ContinuousLinearMap.id ℝ ℂ)).det = 1 by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]] at h
    simpa [show (fun w : ℂ => (⟨-w.re, -w.im⟩ : ℂ)) = fun w : ℂ => -w from
      funext fun w => Complex.ext (by simp) (by simp)] using h

/-- **A chain has plumbed strips.** -/
theorem IsCurveChain.exists_chainPlumbing {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {c : ℕ → Set S}
    {n : ℕ} (hn : 1 ≤ n) (hc : IsCurveChain fun i : Fin n => c (i + 1)) :
    Nonempty (ChainPlumbing o c n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hX : Canon.HasPlaneCharts S := fun x => by
    obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ⟩
  obtain ⟨D, hD, hfst, hsnd, hft, hst⟩ := hc.exists_axisCrossings
  obtain ⟨Θ, ρ, σ, τ, hΘ⟩ := D.exists_isStraight hX
  obtain ⟨μ, hμ, -, hμρ, hthin⟩ := D.exists_thin hΘ
  obtain ⟨hrange, -, -, hloc⟩ := hΘ
  let F : Fin (m + 1) → ℂ → S := fun i w => (Θ i).toFun (w.re, w.im)
  have htw : ∀ i (x y : ℝ) (k : ℤ), (Θ i).toFun (x + k, y) = (Θ i).toFun (x, y) := fun i x y k => by
    rw [(Θ i).map_add_int, CurveStrip.twist_eq_one (Θ i) o, one_zpow, one_mul]
  have hsq : ∀ {x : ℝ}, (x = 1 ∨ x = -1) → x * x = 1 := fun h => by rcases h with e | e <;> simp [e]
  -- the changes of direction along the chain
  have hone : ∀ k : Fin m, ∀ u v : ℝ, |u| < ρ k → |v| < ρ k →
      (Θ k.succ).toFun (u, v) =
        (Θ k.castSucc).toFun (1 / 2 - D.sign k * τ k * v, σ k * D.sign k * u) := by
    intro k u v hu hv
    obtain ⟨-, hσ, hτ, hl⟩ := hloc k
    have habs : ∀ {a b : ℝ}, (a = 1 ∨ a = -1) → |a * b| = |b| := fun h => by
      rcases h with e | e <;> simp [e]
    have h1 := (hl u v hu hv).2.2.2
    have h2 := (hl (-(D.sign k * τ k * v)) (σ k * D.sign k * u)
      (by rwa [abs_neg, mul_assoc, habs (D.sign_eq k), habs hτ])
      (by rwa [mul_assoc, habs hσ, habs (D.sign_eq k)])).2.2.1
    rw [hsnd, hst, zero_add] at h1
    rw [hfst, hft, show σ k * (σ k * D.sign k * u) = D.sign k * u by
      rw [mul_assoc, ← mul_assoc, hsq hσ, one_mul]] at h2
    rw [h1, sub_eq_add_neg, h2]
  obtain ⟨f₀, hf₀, hf₀s⟩ : ∃ f₀ : ℝ, (f₀ = 1 ∨ f₀ = -1) ∧ planeSign o (F 0) 0 * f₀ = 1 :=
    ⟨planeSign o (F 0) 0, mul_self_eq_one_iff.1 planeSign_mul_self, planeSign_mul_self⟩
  let ef : ℕ → ℝ × ℝ := Nat.rec (1, f₀) fun j r =>
    if h : j < m then (σ ⟨j, h⟩ * D.sign ⟨j, h⟩ * r.2, D.sign ⟨j, h⟩ * τ ⟨j, h⟩ * r.1) else r
  have hef : ∀ j, ((ef j).1 = 1 ∨ (ef j).1 = -1) ∧ ((ef j).2 = 1 ∨ (ef j).2 = -1) := by
    intro j
    induction j with
    | zero => exact ⟨.inl rfl, hf₀⟩
    | succ j ih =>
      simp only [ef]
      by_cases h : j < m
      · rw [dif_pos h]
        constructor <;> apply mul_self_eq_one_iff.1
        · rw [mul_mul_mul_comm, hsq ih.2, mul_mul_mul_comm, hsq (hloc _).2.1, hsq (D.sign_eq _)]
          simp
        · rw [mul_mul_mul_comm, hsq ih.1, mul_mul_mul_comm, hsq (hloc _).2.2.1, hsq (D.sign_eq _)]
          simp
      · rw [dif_neg h]; exact ih
  have habs1 : ∀ (j : ℕ) (x : ℝ), |(ef j).1 * x| = |x| ∧ |(ef j).2 * x| = |x| := fun j x => by
    rcases (hef j).1 with h | h <;> rcases (hef j).2 with h' | h' <;> simp [h, h']
  let A : Fin (m + 1) → ℂ → ℂ := fun i w => ⟨(ef i).1 * w.re, (ef i).2 * w.im⟩
  have hAc : ∀ i, Continuous (A i) := fun i =>
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun w : ℂ =>
      ((ef i).1 * w.re, (ef i).2 * w.im))
  have hAi : ∀ i, Injective (A i) := fun i v w h => by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    exact Complex.ext (mul_left_cancel₀ (by rcases (hef i).1 with e | e <;> simp [e]) h1)
      (mul_left_cancel₀ (by rcases (hef i).2 with e | e <;> simp [e]) h2)
  have hAim : ∀ i w, |(A i w).im| = |w.im| := fun i w => by
    rcases (hef i).2 with e | e <;> simp [A, e]
  have hFc : ∀ i, Continuous (F i) := fun i => (Θ i).continuous_toFun.comp (by fun_prop)
  let G : Fin (m + 1) → ℂ → S := fun i => F i ∘ A i
  have hGper : ∀ i (w : ℂ) (k : ℤ), G i (w + k) = G i w := fun i w k => by
    show (Θ i).toFun ((ef i).1 * (w + k).re, (ef i).2 * (w + k).im) = _
    rcases (hef i).1 with e | e
    · simp only [e, Complex.add_re, Complex.intCast_re, one_mul, Complex.add_im,
        Complex.intCast_im, add_zero, htw]
      simp [G, F, A, e]
    · simp only [e, Complex.add_re, Complex.intCast_re, Complex.add_im, Complex.intCast_im,
        add_zero, show (-1 : ℝ) * (w.re + k) = -w.re + ((-k : ℤ) : ℝ) by push_cast; ring, htw]
      simp [G, F, A, e]
  have hGinj : ∀ i, ∀ z w : ℂ, |z.im| ≤ 1 → |w.im| ≤ 1 → G i z = G i w →
      ∃ k : ℤ, w = z + k := fun i z w hz hw h => by
    obtain ⟨k, hk⟩ := (Θ i).injective_mod _ _ (by simpa using (hAim i z).trans_le hz)
      (by simpa using (hAim i w).trans_le hw) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
    rw [CurveStrip.twist_eq_one (Θ i) o, one_zpow, one_mul] at h2
    have him : w.im = z.im := mul_left_cancel₀
      (by rcases (hef i).2 with e | e <;> simp [e]) h2
    rcases (hef i).1 with e | e
    · exact ⟨k, Complex.ext (by simp [A, e] at h1; simpa using h1) (by simpa using him)⟩
    · exact ⟨-k, Complex.ext (by simp [A, e] at h1; simp; linarith) (by simpa using him)⟩
  have hGcross : ∀ (k : Fin m) (z : ℂ), |z.re| < ρ k → |z.im| < ρ k →
      G k.succ z = G k.castSucc (1 / 2 + Complex.I * z) := by
    intro k z hu hv
    have he : (ef k.succ).1 = σ k * D.sign k * (ef k).2 ∧
        (ef k.succ).2 = D.sign k * τ k * (ef k).1 := by
      simp only [Fin.val_succ, ef, dif_pos k.2, Fin.eta, and_self]
    have h := hone k ((ef k.succ).1 * z.re) ((ef k.succ).2 * z.im)
      (by rw [(habs1 _ _).1]; exact hu) (by rw [(habs1 _ _).2]; exact hv)
    show (Θ k.succ).toFun ((ef k.succ).1 * z.re, (ef k.succ).2 * z.im) =
      (Θ k.castSucc).toFun ((ef k).1 * (1 / 2 + Complex.I * z).re,
        (ef k).2 * (1 / 2 + Complex.I * z).im)
    obtain ⟨-, hσ, hτ, -⟩ := hloc k
    have hy : σ k * D.sign k * ((ef k.succ).1 * z.re) = (ef k).2 * z.re := by
      rw [he.1]
      linear_combination ((ef k).2 * z.re * D.sign k * D.sign k) * hsq hσ +
        (ef k).2 * z.re * hsq (D.sign_eq k)
    have hx : D.sign k * τ k * ((ef k.succ).2 * z.im) = (ef k).1 * z.im := by
      rw [he.2]
      linear_combination ((ef k).1 * z.im * D.sign k * D.sign k) * hsq hτ +
        (ef k).1 * z.im * hsq (D.sign_eq k)
    rw [h, hy, hx]
    rcases (hef k).1 with e | e <;> rw [e]
    · congr 2 <;> simp; ring
    · rw [← htw k.castSucc _ _ (-1)]
      congr 2 <;> simp; ring
  have hlocinj : ∀ i w, |w.im| < 1 → ∃ U, IsOpen U ∧ w ∈ U ∧ InjOn (G i) U := fun i w hw => by
    obtain ⟨U, hU, hwU, hUi⟩ := CurveStrip.exists_injOn (Θ i) (A i w) (by rw [hAim]; exact hw)
    exact ⟨A i ⁻¹' U, hU.preimage (hAc i), hwU, hUi.comp (hAi i).injOn (mapsTo_preimage _ _)⟩
  have hsign : ∀ i : Fin (m + 1), ∀ z : ℂ, |z.im| < 1 → planeSign o (G i) z = 1 := by
    have hband : IsPreconnected {z : ℂ | |z.im| < 1} := by
      refine Convex.isPreconnected ?_
      simp only [abs_lt, ofPred_and]
      exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
    suffices h0 : ∀ i : Fin (m + 1), planeSign o (G i) 0 = 1 from fun i z hz =>
      (planeSign_eq_of_isPreconnected hband ((hFc i).comp (hAc i)) (fun w hw => hlocinj i w hw)
        hz (by simp)).trans (h0 i)
    intro i
    induction i using Fin.induction with
    | zero =>
      obtain ⟨U, hU, hU0, hUi⟩ := CurveStrip.exists_injOn (Θ 0) 0 (by simp)
      have hA0 : A 0 0 = 0 := Complex.ext (by simp [A]) (by simp [A])
      rw [planeSign_comp isOpen_univ (hAc 0).continuousOn (hAi 0).injOn (mem_univ _) hU
        (hFc 0).continuousOn hUi (by rw [hA0]; exact hU0), hA0, localSign_scale (hef _).1 (hef _).2]
      simpa [ef] using hf₀s
    | succ k ih =>
      have hev : G k.succ =ᶠ[𝓝 0] G k.castSucc ∘ fun z => 1 / 2 + Complex.I * z := by
        filter_upwards [(isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds
            (show |(0 : ℂ).re| < ρ k by simpa using (hloc k).1),
          (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds
            (show |(0 : ℂ).im| < ρ k by simpa using (hloc k).1)] with z hu hv
        exact hGcross k z hu hv
      obtain ⟨U, hU, hU2, hUi⟩ := hlocinj k.castSucc (1 / 2 + Complex.I * 0) (by simp)
      rw [planeSign_congr hev, planeSign_comp (A := fun z => 1 / 2 + Complex.I * z)
        (G := G k.castSucc) isOpen_univ (by fun_prop) (fun a _ b _ h => by
          simpa using h) (mem_univ _) hU ((hFc _).comp (hAc _)).continuousOn hUi hU2,
        localSign_I_mul, mul_one,
        planeSign_eq_of_isPreconnected hband ((hFc _).comp (hAc _))
          (fun w hw => hlocinj _ w hw) (show |(1 / 2 + Complex.I * 0 : ℂ).im| < 1 by simp)
          (show |(0 : ℂ).im| < 1 by simp)]
      exact ih
  let cl : ℕ → Fin (m + 1) := fun i => ⟨min (i - 1) m, by omega⟩
  have hcl : ∀ (k : Fin (m + 1)), cl (k + 1) = k := fun k => Fin.ext (by simp [cl]; omega)
  refine ⟨{
    strip := fun i => G (cl i)
    width := min μ (1 / 8)
    width_pos := lt_min hμ (by norm_num)
    width_le := min_le_right _ _
    continuous := fun i => (hFc _).comp (hAc _)
    periodic := fun i => hGper _
    injective_mod := fun i => hGinj _
    range_core := fun i h1 hin => ?_
    cross := fun i h1 hin z hu hv => ?_
    overlap := fun i j h1 hij hjn p q hp hq h => ?_
    planeSign_eq_one := fun i h1 hin => hsign _ }⟩
  · obtain ⟨k, rfl⟩ : ∃ k : Fin (m + 1), i = k + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    rw [hcl, ← hD k, ← hrange k]
    have hG : ∀ x : ℝ, G k x = (Θ k).core ((ef k).1 * x) := fun x => by
      show (Θ k).toFun ((ef k).1 * (x : ℂ).re, (ef k).2 * (x : ℂ).im) = _
      simp [Canon.CurveStrip.core]
    simp only [hG]
    exact (Surjective.range_comp (f := fun x : ℝ => (ef k).1 * x)
      (fun y => ⟨(ef k).1 * y, by show _ * (_ * y) = y; rw [← mul_assoc, hsq (hef k).1, one_mul]⟩)
      (Θ k).core)
  · obtain ⟨k, rfl⟩ : ∃ k : Fin m, i = k + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    have e1 : cl (k + 1) = k.castSucc := hcl k.castSucc
    have e2 : cl (k + 1 + 1) = k.succ := hcl k.succ
    rw [e1, e2]
    exact hGcross k z (hu.trans_le ((min_le_left _ _).trans (hμρ k)))
      (hv.trans_le ((min_le_left _ _).trans (hμρ k)))
  · obtain ⟨a, rfl⟩ : ∃ a : Fin (m + 1), i = a + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin (m + 1), j = b + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
    rw [hcl, hcl] at h
    have hne : a ≠ b := fun e => by simp [e] at hij
    obtain ⟨k, N, M, hk⟩ := hthin a b hne _ _
      (by simpa [hAim] using hp.trans_le (min_le_left _ _))
      (by simpa [hAim] using hq.trans_le (min_le_left _ _)) h
    rcases hk with ⟨ha, hb, hu, hu'⟩ | ⟨ha, hb, -, -⟩
    swap
    · rw [hfst] at ha; rw [hsnd] at hb; subst ha hb
      simp at hij
    rw [hfst] at ha; rw [hsnd] at hb; subst ha hb
    rw [hft] at hu; rw [hst, zero_add] at hu'
    refine ⟨by simp, ?_⟩
    -- the point of the square read in the chart
    set e := (ef k.succ).1 with he
    set v₁ := (ef k.castSucc).2 * p.im with hv₁
    set u₂ := e * q.re - M with hu₂
    have hv₁' : |v₁| = |p.im| := (habs1 _ _).2
    have hv₂' : |(ef k.succ).2 * q.im| = |q.im| := (habs1 (k.succ : ℕ) q.im).2
    obtain ⟨-, hσ, hτ, hl⟩ := hloc k
    have hA : G k.castSucc p = (D.chart k).symm
        ⟨(ef k.castSucc).1 * p.re - (1 / 2 + N), σ k * v₁⟩ := by
      have := (hl ((ef k.castSucc).1 * p.re - (1 / 2 + N)) v₁ hu
        (hv₁'.trans_lt (hp.trans_le ((min_le_left _ _).trans (hμρ k))))).2.2.1
      rw [hfst, hft, ← htw _ _ _ N] at this
      rw [← this]
      show (Θ _).toFun _ = _
      congr 2
      ring
    have hB : G k.succ q = (D.chart k).symm
        ⟨-(D.sign k * τ k * ((ef k.succ).2 * q.im)), D.sign k * u₂⟩ := by
      have := (hl u₂ ((ef k.succ).2 * q.im) hu'
        (hv₂'.trans_lt (hq.trans_le ((min_le_left _ _).trans (hμρ k))))).2.2.2
      rw [hsnd, hst, ← htw _ _ _ M] at this
      rw [← this]
      show (Θ _).toFun _ = _
      congr 2
      simp only [hu₂]; ring
    have hchart := (D.chart k).symm.injOn
      ((hl _ v₁ hu (hv₁'.trans_lt (hp.trans_le ((min_le_left _ _).trans (hμρ k))))).1)
      ((hl u₂ _ hu' (hv₂'.trans_lt (hq.trans_le ((min_le_left _ _).trans (hμρ k))))).2.1)
      (hA.symm.trans (h.trans hB))
    have habs : |u₂| = |p.im| := by
      have h2 := congrArg (fun w : ℂ => |w.im|) hchart
      simp only [abs_mul] at h2
      rcases hσ with e1 | e1 <;> rcases D.sign_eq k with e2 | e2 <;>
        simp [e1, e2] at h2 <;> linarith
    have hz : |e * u₂| < min μ (1 / 8) := by
      rw [he, (habs1 _ _).1, habs]
      exact hp
    obtain ⟨b', hb'⟩ : ∃ b' : ℤ, q.re = e * u₂ + b' := by
      rcases (hef k.succ).1 with e1 | e1
      · exact ⟨M, by rw [hu₂, he, e1]; ring⟩
      · exact ⟨-M, by rw [hu₂, he, e1]; push_cast; ring⟩
    have hq' : q = ⟨e * u₂, q.im⟩ + (b' : ℂ) := Complex.ext (by simpa using hb') (by simp)
    have hp' : G k.castSucc p = G k.castSucc (1 / 2 + Complex.I * ⟨e * u₂, q.im⟩) :=
      h.trans ((congrArg (G k.succ) hq').trans ((hGper _ _ _).trans
        (hGcross k ⟨e * u₂, q.im⟩ (hz.trans_le ((min_le_left _ _).trans (hμρ k)))
          (hq.trans_le ((min_le_left _ _).trans (hμρ k))))))
    obtain ⟨a', ha'⟩ := hGinj _ _ p (by
        simpa using hz.le.trans ((min_le_right _ _).trans (by norm_num)))
      (hp.le.trans ((min_le_right _ _).trans (by norm_num))) hp'.symm
    exact ⟨⟨e * u₂, q.im⟩, a', b', hz, hq, ha', hq'⟩

end Surface
