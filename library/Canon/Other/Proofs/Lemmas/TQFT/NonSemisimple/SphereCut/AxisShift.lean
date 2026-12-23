import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PlaneOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpherePairWinding

/-!
# Shifting the points of an axis of the sphere

Any increasing row of points of the great circle through the axis is carried to any other of the
same length by a positive diffeomorphism of the sphere that carries the axis vectors at the points
onto those at the images. Both rows are pushed outwards to evenly spaced points by displacements
along the axis, increasing near it, stationary at the points, cut off far away.

## Main results

* `Canon.SpherePlane.exists_diffeomorph_axisPoint`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.SpherePlane

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The axis vector at a point of the axis. -/
private abbrev axisVector (a : ℝ) : E2 :=
  differential (𝓡 2) (𝓡 2) point (!₂[a, 0] : E2) (EuclideanSpace.single 0 1)

/-- A bounded increasing smooth function with prescribed increasing values at increasing points,
stationary at them and constant past the last one. -/
private lemma exists_monotone_interp : ∀ {n : ℕ} {a d : Fin (n + 1) → ℝ}, StrictMono a →
    Monotone d → ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ Monotone G ∧ (∃ B, ∀ x, |G x| ≤ B) ∧
      (∀ j, G (a j) = d j) ∧ (∀ j, deriv G (a j) = 0) ∧
        ∀ x, a (Fin.last n) ≤ x → G x = d (Fin.last n)
  | 0, a, d, _, _ => ⟨fun _ ↦ d 0, contDiff_const, monotone_const, ⟨|d 0|, fun _ ↦ le_rfl⟩,
      fun j ↦ congrArg d (Fin.ext (by omega)), fun _ ↦ deriv_const _ _, fun _ _ ↦ rfl⟩
  | n + 1, a, d, ha, hd => by
    obtain ⟨G, hG, hm, ⟨B, hB⟩, hv, hG', hlast⟩ := exists_monotone_interp (n := n)
      (ha.comp Fin.strictMono_castSucc) (hd.comp Fin.strictMono_castSucc.monotone)
    set p := a (Fin.last n).castSucc with hp
    set q := a (Fin.last (n + 1)) with hq
    have hpq : p < q := ha (Fin.castSucc_lt_last _)
    set δ := d (Fin.last (n + 1)) - d (Fin.last n).castSucc with hδ
    have hδ0 : 0 ≤ δ := sub_nonneg.2 (hd (Fin.castSucc_lt_last _).le)
    set S : ℝ → ℝ := fun x ↦ Real.smoothTransition ((x - p) / (q - p)) with hS
    have hSq : ∀ x, q ≤ x → S x = 1 := fun x hx ↦
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    refine ⟨fun x ↦ G x + δ * S x, hG.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))),
      fun x y hxy ↦ add_le_add (hm hxy) (mul_le_mul_of_nonneg_left
        (Real.smoothTransition.monotone
          (div_le_div_of_nonneg_right (by linarith) (by linarith))) hδ0),
      ⟨B + δ, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB x) ?_)⟩, fun j ↦ ?_, fun j ↦ ?_,
      fun x hx ↦ ?_⟩
    · rw [abs_mul, abs_of_nonneg hδ0]
      exact mul_le_of_le_one_right hδ0
        ((abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _))
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · show G q + δ * S q = _
        rw [hlast q hpq.le, hSq q le_rfl]
        show d (Fin.last n).castSucc + δ * 1 = _
        ring
      · show G (a j.castSucc) + δ * S (a j.castSucc) = _
        have h : a j.castSucc ≤ p := ha.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))
        rw [show S (a j.castSucc) = 0 from Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero]
        exact hv j
    · have hSd : Differentiable ℝ S := (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)).differentiable (n := ∞) (by simp)
      rw [((hG.differentiable (by simp) _).hasDerivAt.fun_add
        ((hSd _).hasDerivAt.const_mul δ)).deriv]
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ d (Fin.last n).castSucc)
          (eventually_of_mem (Ioi_mem_nhds hpq) fun x hx ↦ hlast x (le_of_lt hx)), deriv_const,
          IsLocalMax.deriv_eq_zero (f := S) (.of_forall fun x ↦
            (Real.smoothTransition.le_one _).trans_eq (hSq q le_rfl).symm)]
        simp
      · have h : a j.castSucc ≤ p := ha.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))
        rw [show deriv G (a j.castSucc) = 0 from hG' j,
          IsLocalMin.deriv_eq_zero (f := S) (.of_forall fun x ↦
            (Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))).trans_le
                (Real.smoothTransition.nonneg _))]
        simp
    · show G x + δ * S x = _
      rw [hlast x ((hpq.le.trans hx :)), hSq x hx]
      show d (Fin.last n).castSucc + δ * 1 = _
      ring

/-- A smooth plateau: one on `[-R, R]`, zero off `(-2 R, 2 R)`, with values in `[0, 1]`. -/
private lemma exists_plateau : ∃ C : ℝ, ∀ R > (0 : ℝ), ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x, |x| ≤ R → f x = 1) ∧ (∀ x, 2 * R ≤ |x| → f x = 0) ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ x, |deriv f x| ≤ C / R := by
  obtain ⟨f, hf⟩ : ∃ f : ContDiffBump (0 : ℝ), f.rIn = 1 ∧ f.rOut = 2 :=
    ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
  obtain ⟨C, hC⟩ := (f.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
    |>.bounded_above_of_compact_support f.hasCompactSupport.deriv
  refine ⟨C, fun R hR ↦ ⟨fun x ↦ f (x / R), f.contDiff.comp (contDiff_id.div_const _),
    fun x hx ↦ f.one_of_mem_closedBall ?_, fun x hx ↦ f.zero_of_le_dist ?_,
    fun x ↦ ⟨f.nonneg, f.le_one⟩, fun x ↦ ?_⟩⟩
  · rw [hf.1, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR,
      div_le_one hR]
    exact hx
  · rw [hf.2, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR, le_div_iff₀ hR]
    exact hx
  · have h : HasDerivAt (fun y ↦ f (y / R)) (deriv f (x / R) * (1 / R)) x :=
      ((f.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id x).div_const R)
    rw [h.deriv, abs_mul, abs_of_pos (one_div_pos.2 hR), mul_one_div]
    exact div_le_div_of_nonneg_right ((Real.norm_eq_abs _).ge.trans (hC _)) hR.le

/-- An increasing row is pushed out to any with larger gaps by a displacement along the axis with
compact support that is stationary at the row. -/
private lemma exists_displacement {n : ℕ} {a c : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (hc : Monotone fun j ↦ c j - a j) :
    ∃ (w : E2 → ℝ) (K : Set E2) (B : ℝ), ContDiff ℝ ∞ w ∧ IsCompact K ∧ (∀ q ∉ K, w q = 0) ∧
      (∀ q, |w q| ≤ B) ∧ (∀ q, 0 < 1 + fderiv ℝ w q (EuclideanSpace.single 0 1)) ∧
      ∀ j, w !₂[a j, 0] = c j - a j ∧
        fderiv ℝ w !₂[a j, 0] (EuclideanSpace.single 0 1) = 0 := by
  obtain ⟨G, hG, hm, ⟨B, hB⟩, hv, hG', -⟩ := exists_monotone_interp ha hc
  obtain ⟨C, hC⟩ := exists_plateau
  set R := ∑ j, |a j| + |C| * |B| + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨f, hf, hf1, hf0, hfb, hfd⟩ := hC R hR0
  have haR : ∀ j, |a j| ≤ R := fun j ↦ by
    have := Finset.single_le_sum (fun i _ ↦ abs_nonneg (a i)) (Finset.mem_univ j)
    have : 0 ≤ |C| * |B| := by positivity
    linarith
  set g : ℝ → ℝ := fun x ↦ f x * G x with hg
  have hgs : ContDiff ℝ ∞ g := hf.mul hG
  have hgd : ∀ x, -1 < deriv g x := fun x ↦ by
    have h1 := (hf.differentiable (by simp) x).hasDerivAt
    have h2 := (hG.differentiable (by simp) x).hasDerivAt
    rw [(h1.fun_mul h2).deriv]
    have h3 : 0 ≤ f x * deriv G x := mul_nonneg (hfb x).1 hm.deriv_nonneg
    have h4 : |deriv f x * G x| < 1 := by
      rw [abs_mul]
      refine (mul_le_mul (hfd x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hfd x))).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_one hR0]
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (a i)
      linarith [le_abs_self (C * B), abs_mul C B]
    linarith [(abs_lt.1 h4).1]
  refine ⟨fun q ↦ g (q 0) * f (q 1), Metric.closedBall 0 (4 * R), |B|, ?_,
    isCompact_closedBall _ _, fun q hq ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun j ↦ ?_⟩
  · exact (hgs.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  · rw [Metric.mem_closedBall, dist_zero_right, not_le, EuclideanSpace.norm_eq,
      Real.lt_sqrt (by positivity)] at hq
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hq
    by_cases h0 : 2 * R ≤ |q 0|
    · simp [hg, hf0 _ h0]
    by_cases h1 : 2 * R ≤ |q 1|
    · simp [hf0 _ h1]
    exfalso
    nlinarith [abs_lt.1 (not_le.1 h0), abs_lt.1 (not_le.1 h1)]
  · show |g (q 0) * f (q 1)| ≤ |B|
    rw [hg, abs_mul, abs_mul, abs_of_nonneg (hfb _).1, abs_of_nonneg (hfb _).1]
    refine ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hfb _).2)
      (hfb _).1).trans (mul_le_of_le_one_right (abs_nonneg _) (hfb _).2)).trans
        ((hB _).trans (le_abs_self B))
  · have h0 : HasFDerivAt (fun u : E2 ↦ g (u 0))
        (deriv g (q 0) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)) q :=
      ((hgs.differentiable (by simp) (q 0)).hasDerivAt.comp_hasFDerivAt q
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt :)
    have h1 : HasFDerivAt (fun u : E2 ↦ f (u 1))
        (deriv f (q 1) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)) q :=
      ((hf.differentiable (by simp) (q 1)).hasDerivAt.comp_hasFDerivAt q
        (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt :)
    rw [(h0.fun_mul h1).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      PiLp.proj_apply, PiLp.single_apply]
    norm_num
    rcases (hfb (q 1)).1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [hgd (q 0), (hfb (q 1)).2]
  · refine ⟨?_, ?_⟩
    · show g ((!₂[a j, 0] : E2) 0) * f ((!₂[a j, 0] : E2) 1) = _
      simp [hg, hf1 _ (haR j), hf1 0 (by simp [hR0.le]), hv]
    have hg0 : deriv g (a j) = 0 := by
      rw [((hf.differentiable (by simp) _).hasDerivAt.fun_mul
        (hG.differentiable (by simp) _).hasDerivAt).deriv, hG' j,
        IsLocalMax.deriv_eq_zero (.of_forall fun x ↦ (hfb x).2.trans_eq (hf1 _ (haR j)).symm)]
      simp
    have h0 : HasFDerivAt (fun u : E2 ↦ g (u 0))
        (deriv g (a j) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)) !₂[a j, 0] :=
      ((hgs.differentiable (by simp) (a j)).hasDerivAt.comp_hasFDerivAt (!₂[a j, 0] : E2)
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt :)
    have h1 : HasFDerivAt (fun u : E2 ↦ f (u 1))
        (deriv f 0 • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)) !₂[a j, 0] :=
      ((hf.differentiable (by simp) 0).hasDerivAt.comp_hasFDerivAt (!₂[a j, 0] : E2)
        (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt :)
    rw [(h0.fun_mul h1).fderiv, hg0]
    simp

/-- An increasing row of points of the axis is pushed out to any with larger gaps. -/
private lemma exists_diffeomorph_gaps {n : ℕ} {a c : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (hc : Monotone fun j ↦ c j - a j) :
    ∃ L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2,
      IsOrientationPreserving (ManifoldOrientation.sphere 2) (ManifoldOrientation.sphere 2) L ∧
      ∀ j, L (axisPoint (a j)) = axisPoint (c j) ∧
        differential (𝓡 2) (𝓡 2) L (axisPoint (a j)) (axisVector (a j)) = axisVector (c j) := by
  obtain ⟨w, K, B, hw, hK, hw0, hwB, hpos, hwa⟩ := exists_displacement ha hc
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, hTv⟩ :=
    exists_isotopy_along hw hwB (EuclideanSpace.single 0 1 : E2) hpos
  have hTK : ∀ s q, q ∉ K → T s q = q := fun s q hq ↦ by
    obtain ⟨k, hk⟩ := hTv s
    simp [hk, hw0 q hq]
  have hUK : ∀ s q, q ∉ K → U s q = q := fun s q hq ↦ by
    conv_lhs => rw [← hTK s q hq, hUT]
  have hφe : Topology.IsOpenEmbedding point :=
    .of_continuous_injective_isOpenMap contMDiff_point.continuous injective_point
      isLocalDiffeomorph_point.isOpenMap
  have hφb : ∀ q, Bijective (mfderiv (𝓡 2) (𝓡 2) point q) := bijective_differential_point
  have hs : ∀ {P : ℝ → E2 → E2}, ContDiff ℝ ∞ (uncurry P) → (∀ s q, q ∉ K → P s q = q) →
      ContMDiff (𝓡 2) (𝓡 2) ∞ (extendById point (P 1)) := fun hP hPK ↦
    (contMDiff_extendById contMDiff_point hφe hφb hP hK hPK).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ {P Q : ℝ → E2 → E2}, (∀ s q, P s (Q s q) = q) → ∀ x : UnitSphere 2,
      extendById point (P 1) (extendById point (Q 1) x) = x := fun {P Q} h x ↦ by
    by_cases hx : x ∈ range point
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply injective_point, extendById_apply injective_point, h]
    · simp only [extendById, extend_apply' _ _ _ hx, id]
  let L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2 :=
    { toFun := extendById point (T 1)
      invFun := extendById point (U 1)
      left_inv := hinv hUT
      right_inv := hinv hTU
      contMDiff_toFun := hs hT hTK
      contMDiff_invFun := hs hU hUK }
  refine ⟨L, ?_, fun j ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨q₀, hq₀⟩ : ∃ q, q ∉ K := by
      by_contra h
      push Not at h
      exact noncompact_univ E2 (eq_univ_of_forall h ▸ hK)
    have hev : (L : UnitSphere 2 → UnitSphere 2) =ᶠ[𝓝 (point q₀)] id := by
      filter_upwards [(hK.image hφe.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨q, hq, he⟩ ↦ hq₀ (injective_point he ▸ hq)] with x hx
      exact extendById_of_notMem (s := 1) hφe hTK hx
    have := SpherePlane.connectedSpace
    exact fun x ↦ PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ ↦ (L.contMDiff y).of_le (by simp))
      (fun y _ ↦ (L.mfderivToContinuousLinearEquiv (by simp) y).bijective)
      (mem_univ (point q₀)) ((preservesOrientationAt_id _).congr hev) (mem_univ x)
  · show extendById point (T 1) (point _) = _
    rw [extendById_apply injective_point, hT1, (hwa j).1]
    refine congrArg point (PiLp.ext fun i ↦ ?_)
    fin_cases i <;> simp
  · have ht := tangentMap_extendById contMDiff_point hφe hφb hT hK hTK 1
      (⟨!₂[a j, 0], EuclideanSpace.single 0 1⟩ : TangentBundle (𝓡 2) E2)
    have hd : fderiv ℝ (T 1) !₂[a j, 0] (EuclideanSpace.single 0 1) =
        (EuclideanSpace.single 0 1 : E2) := by
      rw [show T 1 = fun q ↦ id q + w q • (EuclideanSpace.single 0 1 : E2) from funext hT1,
        ((hasFDerivAt_id _).fun_add
        ((hw.differentiable (by simp) _).hasFDerivAt.smul_const _)).fderiv]
      simp [(hwa j).2]
    have hp : T 1 !₂[a j, 0] = !₂[c j, 0] := by
      rw [hT1, (hwa j).1]
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;> simp
    have h2 := congrArg (fun v : TangentBundle (𝓡 2) (UnitSphere 2) ↦ (v.2 : E2)) ht
    simp only [tangentMap, mfderiv_eq_fderiv] at h2
    refine h2.trans ?_
    rw [hp]
    exact congrArg (differential (𝓡 2) (𝓡 2) point !₂[c j, 0]) hd

/-- An increasing row of points of the axis is carried to any other of the same length by a
positive diffeomorphism that carries the axis vectors at the points onto those at the images. -/
theorem exists_diffeomorph_axisPoint {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) : ∃ L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2,
      IsOrientationPreserving (ManifoldOrientation.sphere 2) (ManifoldOrientation.sphere 2) L ∧
      ∀ j, L (axisPoint (a j)) = axisPoint (b j) ∧
        differential (𝓡 2) (𝓡 2) L (axisPoint (a j))
            (differential (𝓡 2) (𝓡 2) point !₂[a j, 0] (EuclideanSpace.single 0 1)) =
          differential (𝓡 2) (𝓡 2) point !₂[b j, 0] (EuclideanSpace.single 0 1) := by
  rcases n with _ | n
  · exact ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun j ↦ j.elim0⟩
  set D := ∑ j, (|a j| + |b j|) with hD
  set c : Fin (n + 1) → ℝ := fun j ↦ 2 * D * (j : ℕ) with hc
  have hgap : ∀ {x : Fin (n + 1) → ℝ}, (∀ j, |x j| ≤ D) → Monotone fun j ↦ c j - x j :=
    fun {x} hx i j hij ↦ by
      rcases hij.eq_or_lt with rfl | h
      · exact le_rfl
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        have := abs_le.1 (hx i)
        have := abs_le.1 (hx j)
        have hD0 : 0 ≤ D := (abs_nonneg _).trans (hx i)
        show c i - x i ≤ c j - x j
        simp only [hc]
        nlinarith
  obtain ⟨La, hLa, hLa'⟩ := exists_diffeomorph_gaps ha (c := c) (hgap fun j ↦
    (le_add_of_nonneg_right (abs_nonneg (b j))).trans (Finset.single_le_sum
      (fun i _ ↦ add_nonneg (abs_nonneg (a i)) (abs_nonneg (b i))) (Finset.mem_univ j)))
  obtain ⟨Lb, hLb, hLb'⟩ := exists_diffeomorph_gaps hb (c := c) (hgap fun j ↦
    (le_add_of_nonneg_left (abs_nonneg (a j))).trans (Finset.single_le_sum
      (fun i _ ↦ add_nonneg (abs_nonneg (a i)) (abs_nonneg (b i))) (Finset.mem_univ j)))
  refine ⟨La.trans Lb.symm, hLb.symm_diffeomorph.comp hLa
    (Lb.symm.mdifferentiable (by simp)) (La.mdifferentiable (by simp)), fun j ↦ ?_⟩
  obtain ⟨hpa, hda⟩ := hLa' j
  obtain ⟨hpb, hdb⟩ := hLb' j
  have hb' : Lb.symm (axisPoint (c j)) = axisPoint (b j) := by
    rw [← hpb, Diffeomorph.symm_apply_apply]
  refine ⟨(congrArg Lb.symm hpa).trans hb', ?_⟩
  have h1 : ∀ v, differential (𝓡 2) (𝓡 2) (Lb.symm ∘ La) (axisPoint (a j)) v =
      differential (𝓡 2) (𝓡 2) Lb.symm (axisPoint (c j))
        (differential (𝓡 2) (𝓡 2) La (axisPoint (a j)) v) := fun v ↦ by
    rw [← hpa]
    exact DFunLike.congr_fun (mfderiv_comp _ (Lb.symm.mdifferentiable (by simp) _)
      (La.mdifferentiable (by simp) _)) v
  have h2 : differential (𝓡 2) (𝓡 2) Lb.symm (axisPoint (c j)) (axisVector (c j)) =
      axisVector (b j) := by
    rw [← hdb, ← hpb]
    have h := mfderiv_comp (axisPoint (b j)) (Lb.symm.mdifferentiable (by simp) _)
      (Lb.mdifferentiable (by simp) _)
    rw [show (Lb.symm : UnitSphere 2 → UnitSphere 2) ∘ Lb = id from
      funext Lb.symm_apply_apply, mfderiv_id] at h
    exact (DFunLike.congr_fun h _).symm
  refine (h1 _).trans ?_
  rw [hda]
  exact h2

end Canon.SpherePlane

end
