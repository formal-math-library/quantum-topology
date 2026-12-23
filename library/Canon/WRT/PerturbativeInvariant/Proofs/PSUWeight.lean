/-
Lê's theorem for `PSU(n)`, from the values at large primes and the case of diagonal linking.
-/
import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Bridge.Proofs.LMO.OmegaIntegral
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.SplitOmega
import Canon.LMO.NormalizedInvariant
import Canon.Lemmas.LieSuper.SlWeightSeriesMul
import Canon.Lemmas.WRT.OhtsukiCongruence.ExpTransform
import Canon.Lemmas.WRT.OhtsukiCongruence.Inverse
import Canon.Lemmas.WRT.RationalOhtsukiCongruence
import Canon.WRT.PerturbativeInvariant

/-!
# The weight system of `sl_n` carries the LMO invariant to the perturbative `PSU(n)` series

Split framed unknots reduce the theorem to algebraically split links. The value at a large prime,
the series and the weight of the Århus integral are all multiplicative, and the unknots have
invertible ones, so the series of the manifold is that of the split link divided by theirs.

## Main results

* `WRT.slWeightSeries_eq_perturbativePSUSeries_of`
-/

noncomputable section

open scoped Manifold ContDiff
open Jacobi

namespace WRT

/-- The relation `V p` gives at every large prime `p` the `PSU(n)` invariant of surgery
presentations: every framed link has one value, values multiply under split union and are kept by
Kirby moves, and for a rational homology sphere they are the values of the invariant. -/
def IsPSULinkValue (n : ℕ) (V : ℕ → Canon.SpatialFramedLink → ℂ → Prop) : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
    (∀ F, ∃! v, V p F v) ∧
    (∀ A U C x y, A.IsSplitUnion U C → V p A x → V p U y → V p C (x * y)) ∧
    (∀ A C x, A.IsKirbyEquivalent C → V p A x → V p C x) ∧
    ∀ (M : BordismB.ClosedOrientedManifold 3),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      ∀ F : Canon.SpatialFramedLink, F.linkingMatrix.det ≠ 0 →
      ∀ T : Canon.ClosedOrientedManifold 3,
        M.orientation.Diffeomorphic (Manifold.Orientation.ofOther T.orientation) →
        T.IsPresentedBy F → ∀ s, IsPSUValue n p M.carrier M.orientation s ↔ V p F s

/-- The formula for algebraically split links: for diagonal linking with nonzero framings one
series has the congruences of every degree to the values normalised by the Legendre symbol, and
after `q = exp ħ` it is the weight of the Århus integral over the power `n (n - 1) / 2` of the
product of the absolute framings. -/
def IsDiagonalPSUWeightFormula (n : ℕ) (V : ℕ → Canon.SpatialFramedLink → ℂ → Prop) : Prop :=
  ∀ (F : Canon.SpatialFramedLink) (g : Fin F.numComponents → ℤ), (∀ i, g i ≠ 0) →
    F.linkingMatrix = Matrix.diagonal g →
    ∀ S : TangleB F.numComponents 0, S.IsMorse →
      S.ClosesTo (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toLink →
      ∃ x : PowerSeries ℚ,
        (∀ k : ℕ, ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P < p → ∀ v, V p F v →
          CyclotomicAdic.IsCongr p (Complex.exp (2 * Real.pi * Complex.I / p)) (k + 1) x
            ((jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ (n - 1) * v)) ∧
        PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar x) =
          (((∏ i, g i).natAbs : ℂ) ^ (n * (n - 1) / 2))⁻¹ • slWeightSeries ℂ n
            (Aarhus.integral S (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)))

variable {n : ℕ} {V : ℕ → Canon.SpatialFramedLink → ℂ → Prop}

/-- An algebraically split link has its series, its weight formula and its elements `Ω_m` from
one integral. -/
private theorem exists_series_weight_of_diagonal (hn : n ≠ 0)
    (h : IsDiagonalPSUWeightFormula n V) (F : Canon.SpatialFramedLink)
    (g : Fin F.numComponents → ℤ) (hg0 : ∀ i, g i ≠ 0)
    (hg : F.linkingMatrix = Matrix.diagonal g) :
    ∃ (x : PowerSeries ℚ) (a : Space.Completed ℂ),
      (∀ m, Canon.FiniteType.LMO.IsOmega m F (Space.truncatedEquiv ℂ m
        ((F.linkingMatrix.det.natAbs : ℂ) ^ m • Space.Completed.toTruncated ℂ m a))) ∧
      PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar x) =
        (((∏ i, g i).natAbs : ℂ) ^ (n * (n - 1) / 2))⁻¹ • slWeightSeries ℂ n a ∧
      PowerSeries.constantCoeff x ≠ 0 ∧
      ∀ k : ℕ, ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P < p → ∀ v, V p F v →
        CyclotomicAdic.IsCongr p (Complex.exp (2 * Real.pi * Complex.I / p)) (k + 1) x
          ((jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ (n - 1) * v) := by
  obtain ⟨T, hT, hTL⟩ := TangleB.exists_isMorse_closesTo
    (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toLink
  have hdet : F.linkingMatrix.det ≠ 0 := by
    rw [hg, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hg0 i
  obtain ⟨x, hc, hW⟩ := h F g hg0 hg T hT hTL
  refine ⟨x, _, fun m => Aarhus.isOmega_integral rfl (fun _ => rfl) hdet hT hTL m, hW,
    fun h0 => ?_, hc⟩
  have := congrArg PowerSeries.constantCoeff hW
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    OhtsukiLaplace.coeff_toHbar, Finset.sum_range_one, pow_zero, PowerSeries.coeff_zero_one,
    mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul, smul_eq_mul] at this
  simp only [slWeightSeries, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    Aarhus.component_zero_integral, graphWeightSystem_slTrace_one hn, mul_one] at this
  exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun i _ => hg0 i)))) this.symm

/-- The series, the integral and the weight formula of a framed unknot with nonzero framing. -/
private theorem exists_series_weight_framedUnknot (hn : n ≠ 0)
    (h : IsDiagonalPSUWeightFormula n V) {e : ℤ} (he : e ≠ 0) :
    ∃ (x : PowerSeries ℚ) (a : Space.Completed ℂ),
      (∀ m, Canon.FiniteType.LMO.IsOmega m (Canon.SpatialFramedLink.framedUnknot e)
        (Space.truncatedEquiv ℂ m (((Canon.SpatialFramedLink.framedUnknot
          e).linkingMatrix.det.natAbs : ℂ) ^ m • Space.Completed.toTruncated ℂ m a))) ∧
      (Canon.SpatialFramedLink.framedUnknot e).linkingMatrix.det.natAbs = e.natAbs ∧
      PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar x) =
        ((e.natAbs : ℂ) ^ (n * (n - 1) / 2))⁻¹ • slWeightSeries ℂ n a ∧
      PowerSeries.constantCoeff x ≠ 0 ∧
      ∀ k : ℕ, ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P < p →
        ∀ v, V p (Canon.SpatialFramedLink.framedUnknot e) v →
          CyclotomicAdic.IsCongr p (Complex.exp (2 * Real.pi * Complex.I / p)) (k + 1) x
            ((jacobiSym (e.natAbs : ℤ) p : ℂ) ^ (n - 1) * v) := by
  set U := Canon.SpatialFramedLink.framedUnknot e
  have hs : Subsingleton (Fin U.numComponents) := by
    rw [Canon.SpatialFramedLink.numComponents_framedUnknot]; infer_instance
  have hU : U.linkingMatrix = Matrix.diagonal fun _ => e := Matrix.ext fun i j => by
    rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq]
    exact Canon.SpatialFramedLink.linkingMatrix_framedUnknot e i i
  have hp : ∏ _i : Fin U.numComponents, e = e := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Canon.SpatialFramedLink.numComponents_framedUnknot, pow_one]
  obtain ⟨x, a, hΩ, hW, h0, hc⟩ :=
    exists_series_weight_of_diagonal hn h U _ (fun _ => he) hU
  simp only [hp] at hW hc
  exact ⟨x, a, hΩ, by rw [hU, Matrix.det_diagonal, hp], hW, h0, hc⟩

/-- Lê's theorem for `PSU(n)`, given the values at large primes and the case of diagonal linking.

Route: Lê's reduction.  Split framed unknots and slides make a presentation algebraically split
(`Canon.SpatialFramedLink.exists_algebraicallySplit`); the values, the integrals and the weights
of `sl_n` multiply, the congruences of the unknots are invertible, and congruences at infinitely
many primes determine a series. -/
theorem slWeightSeries_eq_perturbativePSUSeries_of (hn : 2 ≤ n) (hV : IsPSULinkValue n V)
    (hD : IsDiagonalPSUWeightFormula n V) (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃! x : PowerSeries ℚ, IsPerturbativePSUSeries n M.carrier M.orientation x) ∧
      (∃ z, LMO.IsNormalizedValue M z) ∧
      ∀ (x : PowerSeries ℚ) (z : Jacobi.Space.Completed ℂ),
        IsPerturbativePSUSeries n M.carrier M.orientation x → LMO.IsNormalizedValue M z →
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.subst (PowerSeries.exp ℚ - 1) x) =
            ((Manifold3.firstHomologyOrder M.carrier : ℂ) ^ (n * (n - 1) / 2))⁻¹ •
              Jacobi.slWeightSeries ℂ n z := by
  classical
  have hn0 : n ≠ 0 := by omega
  -- a presentation and the LMO invariant
  obtain ⟨k₀, L₀, hS, hdet₀⟩ := Aarhus.exists_isSurgery_det_ne_zero hM
  obtain ⟨F, κ, -, hl, hf⟩ := L₀.exists_spatialFramedLink
  obtain ⟨N, hN, hh⟩ := hS.exists_isSurgeryPresentation_toSphere hl hf
  obtain ⟨T₀, hT₀, hTL₀⟩ := TangleB.exists_isMorse_closesTo L₀.toLink
  set b := Aarhus.integral T₀ L₀
  set H := Manifold3.firstHomologyOrder M.carrier with hHdef
  have hmat := Knot.IntFramedLink.linkingMatrix_eq_submatrix hl hf
  have hdet : F.linkingMatrix.det ≠ 0 := by
    rwa [hmat, Matrix.det_submatrix_equiv_self] at hdet₀
  have hH : F.linkingMatrix.det.natAbs = H := by
    rw [hHdef, ← (Aarhus.natAbs_det_linkingMatrix hM hS).1, hmat,
      Matrix.det_submatrix_equiv_self]
  have hH0 : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hH ▸ Int.natAbs_ne_zero.2 hdet)
  obtain ⟨-, ⟨w₀, hw₀⟩, hlmo⟩ := Aarhus.integral_eq_lmo_of Aarhus.isReducedClosure_of_closesTo M hM
  have hb : Aarhus.IsValue M b := ⟨k₀, L₀, T₀, hdet₀, hS, hT₀, hTL₀, rfl⟩
  have hz : ∀ z, LMO.IsNormalizedValue M z → z = b := fun z ⟨_, w, hw, hwz⟩ =>
    GradedCompletion.ext fun d => by
      rw [hlmo b w hb hw d, GradedCompletion.component_apply, GradedCompletion.component_apply,
        hwz d, smul_smul, ← mul_pow, inv_mul_cancel₀ hH0, one_pow, one_smul]
  have hTdiff : M.orientation.Diffeomorphic
      (Manifold.Orientation.ofOther M.toOther.orientation) := by
    show M.orientation.Diffeomorphic (Manifold.Orientation.ofOther M.orientation.toOther)
    rw [Manifold.Orientation.ofOther_toOther]
    exact ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, M.orientation.preserves_diffeomorph_refl⟩
  -- the algebraically split link
  have hFb := Aarhus.isOmega_integral hl hf hdet hT₀ hTL₀
  obtain ⟨m, e, L, g, he, hg, hL, hdetg, hv⟩ := F.exists_algebraicallySplit hdet
  obtain ⟨xL, aL, hLΩ, hLW, -, hLc⟩ := exists_series_weight_of_diagonal hn0 hD L g hg hL
  choose xU u hUΩ hUdet hUW hU0 hUc using
    fun i => exists_series_weight_framedUnknot hn0 hD (he i)
  have hLdet : L.linkingMatrix.det.natAbs = (∏ i, g i).natAbs := by rw [hL, Matrix.det_diagonal]
  have hprod : (∏ i, g i).natAbs = H * ∏ i, (e i).natAbs := by
    rw [hdetg, hH]
    exact congrArg _ (map_prod Int.natAbsHom _ _)
  have hab : aL = b * ∏ i, u i :=
    Aarhus.integral_eq_mul_prod (F := F) (G := L)
      (U := fun i => Canon.SpatialFramedLink.framedUnknot (e i))
      (by rw [hL, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hg i)
      (by rw [hLdet, hprod, hH, Finset.prod_congr rfl fun i _ => hUdet i])
      (Canon.SpatialFramedLink.isOmega_prod_of_multiplicative hv) hFb hUΩ hLΩ
  have hP0 : PowerSeries.constantCoeff (∏ i, xU i) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hU0 i
  set y := xL * (∏ i, xU i)⁻¹ with hy
  -- `y` has the congruences of the manifold
  have hyP : IsPerturbativePSUSeries n M.carrier M.orientation y := by
    refine ⟨hM, fun k => ?_⟩
    obtain ⟨P, hP⟩ := hV
    obtain ⟨PL, hPL⟩ := hLc k
    choose PU hPU using fun i => hUc i k
    refine ⟨P + PL + (∑ i, PU i) + (PowerSeries.constantCoeff (∏ i, xU i)).num.natAbs,
      fun p hp ho hlt => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hex, hmul, hkir, hiff⟩ := hP p hp (by omega)
    obtain ⟨v, hv0, hv1⟩ := hex F
    choose w hw using fun i => (hex (Canon.SpatialFramedLink.framedUnknot (e i))).exists
    refine ⟨v, fun s => ?_, ?_⟩
    · rw [hiff M hM F hdet M.toOther hTdiff ⟨N, hN, hh⟩]
      exact ⟨hv1 s, fun h => h ▸ hv0⟩
    set ζ := Complex.exp (2 * Real.pi * Complex.I / p) with hζdef
    have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hcL := hPL p (by omega) _ (hv ℂ (V p) hmul hkir v w hv0 hw)
    have hcU := CyclotomicAdic.isCongr_prod Finset.univ xU _ fun i _ => hPU i p (by
      have := Finset.single_le_sum (f := PU) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega) (w i) (hw i)
    obtain ⟨hne, hcI⟩ := hcU.inv_of_constantCoeff hζ k.succ_pos fun hd => by
      have := Nat.le_of_dvd (Int.natAbs_pos.2 fun h => hP0 (Rat.num_eq_zero.1 h))
        (Int.natCast_dvd.1 hd)
      omega
    have hJ : (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ (n - 1) * (v * ∏ i, w i) =
        (jacobiSym H p : ℂ) ^ (n - 1) * v *
          ∏ i, ((jacobiSym (e i).natAbs p : ℂ) ^ (n - 1) * w i) := by
      have hj : jacobiSym ((∏ i, (e i).natAbs : ℕ) : ℤ) p = ∏ i, jacobiSym (e i).natAbs p :=
        map_prod (⟨⟨fun q : ℕ => jacobiSym q p, by simp⟩, fun q r => by
          push_cast
          exact jacobiSym.mul_left _ _ _⟩ : ℕ →* ℤ) _ _
      rw [hprod, Nat.cast_mul, jacobiSym.mul_left, hj, Int.cast_mul, Int.cast_prod, mul_pow,
        Finset.prod_mul_distrib, Finset.prod_pow]
      ring
    have hcy := hcL.mul hcI
    rw [hJ, mul_inv_cancel_right₀ hne] at hcy
    exact hcy.exists_congruence
  -- it is the only one
  have huniq : ∀ x, IsPerturbativePSUSeries n M.carrier M.orientation x → x = y := fun x hx =>
    PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext (a := fun i => PowerSeries.coeff i x)
      (b := fun i => PowerSeries.coeff i y) fun j N' => by
      obtain ⟨P, hP⟩ := hx.2 j
      obtain ⟨Q, hQ⟩ := hyP.2 j
      obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (P + Q + N' + 3)
      have ho : Odd p := hp.odd_of_ne_two (by omega)
      obtain ⟨t, ht, -, hc⟩ := hP p hp ho (by omega)
      obtain ⟨t', ht', -, hc'⟩ := hQ p hp ho (by omega)
      obtain rfl : t' = t := (ht t').1 ((ht' t').2 rfl)
      exact ⟨p, by omega, hp, _, _, Complex.isPrimitiveRoot_exp p hp.ne_zero, hc, hc'⟩))
  refine ⟨⟨y, hyP, huniq⟩, ⟨b, hM, w₀, hw₀, fun d => ?_⟩, fun x z hx hzn => ?_⟩
  · rw [← GradedCompletion.component_apply, ← GradedCompletion.component_apply,
      hlmo b w₀ hb hw₀ d, smul_smul, ← mul_pow, mul_inv_cancel₀ hH0, one_pow, one_smul]
  rw [hz z hzn, huniq x hx, ← OhtsukiLaplace.toHbar_apply]
  have hne : (∏ i, PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar (xU i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ h0 => hU0 i (by
      have := congrArg PowerSeries.constantCoeff h0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        OhtsukiLaplace.coeff_toHbar] at this
      simpa using this)
  refine mul_right_cancel₀ hne ?_
  rw [← map_prod, ← map_mul, ← map_prod, ← map_mul, hy, mul_assoc,
    PowerSeries.inv_mul_cancel _ hP0, mul_one, hLW, hab, slWeightSeries_mul hn0,
    slWeightSeries_prod hn0, hprod, map_prod, map_prod, Finset.prod_congr rfl fun i _ => hUW i,
    Finset.prod_smul, smul_mul_smul_comm, Nat.cast_mul, Nat.cast_prod, mul_pow, mul_inv,
    Finset.prod_inv_distrib, Finset.prod_pow]

end WRT

end
