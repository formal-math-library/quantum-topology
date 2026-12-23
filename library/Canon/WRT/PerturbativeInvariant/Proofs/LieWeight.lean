/-
Lê's theorem for `sl_2`, from its case of algebraically split links.
-/
import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Bridge.Proofs.LMO.OmegaIntegral
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.DiagonalSeries
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.SplitOmega
import Canon.Lemmas.LieSuper.SlTwoMultiplicative
import Canon.Lemmas.WRT.OhtsukiCongruence.ExpTransform
import Canon.WRT.PerturbativeInvariant.Proofs.Perturbative

/-!
# The weight system of `sl_2` carries the LMO invariant to the perturbative `SO(3)` series

Split framed unknots reduce the theorem to algebraically split links: both sides are multiplicative
under the split union and both are invertible on the framed unknots. The case of an algebraically
split link is the hypothesis `WRT.IsDiagonalLieWeightFormula`.

## Main results

* `WRT.slWeightSeries_two_eq_perturbativeSeries_of`
-/

noncomputable section

open scoped Manifold ContDiff
open LaurentPolynomial Jacobi

namespace WRT

/-- The formula for algebraically split links: for a framed link with diagonal linking matrix and
nonzero framings, the series of an expansion in the cyclotomic basis of the colours of odd
dimension is, after `q = exp ħ`, the inverse of the product of the absolute framings times the
weight of the Århus integral. -/
def IsDiagonalLieWeightFormula : Prop :=
  ∀ (F : Canon.SpatialFramedLink) (g : Fin F.numComponents → ℤ), (∀ i, g i ≠ 0) →
    F.linkingMatrix = Matrix.diagonal g →
    ∀ S : TangleB F.numComponents 0, S.IsMorse →
      S.ClosesTo (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toLink →
    ∀ D : Canon.LinkDiagram, D.RepresentsFramed F →
    ∀ (κ : D.Component ≃ Fin F.numComponents) (c : (D.Component → ℕ) → ℤ[T;T⁻¹]),
      D.doubledLinkingMatrix = Matrix.diagonal (fun x => 2 * g (κ x)) →
      (∀ p x, Canon.qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p x + 1 : ℕ) (p x) *
        Canon.qNat (isUnit_T (R := ℤ) 1).unit (p x + 1) ∣ c p) →
      (∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
        ∃ H : ℤ[T;T⁻¹],
          Canon.quantumSquare H = ∑ p ∈ Fintype.piFinset fun _ => Finset.range N,
            c p * ∏ x, Canon.cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) ∧
          D.coloredBracket (fun x => (n x : ℤ)) =
            T (∑ x, g (κ x) * ((n x : ℤ) * (n x + 2))) *
              Canon.quantumSquare (Canon.quantumSquare H)) →
      PowerSeries.map (algebraMap ℚ ℂ)
          (OhtsukiLaplace.toHbar (Canon.SpatialFramedLink.expansionLimit (g ∘ κ) c)) =
        ((∏ i, g i).natAbs : ℂ)⁻¹ • slWeightSeries ℂ 2
          (Aarhus.integral S (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)))

/-- An algebraically split link has the series of its congruences, its weight formula and its
elements `Ω_n` from one integral. -/
private theorem exists_series_weight_of_diagonal (h : IsDiagonalLieWeightFormula)
    (F : Canon.SpatialFramedLink) (g : Fin F.numComponents → ℤ) (hg0 : ∀ i, g i ≠ 0)
    (hg : F.linkingMatrix = Matrix.diagonal g) :
    ∃ (x : PowerSeries ℚ) (a : Space.Completed ℂ) (P : ℕ),
      (∀ n, Canon.FiniteType.LMO.IsOmega n F (Space.truncatedEquiv ℂ n
        ((F.linkingMatrix.det.natAbs : ℂ) ^ n • Space.Completed.toTruncated ℂ n a))) ∧
      PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar x) =
        ((∏ i, g i).natAbs : ℂ)⁻¹ • slWeightSeries ℂ 2 a ∧
      PowerSeries.constantCoeff x ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime], P < p → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * p) →
        ∀ D : Canon.LinkDiagram, D.RepresentsFramed F →
          CyclotomicAdic.IsCongr p ((a : ℂ) ^ 4) ((p - 1) / 2) x
            ((jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) * D.oddColourValue p a) := by
  classical
  set L := Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)
  obtain ⟨T, hT, hTL⟩ := TangleB.exists_isMorse_closesTo L.toLink
  have hdet : F.linkingMatrix.det ≠ 0 := by
    rw [hg, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hg0 i
  obtain ⟨D₀, hD₀⟩ := F.exists_representsFramed
  obtain ⟨κ, c, hlk, hdiv, hexp⟩ := F.exists_evenColour_expansion g hg hD₀
  have hnat : (∏ i, g i).natAbs = ∏ y, (g (κ y)).natAbs := by
    rw [← κ.prod_comp]
    exact map_prod Int.natAbsHom _ _
  have hW := h F g hg0 hg T hT hTL D₀ hD₀ κ c hlk hdiv hexp
  refine ⟨Canon.SpatialFramedLink.expansionLimit (g ∘ κ) c, Aarhus.integral T L,
    2 + ∑ i, (g i).natAbs, fun n => Aarhus.isOmega_integral rfl (fun _ => rfl) hdet hT hTL n,
    hW, fun h0 => ?_, fun p hp hP a ha D hD => ?_⟩
  · have := congrArg PowerSeries.constantCoeff hW
    rw [OhtsukiLaplace.toHbar_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← OhtsukiLaplace.toHbar_apply] at this
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (R := ℚ), OhtsukiLaplace.coeff_toHbar,
      Finset.sum_range_one, pow_zero, PowerSeries.coeff_zero_one, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul, smul_eq_mul,
      coeff_slWeightSeries_two, pow_zero, one_mul, Aarhus.component_zero_integral,
      Space.epsilonWeight_one, mul_one] at this
    exact inv_ne_zero (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun i _ => hg0 i))) this.symm
  have hgp : ∀ i, ¬ (p : ℤ) ∣ g i := fun i hd => by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (hg0 i)) (Int.natCast_dvd.1 hd)
    have h2 := Finset.single_le_sum (f := fun i => (g i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  rw [hD.oddColourValue_eq hD₀, hnat]
  exact Canon.SpatialFramedLink.isCongr_expansionLimit hlk hdiv hexp p (by omega)
    (fun x => hgp _) ha

/-- The series, the integral and the weight formula of a framed unknot with nonzero framing. -/
private theorem exists_series_weight_framedUnknot (h : IsDiagonalLieWeightFormula) {e : ℤ}
    (he : e ≠ 0) :
    ∃ (x : PowerSeries ℚ) (a : Space.Completed ℂ) (P : ℕ),
      (∀ n, Canon.FiniteType.LMO.IsOmega n (Canon.SpatialFramedLink.framedUnknot e)
        (Space.truncatedEquiv ℂ n (((Canon.SpatialFramedLink.framedUnknot
          e).linkingMatrix.det.natAbs : ℂ) ^ n • Space.Completed.toTruncated ℂ n a))) ∧
      (Canon.SpatialFramedLink.framedUnknot e).linkingMatrix.det.natAbs = e.natAbs ∧
      PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar x) =
        (e.natAbs : ℂ)⁻¹ • slWeightSeries ℂ 2 a ∧
      PowerSeries.constantCoeff x ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime], P < p → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * p) →
        ∀ D : Canon.LinkDiagram, D.RepresentsFramed (Canon.SpatialFramedLink.framedUnknot e) →
          CyclotomicAdic.IsCongr p ((a : ℂ) ^ 4) ((p - 1) / 2) x
            ((jacobiSym (e.natAbs : ℤ) p : ℂ) * D.oddColourValue p a) := by
  set U := Canon.SpatialFramedLink.framedUnknot e
  have hs : Subsingleton (Fin U.numComponents) := by
    rw [Canon.SpatialFramedLink.numComponents_framedUnknot]; infer_instance
  have hU : U.linkingMatrix = Matrix.diagonal fun _ => e := Matrix.ext fun i j => by
    rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq]
    exact Canon.SpatialFramedLink.linkingMatrix_framedUnknot e i i
  have hp : ∏ _i : Fin U.numComponents, e = e := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Canon.SpatialFramedLink.numComponents_framedUnknot, pow_one]
  obtain ⟨x, a, P, hΩ, hW, h0, hc⟩ :=
    exists_series_weight_of_diagonal h U _ (fun _ => he) hU
  rw [hp] at hW hc
  exact ⟨x, a, P, hΩ, by rw [hU, Matrix.det_diagonal, hp], hW, h0, hc⟩

/-- Lê's theorem for `sl_2`, given its case of algebraically split links.

Route: Lê's reduction.  The LMO invariant is the Århus integral
(`Aarhus.integral_eq_lmo_of`); split framed unknots and slides make a presentation algebraically
split (`Canon.SpatialFramedLink.exists_algebraicallySplit_oddColourValue_isOmega`), both the
series and the integral being then multiplied by those of the unknots, which are invertible. -/
theorem slWeightSeries_two_eq_perturbativeSeries_of (h : IsDiagonalLieWeightFormula)
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃! x : PowerSeries ℚ, IsPerturbativePSUSeries 2 M.carrier M.orientation x) ∧
      (∃ z, LMO.IsNormalizedValue M z) ∧
      ∀ (x : PowerSeries ℚ) (z : Jacobi.Space.Completed ℂ),
        IsPerturbativePSUSeries 2 M.carrier M.orientation x → LMO.IsNormalizedValue M z →
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.subst (PowerSeries.exp ℚ - 1) x) =
            ((Manifold3.firstHomologyOrder M.carrier : ℂ))⁻¹ • Jacobi.slWeightSeries ℂ 2 z := by
  classical
  obtain ⟨k, L₀, hS, hdet₀⟩ := Aarhus.exists_isSurgery_det_ne_zero hM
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
  have hb : Aarhus.IsValue M b := ⟨k, L₀, T₀, hdet₀, hS, hT₀, hTL₀, rfl⟩
  have hz : ∀ z, LMO.IsNormalizedValue M z → z = b := fun z ⟨_, w, hw, hwz⟩ =>
    GradedCompletion.ext fun d => by
      rw [hlmo b w hb hw d, GradedCompletion.component_apply, GradedCompletion.component_apply,
        hwz d, smul_smul, ← mul_pow, inv_mul_cancel₀ hH0, one_pow, one_smul]
  refine ⟨existsUnique_isPerturbativePSUSeries_two M hM, ⟨b, hM, w₀, hw₀, fun d => ?_⟩,
    fun x z hx hzn => ?_⟩
  · rw [← GradedCompletion.component_apply, ← GradedCompletion.component_apply,
      hlmo b w₀ hb hw₀ d, smul_smul, ← mul_pow, mul_inv_cancel₀ hH0, one_pow, one_smul]
  rw [hz z hzn, ← OhtsukiLaplace.toHbar_apply]
  have hFb := Aarhus.isOmega_integral hl hf hdet hT₀ hTL₀
  obtain ⟨n, e, L, g, he, hg, hL, hdetg, hval, hΩ⟩ :=
    F.exists_algebraicallySplit_oddColourValue_isOmega hdet
  obtain ⟨xL, aL, PL, hLΩ, hLW, -, hLc⟩ := exists_series_weight_of_diagonal h L g hg hL
  choose xU u PU hUΩ hUdet hUW hU0 hUc using
    fun i => exists_series_weight_framedUnknot h (he i)
  have hLdet : L.linkingMatrix.det.natAbs = (∏ i, g i).natAbs := by rw [hL, Matrix.det_diagonal]
  have hprod : (∏ i, g i).natAbs = H * ∏ i, (e i).natAbs := by
    rw [hdetg, hH]
    exact congrArg _ (map_prod Int.natAbsHom _ _)
  have hab : aL = b * ∏ i, u i :=
    Aarhus.integral_eq_mul_prod (F := F) (G := L)
      (U := fun i => Canon.SpatialFramedLink.framedUnknot (e i))
      (by rw [hL, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hg i)
      (by rw [hLdet, hprod, hH, Finset.prod_congr rfl fun i _ => hUdet i]) hΩ hFb hUΩ hLΩ
  have hxL : xL = x * ∏ i, xU i := by
    refine PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext
      (a := fun j => PowerSeries.coeff j xL) (b := fun j => PowerSeries.coeff j (x * ∏ i, xU i))
      fun j N' => ?_))
    obtain ⟨Px, hPx⟩ := hx.2 j
    obtain ⟨p, hle, hp⟩ :=
      Nat.exists_infinite_primes (N' + Px + PL + (∑ i, PU i) + 2 * j + 4)
    have : Fact p.Prime := ⟨hp⟩
    have ho : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨t, ht, hint, m, hm, d, hd, heq⟩ := hPx p hp ho (by omega)
    obtain ⟨a, ha, ha4⟩ := exists_primitiveRoot_pow_four_eq_exp ho (by omega : 3 ≤ p)
    obtain ⟨DF, hDF⟩ := F.exists_representsFramed
    obtain ⟨DL, hDL⟩ := L.exists_representsFramed
    choose DU hDU using fun i =>
      (Canon.SpatialFramedLink.framedUnknot (e i)).exists_representsFramed
    have hTdiff : M.orientation.Diffeomorphic
        (Manifold.Orientation.ofOther M.toOther.orientation) := by
      show M.orientation.Diffeomorphic (Manifold.Orientation.ofOther M.orientation.toOther)
      rw [Manifold.Orientation.ofOther_toOther]
      exact ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, M.orientation.preserves_diffeomorph_refl⟩
    have hts : t = DF.oddColourValue p a := (ht _).1
      ((hM.isPSUValue_two_iff_oddColourValue hTdiff hdet ⟨N, hN, hh⟩ ho (by omega) ha ha4
        hDF _).2 rfl) |>.symm
    have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun h0 => hm (h0 ▸ dvd_zero _)
    have hxc : CyclotomicAdic.IsCongr p ((a : ℂ) ^ 4) (j + 1) x
        ((jacobiSym H p : ℂ) * DF.oddColourValue p a) := by
      rw [ha4]
      refine ⟨fun i hi => hint i hi, d / m, ⟨m, hm, by rwa [mul_div_cancel₀ _ hm0]⟩, ?_⟩
      rw [← hts, CyclotomicAdic.partialSum, ← mul_div_assoc, eq_div_iff hm0, ← heq, pow_one]
      ring
    have hcx := hxc.mul (CyclotomicAdic.isCongr_prod Finset.univ xU _ fun i _ =>
      (hUc i p (by
        have := Finset.single_le_sum (f := PU) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega) a ha _ (hDU i)).mono (M := j + 1) (by omega))
    have hv : (jacobiSym H p : ℂ) * DF.oddColourValue p a *
        ∏ i, ((jacobiSym (e i).natAbs p : ℂ) * (DU i).oddColourValue p a) =
          (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) * DL.oddColourValue p a := by
      rw [hval p a DF DL DU (by omega) ho ha hDF hDL hDU, hprod, Nat.cast_mul,
        jacobiSym.mul_left, Int.cast_mul, Finset.prod_mul_distrib]
      have hj : jacobiSym ((∏ i, (e i).natAbs : ℕ) : ℤ) p = ∏ i, jacobiSym (e i).natAbs p :=
        map_prod (⟨⟨fun q : ℕ => jacobiSym q p, by simp⟩, fun q r => by
          push_cast
          exact jacobiSym.mul_left _ _ _⟩ : ℕ →* ℤ) _ _
      rw [hj, Int.cast_prod]
      ring
    rw [hv] at hcx
    exact ⟨p, by omega, hp, _, _, ha4 ▸ Complex.isPrimitiveRoot_exp p hp.ne_zero,
      ((hLc p (by omega) a ha DL hDL).mono (M := j + 1) (by omega)).exists_congruence.2,
      hcx.exists_congruence.2⟩
  have hne : (∏ i, PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar (xU i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ h0 => hU0 i (by
      have := congrArg PowerSeries.constantCoeff h0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        OhtsukiLaplace.coeff_toHbar] at this
      simpa using this)
  refine mul_right_cancel₀ hne ?_
  rw [← map_prod, ← map_mul, ← map_prod, ← map_mul, ← hxL, hLW, hab, slWeightSeries_two_mul,
    slWeightSeries_two_prod, hprod, map_prod, map_prod, Finset.prod_congr rfl fun i _ => hUW i,
    Finset.prod_smul, smul_mul_smul_comm, Nat.cast_mul, Nat.cast_prod, mul_inv,
    Finset.prod_inv_distrib]

end WRT

end
