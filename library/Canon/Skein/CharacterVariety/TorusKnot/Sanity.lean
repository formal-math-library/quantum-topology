import Canon.Skein.CharacterVariety.TorusKnot
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Analysis.Convex.Contractible

open scoped Manifold

noncomputable section

open scoped MatrixGroups
open Skein

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TorusKnotGroup.Sanity

/-- The defining relation `a² = b^{2n+1}` holds in the torus knot group. -/
private theorem rel (n : ℤ) :
    (PresentedGroup.of 0 : TorusKnotGroup n) ^ 2 = PresentedGroup.of 1 ^ (2 * n + 1) := by
  have h := PresentedGroup.one_of_mem
    (rels := {FreeGroup.of (0 : Fin 2) ^ 2 * (FreeGroup.of 1 ^ (2 * n + 1))⁻¹}) rfl
  rw [map_mul, map_pow, map_inv, map_zpow, mul_inv_eq_one] at h
  exact h

/-- The abelianisation `a ↦ 2n+1`, `b ↦ 2` of `⟨a, b | a² = b^{2n+1}⟩`. -/
def abel (n : ℤ) : TorusKnotGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := ![Multiplicative.ofAdd (2 * n + 1), Multiplicative.ofAdd 2]) <| by
    rintro r (rfl : r = _)
    simp only [map_mul, map_pow, map_inv, map_zpow, FreeGroup.lift_apply_of,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul, zsmul_eq_mul]
    push_cast; ring

private theorem abel_of0 (n : ℤ) :
    abel n (PresentedGroup.of 0) = Multiplicative.ofAdd (2 * n + 1) :=
  PresentedGroup.toGroup.of _

private theorem abel_of1 (n : ℤ) : abel n (PresentedGroup.of 1) = Multiplicative.ofAdd 2 :=
  PresentedGroup.toGroup.of _

/-- The meridian generates `H₁ = ℤ`: the abelianisation sends `m` to `1`. -/
theorem abel_meridian (n : ℤ) : abel n (meridian n) = Multiplicative.ofAdd 1 := by
  apply Multiplicative.toAdd.injective
  rw [meridian, map_mul, map_zpow, abel_of0, abel_of1]
  simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
  push_cast; ring

/-- The longitude is null-homologous: the abelianisation sends `l` to `0`. -/
theorem abel_longitude (n : ℤ) : abel n (longitude n) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [longitude, map_mul, map_pow, map_zpow, abel_of0, abel_meridian]
  simp only [toAdd_mul, toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul,
    zsmul_eq_mul]
  push_cast; ring

/-- The meridian and the longitude commute (they lie on the boundary torus). -/
theorem meridian_commute_longitude (n : ℤ) : Commute (meridian n) (longitude n) := by
  have hc1 : Commute ((PresentedGroup.of 0 : TorusKnotGroup n) ^ 2) (PresentedGroup.of 0) :=
    (Commute.refl _).pow_left 2
  have hc2 : Commute ((PresentedGroup.of 0 : TorusKnotGroup n) ^ 2) (PresentedGroup.of 1) := by
    rw [rel]; exact (Commute.refl _).zpow_left _
  have hcm : Commute ((PresentedGroup.of 0 : TorusKnotGroup n) ^ 2) (meridian n) :=
    hc1.mul_right (hc2.zpow_right _)
  exact hcm.symm.mul_right ((Commute.refl _).zpow_right _)

/-- For `n = 0` (the unknot) the longitude is trivial. -/
theorem longitude_zero : longitude 0 = 1 := by
  simp only [longitude, meridian, neg_zero, zpow_zero, mul_one, mul_zero, zero_sub]
  group

/-- `(ζ - ζ⁻¹) φ_k(ζ) = ζ^k - ζ^{-k}`. -/
theorem phi_mul_sub {K : Type*} [Field K] (k : ℕ) (ζ : K) :
    phi k ζ * (ζ - ζ⁻¹) = ζ ^ k - ζ⁻¹ ^ k :=
  geom_sum₂_mul ζ ζ⁻¹ k

/-- `φ_k(1) = k` (the catalogue's statement `|φ_k(±1)| = 2k - 1`, as we read and formalise it, fails in Lean). -/
theorem phi_one (k : ℕ) : phi k (1 : ℂ) = k := by
  simp [phi]

/-- `φ_k` is the library's balanced integer: `φ_k(ζ) = [k]_ζ = balancedInt ζ k` for a unit `ζ`. -/
theorem phi_eq_balancedInt {K : Type*} [Field K] (k : ℕ) (ζ : Kˣ) :
    phi k (ζ : K) = balancedInt ζ (k : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [phi, balancedInt]
  rw [balancedInt, Int.sign_natCast_of_ne_zero hk.ne', Int.natAbs_natCast, Int.cast_one, one_mul,
    phi, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show k - 1 - (k - 1 - j) = j by omega, Units.val_zpow_eq_zpow_val,
    show (k : ℤ) - 1 - 2 * (j : ℕ) = ((k - 1 - j : ℕ) : ℤ) + -(j : ℤ) by omega,
    zpow_add₀ ζ.ne_zero, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]

variable (n : ℤ) (τ : ℂ) (ζ : ℂˣ) (hζ : ζ ^ (2 * n + 1) = -1) (hτ : ζ ≠ -1 ∨ τ = 0)

private theorem rep_of0 :
    ((rep n τ ζ hζ hτ (PresentedGroup.of 0) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.I, 1; 0, -Complex.I] := by
  simp only [rep, PresentedGroup.toGroup.of]
  rfl

private theorem rep_of1 :
    ((rep n τ ζ hζ hτ (PresentedGroup.of 1) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(ζ : ℂ), 0; τ, (ζ : ℂ)⁻¹] := by
  simp only [rep, PresentedGroup.toGroup.of]
  rfl

/-- `ρ_{τ,ζ}(b)^k = [[ζ^k, 0], [τ φ_k(ζ), ζ^{-k}]]`. -/
theorem rep_b_pow (k : ℕ) :
    ((rep n τ ζ hζ hτ (PresentedGroup.of 1) ^ k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(ζ : ℂ) ^ k, 0; τ * phi k (ζ : ℂ), (ζ : ℂ)⁻¹ ^ k] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [phi]
  | succ k ih =>
    have hφ : phi (k + 1) (ζ : ℂ) = (ζ : ℂ) ^ k + (ζ : ℂ)⁻¹ * phi k (ζ : ℂ) := by
      simp only [phi, add_tsub_cancel_right]; exact geom_sum₂_succ_eq _ _
    rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul, ih, hφ, rep_of1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_succ] <;> ring

/-- `ρ_{τ,ζ}(a)² = ρ_{τ,ζ}(b)^{2n+1} = -I`. -/
theorem rep_a_sq_and_b_pow :
    rep n τ ζ hζ hτ (PresentedGroup.of 0) ^ 2 = -1 ∧
      rep n τ ζ hζ hτ (PresentedGroup.of 1) ^ (2 * n + 1) = -1 := by
  have h1 : rep n τ ζ hζ hτ (PresentedGroup.of 0) ^ 2 = -1 := by
    rw [sq]; ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, rep_of0]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h1, ?_⟩
  rw [← h1, ← map_pow, ← map_zpow, rel]

/-- For the trefoil (`n = 1`), `tr ρ_{τ,ζ}(m) = i(ζ⁻¹ - ζ) - τ`. -/
theorem rep_meridian_trace_trefoil (hζ1 : ζ ^ (2 * 1 + 1 : ℤ) = -1) :
    Matrix.trace ((rep 1 τ ζ hζ1 hτ (meridian 1) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.I * ((ζ : ℂ)⁻¹ - ζ) - τ := by
  rw [meridian, map_mul, map_zpow, zpow_neg_one, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, rep_of0, rep_of1]
  simp only [Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  ring

/-- The hypothesis `ζ ≠ -1 ∨ τ = 0` is needed: for `ζ = -1`, `τ = 1`, `n = 1`,
`[[ζ, 0], [τ, ζ⁻¹]]^{2n+1} ≠ -I`. -/
theorem b_pow_ne_neg_one_of_zeta_neg_one : (!![(-1 : ℂ), 0; 1, -1]) ^ 3 ≠ -1 := by
  intro h
  have := congrFun (congrFun h 1) 0
  norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at this

end TorusKnotGroup.Sanity

namespace TorusKnot.Sanity

open Polynomial.Chebyshev
open Polynomial (X)

/-- `τ_{n,p,q}` is DKS's `|p/2 - (2n+1)q| - δ_{2∤p}/2`. -/
theorem fillingTau_eq_source (n p q : ℤ) :
    (fillingTau n p q : ℚ) = |(p : ℚ) / 2 - (2 * n + 1) * q| - if Odd p then 1 / 2 else 0 := by
  obtain ⟨m, hmdef⟩ : ∃ m, m = (p - (4 * n + 2) * q).natAbs := ⟨_, rfl⟩
  have hτ : fillingTau n p q = m / 2 := by rw [fillingTau, hmdef]
  have hm' : (2 : ℚ) * ((m / 2 : ℕ) : ℚ) + ((m % 2 : ℕ) : ℚ) = m := by
    exact_mod_cast Nat.div_add_mod m 2
  have habs : |(p : ℚ) / 2 - (2 * n + 1) * q| = (m : ℚ) / 2 := by
    rw [hmdef, Nat.cast_natAbs, Int.cast_abs,
      show (p : ℚ) / 2 - (2 * n + 1) * q = ((p - (4 * n + 2) * q : ℤ) : ℚ) / 2 by push_cast; ring,
      abs_div, abs_two]
  have hodd : Odd p ↔ m % 2 = 1 := by
    rw [← Nat.odd_iff, hmdef, Int.natAbs_odd, Int.odd_iff, Int.odd_iff,
      show (4 * n + 2) * q = 2 * ((2 * n + 1) * q) by ring]
    omega
  rw [hτ, habs]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [if_neg (fun hp => absurd (hodd.1 hp) (by omega))]
    rw [h] at hm'; push_cast at hm'; linarith
  · rw [if_pos (hodd.2 h)]
    rw [h] at hm'; push_cast at hm'; linarith

/-- For the trefoil and `p = q = 1`, `τ_{1,1,1} = 2`. -/
theorem fillingTau_one_one_one : fillingTau 1 1 1 = 2 := by decide

/-- `2 τ_{n,q} + 1 = |(4n+2)q - 1|`, i.e. `τ_{n,q} = (|(4n+2)q - 1| - 1)/2`. -/
theorem two_mul_surgeryTau_add_one (n q : ℤ) :
    2 * (surgeryTau n q : ℤ) + 1 = |(4 * n + 2) * q - 1| := by
  have hodd : Odd (1 - (4 * n + 2) * q) := ⟨-((2 * n + 1) * q), by ring⟩
  have h2 := Nat.div_add_mod (1 - (4 * n + 2) * q).natAbs 2
  rw [Nat.odd_iff.1 (Int.natAbs_odd.2 hodd)] at h2
  rw [surgeryTau, fillingTau, abs_sub_comm, ← Int.natCast_natAbs]
  omega

private theorem C_three : C ℂ 3 = X * (X ^ 2 - 2) - X := by
  rw [show (3 : ℤ) = 1 + 2 by norm_num, C_add_two, show (1 : ℤ) + 1 = 2 by norm_num, C_two, C_one]

private theorem C_four : C ℂ 4 = X * (X * (X ^ 2 - 2) - X) - (X ^ 2 - 2) := by
  rw [show (4 : ℤ) = 2 + 2 by norm_num, C_add_two, show (2 : ℤ) + 1 = 3 by norm_num, C_three,
    C_two]

private theorem C_five :
    C ℂ 5 = X * (X * (X * (X ^ 2 - 2) - X) - (X ^ 2 - 2)) - (X * (X ^ 2 - 2) - X) := by
  rw [show (5 : ℤ) = 3 + 2 by norm_num, C_add_two, show (3 : ℤ) + 1 = 4 by norm_num, C_four,
    C_three]

/-- The golden ratios `t = 2 cos(π/5)`, `2 cos(3π/5)` (roots of `t² = t + 1`) lie in `T_{1,1,1}`. -/
theorem mem_rootSet_of_sq_eq_add_one (t : ℂ) (ht : t ^ 2 = t + 1) : t ∈ rootSet 1 1 1 := by
  have hk : (((1 : ℤ) - (4 * 1 + 2) * 1).natAbs : ℤ) = 5 := by decide
  simp only [rootSet, Set.mem_ofPred_eq]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [hk, C_five]
    simp
    linear_combination (t ^ 3 + t ^ 2 - 3 * t - 2) * ht
  · rw [h] at ht; norm_num at ht
  · rw [h] at ht; norm_num at ht

/-- At the reducible slope `p/q = (4n+2)/1`, `k = 0` and `T_{n,p,q}` is empty. -/
theorem rootSet_reducible_slope (n : ℤ) : rootSet n (4 * n + 2) 1 = ∅ := by
  ext t
  simp only [rootSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, -⟩
  rw [show (4 * n + 2 - (4 * n + 2) * 1).natAbs = 0 by simp, Nat.cast_zero, C_zero] at h
  norm_num at h

/-- For the unknot `T(2,1)` and `q = 2`: `P_3(t) = (t - 2)(t + 1)²`, so `-1 ∈ T_{0,2}`. -/
theorem neg_one_mem_surgeryRootSet : (-1 : ℂ) ∈ surgeryRootSet 0 2 := by
  have hk : (((1 : ℤ) - (4 * 0 + 2) * 2).natAbs : ℤ) = 3 := by decide
  simp only [surgeryRootSet, rootSet, Set.mem_ofPred_eq]
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [hk, C_three]
  norm_num

end TorusKnot.Sanity

namespace Skein.TorusKnotSanity

private theorem diagonalSL2_eq (l : ℂˣ) :
    diagonalSL2 l = Matrix.SpecialLinearGroup.diag2 (l : ℂ) l.ne_zero :=
  rfl

private theorem torusCover_fst (q : ℂˣ × ℂˣ) :
    (torusCover q : Fin 3 → ℂ) 0 = (q.1 : ℂ) + (q.1 : ℂ)⁻¹ := by
  simp [torusCover, torusTraceCoords, diagonalSL2_eq, Matrix.SpecialLinearGroup.diag2_coe',
    Matrix.trace_fin_two_of]

private theorem torusCover_snd (q : ℂˣ × ℂˣ) :
    (torusCover q : Fin 3 → ℂ) 1 = (q.2 : ℂ) + (q.2 : ℂ)⁻¹ := by
  simp [torusCover, torusTraceCoords, diagonalSL2_eq, Matrix.SpecialLinearGroup.diag2_coe',
    Matrix.trace_fin_two_of]

private theorem norm_add_inv_le_two (u : ℂˣ) (hu : IsOfFinOrder u) :
    ‖(u : ℂ) + (u : ℂ)⁻¹‖ ≤ 2 := by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have h1 : ‖(u : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]) hk.ne'
  calc ‖(u : ℂ) + (u : ℂ)⁻¹‖ ≤ ‖(u : ℂ)‖ + ‖(u : ℂ)⁻¹‖ := norm_add_le _ _
    _ = 2 := by rw [norm_inv, h1]; norm_num

private theorem not_le_two : ¬ ‖(2 : ℂ) + 2⁻¹‖ ≤ 2 := by
  have hc : (2 : ℂ) + 2⁻¹ = ((5 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  norm_num

/-- The trivial character `(2, 2, 2) = p(1, 1)` is a torsion point. -/
theorem torusCover_one_mem : torusCover (1, 1) ∈ torusTorsionPoints :=
  ⟨(1, 1), ⟨IsOfFinOrder.one, IsOfFinOrder.one⟩, rfl⟩

/-- `p(1, 2) = (2, 5/2, 5/2)` is not a torsion point. -/
theorem torusCover_one_two_not_mem :
    torusCover (1, Units.mk0 2 two_ne_zero) ∉ torusTorsionPoints := by
  rintro ⟨q, ⟨-, hq⟩, he⟩
  have h := congrArg (fun x : torusCharacterVariety => (x : Fin 3 → ℂ) 1) he
  simp only [torusCover_snd, Units.val_mk0] at h
  exact not_le_two (h ▸ norm_add_inv_le_two q.2 hq)

/-- `p(2, 1) = (5/2, 2, 5/2)` is not a torsion point. -/
theorem torusCover_two_one_not_mem :
    torusCover (Units.mk0 2 two_ne_zero, 1) ∉ torusTorsionPoints := by
  rintro ⟨q, ⟨hq, -⟩, he⟩
  have h := congrArg (fun x : torusCharacterVariety => (x : Fin 3 → ℂ) 0) he
  simp only [torusCover_fst, Units.val_mk0] at h
  exact not_le_two (h ▸ norm_add_inv_le_two q.1 hq)

private theorem lift_mk_X {G : Type*} [Group G] {S : Type*} [CommRing S] [Algebra ℂ S]
    (ρ : G →* SL(2, S)) (g : G) (i j : Fin 2) :
    SLRepRing.lift (R := ℂ) ρ (Ideal.Quotient.mk (slRepIdeal ℂ 2 G) (MvPolynomial.X (g, i, j))) =
      (ρ g : Matrix (Fin 2) (Fin 2) S) i j :=
  MvPolynomial.aeval_X (R := ℂ)
    (fun y : G × Fin 2 × Fin 2 => (ρ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2) (g, i, j)

private theorem mk_characterTrace {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) (g : G) :
    SLnCharacterPoints.mk ρ (characterTrace ℂ 2 G g) =
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ) := by
  change SLRepRing.lift (R := ℂ) ρ
    (Matrix.trace (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) _)) = _
  simp only [Matrix.trace, Matrix.diag, map_sum]
  exact Finset.sum_congr rfl fun i _ => lift_mk_X ρ g i i

private theorem comap_mk {G H : Type*} [Group G] [Group H] (φ : G →* H) (ρ : H →* SL(2, ℂ)) :
    SLnCharacterPoints.comap φ (SLnCharacterPoints.mk ρ) = SLnCharacterPoints.mk (ρ.comp φ) := by
  have key : (SLRepRing.lift (R := ℂ) ρ).comp
      (SLRepRing.lift (R := ℂ) ((universalRep ℂ 2 H).comp φ)) =
        SLRepRing.lift (R := ℂ) (ρ.comp φ) := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨g, i, j⟩ => ?_)
    show SLRepRing.lift (R := ℂ) ρ (SLRepRing.lift (R := ℂ) ((universalRep ℂ 2 H).comp φ)
      (Ideal.Quotient.mk _ (MvPolynomial.X (g, i, j)))) =
        SLRepRing.lift (R := ℂ) (ρ.comp φ) (Ideal.Quotient.mk _ (MvPolynomial.X (g, i, j)))
    rw [lift_mk_X ((universalRep ℂ 2 H).comp φ), lift_mk_X (ρ.comp φ)]
    exact lift_mk_X ρ (φ g) i j
  exact AlgHom.ext fun x => DFunLike.congr_fun key (x : SLRepRing ℂ 2 G)

/-- `f_{s,t}` sends the trivial character of `ℤ²` to the trivial character of `ℤⁿ`. -/
theorem coordPullback_trivial (n : ℕ) (s t : Fin n) :
    coordPullback n s t (SLnCharacterPoints.mk 1) = SLnCharacterPoints.mk 1 := by
  rw [coordPullback, comap_mk, MonoidHom.one_comp]

/-- In coordinates, for `n = 3`, `(s, t) = (0, 1)`: `c₀ = a₁`, `c₁ = a₂`, `c₂ = 2`. -/
theorem coordPullback_trace (ρ : Multiplicative (Fin 2 → ℤ) →* SL(2, ℂ)) :
    coordPullback 3 0 1 (SLnCharacterPoints.mk ρ)
        (characterTrace ℂ 2 _ (Multiplicative.ofAdd (Pi.single 0 1))) =
      Matrix.trace (ρ (Multiplicative.ofAdd (Pi.single 0 1)) : Matrix (Fin 2) (Fin 2) ℂ) ∧
    coordPullback 3 0 1 (SLnCharacterPoints.mk ρ)
        (characterTrace ℂ 2 _ (Multiplicative.ofAdd (Pi.single 1 1))) =
      Matrix.trace (ρ (Multiplicative.ofAdd (Pi.single 1 1)) : Matrix (Fin 2) (Fin 2) ℂ) ∧
    coordPullback 3 0 1 (SLnCharacterPoints.mk ρ)
        (characterTrace ℂ 2 _ (Multiplicative.ofAdd (Pi.single 2 1))) = 2 := by
  have h0 : coordProjection 3 0 1 (Multiplicative.ofAdd (Pi.single 0 1)) =
      Multiplicative.ofAdd (Pi.single 0 1) := by
    apply Multiplicative.toAdd.injective; funext k; fin_cases k <;> rfl
  have h1 : coordProjection 3 0 1 (Multiplicative.ofAdd (Pi.single 1 1)) =
      Multiplicative.ofAdd (Pi.single 1 1) := by
    apply Multiplicative.toAdd.injective; funext k; fin_cases k <;> rfl
  have h2 : coordProjection 3 0 1 (Multiplicative.ofAdd (Pi.single 2 1)) = 1 := by
    apply Multiplicative.toAdd.injective; funext k; fin_cases k <;> rfl
  simp [coordPullback, comap_mk, mk_characterTrace, h0, h1, h2]

/-- `X(1)` is a single point. -/
instance subsingleton_unit : Subsingleton (SLnCharacterPoints ℂ 2 Unit) := by
  have gen (x : Unit × Fin 2 × Fin 2) : ∃ c : ℂ, algebraMap ℂ (SLRepRing ℂ 2 Unit) c =
      Ideal.Quotient.mk (slRepIdeal ℂ 2 Unit) (MvPolynomial.X x) := by
    obtain ⟨u, i, j⟩ := x
    refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℂ) i j, ?_⟩
    have h1 : universalRep ℂ 2 Unit u = 1 :=
      (congrArg (universalRep ℂ 2 Unit) (Subsingleton.elim u 1)).trans (map_one _)
    change _ = (universalRep ℂ 2 Unit u : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 Unit)) i j
    rw [h1, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hS (y : SLRepRing ℂ 2 Unit) : ∃ c : ℂ, algebraMap ℂ (SLRepRing ℂ 2 Unit) c = y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨a, by rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]⟩
    | add p r hp hr =>
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hr
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p x hp =>
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := gen x
      exact ⟨a * b, by rw [map_mul, map_mul, ha, hb]⟩
  refine ⟨fun χ₁ χ₂ => AlgHom.ext fun x => ?_⟩
  obtain ⟨c, hc⟩ := hS (x : SLRepRing ℂ 2 Unit)
  have hx : x = algebraMap ℂ (characterRing ℂ 2 Unit) c := Subtype.ext hc.symm
  rw [hx, AlgHom.commutes, AlgHom.commutes]

/-- Trivial filling data (`1 → 1 → 1`) is not excluded: `X(1)` is finite and `r` is injective. -/
theorem not_isExcludedFilling_id :
    ¬ IsExcludedFilling (MonoidHom.id Unit) (MonoidHom.id Unit) := by
  rintro (h | ⟨χ, χ', hne, -⟩)
  · exact not_finite_iff_infinite.mpr h inferInstance
  · exact hne (Subsingleton.elim _ _)

/-- With `X(M)` finite, a multiple value suffices: for `1 → ℤ → 1` the characters `2`, `-2` of `ℤ`
restrict to the same character of the trivial boundary group. -/
theorem isExcludedFilling_of_multipleValue :
    IsExcludedFilling (1 : Unit →* Multiplicative ℤ) (1 : Multiplicative ℤ →* Unit) := by
  refine Or.inr ⟨SLnCharacterPoints.mk 1, SLnCharacterPoints.mk (zpowersHom SL(2, ℂ) (-1)),
    fun h => ?_, Subsingleton.elim _ _⟩
  have := congrArg (fun χ => χ (characterTrace ℂ 2 _ (Multiplicative.ofAdd 1))) h
  norm_num [comap_mk, mk_characterTrace, Matrix.trace_one] at this

end Skein.TorusKnotSanity

namespace KnotTube.TorusKnotSanity

/-- The loop `t ↦ e^{2πit}` of `S¹` at `1`. -/
def circleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

variable {f : Circle → 𝕊³} (T : KnotTube f)

private theorem mk_eq_one_of_factor {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (ψ : C(Y, X)) {x : X} {y : Y} (γ : Path x x) (δ : Path y y)
    (hy : ψ y = x) (h : ∀ t, γ t = ψ (δ t)) : FundamentalGroup.Concat.mk γ = 1 := by
  subst hy
  have hγ : γ = δ.map ψ.continuous := Path.ext (funext h)
  rw [hγ, FundamentalGroup.Concat.one_eq_mk_refl]
  have := (SimplyConnectedSpace.paths_homotopic δ (Path.refl y)).map ψ
  exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath (Quotient.sound this))

private theorem map_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    {x : X} (γ : Path x x) :
    FundamentalGroup.Concat.map φ rfl (FundamentalGroup.Concat.mk γ) =
      FundamentalGroup.Concat.mk (γ.map φ.continuous) := by
  change MulOpposite.op (FundamentalGroup.mapOfEq φ rfl _) = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

end KnotTube.TorusKnotSanity
