import Canon.Lemmas.Subfactor.Chirality.Classification
import Canon.Lemmas.Subfactor.Chirality.ForkWalks
import Canon.Lemmas.Subfactor.Chirality.ShortArm
import Canon.Lemmas.Subfactor.Critical.Rotation
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Subfactor.ADE.Proofs.Lattice

/-!
# The pointings of trees with three arms in index below four

Let the principal graph be a tree with arms of `p`, `q`, `r` edges pointed at the end of the first.
If `p = 1` and `q, r ≥ 2` the index is at least `4`. If `r = 1`, the new element at the depth
`p + 1` has a phase that is a `(p + 1)`-st root of unity and equals a power of the root
`exp (π i / h)` of the modulus, so `h` divides `(p + 1) (p + 2)`.

## Main results

* `Subfactor.not_isomorphic_threeArmTree_one`: no short arm between two longer ones.
* `Subfactor.dvd_of_isomorphic_threeArmTree`: the divisibility.
-/

open Module Polynomial
open scoped Real ComplexConjugate

namespace Subfactor

open PointedGraph

universe u v

/-- Two steps beyond a fork at depth one with two longer arms there are at least eleven closed
walks. -/
theorem eleven_le_walkCount_threeArm {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    11 ≤ (threeArmTree 1 q r).walkCount (2 * 3) (threeArmTree 1 q r).base := by
  set G := threeArmTree 1 q r with hG
  have h2 : ∀ w : Fin (1 + q + r + 1), G.walkCount 2 w =
      if w.val ≤ 1 then stemWalk 2 w else if ArmRel 1 q w 1 then stemWalk 1 1 else 0 :=
    walkCount_threeArm_step le_rfl (walkCount_threeArm_of_le le_rfl)
  let v : ℕ → Fin (1 + q + r + 1) := fun i => ⟨i % (1 + q + r + 1), Nat.mod_lt _ (by omega)⟩
  have hv : ∀ i, i < 1 + q + r + 1 → (v i).val = i := fun i hi => Nat.mod_eq_of_lt hi
  have hstep : ∀ (i j : ℕ), i < 1 + q + r + 1 → j < 1 + q + r + 1 → ArmRel 1 q i j →
      G.walkCount 2 (v j) ≤ G.walkCount 2 (v j) * G.adj (v i) (v j) := fun i j hi hj h => by
    rw [hG, threeArmTree_adj, hv i hi, hv j hj, if_pos h, mul_one]
  have hone : ∀ i j, i < 1 + q + r + 1 → 2 ≤ j → j < 1 + q + r + 1 → ArmRel 1 q i j →
      ArmRel 1 q j 1 → 1 ≤ G.walkCount 3 (v i) := by
    intro i j hi hj hj' hij hj1
    rw [G.walkCount_succ_eq_sum 2 (v i) Finset.univ fun w _ => Finset.mem_univ w]
    refine le_trans (le_trans ?_ (hstep i j hi hj' hij)) (Finset.single_le_sum
      (f := fun w => G.walkCount 2 w * G.adj (v i) w) (fun w _ => Nat.zero_le _)
      (Finset.mem_univ (v j)))
    rw [h2, hv j hj', if_neg (by omega), if_pos hj1]
    decide
  have hthree : 3 ≤ G.walkCount 3 (v 1) := by
    rw [G.walkCount_succ_eq_sum 2 (v 1) Finset.univ fun w _ => Finset.mem_univ w]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset
      (Finset.subset_univ ({v 0, v 2, v (q + 2)} : Finset (Fin (1 + q + r + 1)))))
    rw [Finset.sum_insert (by simp [Fin.ext_iff, hv 0, hv 2 (by omega), hv (q + 2) (by omega)]),
      Finset.sum_pair (by simp [Fin.ext_iff, hv 2 (by omega), hv (q + 2) (by omega)]; omega)]
    refine le_trans ?_ (add_le_add (hstep 1 0 (by omega) (by omega) (by simp [ArmRel]))
      (add_le_add (hstep 1 2 (by omega) (by omega) (by simp [ArmRel]; omega))
        (hstep 1 (q + 2) (by omega) (by omega) (by simp [ArmRel]; omega))))
    rw [h2, h2, h2, hv 0 (by omega), hv 2 (by omega), hv (q + 2) (by omega), if_pos (by omega),
      if_neg (by omega), if_pos (by simp [ArmRel]; omega), if_neg (by omega),
      if_pos (by simp [ArmRel]; omega)]
    decide
  rw [walkCount_two_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset
    (Finset.subset_univ ({v 1, v 3, v (q + 3)} : Finset (Fin (1 + q + r + 1)))))
  rw [Finset.sum_insert (by simp [Fin.ext_iff, hv 1 (by omega), hv 3 (by omega),
      hv (q + 3) (by omega)]),
    Finset.sum_pair (by simp [Fin.ext_iff, hv 3 (by omega), hv (q + 3) (by omega)]; omega)]
  refine le_trans (by norm_num : 11 ≤ 3 ^ 2 + (1 ^ 2 + 1 ^ 2)) ?_
  gcongr
  · exact hone 3 2 (by omega) le_rfl (by omega) (by simp [ArmRel]; omega) (by simp [ArmRel]; omega)
  · exact hone (q + 3) (q + 2) (by omega) (by omega) (by omega) (by simp [ArmRel]; omega)
      (by simp [ArmRel]; omega)

/-- The walks one step beyond a fork with a leaf, against the half-line. -/
theorem walkCount_threeArm_le_catalan_add {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (threeArmTree p q 1).walkCount (2 * (p + 1 + 1)) (threeArmTree p q 1).base ≤
      catalan (p + 1 + 1) + (2 * (p + 1) + 1) := by
  rw [show p + 1 + 1 = p + 2 from rfl, walkCount_threeArm_fork_succ hp hq le_rfl]
  split_ifs <;> omega

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- **No short arm between two longer ones.** -/
theorem not_isomorphic_threeArmTree_one (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    (hlt : VonNeumannAlgebra.jonesIndex N M < 4) {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    ¬ Γ.Isomorphic (threeArmTree 1 q r) := by
  rintro ⟨g, hbase, hadj⟩
  obtain ⟨B, _, _, _, _, T, e, tr, L, hJ, hst, hlt2, -, hdim, -⟩ := exists_realised_lattice hΓ hlt
  have hk : ∀ k, finrank ℂ (L.alg 0 k) =
      (threeArmTree 1 q r).walkCount (2 * k) (threeArmTree 1 q r).base := fun k => by
    rw [hdim, ← hbase, Γ.walkCount_congr _ g hbase hadj]
  have h2 : finrank ℂ (L.alg 0 2) = 3 := by
    rw [hk, show (2 : ℕ) = 1 + 1 from rfl,
      walkCount_threeArm_fork (by omega) (by omega)]
    simp [catalan_two]
  have h3 := hst.finrank_alg_three_le hlt2 h2
  rw [hk] at h3
  exact absurd h3 (not_le.2 (lt_of_lt_of_le (by norm_num) (eleven_le_walkCount_threeArm hq hr)))

/-- **The phase at a fork with a leaf.** If the principal graph has arms of `p`, `q`, `1` edges,
pointed at the end of the first, and the index is `4 cos² (π / h)`, then `h` divides
`(p + 1) (p + 2)`. -/
theorem dvd_of_isomorphic_threeArmTree (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    {p q h : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hh : p + 3 < h)
    (hind : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((2 * Real.cos (π / h)) ^ 2))
    (hiso : Γ.Isomorphic (threeArmTree p q 1)) : h ∣ (p + 1) * (p + 2) := by
  have hh4 : (4 : ℝ) < h := by exact_mod_cast (by omega : 4 < h)
  have hx0 : 0 < π / h := by positivity
  have hx2 : π / h < π / 2 := div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have hcos : 0 < Real.cos (π / h) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
  have hcos1 : Real.cos (π / h) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hx0
  have hlt : VonNeumannAlgebra.jonesIndex N M < 4 := by
    rw [hind, show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    nlinarith
  obtain ⟨B, _, _, _, _, T, e, tr, L, hJ, -, -, hmod, hdim, φ, hφ, hφe, -⟩ :=
    exists_realised_lattice hΓ hlt
  obtain ⟨g, hbase, hadj⟩ := hiso
  have hk : ∀ k, finrank ℂ (L.alg 0 k) =
      (threeArmTree p q 1).walkCount (2 * k) (threeArmTree p q 1).base := fun k => by
    rw [hdim, ← hbase, Γ.walkCount_congr _ g hbase hadj]
  have hd : L.modulus = 2 * Real.cos (π / h) := by
    rw [hind, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)] at hmod
    exact ((sq_eq_sq₀ (by linarith) L.modulus_pos.le).1 hmod).symm
  have hS : ∀ j ≤ p + 2, (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0 := fun j hj => by
    rw [hd]; exact TemperleyLiebB.ChebyshevValues.eval_S_real_ne_zero _ _ (by omega)
  have hTL : ∀ k ≤ p + 2, finrank ℂ (L.jonesAlg 0 k) = catalan k := fun k hk' =>
    L.finrank_jonesAlg_eq_catalan fun j hj => hS j (hj.trans hk')
  have h0 : L.alg 0 p ≤ L.jonesAlg 0 p := fun z hz => by
    have : FiniteDimensional ℂ (L.alg 0 p).toSubalgebra.toSubmodule := L.alg_finite 0 p
    have heq : (L.jonesAlg 0 p).toSubalgebra.toSubmodule = (L.alg 0 p).toSubalgebra.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le (fun w hw => L.jonesAlg_le_alg _ _ hw) (by
        show finrank ℂ (L.alg 0 p) ≤ finrank ℂ (L.jonesAlg 0 p)
        rw [hTL p (by omega), hk, walkCount_threeArm_eq_catalan le_rfl])
    exact heq.ge hz
  have h1 : L.alg 1 (p + 1) ≤ L.jonesAlg 1 (p + 1) := fun z hz => by
    have : FiniteDimensional ℂ (L.alg 1 (p + 1)).toSubalgebra.toSubmodule := L.alg_finite _ _
    have heq : (L.jonesAlg 1 (p + 1)).toSubalgebra.toSubmodule =
        (L.alg 1 (p + 1)).toSubalgebra.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le (fun w hw => L.jonesAlg_le_alg _ _ hw) (by
        show finrank ℂ (L.alg 1 (p + 1)) ≤ finrank ℂ (L.jonesAlg 1 (p + 1))
        rw [← L.finrank_alg_succ 0 p (Nat.zero_le p), L.finrank_jonesAlg_succ, hTL p (by omega),
          hk, walkCount_threeArm_eq_catalan le_rfl])
    exact heq.ge hz
  have hn : finrank ℂ (L.alg 0 (p + 1)) = finrank ℂ (L.jonesAlg 0 (p + 1)) + 1 := by
    rw [hk, walkCount_threeArm_fork hq le_rfl, hTL _ (by omega)]
  obtain ⟨x, hx, hx0', -⟩ := L.exists_isCapless (Nat.le_add_left 1 p)
    (by simpa using h0) h1 hn
  obtain ⟨ω, hω, hω1⟩ := hx.exists_phase (Nat.le_add_left 1 p) hx0' hn.le
  obtain ⟨z, hz0, hzz, hdz, hpow⟩ :=
    LambdaLattice.exists_root_of_modulus_eq (h := h) (by omega) hd
  have hphase := hx.pow_eq_phase (by omega) hx0' hω hω1 (by
    rw [hk, hTL _ le_rfl]
    exact walkCount_threeArm_le_catalan_add hp hq) hz0 hzz hdz
  -- the phase is a root of unity
  obtain ⟨a, ha, hxa, hy⟩ := hx.exists_side_mul_e (Nat.le_add_left 1 p)
  have has : star a = ω • a := by
    have hs : L.cupSide (p + 1) x = ((L.modulus ^ (p + 1 + 1) * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) • a := by
      rw [LambdaLattice.cupSide, hy, smul_smul]
      push_cast
      rfl
    have hr : ((L.modulus ^ (p + 1 + 1) * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero _ L.modulus_pos.ne')
        (pow_ne_zero _ (inv_ne_zero L.modulus_pos.ne')))
    rw [hs, star_smul, Complex.star_def, Complex.conj_ofReal, smul_comm] at hω
    exact smul_right_injective _ hr hω
  have hasc : ∀ m, (φ (L.asc 0 m) : B) = Tower.up e 1 m := by
    intro m
    induction m with
    | zero => simp [Tower.up_zero]
    | succ m ih =>
      rw [L.asc_succ, map_mul, MulMemClass.coe_mul, ih, hφe, Tower.up_succ_right,
        Nat.zero_add, Nat.add_comm 1 m]
  have hRa : (φ x : B) * Tower.down e 1 (p + 1) = (φ a : B) * e 1 := by
    rw [← hφe 1, ← Tower.star_up hJ.isAlgebraic le_rfl, ← hasc, ← StarMemClass.coe_star,
      ← map_star, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← map_mul, ← map_mul, hxa]
  have hRs : star (φ x : B) = φ x := by
    rw [← StarMemClass.coe_star, ← map_star, hx.star_eq]
  have hR0 : (φ x : B) ≠ 0 := fun h0' =>
    hx0' (φ.injective (Subtype.ext (by rw [map_zero]; exact h0')))
  have hωn : ω ^ (p + 1) = 1 := by
    refine Tower.pow_eq_one_of_side hJ.isAlgebraic (by omega) ((hφ 0 (p + 1) x).1 hx.mem) hRs hR0
      ((hφ 1 (p + 1 + 1) a).1 ha) hRa ?_ hω1
    rw [← StarMemClass.coe_star, ← map_star, has, map_smul]
    rfl
  have h1' : z ^ ((2 * (p + 1) + 2) * (p + 1)) = 1 := by
    rw [pow_mul]
    rcases hphase with h' | h' <;> rw [h']
    · exact hωn
    · rw [inv_pow, hωn, inv_one]
  rw [hpow, Complex.exp_eq_one_iff] at h1'
  obtain ⟨n, hn'⟩ := h1'
  have h2 : (((2 * (p + 1) + 2) * (p + 1) : ℕ) : ℝ) * (π / h) = n * (2 * π) := by
    have := congrArg Complex.im hn'
    simpa using this
  have h3 : (((p + 1) * (p + 2) : ℕ) : ℝ) = n * h := by
    have hh0 : (h : ℝ) ≠ 0 := by linarith
    field_simp at h2
    push_cast at h2 ⊢
    nlinarith [Real.pi_pos]
  rw [← Int.natCast_dvd_natCast]
  exact ⟨n, by rw [mul_comm (h : ℤ)]; exact_mod_cast h3⟩

end Subfactor
