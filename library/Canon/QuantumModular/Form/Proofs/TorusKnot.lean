/-
The Kashaev invariants of torus knots as radial limits of Eichler integrals: proof.
-/
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Lemmas.EichlerIntegral.TorusKashaev
import Canon.Lemmas.EichlerIntegral.TorusModular
import Canon.Lemmas.QuantumModular.Automorphy
import Canon.Knot.SphereMirror
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.QuantumModular.Form.Proofs.StrangeIdentity
import Canon.QuantumModular.Form.Statements

/-!
# The Kashaev invariants of torus knots as radial limits: proof
-/

open Filter Topology Complex ComplexConjugate MatrixGroups EichlerIntegral Finset
open scoped Manifold ContDiff

namespace QuantumModular

/-- The four residues `st - e₁ s - e₂ t` of the torus signs are different modulo `2 s t`. -/
theorem torus_residue_injective {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hco : Nat.Coprime s t)
    {e e' : ℤˣ × ℤˣ} {n : ℤ} (h : n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t])
    (h' : n ≡ s * t - e'.1 * s - e'.2 * t [ZMOD 2 * s * t]) : e = e' := by
  have hlt : (s : ℤ) + t < s * t := by exact_mod_cast add_lt_mul_of_coprime hs ht hco
  have hne : (s : ℤ) ≠ t := fun hst => by
    rw [Int.ofNat_inj.1 hst, Nat.coprime_self] at hco
    omega
  have hd := Int.modEq_iff_dvd.1 (h.symm.trans h')
  obtain ⟨k, hk⟩ := hd
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or a' with rfl | rfl <;>
    rcases Int.units_eq_one_or b' with rfl | rfl <;>
    first
      | rfl
      | (exfalso
         simp only [Units.val_one, Units.val_neg] at hk
         have hk0 : k = 0 := by
           have h1 : (2 * (s : ℤ) * t) * k ≤ 2 * (s + t) := by linarith
           have h2 : -(2 * ((s : ℤ) + t)) ≤ (2 * (s : ℤ) * t) * k := by linarith
           rcases lt_trichotomy k 0 with hk' | hk' | hk'
           · nlinarith
           · exact hk'
           · nlinarith
         subst hk0
         omega)

/-- At the label `(s - 1, 1)` the sign of the minimal model is the sum over the signs of the four
residues `st - e₁ s - e₂ t`. -/
theorem minimalModelSign_torus_eq_sum (s t : ℕ) (hs : 1 ≤ s) (n : ℤ) :
    (minimalModelSign s t (s - 1) 1 n : ℂ) = ∑ e : ℤˣ × ℤˣ,
      if n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t]
        then ((e.1 * e.2 : ℤˣ) : ℂ) else 0 := by
  rw [minimalModelSign, Int.cast_sum]
  refine Fintype.sum_equiv
    ⟨fun e => (-e.2, e.1), fun e => (e.2, -e.1), fun e => by simp, fun e => by simp⟩ _ _
    fun e => ?_
  simp only [Equiv.coe_fn_mk, neg_mul, mul_comm e.2 e.1, Units.val_neg,
    apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_zero]
  refine if_congr ?_ rfl rfl
  obtain ⟨j, hj⟩ : (2 : ℤ) ∣ (e.1 : ℤ) - 1 := by
    rcases Int.units_eq_one_or e.1 with h | h <;> simp [h]
  push_cast [Nat.cast_sub hs]
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k - j, by linear_combination hk - (s : ℤ) * t * hj⟩
  · exact ⟨k + j, by linear_combination hk + (s : ℤ) * t * hj⟩

/-- The characters, the radial limits, the identity with Kashaev's invariants and the quantum
modularity for a torus knot, without the trefoil value and the mirror image. -/
theorem kashaev_torusKnot_radialLimit_core (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (h : Int.gcd (s : ℤ) (t : ℤ) = 1) :
    let χ : ℤ → ℂ := fun n =>
      ∑ e : ℤˣ × ℤˣ, if n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t]
        then ((e.1 * e.2 : ℤˣ) : ℂ) else 0
    let m : ℕ := s * t - s - t
    let Φ : ℂ → ℂ := fun τ =>
      ∑' n : ℕ, (n : ℂ) * χ n * exp (2 * Real.pi * I * τ * n ^ 2 / (4 * s * t))
    (∀ (e : ℤˣ × ℤˣ) (n : ℤ), n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t] →
        χ n = ((e.1 * e.2 : ℤˣ) : ℂ)) ∧
      (∀ n : ℤ, χ (n + 2 * s * t) = χ n ∧ χ (-n) = χ n) ∧
      (∀ n : ℕ, χ n ≠ 0 → m ^ 2 ≤ n ^ 2 ∧ 4 * s * t ∣ n ^ 2 - m ^ 2) ∧
      ∃ f : ℚ → ℂ,
        (∀ x : ℚ, Tendsto (fun y : ℝ => Φ ((x : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (f x))) ∧
          (∀ N : ℕ, 1 ≤ N →
            let ζ : ℂ := exp (2 * Real.pi * I / N)
            Kashaev.ofLink (Knot.torusKnot s t h) N =
                ζ ^ ((s - 1) * (t - 1) / 2) *
                  (-(1 / 2) * exp (-(2 * Real.pi * I * m ^ 2) / (4 * s * t * N)) * f (1 / N)) ∧
              Tendsto
                (fun u : ℝ => ζ ^ ((s - 1) * (t - 1) / 2) *
                  (-(1 / 2) * ∑' n : ℕ, (n : ℂ) * χ n *
                    (ζ * exp (-(u : ℂ))) ^ ((n ^ 2 - m ^ 2) / (4 * s * t))))
                (𝓝[>] 0) (𝓝 (Kashaev.ofLink (Knot.torusKnot s t h) N))) ∧
          ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
            IsQuantumModularForm (3 / 2) Γ v f ∧ ∀ γ, IsOfFinOrder (v γ) := by
  intro χ m Φ
  have hco : Nat.Coprime s t := by simpa [Int.gcd_natCast_natCast] using h
  have hlt := add_lt_mul_of_coprime hs ht hco
  have hval : ∀ (e : ℤˣ × ℤˣ) (n : ℤ), n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t] →
      χ n = ((e.1 * e.2 : ℤˣ) : ℂ) := fun e n hn => by
    simp only [χ]
    rw [Finset.sum_eq_single e, if_pos hn]
    · exact fun e' _ he => if_neg fun h' => he (torus_residue_injective hs ht hco h' hn)
    · simp
  have hzero : ∀ n : ℤ, χ n ≠ 0 → ∃ e : ℤˣ × ℤˣ,
      n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t] := fun n hn => by
    by_contra hne
    exact hn (Finset.sum_eq_zero fun e _ => if_neg fun h' => hne ⟨e, h'⟩)
  have hper : ∀ n : ℤ, χ (n + 2 * s * t) = χ n ∧ χ (-n) = χ n := fun n => by
    refine ⟨?_, ?_⟩
    · simp only [χ]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine if_congr (iff_of_eq ?_) rfl rfl
      rw [Int.ModEq, Int.ModEq, Int.add_emod_right]
    · simp only [χ]
      refine Fintype.sum_equiv (Equiv.neg _) _ _ fun e => ?_
      simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Units.val_neg, neg_mul_neg]
      refine if_congr ?_ rfl rfl
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨1 - k, by linear_combination -hk⟩
  have hnat : ∀ n : ℕ, χ n = (torusSign s t n : ℂ) := fun n => by
    have key : ∀ (r : ℕ) (z : ℤ), r < 2 * s * t → z = r →
        (((n : ℤ) ≡ z [ZMOD 2 * s * t]) ↔ n % (2 * s * t) = r) := by
      rintro r z hr rfl
      rw [show (2 : ℤ) * s * t = ((2 * s * t : ℕ) : ℤ) by push_cast; ring,
        Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt hr]
    have h2 : 2 * s * t = s * t + s * t := by ring
    simp only [χ, Fintype.sum_prod_type, UnitsInt.univ, Finset.sum_insert, Finset.mem_singleton,
      (by decide : (1 : ℤˣ) ≠ -1), not_false_eq_true, Finset.sum_singleton, Units.val_one,
      Units.val_neg, one_mul, mul_one, mul_neg, neg_mul, neg_neg]
    rw [if_congr (key (s * t - s - t) _ (by omega) (by omega)) rfl rfl,
      if_congr (key (s * t + t - s) _ (by omega) (by omega)) rfl rfl,
      if_congr (key (s * t + s - t) _ (by omega) (by omega)) rfl rfl,
      if_congr (key (s * t + s + t) _ (by omega) (by omega)) rfl rfl]
    simp only [torusSign, residueInd]
    split_ifs <;> norm_num
  have hdvd : ∀ n : ℕ, χ n ≠ 0 → m ^ 2 ≤ n ^ 2 ∧ 4 * s * t ∣ n ^ 2 - m ^ 2 := fun n hn => by
    obtain ⟨e, he⟩ := hzero n hn
    have hm : (m : ℤ) = s * t - s - t := by simp only [m]; omega
    have hle : m ≤ n := by
      by_contra hnm
      have hmod : n % (2 * s * t) = n := Nat.mod_eq_of_lt (by simp only [m] at hnm; nlinarith)
      have h0 := hn
      rw [hnat] at h0
      simp only [torusSign, residueInd, hmod] at h0
      refine h0 ?_
      simp only [m] at hnm
      split_ifs <;> first | omega | norm_num
    refine ⟨Nat.pow_le_pow_left hle 2, Int.natCast_dvd_natCast.1 ?_⟩
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left hle 2)]
    rw [hm]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 he
    have hn' : (n : ℤ) = s * t - e.1 * s - e.2 * t - 2 * s * t * k := by linear_combination -hk
    obtain ⟨a, b⟩ := e
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg] at hn' <;> rw [hn']
    · exact ⟨s * t * k ^ 2 - k * (s * t - s - t), by ring⟩
    · exact ⟨s * t * k ^ 2 - k * (s * t - s + t) + (t - 1), by ring⟩
    · exact ⟨s * t * k ^ 2 - k * (s * t + s - t) + (s - 1), by ring⟩
    · exact ⟨s * t * k ^ 2 - k * (s * t + s + t) + (s + t), by ring⟩
  choose f hf using fun x : ℚ => exists_tendsto_torusEichler hs ht hco x
  have hf' : ∀ x : ℚ, Tendsto (fun y : ℝ => Φ ((x : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (f x)) :=
    fun x => by simpa only [Φ, hnat] using hf x
  refine ⟨hval, hper, hdvd, f, hf', fun N hN => ?_, ?_⟩
  · intro ζ
    have : NeZero N := ⟨by omega⟩
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    obtain ⟨v, hv, hev⟩ := eval₂_ofLink_torusKnot hs ht h _ (Knot.Link.IsotopicB.refl _) N hN
    have hv' : f (1 / N) = v :=
      tendsto_nhds_unique (by simpa using hf (1 / N)) hv
    rw [Kashaev.ofLink_eq_eval₂_ofLink _ (by omega : N ≠ 0), hev]
    refine ⟨by simp only [hv', ζ, m, neg_mul, neg_div], ?_⟩
    have hu : Tendsto (fun u : ℝ => u / (2 * Real.pi)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const _).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u (hu : (0 : ℝ) < u) => by
          exact div_pos hu (by positivity)⟩
    have hpre := (((by fun_prop : Continuous fun y : ℝ =>
      exp (-(2 * Real.pi * I * ((N : ℂ)⁻¹ + y * I) * (m : ℂ) ^ 2) / (4 * s * t))).tendsto'
        0 _ rfl).mono_left nhdsWithin_le_nhds).comp hu
    have hlim := ((hpre.mul ((hf' (1 / N)).comp hu)).const_mul (-(1 / 2) : ℂ)).const_mul
      (ζ ^ ((s - 1) * (t - 1) / 2))
    rw [hv'] at hlim
    convert hlim using 1
    · funext u
      simp only [Function.comp_apply, Φ, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : χ n = 0
      · simp [hn]
      obtain ⟨hle, d, hd⟩ := hdvd n hn
      have hd' : (n : ℂ) ^ 2 = (m : ℂ) ^ 2 + 4 * s * t * d := by
        exact_mod_cast (show n ^ 2 = m ^ 2 + 4 * s * t * d by omega)
      rw [hd, Nat.mul_div_cancel_left _ (by positivity : 0 < 4 * s * t), hd',
        mul_left_comm (exp _) ((n : ℂ) * χ n), ← Complex.exp_add, ← Complex.exp_add,
        ← exp_nat_mul _ d]
      congr 4
      have : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      linear_combination (-(4 * (s : ℂ) * t * d * N * u)) * Complex.I_sq
    · rw [mul_assoc (-(1 / 2) : ℂ), show
          -(2 * Real.pi * I * ((N : ℂ)⁻¹ + ((0 : ℝ) : ℂ) * I) * (m : ℂ) ^ 2) / (4 * s * t) =
            -(2 * Real.pi * I) * ((s * t - s - t : ℕ) : ℂ) ^ 2 / (4 * s * t * N) by
        simp only [m, ofReal_zero, zero_mul, add_zero]
        ring]
  · have : NeZero (4 * s * t) := ⟨by positivity⟩
    obtain ⟨ε, hε, hmod, hlaw⟩ := exists_quantum_modular_torus hs ht hco hf
    simpa using exists_isQuantumModularForm (k := 3) hε hmod hlaw


attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The mirror image of a knot of the 3-sphere has the complex conjugate Kashaev invariant. -/
theorem ofLink_sphereMirror
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) :
    Kashaev.ofLink K.sphereMirror N = conj (Kashaev.ofLink K N) := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  have hmir : K₀.mirror.toSphere.IsotopicB K.sphereMirror := by
    have e : K₀.mirror.toSphere = K₀.toSphere.sphereMirror := by
      rw [Braid.mirror_toSphere_eq_mapDiffeo]
      refine Knot.Link.ext fun i t => Subtype.ext ?_
      show Knot.reflectFour (K₀.toSphere i t) = Knot.sphereMirrorMap (K₀.toSphere i t)
      rw [Knot.sphereMirrorMap_apply, Knot.reflectFour_apply]
    rw [e]
    exact hK₀.symm.map (Manifold.sphereEquiv Knot.sphereMirrorMap)
      ((Manifold.contMDiff_sphereEquiv Knot.sphereMirrorMap).of_le le_top)
      (Manifold.sphereEquiv Knot.sphereMirrorMap).injective
      (Knot.Link.injective_mfderiv_sphereEquiv Knot.sphereMirrorMap)
  obtain ⟨m, w, w₂, L₂, -, hL₂, hiso⟩ := ColoredJones.exists_isClosure_mk K₀
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
    obtain ⟨g, -⟩ := hL₂
    have := (g 0).pos
    omega⟩
  have h1 : Braid.IsClosure (Braid.BraidGroup.mk (m + 1)
      (FreeGroup.mk (w₂.map fun x => (x.1, !x.2)))) K₀.mirror :=
    ⟨_, L₂.mirror, rfl, hL₂.mirror, Knot.Link.IsotopicB.mirror hiso⟩
  have h2 : Braid.IsClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w₂)) K₀ :=
    ⟨w₂, L₂, rfl, hL₂, hiso⟩
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Kashaev.ofLink_eq_invariant h1 hmir, Kashaev.ofLink_eq_invariant h2 hK₀.symm]
    simp [Kashaev.invariant]
  have hnorm : ‖exp (2 * Real.pi * I / N / 4)‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I / N / 4 = ((2 * Real.pi / N / 4 : ℝ) : ℂ) * I by
      push_cast
      ring, norm_exp_ofReal_mul_I]
  have hinv : (Units.mk0 (exp (2 * Real.pi * I / N / 4)) (exp_ne_zero _))⁻¹ =
      Units.map (starRingEnd ℂ : ℂ →* ℂ)
        (Units.mk0 (exp (2 * Real.pi * I / N / 4)) (exp_ne_zero _)) := by
    ext
    rw [Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
    exact inv_eq_conj hnorm
  rw [Kashaev.ofLink_eq_eval₂_ofLink _ hN, Kashaev.ofLink_eq_eval₂_ofLink _ hN,
    ColoredJones.eval₂_exp_ofLink h1 hmir, ColoredJones.eval₂_exp_ofLink h2 hK₀.symm,
    ColoredJones.normalized_mirror, LaurentPolynomial.eval₂_invert, hinv,
    ColoredJones.eval₂_conj]

/-- The right-handed trefoil has Kashaev's invariant `ζ ∑ (ζ;ζ)_k`, by the case `s = 2`, `t = 3`
and Zagier's strange identity. -/
theorem ofLink_torusKnot_two_three (h₀ : Int.gcd ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1) (N : ℕ)
    (hN : 1 ≤ N) :
    Kashaev.ofLink (Knot.torusKnot (2 : ℕ) (3 : ℕ) h₀) N =
      exp (2 * Real.pi * I / N) * ∑ k ∈ Finset.range N, ∏ j ∈ Finset.range k,
        (1 - exp (2 * Real.pi * I / N) ^ (j + 1)) := by
  obtain ⟨-, -, -, f, -, hval, -⟩ :=
    kashaev_torusKnot_radialLimit_core 2 3 le_rfl (by norm_num) h₀
  have h1 := (hval N hN).2
  set ζ : ℂ := exp (2 * Real.pi * I / N) with hζ
  have hprim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by omega)
  obtain ⟨-, hlim⟩ := zagier_strangeIdentity_proved.2.2.1 ζ
    (isOfFinOrder_iff_pow_eq_one.2 ⟨N, by omega, hprim.pow_eq_one⟩)
  beta_reduce at hlim h1
  rw [← hprim.eq_orderOf] at hlim
  have h2 := hlim.const_mul ζ
  refine tendsto_nhds_unique h1 (h2.congr fun u => ?_)
  norm_num
  refine Or.inl (tsum_congr fun n => ?_)
  simp only [Fintype.sum_prod_type, UnitsInt.univ, Finset.sum_insert, Finset.mem_singleton,
    (by decide : (1 : ℤˣ) ≠ -1), not_false_eq_true, Finset.sum_singleton, Units.val_one,
    Units.val_neg, Int.ModEq]
  norm_num
  split_ifs <;> first | rfl | omega | norm_num

/-- The radial limits of the Eichler integral of a torus knot exist, give its Kashaev invariants,
and form a quantum modular form of weight `3/2`.

Route: the formula of Rosso and Jones, in the form of Morton, for the coloured Jones polynomial
(`ColoredJones.unnormalized_torusBraid`) is evaluated at the root of unity
(`EichlerIntegral.conj_eval₂_of_torus_formula`), which is Kashaev's invariant by
`Kashaev.ofLink_eq_eval₂_ofLink`, the theorem of H. Murakami and J. Murakami; the result is
identified with the limit of the periodic series by summation by parts
(`EichlerIntegral.eval₂_ofLink_torusKnot`).  The value for the trefoil comes from Zagier's strange
identity (`QuantumModular.zagier_strangeIdentity_proved`).  Departures: the radial limits exist
because the signs have sum zero over a period (`EichlerIntegral.exists_tendsto_torusEichler`); the
Mellin transform and the values of twisted L-functions are not used.  The modularity is the cocycle
of the period integral of the unary theta series (`EichlerIntegral.exists_quantum_modular_torus`),
in place of the vector-valued form of the source. -/
theorem kashaev_torusKnot_radialLimit_proved (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (h : Int.gcd (s : ℤ) (t : ℤ) = 1) :
    let χ : ℤ → ℂ := fun n => minimalModelSign s t (s - 1) 1 n
    let m : ℕ := s * t - s - t
    let Φ : ℂ → ℂ := fun τ =>
      ∑' n : ℕ, (n : ℂ) * χ n * exp (2 * Real.pi * I * τ * n ^ 2 / (4 * s * t))
    (∀ (h₀ : Int.gcd ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1) (N : ℕ), 1 ≤ N →
        let ζ : ℂ := exp (2 * Real.pi * I / N)
        Kashaev.ofLink (Knot.torusKnot (2 : ℕ) (3 : ℕ) h₀) N =
          ζ * ∑ k ∈ Finset.range N, ∏ j ∈ Finset.range k, (1 - ζ ^ (j + 1))) ∧
      (∀ N : ℕ, Kashaev.ofLink (Knot.torusKnot s t h).sphereMirror N =
        conj (Kashaev.ofLink (Knot.torusKnot s t h) N)) ∧
      (∀ (e : ℤˣ × ℤˣ) (n : ℤ), n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t] →
        χ n = ((e.1 * e.2 : ℤˣ) : ℂ)) ∧
      (∀ n : ℤ, χ (n + 2 * s * t) = χ n ∧ χ (-n) = χ n) ∧
      (∀ n : ℕ, χ n ≠ 0 → m ^ 2 ≤ n ^ 2 ∧ 4 * s * t ∣ n ^ 2 - m ^ 2) ∧
      ∃ f : ℚ → ℂ,
        (∀ x : ℚ, Tendsto (fun y : ℝ => Φ ((x : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (f x))) ∧
          (∀ N : ℕ, 1 ≤ N →
            let ζ : ℂ := exp (2 * Real.pi * I / N)
            Kashaev.ofLink (Knot.torusKnot s t h) N =
                ζ ^ ((s - 1) * (t - 1) / 2) *
                  (-(1 / 2) * exp (-(2 * Real.pi * I * m ^ 2) / (4 * s * t * N)) * f (1 / N)) ∧
              Tendsto
                (fun u : ℝ => ζ ^ ((s - 1) * (t - 1) / 2) *
                  (-(1 / 2) * ∑' n : ℕ, (n : ℂ) * χ n *
                    (ζ * exp (-(u : ℂ))) ^ ((n ^ 2 - m ^ 2) / (4 * s * t))))
                (𝓝[>] 0) (𝓝 (Kashaev.ofLink (Knot.torusKnot s t h) N))) ∧
          ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
            IsQuantumModularForm (3 / 2) Γ v f ∧ ∀ γ, IsOfFinOrder (v γ) := by
  intro χ m Φ
  have hχ : χ = fun n : ℤ => ∑ e : ℤˣ × ℤˣ,
      if n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t]
        then ((e.1 * e.2 : ℤˣ) : ℂ) else 0 :=
    funext (minimalModelSign_torus_eq_sum s t (by omega))
  simp only [Φ, hχ]
  obtain ⟨hval, hper, hdvd, f, hf, hN, Γ, v, hv, hord⟩ :=
    kashaev_torusKnot_radialLimit_core s t hs ht h
  exact ⟨ofLink_torusKnot_two_three, fun N => ofLink_sphereMirror _ N, hval, hper, hdvd, f, hf,
    hN, Γ, v, hv, hord⟩

end QuantumModular
