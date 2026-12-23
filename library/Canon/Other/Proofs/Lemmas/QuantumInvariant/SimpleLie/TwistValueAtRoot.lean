import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Parity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistApproximant

/-!
# The twist value of an invariant weight function at a root of unity

The step of Habiro–Lê's Proposition 8.28 for one component. A central element is given by its
values `Φ` at the weights, which the Weyl group does not change, and by approximants of its weight
function over the Habiro ring of the variable `v`; its twist value `z` is the limit of the Gauss
functional. When `z` is the series of an element `J` of that ring, the value of `J` at a root of
unity is the combination of the values of `Φ` there given by a strong Kirby colour, also where the
denominator `δ_ε` vanishes.

The Habiro ring is read in the series in `t = √ℏ` at `v = exp (t ^ 2 / 2)`, so that
`q = v ^ 2 = exp (t ^ 2)`.

## Main statements

* `Canon.CartanDatum.forall_eventually_dvd_sub_weightValue`: the values of approximants converge
  in the Habiro ring.
* `Canon.CartanDatum.IsFiniteType.eval_twistValue_eq_colourSum`
-/

noncomputable section

open AddMonoidAlgebra Filter
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The value at a weight commutes with ring maps. -/
lemma map_weightValue {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : Rˣ) (x : I → ℤ)
    (g : AddMonoidAlgebra R (I →₀ ℤ)) :
    φ (D.weightValue q x g) =
      D.weightValue (Units.map (φ : R →* S) q) x (mapRingHom (I →₀ ℤ) φ g) := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single y c => simp [← map_zpow]

/-- The value at a weight takes the ideal of length `M` into the multiples of `(q; q)_⌈M/2⌉`. -/
theorem qPochhammer_dvd_weightValue_of_mem {R : Type*} [CommRing R] (q : Rˣ) (x : I → ℤ) (M : ℕ)
    {f : AddMonoidAlgebra R (I →₀ ℤ)} (hf : f ∈ D.rootPochhammerIdeal q M) :
    qPochhammer (q : R) ((M + 1) / 2) ∣ D.weightValue q x f := by
  rw [rootPochhammerIdeal] at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine dvd_trans ?_ (show qPochhammer ((q ^ D.d i : Rˣ) : R) ((M + 1) / 2) ∣ _ by
      simpa [rootPochhammer] using QuadraticPochhammer.qPochhammer_dvd_of_quadratic_line_step q
        (D.d i) (D.weightPairing x) (D.weightValue q x).toLinearMap
        (fun y c ↦ weightValue_single x y c) (Finsupp.single i 1)
        (fun y ↦ ⟨0, x i, fun n ↦ by
          rw [map_add, map_zsmul, D.weightPairing_single, smul_eq_mul]; ring⟩) M 1)
    rw [Units.val_pow_eq_pow_val]
    exact qPochhammer_dvd_qPochhammer_pow _ _ _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact dvd_add ha hb
  | smul a b _ hb => rw [smul_eq_mul, map_mul]; exact hb.mul_left _

open HabiroRing in
/-- The values of approximants at a weight converge in the Habiro ring, whose variable is a root
of the parameter `u`, to the element that has this limit as value at a series. -/
theorem forall_eventually_dvd_sub_weightValue {u : (HabiroRing ℤ)ˣ} {d : ℕ} (hd : 0 < d)
    (hu : (u : HabiroRing ℤ) = HabiroRing.q ℤ ^ d) (x : I → ℤ) {e : PowerSeries ℂ}
    (he : PowerSeries.constantCoeff e = 1) (hne : e ≠ 1)
    {g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ)}
    (hg : ∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal u M) {z : HabiroRing ℤ}
    (hz : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      seriesValue he z - seriesValue he (D.weightValue u x (g n))) :
    ∀ M, ∀ᶠ n in atTop, qPochhammer (u : HabiroRing ℤ) M ∣ z - D.weightValue u x (g n) := by
  rw [hu]
  refine forall_eventually_dvd_sub_of_seriesValue he hne hd (fun N ↦ ?_) hz
  refine (hg (2 * N)).mono fun n hn ↦ ?_
  rw [← map_sub]
  refine dvd_trans ?_ (qPochhammer_dvd_weightValue_of_mem u x (2 * N) hn)
  rw [hu, show (2 * N + 1) / 2 = N by omega]
  exact qPochhammer_dvd_qPochhammer_pow _ d N

end Canon.CartanDatum

namespace Canon.FormalQuantumGroup

open HabiroRing

/-- A power of `q = exp ℏ` is the series of an even power of `v`. -/
theorem rootParameter_zpow_eq_parameterHom (n : ℤ) :
    ((rootParameter ℂ ^ n : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = parameterHom (T (2 * n)) := by
  rw [rootParameter_zpow, parameterHom_T]
  congr 2
  push_cast
  simp only [map_div₀, map_one, map_ofNat]
  ring_nf

/-- The series of `v ^ 2` is `q = exp ℏ`. -/
theorem map_seriesValue_sq {v : (HabiroRing ℤ)ˣ} (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ) :
    Units.map (seriesValue (constantCoeff_parameterHom_T 1) : HabiroRing ℤ →* PowerSeries ℂ)
      (v ^ 2) = rootParameter ℂ := by
  ext : 1
  have h := rootParameter_zpow_eq_parameterHom 1
  rw [zpow_one] at h
  rw [h, Units.coe_map, MonoidHom.coe_coe, Units.val_pow_eq_pow_val, hv, map_pow, seriesValue_q,
    ← map_pow, LaurentPolynomial.T_pow]
  norm_num

end Canon.FormalQuantumGroup

namespace Canon.CartanDatum

open FormalQuantumGroup HabiroRing

variable {I : Type*} {D : CartanDatum I} {v : (HabiroRing ℤ)ˣ}

/-- **The twist value at a root of unity is the value of the colour**: `Φ` is the function of a
central element on the weights, `g` approximants of it and `z` the twist value. -/
theorem IsFiniteType.eval_twistValue_eq_colourSum (h : D.IsFiniteType)
    [Fintype D.weightLattice.weylGroup] (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ) (ε : ℤˣ)
    {g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ)}
    (hg : ∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M)
    {Φ : (I → ℤ) → PowerSeries ℂ}
    (hΦ : ∀ x M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      Φ x - D.weightValue (rootParameter ℂ) x
        (mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    (hW : ∀ w ∈ D.weightLattice.weylGroup, ∀ x, Φ (w x) = Φ x)
    {z : PowerSeries ℂ}
    (hz : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      (Fintype.card D.weightLattice.weylGroup : PowerSeries ℂ) *
          D.twistDenominator (rootParameter ℂ) ε * z -
        D.gaussValue (rootParameter ℂ) ε (D.denominatorSquare *
          mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    {J : HabiroRing ℤ} (hJ : seriesValue (constantCoeff_parameterHom_T 1) J = z)
    {ζ : ℂ} (hζ : IsOfFinOrder ζ) {ι : Type*} (s : Finset ι) (coef : ι → ℂ) (x : ι → (I → ℤ))
    (u : ℂ)
    (hslide : ∀ l : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom l) →
      u * ((((Units.map ((eval ζ hζ : HabiroRing ℤ →+* ℂ) : HabiroRing ℤ →* ℂ) v ^ 2) ^
            (-(ε : ℤ) * D.twistExponentOfRoot l) : ℂˣ) : ℂ) *
          D.weightValue (Units.map ((eval ζ hζ : HabiroRing ℤ →+* ℂ) : HabiroRing ℤ →* ℂ) v ^ 2)
            D.weylVector (D.rootCharacter ℂ l)) =
        ∑ i ∈ s, coef i *
          D.weightValue (Units.map ((eval ζ hζ : HabiroRing ℤ →+* ℂ) : HabiroRing ℤ →* ℂ) v ^ 2)
            (x i) (D.rootCharacter ℂ l))
    {P : ι → HabiroRing ℤ}
    (hP : ∀ i ∈ s, seriesValue (constantCoeff_parameterHom_T 1) (P i) = Φ (x i)) :
    u * eval ζ hζ J = ∑ i ∈ s, coef i * eval ζ hζ (P i) := by
  classical
  have he := constantCoeff_parameterHom_T 1
  have hne := parameterHom_T_ne_one (one_ne_zero (α := ℤ))
  set ψ := seriesValue (constantCoeff_parameterHom_T 1) with hψ
  have hinj : Function.Injective ψ := seriesValue_injective _ hne
  have : IsDomain (HabiroRing ℤ) := hinj.isDomain
  have : CharZero (HabiroRing ℤ) :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := ℂ)
      (by simpa using congrArg (fun c ↦ PowerSeries.constantCoeff (ψ c)) hab)⟩
  have hsq : Units.map (ψ : HabiroRing ℤ →* PowerSeries ℂ) (v ^ 2) = rootParameter ℂ :=
    map_seriesValue_sq hv
  have hu : ((v ^ 2 : (HabiroRing ℤ)ˣ) : HabiroRing ℤ) = HabiroRing.q ℤ ^ 2 := by
    rw [Units.val_pow_eq_pow_val, hv]
  set ev : HabiroRing ℤ →+* ℂ := eval ζ hζ with hevdef
  -- the root kills the symbols of large index
  set r := orderOf ζ
  have hr : 0 < r := orderOf_pos_iff.2 hζ
  have hq : ev ((v ^ 2 : (HabiroRing ℤ)ˣ) : HabiroRing ℤ) ^ r = 1 := by
    rw [hu, map_pow, HabiroRing.q, hevdef,
      eval_eq_aeval hζ _ le_rfl (proj_ofPolynomial _ Polynomial.X), Polynomial.aeval_X, ← pow_mul,
      mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  -- the twist value and the denominator
  have hL := forall_eventually_dvd_sub_gaussValue (D := D) two_pos hu ε he hne hg
    (z := D.twistDenominator (v ^ 2) ε *
      ((Fintype.card D.weightLattice.weylGroup : HabiroRing ℤ) * J)) fun M ↦
    (hz M).mono fun n hn ↦ by
      convert hn using 2
      · rw [map_mul, map_mul, map_natCast, h.map_twistDenominator ψ ε, hsq, hJ]
        ring
      · rw [h.map_gaussValue_denominatorSquare ψ ε, hsq]
  have hδ : IsLeftRegular (D.twistDenominator (v ^ 2) ε) := by
    refine IsLeftCancelMulZero.mul_left_cancel_of_ne_zero fun h0 ↦ ?_
    have h1 := congrArg ψ h0
    rw [h.map_twistDenominator, hsq, map_zero, twistDenominator,
      finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots, Finset.prod_eq_zero_iff] at h1
    obtain ⟨β, hβ, h1⟩ := h1
    rw [rootParameter_zpow_eq_parameterHom, sub_eq_zero] at h1
    refine parameterHom_T_ne_one (mul_ne_zero two_ne_zero (mul_ne_zero ?_ ?_)) h1
    · simp
    · exact (weightPairing_weylVector_pos (h.finite_positiveRoots.mem_toFinset.1 hβ)).ne'
  -- a late approximant
  obtain ⟨M₀, hM₀⟩ := h.exists_forall_map_eq_of_approximant (v ^ 2) ε ev hδ hr hq
  obtain ⟨m, hm⟩ := exists_forall_map_weightValue_eq (D := D) hr hq hg
  obtain ⟨n, hn, hnM⟩ := ((eventually_ge_atTop m).and (hL M₀)).exists
  obtain ⟨t, ht, ht'⟩ := h.exists_twistFunctional_eq_colourSum ev v s coef x u ε hslide
    (f := mapDomain D.weightLattice.rootHom (g n))
    (fun μ hμ ↦ mem_range_of_mem_support_mapDomain hμ) (g := fun i ↦ ev (P i))
    fun w hw i hi ↦ by
      conv_lhs => rw [← w.apply_symm_apply (x i)]
      rw [h.weightValueAtRoot_scalarTransport v hw]
      have hPw := forall_eventually_dvd_sub_weightValue two_pos hu (w.symm (x i)) he hne hg
        (z := P i) fun M ↦ (hΦ (w.symm (x i)) M).mono fun k hk ↦ by
          convert hk using 2
          · rw [hP i hi, ← hW w hw (w.symm (x i)), LinearEquiv.apply_symm_apply]
          · rw [map_weightValue, hsq]
      obtain ⟨N, hN, c, hc⟩ := ((eventually_ge_atTop m).and (hPw r)).exists
      rw [hm n hn, ← hm N hN, eq_comm, ← sub_eq_zero, ← map_sub, hc, map_mul, map_qPochhammer,
        qPochhammer]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_range.2
        (show r - 1 < r by omega)) (by rw [show r - 1 + 1 = r by omega, hq, sub_self])) _
  have hev := hM₀ M₀ le_rfl _ t (g n) hnM ht
  rw [map_mul, map_natCast] at hev
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2
    (Fintype.card_ne_zero (α := D.weightLattice.weylGroup))) ?_
  rw [mul_left_comm, hev, ht']

end Canon.CartanDatum

end
