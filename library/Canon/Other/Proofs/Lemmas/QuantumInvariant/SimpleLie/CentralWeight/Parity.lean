import Canon.Other.Proofs.Lemmas.QuantumGroup.ConnectionIndex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.NegVariable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.Approximant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.GaussSeries

/-!
# The parity of the twist value of a central element

Let a central element be given by the series `F` of its Cartan part with approximants over the
Habiro ring in `v`, and let the values of `F` at the dominant weights in the root lattice lie in
the Habiro ring in `q = v ^ 2`. The approximants with `-v` for `v` have the same limit, as those
weights, also without finitely many levels of the twist exponent, are Zariski dense and the
values at the weights see only `q`. So the twist value, a limit
of Gauss values, is unchanged by `v ↦ -v` and lies in the Habiro ring in `q`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 6 and 7, with the grading replaced by parity.

## Main statements

* `Canon.FormalQuantumGroup.eq_of_forall_cartanEval_root`: the dominant weights in the root
  lattice determine a series.
* `Canon.CartanDatum.IsFiniteType.mem_range_habiroSeries_of_approximant`: the parity.
-/

noncomputable section

open AddMonoidAlgebra Filter
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {k : Type*} [Field k]
  [CharZero k]

omit [DecidableEq I] in
/-- A polynomial that vanishes at the dominant weights in the root lattice whose twist exponents
avoid a finite set vanishes: the exponent is a quadratic polynomial that is not constant. -/
theorem eval_eq_zero_of_forall_root [Nonempty I] (h : D.IsFiniteType) (A : Finset ℤ)
    {P : MvPolynomial I k}
    (hP : ∀ y : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom y) →
      D.twistExponentOfRoot y ∉ A →
        MvPolynomial.eval (fun i ↦ ((D.d i * D.weightLattice.rootHom y i : ℤ) : k)) P = 0) :
    P = 0 := by
  classical
  set c : ℕ := D.connectionIndex
  have hc : ∀ i, ((D.d i * c : ℤ) : k) ≠ 0 := fun i ↦
    Int.cast_ne_zero.2 (mul_ne_zero (by exact_mod_cast (D.d_pos i).ne')
      (by exact_mod_cast h.connectionIndex_pos.ne'))
  -- roots `y i` over the multiples of the fundamental weights
  choose y hy using fun i ↦ D.connectionIndex_nsmul_mem (Pi.single i (1 : ℤ))
  set q : MvPolynomial I k :=
    MvPolynomial.C (1 / 2 : k) * (∑ i, ∑ j, MvPolynomial.C ((D.form (y i) (y j) : ℤ) : k) *
      (MvPolynomial.X i * MvPolynomial.X j)) +
    ∑ i, MvPolynomial.C ((D.weightPairing D.weylVector (y i) : ℤ) : k) * MvPolynomial.X i
  have hq : ∀ x : I → ℕ, MvPolynomial.eval (fun i ↦ (x i : k)) q =
      (D.twistExponentOfRoot (∑ i, (x i : ℤ) • y i) : k) := fun x ↦ by
    set Y := ∑ i, (x i : ℤ) • y i
    have hh : (D.halfNorm Y : k) = (1 / 2) * (D.form Y Y : k) := by
      rw [← D.two_mul_halfNorm, Int.cast_mul, Int.cast_ofNat]
      ring
    rw [CartanDatum.twistExponentOfRoot, Int.cast_add, hh]
    simp only [q, Y, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [D.form_comm (y j) (y i)]; ring)
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have hqne : ∀ a : ℤ, q - MvPolynomial.C (a : k) ≠ 0 := fun a e ↦ by
    obtain ⟨i⟩ := ‹Nonempty I›
    have hval : ∀ t : ℕ, D.twistExponentOfRoot ((t : ℤ) • y i) = a := fun t ↦ by
      have e1 := congrArg (MvPolynomial.eval fun j ↦ ((Pi.single i t : I → ℕ) j : k))
        (sub_eq_zero.1 e)
      rw [hq, MvPolynomial.eval_C, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp),
        Pi.single_eq_same] at e1
      exact Int.cast_injective e1
    have h0 := hval 0
    have h1 := hval 1
    have h2 := hval 2
    simp only [CartanDatum.twistExponentOfRoot, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_smul, one_smul, map_zero, map_smul, smul_eq_mul] at h0 h1 h2
    have f0 := D.two_mul_halfNorm (0 : I →₀ ℤ)
    have f1 := D.two_mul_halfNorm (y i)
    have f2 := D.two_mul_halfNorm ((2 : ℤ) • y i)
    simp only [map_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at f0 f2
    have hyi : y i ≠ 0 := fun e0 ↦ by
      have := congrFun (hy i) i
      rw [e0, map_zero] at this
      simp at this
      exact h.connectionIndex_pos.ne' (by exact_mod_cast this.symm)
    linarith [h.2 _ hyi]
  -- the product with the levels vanishes at all natural points
  set R : MvPolynomial I k :=
    MvPolynomial.bind₁ (fun i ↦ MvPolynomial.C ((D.d i * c : ℤ) : k) * MvPolynomial.X i) P
  have hR : ∀ x : I → k, MvPolynomial.eval x R =
      MvPolynomial.eval (fun i ↦ ((D.d i * c : ℤ) : k) * x i) P := fun x ↦ by
    simp only [R, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  have hzero : R * ∏ a ∈ A, (q - MvPolynomial.C (a : k)) = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → k))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun z hz ↦ ?_
    choose x hx using fun i ↦ hz i (Set.mem_univ i)
    obtain rfl : (fun i ↦ (x i : k)) = z := funext hx
    set Y := ∑ i, (x i : ℤ) • y i
    have hroot : D.weightLattice.rootHom Y = fun i ↦ ((c * x i : ℕ) : ℤ) := by
      funext i
      simp only [Y, map_sum, map_smul, hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
      simp [c, mul_comm]
    rw [map_zero, map_mul, map_prod]
    by_cases hA : D.twistExponentOfRoot Y ∈ A
    · rw [Finset.prod_eq_zero hA (by simp [hq, Y]), mul_zero]
    · refine mul_eq_zero_of_left ?_ _
      rw [hR, ← hP Y (fun i ↦ by rw [hroot]; exact Int.natCast_nonneg _) hA]
      congr 1
      congr 1
      funext i
      rw [hroot]
      push_cast
      ring
  have hR0 : R = 0 := (mul_eq_zero.1 hzero).resolve_right
    (Finset.prod_ne_zero_iff.2 fun a _ ↦ hqne a)
  refine MvPolynomial.funext fun μ ↦ ?_
  have e := hR fun i ↦ μ i / ((D.d i * c : ℤ) : k)
  rw [hR0, map_zero] at e
  rw [map_zero, e]
  congr 1
  congr 1
  funext i
  exact (mul_div_cancel₀ _ (hc i)).symm

omit [DecidableEq I] in
/-- The values at the dominant weights in the root lattice whose twist exponents avoid a finite
set determine a series. -/
theorem eq_of_forall_cartanEval_root [Nonempty I] (h : D.IsFiniteType) (A : Finset ℤ)
    {F G : PowerSeries (MvPolynomial I k)}
    (hFG : ∀ y : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom y) →
      D.twistExponentOfRoot y ∉ A →
        cartanEval (fun i ↦ ((D.d i * D.weightLattice.rootHom y i : ℤ) : k)) F =
          cartanEval (fun i ↦ ((D.d i * D.weightLattice.rootHom y i : ℤ) : k)) G) : F = G := by
  refine sub_eq_zero.1 (eq_zero_of_forall_cartanEval_eq_zero fun μ ↦ PowerSeries.ext fun N ↦ ?_)
  obtain ⟨P, hP⟩ := exists_coeff_cartanEval (F - G) N
  have hP0 : P = 0 := eval_eq_zero_of_forall_root h A fun y hy hA ↦ by
    rw [← hP, map_sub, hFG y hy hA, sub_self, map_zero]
  rw [hP, hP0, map_zero, map_zero]

/-- The Habiro ring in `q` is read as the elements in `v ^ 2` of the one in `v`. -/
theorem seriesValue_expand_two (f : HabiroRing ℤ) :
    HabiroRing.seriesValue (constantCoeff_parameterHom_T 1) (HabiroRing.expand 2 f) =
      habiroSeries f :=
  HabiroRing.seriesValue_expand _ _ (by rw [← map_pow, LaurentPolynomial.T_pow]; norm_num) f

end Canon.FormalQuantumGroup

namespace Canon.CartanDatum

open FormalQuantumGroup HabiroRing

variable {I : Type*} [Fintype I] {D : CartanDatum I}

omit [Fintype I] in
/-- Ring maps take the products over the simple roots into those. -/
theorem mapRingHom_mem_rootPochhammerIdeal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {q : Rˣ} {M : ℕ} {f : AddMonoidAlgebra R (I →₀ ℤ)} (hf : f ∈ D.rootPochhammerIdeal q M) :
    mapRingHom (I →₀ ℤ) φ f ∈ D.rootPochhammerIdeal (Units.map (φ : R →* S) q) M := by
  refine (Ideal.map_le_iff_le_comap (f := mapRingHom (I →₀ ℤ) φ)
    (K := D.rootPochhammerIdeal (Units.map (φ : R →* S) q) M)).1 ?_ hf
  rw [rootPochhammerIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨i, ?_⟩
  simp [CartanDatum.rootPochhammer, map_prod, ← map_pow]

/-- **The parity of the twist value**: when the values of `F` at the dominant weights in the root
lattice with twist exponents outside a finite set lie in the Habiro ring in `q`, so does the twist
value. -/
theorem IsFiniteType.mem_range_habiroSeries_of_approximant [DecidableEq I] [Nonempty I]
    (h : D.IsFiniteType) (A : Finset ℤ)
    [Fintype D.weightLattice.weylGroup] {v : (HabiroRing ℤ)ˣ}
    (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ) (ε : ℤˣ) {F : PowerSeries (MvPolynomial I ℂ)}
    {g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ)}
    (hg : ∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M)
    (hF : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣
      F - D.cartanSeries ℂ
        (mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    (hval : ∀ y : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom y) →
      D.twistExponentOfRoot y ∉ A →
        cartanEval (fun i ↦ ((D.d i * D.weightLattice.rootHom y i : ℤ) : ℂ)) F ∈ habiroSeries.range)
    {z : PowerSeries ℂ}
    (hz : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      (Fintype.card D.weightLattice.weylGroup : PowerSeries ℂ) *
          D.twistDenominator (rootParameter ℂ) ε * z -
        D.gaussValue (rootParameter ℂ) ε (D.denominatorSquare *
          mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    (hzR : z ∈ (seriesValue (constantCoeff_parameterHom_T 1)).range) :
    z ∈ habiroSeries.range := by
  obtain ⟨J, hJ⟩ := hzR
  set ψ := seriesValue (constantCoeff_parameterHom_T 1)
  set σ : HabiroRing ℤ →+* HabiroRing ℤ := negVariable
  have he := constantCoeff_parameterHom_T 1
  have hne := parameterHom_T_ne_one (one_ne_zero (α := ℤ))
  have hinj : Function.Injective ψ := seriesValue_injective _ hne
  have : IsDomain (HabiroRing ℤ) := hinj.isDomain
  have hsq : Units.map (ψ : HabiroRing ℤ →* PowerSeries ℂ) (v ^ 2) = rootParameter ℂ :=
    map_seriesValue_sq hv
  have hu : ((v ^ 2 : (HabiroRing ℤ)ˣ) : HabiroRing ℤ) = HabiroRing.q ℤ ^ 2 := by
    rw [Units.val_pow_eq_pow_val, hv]
  have hσu : Units.map (σ : HabiroRing ℤ →* HabiroRing ℤ) (v ^ 2) = v ^ 2 := by
    ext : 1
    rw [Units.coe_map, MonoidHom.coe_coe, hu, map_pow, negVariable_q, neg_sq]
  have hσsym : ∀ M, σ (qPochhammer ((v ^ 2 : (HabiroRing ℤ)ˣ) : HabiroRing ℤ) M) =
      qPochhammer ((v ^ 2 : (HabiroRing ℤ)ˣ) : HabiroRing ℤ) M := fun M ↦ by
    rw [map_qPochhammer, hu, map_pow, negVariable_q, neg_sq]
  have hX : ∀ M, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      ψ (qPochhammer ((v ^ 2 : (HabiroRing ℤ)ˣ) : HabiroRing ℤ) M) := fun M ↦ by
    rw [map_qPochhammer, hu, qPochhammer, Finset.pow_eq_prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ PowerSeries.X_dvd_iff.2 (by
      simp [ψ, seriesValue_q, constantCoeff_parameterHom_T])
  -- the approximants with `-v` for `v`
  set g' : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ) := fun n ↦ mapRingHom (I →₀ ℤ) σ (g n)
  have hg' : ∀ M, ∀ᶠ n in atTop, g' (n + 1) - g' n ∈ D.rootPochhammerIdeal (v ^ 2) M := fun M ↦
    (hg M).mono fun n hn ↦ by
      simpa only [g', map_sub, hσu] using mapRingHom_mem_rootPochhammerIdeal σ hn
  obtain ⟨F', hF'⟩ := exists_powerSeries_limit
    (G := fun n ↦ D.cartanSeries ℂ (mapRingHom (I →₀ ℤ) ψ (g' n))) fun M ↦
    (hg' M).mono fun n hn ↦ by
      rw [← map_sub, ← map_sub]
      exact X_pow_dvd_cartanSeries_of_mem_rootPochhammerIdeal
        (hsq ▸ mapRingHom_mem_rootPochhammerIdeal ψ hn)
  have hlim : ∀ {G : PowerSeries (MvPolynomial I ℂ)}
      {f : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ)} (_ : ∀ M, ∀ᶠ n in atTop,
        (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣
          G - D.cartanSeries ℂ (mapRingHom (I →₀ ℤ) ψ (f n))) (l : I → ℤ) (M : ℕ),
      ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
        cartanEval (fun i ↦ ((D.d i * l i : ℤ) : ℂ)) G -
          ψ (D.weightValue (v ^ 2) (l + D.weylVector) (f n)) := fun hG l M ↦
    (hG M).mono fun n hn ↦ by
      have h' := X_pow_dvd_cartanEval (fun i ↦ ((D.d i * l i : ℤ) : ℂ)) hn
      rwa [map_sub, cartanEval_cartanSeries, ← hsq, ← map_weightValue] at h'
  -- they have the same limit
  have hFF : F' = F := by
    refine eq_of_forall_cartanEval_root h A fun y hy hA ↦ ?_
    obtain ⟨P, hP⟩ := hval y hy hA
    set l := D.weightLattice.rootHom y
    have hconv := forall_eventually_dvd_sub_weightValue (D := D) two_pos hu (l + D.weylVector) he
      hne hg (z := expand 2 P) fun M ↦ (hlim hF l M).mono fun n hn ↦ by
        rwa [seriesValue_expand_two, hP]
    refine sub_eq_zero.1 (series_eq_zero _ fun M ↦ ?_)
    obtain ⟨n, h1, h2⟩ := ((hconv M).and (hlim hF' l M)).exists
    have h3 := (hX M).trans (map_dvd ψ (hσsym M ▸ map_dvd σ h1))
    rw [map_sub σ, negVariable_expand_two, map_weightValue σ, hσu, map_sub ψ,
      seriesValue_expand_two, hP] at h3
    obtain ⟨c, hc⟩ := dvd_sub h2 h3
    refine ⟨c, ?_⟩
    rw [smul_eq_mul, ← hc]
    ring
  -- the twist value
  set L := D.twistDenominator (v ^ 2) ε *
    ((Fintype.card D.weightLattice.weylGroup : HabiroRing ℤ) * J)
  have hψL : ψ L = (Fintype.card D.weightLattice.weylGroup : PowerSeries ℂ) *
      D.twistDenominator (rootParameter ℂ) ε * z := by
    rw [map_mul, map_mul, map_natCast, h.map_twistDenominator ψ ε, hsq, hJ]
    ring
  have hL := forall_eventually_dvd_sub_gaussValue (D := D) two_pos hu ε he hne hg (z := L) fun M ↦
    (hz M).mono fun n hn ↦ by
      rwa [hψL, h.map_gaussValue_denominatorSquare ψ ε, hsq]
  have hσL : σ L = L := hinj <| sub_eq_zero.1 <| series_eq_zero _ fun M ↦ by
    obtain ⟨n, h1, h2, h3, h4⟩ := ((hL M).and ((hz M).and ((hF M).and (hF' M)))).exists
    have e1 := (hX M).trans (map_dvd ψ (hσsym M ▸ map_dvd σ h1))
    rw [map_sub σ, h.map_gaussValue_denominatorSquare σ ε, hσu, map_sub ψ,
      h.map_gaussValue_denominatorSquare ψ ε, hsq] at e1
    rw [hFF] at h4
    have e2 := X_pow_dvd_gaussValue (D := D) ε (f := D.denominatorSquare *
      (mapRingHom (I →₀ ℤ) ψ (g n) - mapRingHom (I →₀ ℤ) ψ (g' n))) (M := M) (by
        rw [map_mul, map_sub]
        refine Dvd.dvd.mul_left ?_ _
        simpa only [sub_sub_sub_cancel_left] using dvd_sub h4 h3)
    rw [mul_sub, map_sub] at e2
    rw [← hψL] at h2
    obtain ⟨c, hc⟩ := dvd_sub (dvd_sub e1 h2) e2
    refine ⟨c, ?_⟩
    rw [smul_eq_mul, ← hc]
    ring
  have hδ : D.twistDenominator (v ^ 2) ε ≠ 0 := fun h0 ↦ by
    have h1 := congrArg ψ h0
    rw [h.map_twistDenominator, hsq, map_zero, twistDenominator,
      finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots, Finset.prod_eq_zero_iff] at h1
    obtain ⟨β, hβ, h1⟩ := h1
    rw [rootParameter_zpow_eq_parameterHom, sub_eq_zero] at h1
    refine parameterHom_T_ne_one (mul_ne_zero two_ne_zero (mul_ne_zero ?_ ?_)) h1
    · simp
    · exact (weightPairing_weylVector_pos (h.finite_positiveRoots.mem_toFinset.1 hβ)).ne'
  have hcard : (Fintype.card D.weightLattice.weylGroup : HabiroRing ℤ) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun c ↦ PowerSeries.constantCoeff (ψ c)) h0
    simp [Fintype.card_ne_zero] at h1
  rw [map_mul, map_mul, map_natCast, h.map_twistDenominator σ ε, hσu] at hσL
  obtain ⟨J', hJ'⟩ := mem_range_expand_two_of_negVariable_eq
    (mul_left_cancel₀ hcard (mul_left_cancel₀ hδ hσL))
  exact ⟨J', by rw [← seriesValue_expand_two, hJ', hJ]⟩

end Canon.CartanDatum

end
