import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistValueAtRoot

/-!
# One slot of the induction on the components

A central element of the core is given by the series `F` of its Cartan part, invariant under the
Weyl group as a function of `λ + ρ`, and by approximants of it over the Habiro ring of the
variable `v`. Its twist value at a root of unity is then the combination given by a strong Kirby
colour of its quantum traces on the modules of the colour, a trace being the value of `F` at the
highest weight times the quantum dimension.

## Main statements

* `Canon.CartanDatum.cartanEval_mem_range_seriesValue`: the values of `F` at the weights.
* `Canon.CartanDatum.IsFiniteType.eval_twistValue_eq_traceSum`
-/

noncomputable section

open AddMonoidAlgebra Filter
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.CartanDatum

open FormalQuantumGroup HabiroRing

variable {I : Type*} [Fintype I] {D : CartanDatum I} {v : (HabiroRing ℤ)ˣ}

/-- The values of approximants of the series `F` approximate those of `F`. -/
theorem forall_eventually_dvd_cartanEval_sub_weightValue {g : ℕ → AddMonoidAlgebra
      (PowerSeries ℂ) (I →₀ ℤ)} {F : PowerSeries (MvPolynomial I ℂ)}
    (hF : ∀ M, ∀ᶠ n in atTop,
      (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣ F - D.cartanSeries ℂ (g n))
    (y : I → ℤ) (M : ℕ) :
    ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      cartanEval (fun j ↦ ((D.d j * (y - D.weylVector) j : ℤ) : ℂ)) F -
        D.weightValue (rootParameter ℂ) y (g n) :=
  (hF M).mono fun n hn ↦ by
    obtain ⟨G, hG⟩ := hn
    rw [eq_add_of_sub_eq hG, map_add, map_mul, map_pow, cartanEval_cartanSeries, sub_add_cancel,
      add_sub_cancel_right, cartanEval]
    refine dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ?_ M) _
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, HAdic.coeff_extend]
    simp

/-- The values of a series with approximants over the Habiro ring in `v` are series of elements
of that ring. -/
theorem cartanEval_mem_range_seriesValue (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ)
    {g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ)}
    (hg : ∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M)
    {F : PowerSeries (MvPolynomial I ℂ)}
    (hF : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣
      F - D.cartanSeries ℂ
        (mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    (y : I → ℤ) :
    cartanEval (fun j ↦ ((D.d j * (y - D.weylVector) j : ℤ) : ℂ)) F ∈
      (seriesValue (constantCoeff_parameterHom_T 1)).range := by
  set ψ := seriesValue (constantCoeff_parameterHom_T 1)
  have hu : ((v ^ 2 : (HabiroRing ℤ)ˣ) : HabiroRing ℤ) = HabiroRing.q ℤ ^ 2 := by
    rw [Units.val_pow_eq_pow_val, hv]
  obtain ⟨P, hP⟩ := exists_forall_eventually_dvd_sub (d := 2) two_pos
    (a := fun n ↦ D.weightValue (v ^ 2) y (g n)) fun N ↦ (hg (2 * N)).mono fun n hn ↦ by
      rw [← map_sub]
      refine dvd_trans ?_ (qPochhammer_dvd_weightValue_of_mem (v ^ 2) y (2 * N) hn)
      rw [hu, show (2 * N + 1) / 2 = N by omega]
      exact qPochhammer_dvd_qPochhammer_pow _ 2 N
  refine ⟨P, PowerSeries.ext fun j ↦ ?_⟩
  obtain ⟨n, h1, h2⟩ := ((hP (j + 1)).and
    (forall_eventually_dvd_cartanEval_sub_weightValue hF y (j + 1))).exists
  have hX : (PowerSeries.X : PowerSeries ℂ) ^ (j + 1) ∣
      ψ (qPochhammer (HabiroRing.q ℤ ^ 2) (j + 1)) := by
    rw [map_qPochhammer, qPochhammer, Finset.pow_eq_prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ PowerSeries.X_dvd_iff.2 (by
      simp [ψ, seriesValue_q, constantCoeff_parameterHom_T])
  have h' := dvd_sub (hX.trans (map_dvd ψ h1)) h2
  rw [map_sub, map_weightValue, map_seriesValue_sq hv, sub_sub_sub_cancel_right] at h'
  simpa [sub_eq_zero] using PowerSeries.X_pow_dvd_iff.1 h' j j.lt_succ_self

/-- **One slot**: the value at a root of unity of the twist value of a central element is the sum
over the colour of the values of its quantum traces. -/
theorem IsFiniteType.eval_twistValue_eq_traceSum (h : D.IsFiniteType)
    [Fintype D.weightLattice.weylGroup] (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ) (ε : ℤˣ)
    {F : PowerSeries (MvPolynomial I ℂ)}
    (hW : ∀ w ∈ D.weightLattice.weylGroup, ∀ y : I → ℤ,
      cartanEval (fun j ↦ ((D.d j * (w y - D.weylVector) j : ℤ) : ℂ)) F =
        cartanEval (fun j ↦ ((D.d j * (y - D.weylVector) j : ℤ) : ℂ)) F)
    {g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ)}
    (hg : ∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M)
    (hF : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣
      F - D.cartanSeries ℂ
        (mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    {z : PowerSeries ℂ}
    (hz : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      (Fintype.card D.weightLattice.weylGroup : PowerSeries ℂ) *
          D.twistDenominator (rootParameter ℂ) ε * z -
        D.gaussValue (rootParameter ℂ) ε (D.denominatorSquare *
          mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    {J : HabiroRing ℤ} (hJ : seriesValue (constantCoeff_parameterHom_T 1) J = z)
    {ζ : ℂ} (hζ : IsOfFinOrder ζ) (s : Finset (I → ℕ)) (coef : (I → ℕ) → ℂ) (u : ℂ)
    (dim γ : (I → ℕ) → HabiroRing ℤ)
    (hslide : ∀ l : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom l) →
      u * ((((Units.map ((eval ζ hζ : HabiroRing ℤ →+* ℂ) : HabiroRing ℤ →* ℂ) v ^ 2) ^
            (-(ε : ℤ) * D.twistExponentOfRoot l) : ℂˣ) : ℂ) *
          D.weightValue (Units.map ((eval ζ hζ : HabiroRing ℤ →+* ℂ) : HabiroRing ℤ →* ℂ) v ^ 2)
            D.weylVector (D.rootCharacter ℂ l)) =
        ∑ m ∈ s, coef m * eval ζ hζ (dim m) *
          D.weightValue (Units.map ((eval ζ hζ : HabiroRing ℤ →+* ℂ) : HabiroRing ℤ →* ℂ) v ^ 2)
            ((fun j ↦ (m j : ℤ)) + D.weylVector) (D.rootCharacter ℂ l))
    (hγ : ∀ m ∈ s, seriesValue (constantCoeff_parameterHom_T 1) (γ m) =
      cartanEval (fun j ↦ ((D.d j * (m j : ℤ) : ℤ) : ℂ)) F *
        seriesValue (constantCoeff_parameterHom_T 1) (dim m)) :
    u * eval ζ hζ J = ∑ m ∈ s, coef m * eval ζ hζ (γ m) := by
  set ψ := seriesValue (constantCoeff_parameterHom_T 1)
  have hne := parameterHom_T_ne_one (one_ne_zero (α := ℤ))
  have hinj : Function.Injective ψ := seriesValue_injective _ hne
  have hu : ((v ^ 2 : (HabiroRing ℤ)ˣ) : HabiroRing ℤ) = HabiroRing.q ℤ ^ 2 := by
    rw [Units.val_pow_eq_pow_val, hv]
  have hsq : Units.map (ψ : HabiroRing ℤ →* PowerSeries ℂ) (v ^ 2) = rootParameter ℂ :=
    map_seriesValue_sq hv
  set Φ : (I → ℤ) → PowerSeries ℂ := fun y ↦
    cartanEval (fun j ↦ ((D.d j * (y - D.weylVector) j : ℤ) : ℂ)) F
  have hΦ : ∀ (y : I → ℤ) M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      Φ y - D.weightValue (rootParameter ℂ) y (mapRingHom (I →₀ ℤ) ψ (g n)) :=
    forall_eventually_dvd_cartanEval_sub_weightValue hF
  -- the values of `F` are series of elements of the Habiro ring
  choose P hPΦ using fun y : I → ℤ ↦
    RingHom.mem_range.1 (cartanEval_mem_range_seriesValue hv hg hF y)
  have hkey := h.eval_twistValue_eq_colourSum hv ε hg hΦ hW hz hJ hζ s
    (fun m ↦ coef m * eval ζ hζ (dim m)) (fun m ↦ (fun j ↦ (m j : ℤ)) + D.weylVector) u hslide
    (P := fun m ↦ P ((fun j ↦ (m j : ℤ)) + D.weylVector)) fun m _ ↦ hPΦ _
  rw [hkey]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have e : γ m = P ((fun j ↦ (m j : ℤ)) + D.weylVector) * dim m := hinj (by
    rw [map_mul, hPΦ, hγ m hm]
    simp)
  rw [e, map_mul]
  ring

end Canon.CartanDatum

end
