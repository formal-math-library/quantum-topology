import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistColourAgreement
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistContinuity

/-!
# Approximants of weight functions at a root of unity

An element of the completed Cartan Laurent ring is a limit of elements of `R[Y]` modulo the
products over the simple roots, and the twist value is the limit of the Gauss functional there.
At a value `ev` of the scalars with `q ^ r = 1`, a late approximant has the values at the weights
and, up to `δ_ε` times something that vanishes, the twist value, also where `δ_ε` vanishes.

## Main statements

* `Canon.CartanDatum.IsFiniteType.exists_forall_map_eq_of_approximant`
* `Canon.CartanDatum.IsFiniteType.weightValueAtRoot_scalarTransport`
* `Canon.CartanDatum.map_weightValue_eq_zero_of_mem_rootPochhammerIdeal`
* `Canon.CartanDatum.exists_forall_map_weightValue_eq`: the values of the approximants stabilise.
* `Canon.CartanDatum.forall_eventually_dvd_sub_gaussValue`: their Gauss values converge in the
  Habiro ring, to the element with that value at a series.
-/

noncomputable section

open AddMonoidAlgebra

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I} {R k : Type*} [CommRing R] [Field k] {q : Rˣ}
  {ev : R →+* k}

/-- At a root the value at a weight kills the deep ideals. -/
theorem map_weightValue_eq_zero_of_mem_rootPochhammerIdeal {r M : ℕ} (hr : 0 < r)
    (hq : ev (q : R) ^ r = 1) (hM : r ≤ M) (x : I → ℤ) {f : AddMonoidAlgebra R (I →₀ ℤ)}
    (hf : f ∈ D.rootPochhammerIdeal q M) : ev (D.weightValue q x f) = 0 := by
  suffices D.rootPochhammerIdeal q M ≤
      RingHom.ker (ev.comp (D.weightValue q x).toRingHom) from this hf
  rw [rootPochhammerIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have h := weightValue_eq_zero_of_mem_rootPochhammerIdeal (q := Units.map (ev : R →* k) q) hr
    (Units.ext (by simpa using hq)) hM x
    (Ideal.subset_span ⟨i, rfl⟩ :
      rootPochhammer (Units.map (ev : R →* k) q ^ D.d i) (Finsupp.single i 1) M ∈
      D.rootPochhammerIdeal (Units.map (ev : R →* k) q) M)
  rw [weightValue_rootPochhammer] at h
  simpa [weightValue_rootPochhammer, map_prod, ← map_zpow, ← map_pow] using h

/-- The values of approximants at the weights stabilise at a root. -/
theorem exists_forall_map_weightValue_eq {r : ℕ} (hr : 0 < r) (hq : ev (q : R) ^ r = 1)
    {g : ℕ → AddMonoidAlgebra R (I →₀ ℤ)}
    (hg : ∀ M, ∀ᶠ n in Filter.atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal q M) :
    ∃ n, ∀ m, n ≤ m → ∀ x, ev (D.weightValue q x (g m)) = ev (D.weightValue q x (g n)) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hg r)
  refine ⟨n, fun m hm x ↦ ?_⟩
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h0 := map_weightValue_eq_zero_of_mem_rootPochhammerIdeal hr hq le_rfl x (hn m hm)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, ih]

open Filter HabiroRing in
/-- The Gauss values of approximants converge in the Habiro ring, whose variable is a root of the
parameter `u`, to the element that has this limit as value at a series. -/
theorem forall_eventually_dvd_sub_gaussValue {u : (HabiroRing ℤ)ˣ} {d : ℕ} (hd : 0 < d)
    (hu : (u : HabiroRing ℤ) = HabiroRing.q ℤ ^ d) (ε : ℤˣ) {e : PowerSeries ℂ}
    (he : PowerSeries.constantCoeff e = 1) (hne : e ≠ 1)
    {g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ)}
    (hg : ∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal u M) {z : HabiroRing ℤ}
    (hz : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      seriesValue he z - seriesValue he (D.gaussValue u ε (D.denominatorSquare * g n))) :
    ∀ M, ∀ᶠ n in atTop, qPochhammer (u : HabiroRing ℤ) M ∣
      z - D.gaussValue u ε (D.denominatorSquare * g n) := by
  rw [hu]
  refine forall_eventually_dvd_sub_of_seriesValue he hne hd (fun N ↦ ?_) hz
  refine (hg (2 * N)).mono fun n hn ↦ ?_
  rw [← map_sub, ← mul_sub]
  refine dvd_trans ?_ (qPochhammer_dvd_gaussValue_of_mem u ε (2 * N)
    (Ideal.mul_mem_left _ _ hn))
  rw [hu, show (2 * N + 1) / 2 = N by omega]
  exact qPochhammer_dvd_qPochhammer_pow _ d N

/-- The Gauss value after the square of the denominator commutes with ring maps. -/
theorem IsFiniteType.map_gaussValue_denominatorSquare (h : D.IsFiniteType) {R' : Type*}
    [CommRing R'] (φ : R →+* R') (ε : ℤˣ) (f : AddMonoidAlgebra R (I →₀ ℤ)) :
    φ (D.gaussValue q ε (D.denominatorSquare * f)) =
      D.gaussValue (Units.map (φ : R →* R') q) ε
        (D.denominatorSquare * AddMonoidAlgebra.mapRingHom _ φ f) := by
  have hφ : ∀ F : AddMonoidAlgebra R (I →₀ ℤ), φ (D.gaussValue q ε F) =
      D.gaussValue (Units.map (φ : R →* R') q) ε (AddMonoidAlgebra.mapRingHom _ φ F) := fun F ↦ by
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single y c => simp [← map_zpow]
  have hΔ : AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ D.denominatorSquare = D.denominatorSquare := by
    simp [denominatorSquare, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots,
      map_prod, map_ofNat]
  rw [hφ, map_mul, hΔ]

/-- The denominator commutes with ring maps. -/
theorem IsFiniteType.map_twistDenominator (h : D.IsFiniteType) {R' : Type*} [CommRing R']
    (φ : R →+* R') (ε : ℤˣ) :
    φ (D.twistDenominator q ε) = D.twistDenominator (Units.map (φ : R →* R') q) ε := by
  simp [twistDenominator, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots, map_prod,
    ← map_zpow]

/-- An element with exponents in the root lattice. -/
lemma mem_range_of_mem_support_mapDomain {g : AddMonoidAlgebra R (I →₀ ℤ)} {μ : I → ℤ}
    (hμ : μ ∈ (mapDomain D.weightLattice.rootHom g).coeff.support) :
    μ ∈ LinearMap.range D.weightLattice.rootHom := by
  classical
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (f := D.weightLattice.rootHom) (s := g.coeff) hμ)
  exact ⟨y, rfl⟩

namespace IsFiniteType

variable (h : D.IsFiniteType)
include h

/-- The value at a weight of an element of `R[Y]`. -/
lemma weightValueAtRoot_mapDomain (v : Rˣ) (x : I → ℤ) (g : AddMonoidAlgebra R (I →₀ ℤ)) :
    D.weightValueAtRoot ev v x (mapDomain D.weightLattice.rootHom g) =
      ev (D.weightValue (v ^ 2) x g) := by
  rw [weightValueAtRoot_apply, h.rootRestrict_mapDomain]

/-- The Weyl group moves the weights. -/
theorem weightValueAtRoot_scalarTransport (v : Rˣ) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) (x : I → ℤ) (g : AddMonoidAlgebra R (I →₀ ℤ)) :
    D.weightValueAtRoot ev v (w x)
        (scalarTransport R w (mapDomain D.weightLattice.rootHom g)) =
      ev (D.weightValue (v ^ 2) x g) := by
  obtain ⟨c, -, hroot, hpair⟩ := D.exists_pairing_companion hw
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [mapDomain_add, map_add, ha, hb]
  | single y s =>
    rw [mapDomain_single, scalarTransport_single, hroot, ← mapDomain_single,
      h.weightValueAtRoot_mapDomain, weightValue_single, weightValue_single, hpair]

/-- A late approximant `g` of the twist value: when `δ_ε z` agrees with the Gauss functional at
`g` modulo `(q; q)_M` and that value is `δ_ε t`, then `z` and `t` have one value at the root. -/
theorem exists_forall_map_eq_of_approximant (q : Rˣ) (ε : ℤˣ) (ev : R →+* k)
    (hδ : IsLeftRegular (D.twistDenominator q ε)) {r : ℕ} (hr : 0 < r)
    (hq : ev (q : R) ^ r = 1) :
    ∃ M₀, ∀ M, M₀ ≤ M → ∀ (z t : R) (g : AddMonoidAlgebra R (I →₀ ℤ)),
      qPochhammer (q : R) M ∣
          D.twistDenominator q ε * z - D.gaussValue q ε (D.denominatorSquare * g) →
      D.twistFunctional q ε (mapDomain D.weightLattice.rootHom g) =
          D.twistDenominator q ε * t →
      ev z = ev t := by
  obtain ⟨n, hn⟩ := h.exists_forall_twistDenominator_mul_dvd_qPochhammer q ε hr
  refine ⟨n, fun M hM z t g hz ht ↦ ?_⟩
  obtain ⟨c, hc⟩ := (hn M hM).trans hz
  simp only [twistFunctional, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    h.rootRestrict_mapDomain] at ht
  have hzt : z = t + (1 - (q : R) ^ r) * c := hδ (show _ * z = _ * _ by
    linear_combination hc + ht)
  simp [hzt, hq]

end IsFiniteType

end Canon.CartanDatum

end
