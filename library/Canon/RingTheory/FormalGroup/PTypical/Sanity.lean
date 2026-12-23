import Canon.RingTheory.FormalGroup.PTypical
import Mathlib.Tactic.LinearCombination

noncomputable section

open Finset

namespace FormalGroup.PTypicalSanity

open FormalGroup

section Helpers

private theorem coeff_succ_fes {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → K) (g : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.functionalEquationSeries σ q hq s g) =
      algebraMap A K (PowerSeries.coeff (n + 1) g) + ∑ i ∈ range (n + 1),
        if q ^ (i + 1) ∣ n + 1 then s i.succPNat * (σ ^ (i + 1))
          (PowerSeries.coeff ((n + 1) / q ^ (i + 1))
            (PowerSeries.functionalEquationSeries σ q hq s g)) else 0 := by
  simp only [PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk,
    PowerSeries.functionalEquationSeries.go]

private theorem map_fes {A A' K K' : Type*} [CommRing A] [CommRing A'] [CommRing K] [CommRing K']
    [Algebra A K] [Algebra A' K'] (ψ : K →+* K') {q : ℕ} (hq : 1 < q) {σ : K →+* K}
    {σ' : K' →+* K'} {s : ℕ+ → K} {s' : ℕ+ → K'} {g : PowerSeries A} {g' : PowerSeries A'}
    (hσ : ∀ x, ψ (σ x) = σ' (ψ x)) (hs : ∀ i, ψ (s i) = s' i)
    (hg : ∀ n, ψ (algebraMap A K (PowerSeries.coeff (n + 1) g)) =
      algebraMap A' K' (PowerSeries.coeff (n + 1) g')) :
    PowerSeries.map ψ (PowerSeries.functionalEquationSeries σ q hq s g) =
      PowerSeries.functionalEquationSeries σ' q hq s' g' := by
  have hσk : ∀ k x, ψ ((σ ^ k) x) = (σ' ^ k) (ψ x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change ψ (σ ((σ ^ k) x)) = σ' ((σ' ^ k) (ψ x))
      rw [hσ, ih]
  ext n
  rw [PowerSeries.coeff_map]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [PowerSeries.functionalEquationSeries, PowerSeries.functionalEquationSeries.go]
    · rw [coeff_succ_fes, coeff_succ_fes, map_add, map_sum, hg]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [map_mul, hs, hσk, ih _ (Nat.div_lt_self n.succ_pos (one_lt_pow₀ hq i.succ_ne_zero))]
      · exact map_zero ψ

private theorem fes_zero {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (σ : K →+* K)
    (q : ℕ) (hq : 1 < q) (g : PowerSeries A) (hg : g.constantCoeff = 0) :
    PowerSeries.functionalEquationSeries σ q hq 0 g = PowerSeries.map (algebraMap A K) g := by
  ext n
  rw [PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  cases n with
  | zero => simp [PowerSeries.functionalEquationSeries.go, hg]
  | succ n => simp [PowerSeries.functionalEquationSeries.go]

private theorem fgl_ext {R : Type*} [CommRing R] {F G : FGL R}
    (h : F.toFormalGroup.toPowerSeries = G.toFormalGroup.toPowerSeries) : F = G := by
  rcases F with ⟨⟨f, _, _, _, _⟩, _⟩
  rcases G with ⟨⟨g, _, _, _, _⟩, _⟩
  dsimp only at h
  subst h
  rfl

private theorem val_add_of_eq_add {R : Type*} [CommRing R] (G : FormalGroup R)
    (hG : G.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1) (x y : G.Point Unit) :
    (x + y).val = x.val + y.val := by
  have h : MvPowerSeries.HasSubst ![x.val, y.val] :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
      fin_cases i
      exacts [x.prop, y.prop]
  rw [FormalGroup.add_apply, hG, MvPowerSeries.subst_add h, MvPowerSeries.subst_X h,
    MvPowerSeries.subst_X h]
  rfl

private theorem val_add_of_eq_mul {R : Type*} [CommRing R] (G : FormalGroup R)
    (hG : G.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      MvPowerSeries.X 0 * MvPowerSeries.X 1) (x y : G.Point Unit) :
    (x + y).val = x.val + y.val + x.val * y.val := by
  have h : MvPowerSeries.HasSubst ![x.val, y.val] :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
      fin_cases i
      exacts [x.prop, y.prop]
  rw [FormalGroup.add_apply, hG, MvPowerSeries.subst_add h, MvPowerSeries.subst_add h,
    MvPowerSeries.subst_mul h, MvPowerSeries.subst_X h, MvPowerSeries.subst_X h]
  rfl

private theorem val_sum_of_eq_add {R : Type*} [CommRing R] (G : FormalGroup R) [G.IsComm]
    (hG : G.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1) (m : ℕ)
    (f : ℕ → G.Point Unit) : (∑ i ∈ range m, f i).val = ∑ i ∈ range m, (f i).val := by
  induction m with
  | zero => rw [Finset.sum_range_zero, Finset.sum_range_zero]; rfl
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, val_add_of_eq_add G hG, ih]

private theorem sum_root_pow {A : Type*} [CommRing A] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∑ i ∈ range ℓ, AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ i = 0 := by
  have h : Polynomial.aeval (AdjoinRoot.root (Polynomial.cyclotomic ℓ A))
      (∑ i ∈ range ℓ, (Polynomial.X : Polynomial A) ^ i) = 0 := by
    rw [← Polynomial.cyclotomic_prime A ℓ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa [map_sum] using h

private theorem eq_zero_of_dite {B : Type*} [CommRing B] (N S : PowerSeries B)
    {d : Decidable (IsUnit (PowerSeries.coeff 1 N))} (hN : N.constantCoeff = 0)
    (hS : S.constantCoeff = 0)
    (h0 : (if h : IsUnit (PowerSeries.coeff 1 N) then
      (PowerSeries.substInvOfIsUnit N h).subst S else S) = 0) : S = 0 := by
  split_ifs at h0 with h
  · have hI := PowerSeries.HasSubst.substInvOfIsUnit N h
    have hS' := PowerSeries.HasSubst.of_constantCoeff_zero' hS
    have e : PowerSeries.subst (PowerSeries.subst S (PowerSeries.substInvOfIsUnit N h)) N =
        PowerSeries.subst (0 : PowerSeries B) N := by rw [h0]
    rwa [← PowerSeries.subst_comp_subst_apply hI hS',
      PowerSeries.subst_substInvOfIsUnit_right N hN h, PowerSeries.subst_X hS',
      PowerSeries.subst_zero_of_constantCoeff_zero hN] at e
  · exact h0

/-- `V ↦ 0` carries `f_V` to `X`. -/
private theorem map_constantCoeff_hazewinkelLogV (p : ℕ) [Fact p.Prime] :
    PowerSeries.map MvPolynomial.constantCoeff (hazewinkelLogV p) = PowerSeries.X := by
  have hp := (Fact.out : p.Prime)
  have hc : (MvPolynomial.constantCoeff : MvPolynomial ℕ+ ℚ →+* ℚ).comp
      (MvPolynomial.expand p).toRingHom = MvPolynomial.constantCoeff :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp [hp.ne_zero])
  rw [hazewinkelLogV]
  refine (map_fes _ _ (σ' := RingHom.id ℚ) (s' := 0) (g' := (PowerSeries.X : PowerSeries ℤ))
    ?_ ?_ ?_).trans ?_
  · exact fun x ↦ RingHom.congr_fun hc x
  · intro i; simp
  · intro n; simp
  · rw [fes_zero _ _ _ _ (by simp)]; simp

/-- `V ↦ 0`, `T ↦ 0` carries `f_{V,T}` to `X`. -/
private theorem map_constantCoeff_hazewinkelLogVT (p : ℕ) [Fact p.Prime] :
    PowerSeries.map MvPolynomial.constantCoeff (hazewinkelLogVT p) = PowerSeries.X := by
  have hp := (Fact.out : p.Prime)
  have hc : (MvPolynomial.constantCoeff : MvPolynomial (ℕ+ ⊕ ℕ+) ℚ →+* ℚ).comp
      (MvPolynomial.expand p).toRingHom = MvPolynomial.constantCoeff :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp [hp.ne_zero])
  rw [hazewinkelLogVT]
  refine (map_fes _ _ (σ' := RingHom.id ℚ) (s' := 0) (g' := (PowerSeries.X : PowerSeries ℤ))
    ?_ ?_ ?_).trans ?_
  · exact fun x ↦ RingHom.congr_fun hc x
  · intro i; simp
  · intro n; simp [PowerSeries.coeff_X, apply_ite]
  · rw [fes_zero _ _ _ _ (by simp)]; simp

/-- A law over `ℤ[σ]` whose image over `ℚ[σ]` has a logarithm specialising to `X` at `0`
specialises to `𝔾ₐ`. -/
private theorem baseChange_constantCoeff_eq {σ : Type*} (L : PowerSeries (MvPolynomial σ ℚ))
    (hL : PowerSeries.map MvPolynomial.constantCoeff L = PowerSeries.X)
    (F : FGL (MvPolynomial σ ℤ))
    (hF : L.subst (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      L.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        L.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    (FGL.baseChange MvPolynomial.constantCoeff).obj F = ⟨𝔾ₐ⟩ := by
  apply fgl_ext
  let ι : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  let c : MvPolynomial σ ℚ →+* ℚ := MvPolynomial.constantCoeff
  have hc : c.comp ι = (Int.castRingHom ℚ).comp MvPolynomial.constantCoeff :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp [c, ι]) (fun i ↦ by simp [c, ι])
  have h0 : MvPowerSeries.constantCoeff (MvPowerSeries.map c
      (F.toFormalGroup.map ι).toPowerSeries) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, (F.toFormalGroup.map ι).zero_constantCoeff, map_zero]
  have h1 := congrArg (MvPowerSeries.map c) hF
  rw [map_add, PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero
      (F.toFormalGroup.map ι).zero_constantCoeff),
    PowerSeries.map_subst (PowerSeries.HasSubst.X 0),
    PowerSeries.map_subst (PowerSeries.HasSubst.X 1),
    hL, MvPowerSeries.map_X, MvPowerSeries.map_X, PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 1),
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero h0),
    FormalGroup.map_toPowerSeries, MvPowerSeries.map_map, hc, ← MvPowerSeries.map_map] at h1
  change MvPowerSeries.map MvPolynomial.constantCoeff F.toFormalGroup.toPowerSeries =
    MvPowerSeries.X 0 + MvPowerSeries.X 1
  ext n
  have h2 := congrArg (MvPowerSeries.coeff n) h1
  rw [MvPowerSeries.coeff_map, eq_intCast] at h2
  apply Int.cast_injective (α := ℚ)
  rw [h2, show (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) =
    MvPowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.X 0 + MvPowerSeries.X 1) by
      simp [MvPowerSeries.map_X], MvPowerSeries.coeff_map, eq_intCast]

/-- The point `c x` of `F` base-changed to `A[ζ] = A[t]/(Φₙ(t))`. -/
private def pt {A : Type*} [CommRing A] (F : FGL A) (n : ℕ)
    (c : AdjoinRoot (Polynomial.cyclotomic n A)) :
    ((FGL.baseChange (algebraMap A (AdjoinRoot (Polynomial.cyclotomic n A)))).obj
      F).toFormalGroup.Point Unit :=
  ⟨PowerSeries.C c * PowerSeries.X, PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)⟩

private theorem pt_val {A : Type*} [CommRing A] (F : FGL A) (n : ℕ)
    (c : AdjoinRoot (Polynomial.cyclotomic n A)) :
    (pt F n c).val = PowerSeries.C c * PowerSeries.X := rfl

open scoped Classical in
private theorem typicalSeries_eq {A : Type*} [CommRing A] (F : FGL A) (n : ℕ) :
    F.typicalSeries n = if h : IsUnit (PowerSeries.coeff 1 (n • pt F n 1).val) then
      (PowerSeries.substInvOfIsUnit (n • pt F n 1).val h).subst
        (∑ i ∈ range n, pt F n (AdjoinRoot.root _ ^ i)).val
    else (∑ i ∈ range n, pt F n (AdjoinRoot.root _ ^ i)).val := rfl

/-- The specialisation `V ↦ 0`, `T₁ ↦ 1`, `Tᵢ ↦ 0` (`i ≥ 2`) of `ℚ[V;T]`. -/
def evalT1 : MvPolynomial (ℕ+ ⊕ ℕ+) ℚ →+* ℚ :=
  (MvPolynomial.aeval (Sum.elim 0 (Pi.single 1 1) : ℕ+ ⊕ ℕ+ → ℚ)).toRingHom

/-- The coefficient of `XY` in `G²` for `G` without constant term. -/
private theorem coeff_XY_sq {K : Type*} [CommRing K] (G : MvPowerSeries (Fin 2) K)
    (hG : G.constantCoeff = 0) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (G ^ 2) =
      2 * MvPowerSeries.coeff (Finsupp.single 0 1) G *
        MvPowerSeries.coeff (Finsupp.single 1 1) G := by
  have hxy : (Finsupp.single 0 1, Finsupp.single 1 1) ≠
      ((Finsupp.single 1 1, Finsupp.single 0 1) : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) := by
    intro h
    simpa using congrArg (fun q ↦ q.1 0) h
  rw [pow_two, MvPowerSeries.coeff_mul, ← Finset.sum_subset (s₁ :=
    {(Finsupp.single 0 1, Finsupp.single 1 1), (Finsupp.single 1 1, Finsupp.single 0 1)})]
  · rw [Finset.sum_pair hxy]
    ring
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [Finset.mem_antidiagonal, add_comm]
  · rintro ⟨a, b⟩ hq hnot
    rw [Finset.mem_antidiagonal] at hq
    have h0 : a 0 + b 0 = 1 := by simpa using congrArg (· 0) hq
    have h1 : a 1 + b 1 = 1 := by simpa using congrArg (· 1) hq
    have hc : MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ) G = 0 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hG]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show a 0 ≤ 1 by omega) with h00 | h00 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show a 1 ≤ 1 by omega) with h01 | h01
    · have : a = 0 := by ext i; fin_cases i <;> simp [h00, h01]
      simp [this, hc]
    · exfalso
      refine hnot ?_
      have ha : a = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h00, h01]
      have hb : b = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp <;> omega
      simp [ha, hb]
    · exfalso
      refine hnot ?_
      have ha : a = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h00, h01]
      have hb : b = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp <;> omega
      simp [ha, hb]
    · have : b = 0 := by ext i; fin_cases i <;> simp <;> omega
      simp [this, hc]

/-- Only `L`'s coefficients of `X` and `X²` reach the `XY` coefficient of `L(G)`. -/
private theorem coeff_XY_subst {K : Type*} [CommRing K] (L : PowerSeries K)
    (G : MvPowerSeries (Fin 2) K) (hG : G.constantCoeff = 0) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (L.subst G) =
      PowerSeries.coeff 1 L * MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) G +
        PowerSeries.coeff 2 L *
          MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (G ^ 2) := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset (s := {1, 2})]
  · simp [smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hne
    apply hd
    rcases Nat.lt_or_ge d 3 with h | h
    · obtain rfl : d = 0 := by omega
      have : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ 0 := by
        intro h0
        simpa using congrArg (· 0) h0
      simp [MvPowerSeries.coeff_one, this]
    · rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
      refine lt_of_lt_of_le ?_ (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hG)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
      exact_mod_cast (by omega : 1 + 1 < d)

/-- If `L` has linear coefficient `1` and `L(G(X, Y)) = L(X) + L(Y)` for a law `G`, then the
coefficient of `XY` in `G` is `-2 l₂`. -/
private theorem coeff_XY_of_log {K : Type*} [CommRing K] (L : PowerSeries K)
    (hL : PowerSeries.coeff 1 L = 1) (G : FormalGroup K)
    (h : L.subst G.toPowerSeries = L.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) +
      L.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) G.toPowerSeries =
      -2 * PowerSeries.coeff 2 L := by
  have e := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h
  rw [map_add, coeff_XY_subst _ _ G.zero_constantCoeff,
    coeff_XY_subst _ _ (MvPowerSeries.constantCoeff_X 0),
    coeff_XY_subst _ _ (MvPowerSeries.constantCoeff_X 1), coeff_XY_sq _ G.zero_constantCoeff,
    coeff_XY_sq _ (MvPowerSeries.constantCoeff_X 0),
    coeff_XY_sq _ (MvPowerSeries.constantCoeff_X 1), G.lin_coeff_X, G.lin_coeff_Y, hL] at e
  have h01 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h0
    simpa using congrArg (· 0) h0
  have hx : ∀ i : Fin 2, (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠
      Finsupp.single i 1 := by
    intro i h0
    fin_cases i
    · simpa using congrArg (· 1) h0
    · simpa using congrArg (· 0) h0
  simp [MvPowerSeries.coeff_X, hx, h01, h01.symm] at e
  linear_combination e

/-- The image over `ℚ[σ]` of the `XY` coefficient of an integral law with logarithm `L`. -/
private theorem map_coeff_XY {σ : Type*} (L : PowerSeries (MvPolynomial σ ℚ))
    (hL : PowerSeries.coeff 1 L = 1) (F : FGL (MvPolynomial σ ℤ))
    (hF : L.subst (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      L.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        L.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    MvPolynomial.map (Int.castRingHom ℚ)
        (MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
          F.toFormalGroup.toPowerSeries) = -2 * PowerSeries.coeff 2 L := by
  rw [← coeff_XY_of_log L hL _ hF, FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map]

/-- `f_V` has linear coefficient `1`. -/
private theorem coeff_one_hazewinkelLogV (p : ℕ) [Fact p.Prime] :
    PowerSeries.coeff 1 (hazewinkelLogV p) = 1 := by
  have hp := (Fact.out : p.Prime)
  simp [hazewinkelLogV, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, hp.ne_one, PowerSeries.coeff_X]

/-- `f_{V,T}` has linear coefficient `1`. -/
private theorem coeff_one_hazewinkelLogVT (p : ℕ) [Fact p.Prime] :
    PowerSeries.coeff 1 (hazewinkelLogVT p) = 1 := by
  have hp := (Fact.out : p.Prime)
  simp [hazewinkelLogVT, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, hp.ne_one]

end Helpers

namespace CoordinateProjection

/-- `φ_n(V_m) = 1` if `m = n` and `0` otherwise (over `ℤ`). -/
theorem coordinateProjection_X (n m : ℕ+) :
    MvPolynomial.coordinateProjection ℤ n (MvPolynomial.X m) = if m = n then 1 else 0 := by
  simp [MvPolynomial.coordinateProjection, Pi.single_apply]

end CoordinateProjection

/-- `φ_n` (over `ℚ`) carries `f_V` to Hazewinkel's `f_{θ_n}(X) = X + p⁻¹ f_{θ_n}(X^{pⁿ})`, the
logarithm of `F_{p,n} = φ_n* F_V` of (3.3.12). -/
theorem map_hazewinkelLogV_coordinateProjection (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    PowerSeries.map (MvPolynomial.coordinateProjection ℚ n).toRingHom (hazewinkelLogV p) =
      hazewinkelLogTheta p n := by
  have hp := (Fact.out : p.Prime)
  have hc : (MvPolynomial.coordinateProjection ℚ n).comp (MvPolynomial.expand p) =
      MvPolynomial.coordinateProjection ℚ n := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    by_cases hi : i = n <;> simp [MvPolynomial.coordinateProjection, hi, hp.ne_zero]
  rw [hazewinkelLogV, hazewinkelLogTheta]
  exact map_fes _ _ (fun x ↦ AlgHom.congr_fun hc x)
    (fun i ↦ by by_cases hi : i = n <;> simp [MvPolynomial.coordinateProjection, hi])
    (fun m ↦ by simp)

/-- `f_V` at `p = 2`: the coefficient of `X⁴` is `V₂/2 + (V₁/2)(V₁²/2)`
(`a₂ = p⁻¹V₁ σ(a₁) + p⁻¹V₂` with `a₁ = V₁/2` and the Frobenius twist `σ(V₁) = V₁²`). -/
theorem coeff_four_hazewinkelLogV :
    PowerSeries.coeff 4 (hazewinkelLogV 2) =
      MvPolynomial.C (1 / 2) * MvPolynomial.X 2 +
        MvPolynomial.C (1 / 2) * MvPolynomial.X 1 *
          (MvPolynomial.C (1 / 2) * MvPolynomial.X 1 ^ 2) := by
  have e1 : Nat.succPNat 0 = 1 := rfl
  have e2 : Nat.succPNat 1 = 2 := rfl
  simp [hazewinkelLogV, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, e1, e2,
    MvPolynomial.expand_X, PowerSeries.coeff_X]
  all_goals ring

/-- `f_{V,T}` at `p = 2`: the coefficient of `X²` is `T₁ + V₁/2`, and of `X⁴` is
`T₂ + V₂/2 + (V₁/2)(T₁² + V₁²/2)`. -/
theorem coeff_hazewinkelLogVT :
    PowerSeries.coeff 2 (hazewinkelLogVT 2) =
        MvPolynomial.X (Sum.inr 1) + MvPolynomial.C (1 / 2) * MvPolynomial.X (Sum.inl 1) ∧
      PowerSeries.coeff 4 (hazewinkelLogVT 2) =
        MvPolynomial.X (Sum.inr 2) + MvPolynomial.C (1 / 2) * MvPolynomial.X (Sum.inl 2) +
          MvPolynomial.C (1 / 2) * MvPolynomial.X (Sum.inl 1) *
            (MvPolynomial.X (Sum.inr 1) ^ 2 +
              MvPolynomial.C (1 / 2) * MvPolynomial.X (Sum.inl 1) ^ 2) := by
  have e1 : Nat.succPNat 0 = 1 := rfl
  have e2 : Nat.succPNat 1 = 2 := rfl
  constructor
  all_goals
    simp [hazewinkelLogVT, PowerSeries.functionalEquationSeries,
      PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, e1, e2,
      MvPolynomial.expand_X]
    all_goals ring

/-- Agreement: `f_{V,T}` at `T = 0` is `f_V` (with `Vᵢ ↦ X (.inl i)`). -/
theorem map_hazewinkelLogVT_T_zero (p : ℕ) [Fact p.Prime] :
    PowerSeries.map (MvPolynomial.aeval (R := ℚ) (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl i)) 0 :
        ℕ+ ⊕ ℕ+ → MvPolynomial (ℕ+ ⊕ ℕ+) ℚ)).toRingHom (hazewinkelLogVT p) =
      PowerSeries.map (MvPolynomial.rename (R := ℚ) (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom
        (hazewinkelLogV p) := by
  have hp := (Fact.out : p.Prime)
  set τ := MvPolynomial.aeval (R := ℚ) (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl i)) 0 :
    ℕ+ ⊕ ℕ+ → MvPolynomial (ℕ+ ⊕ ℕ+) ℚ)
  have hτ : τ.comp (MvPolynomial.expand p) = (MvPolynomial.expand p).comp τ :=
    MvPolynomial.algHom_ext fun v ↦ by rcases v with i | i <;> simp [τ, hp.ne_zero]
  have hr : (MvPolynomial.rename (R := ℚ) (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).comp (MvPolynomial.expand p) =
      (MvPolynomial.expand p).comp (MvPolynomial.rename Sum.inl) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  rw [hazewinkelLogVT, hazewinkelLogV]
  refine (map_fes _ _ (σ' := (MvPolynomial.expand p).toRingHom)
    (s' := fun i ↦ MvPolynomial.C (p : ℚ)⁻¹ * MvPolynomial.X (Sum.inl i))
    (g' := (PowerSeries.X : PowerSeries ℤ)) ?_ ?_ ?_).trans (map_fes _ _ ?_ ?_ ?_).symm
  · exact fun x ↦ AlgHom.congr_fun hτ x
  · intro i; simp [τ]
  · intro n; simp [τ, PowerSeries.coeff_X, apply_ite]
  · exact fun x ↦ AlgHom.congr_fun hr x
  · intro i; simp
  · intro n; simp

/-- Once `F_V` exists, its specialisation `V ↦ 0` is the additive law `𝔾ₐ` over `ℤ`. -/
theorem baseChange_constantCoeff_hazewinkelV (p : ℕ) [Fact p.Prime]
    (h : ∃ F : FGL (MvPolynomial ℕ+ ℤ), (hazewinkelLogV p).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogV p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogV p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    (FGL.baseChange MvPolynomial.constantCoeff).obj (FGL.hazewinkelV p) = ⟨𝔾ₐ⟩ :=
  baseChange_constantCoeff_eq _ (map_constantCoeff_hazewinkelLogV p) _ (Classical.epsilon_spec h)

/-- Once `F_{V,T}` exists, its specialisation `V ↦ 0`, `T ↦ 0` is `𝔾ₐ` over `ℤ`. -/
theorem baseChange_constantCoeff_hazewinkelVT (p : ℕ) [Fact p.Prime]
    (h : ∃ F : FGL (MvPolynomial (ℕ+ ⊕ ℕ+) ℤ), (hazewinkelLogVT p).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogVT p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogVT p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    (FGL.baseChange MvPolynomial.constantCoeff).obj (FGL.hazewinkelVT p) = ⟨𝔾ₐ⟩ :=
  baseChange_constantCoeff_eq _ (map_constantCoeff_hazewinkelLogVT p) _ (Classical.epsilon_spec h)

/-- Once `F_V` exists, at `p = 2` the coefficient of `XY` in `F_V` is `-V₁`: from
`f_V = X + (V₁/2) X² + ⋯` and `f_V(F_V) = f_V(X) + f_V(Y)`. This rules out the `𝔾ₐ` fallback and
the inverted combination `f_V(f_V⁻¹(X) + f_V⁻¹(Y))` (coefficient `+V₁`). -/
theorem coeff_XY_hazewinkelV
    (h : ∃ F : FGL (MvPolynomial ℕ+ ℤ), (hazewinkelLogV 2).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogV 2).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogV 2).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (FGL.hazewinkelV 2).toFormalGroup.toPowerSeries = -MvPolynomial.X 1 := by
  have e1 : Nat.succPNat 0 = 1 := rfl
  have h2 : PowerSeries.coeff 2 (hazewinkelLogV 2) =
      MvPolynomial.C (1 / 2) * MvPolynomial.X 1 := by
    simp [hazewinkelLogV, PowerSeries.functionalEquationSeries,
      PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, e1, PowerSeries.coeff_X]
  apply MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
  have hc : (2 : MvPolynomial ℕ+ ℚ) * MvPolynomial.C (1 / 2) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]; norm_num
  rw [map_coeff_XY _ (coeff_one_hazewinkelLogV 2) (FGL.hazewinkelV 2) (Classical.epsilon_spec h),
    h2, map_neg, MvPolynomial.map_X]
  linear_combination (-MvPolynomial.X 1) * hc

/-- Once `F_{V,T}` exists, at `p = 2` the coefficient of `XY` in `F_{V,T}` is `-(2T₁ + V₁)`,
from `f_{V,T} = X + (T₁ + V₁/2) X² + ⋯`. -/
theorem coeff_XY_hazewinkelVT
    (h : ∃ F : FGL (MvPolynomial (ℕ+ ⊕ ℕ+) ℤ), (hazewinkelLogVT 2).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogVT 2).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogVT 2).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (FGL.hazewinkelVT 2).toFormalGroup.toPowerSeries =
        -(2 * MvPolynomial.X (Sum.inr 1) + MvPolynomial.X (Sum.inl 1)) := by
  have e1 : Nat.succPNat 0 = 1 := rfl
  have h2 : PowerSeries.coeff 2 (hazewinkelLogVT 2) =
      MvPolynomial.X (Sum.inr 1) + MvPolynomial.C (1 / 2) * MvPolynomial.X (Sum.inl 1) := by
    simp [hazewinkelLogVT, PowerSeries.functionalEquationSeries,
      PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, e1]
  have hc : (2 : MvPolynomial (ℕ+ ⊕ ℕ+) ℚ) * MvPolynomial.C (1 / 2) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]; norm_num
  apply MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
  rw [map_coeff_XY _ (coeff_one_hazewinkelLogVT 2) (FGL.hazewinkelVT 2)
    (Classical.epsilon_spec h), h2]
  simp only [map_neg, map_add, map_mul, MvPolynomial.map_X, map_ofNat]
  linear_combination (-MvPolynomial.X (Sum.inl 1)) * hc

/-- Once `α_{V,T}` exists: at `p = 2`, `V ↦ 0`, `T₁ ↦ 1`, `Tᵢ ↦ 0` (`i ≥ 2`) one has
`f_{V,T} ↦ X + X²` and `f_V ↦ X`, so `α ↦ X - X² + ⋯` (`α + α² = X`); the opposite direction
`f_V⁻¹(f_{V,T}(X))` would give `X + X²`. -/
theorem coeff_map_hazewinkelAlpha
    (h : ∃ a : PowerSeries (MvPolynomial (ℕ+ ⊕ ℕ+) ℤ), a.constantCoeff = 0 ∧
      (hazewinkelLogVT 2).subst (PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ)) a) =
        PowerSeries.map (MvPolynomial.rename (R := ℚ) (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom
          (hazewinkelLogV 2)) :
    PowerSeries.coeff 1 (PowerSeries.map evalT1
        (PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ)) (hazewinkelAlpha 2))) = 1 ∧
      PowerSeries.coeff 2 (PowerSeries.map evalT1
        (PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ)) (hazewinkelAlpha 2))) = -1 := by
  have hs : (hazewinkelAlpha 2).constantCoeff = 0 ∧
      (hazewinkelLogVT 2).subst (PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ))
        (hazewinkelAlpha 2)) = PowerSeries.map (MvPolynomial.rename (R := ℚ)
          (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom (hazewinkelLogV 2) := Classical.epsilon_spec h
  obtain ⟨h0, hα⟩ := hs
  set a := PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ)) (hazewinkelAlpha 2) with ha
  set b := PowerSeries.map evalT1 a with hb
  have ha0 : a.constantCoeff = 0 := by
    rw [ha, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  have hb0 : b.constantCoeff = 0 := by
    rw [hb, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ha0, map_zero]
  have hσ : ∀ x, evalT1 ((MvPolynomial.expand 2).toRingHom x) = RingHom.id ℚ (evalT1 x) := by
    have hc : evalT1.comp (MvPolynomial.expand 2).toRingHom = evalT1 :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp [evalT1]) (fun v ↦ by
        rcases v with i | i
        · simp [evalT1]
        · by_cases hi : i = 1 <;> simp [evalT1, hi])
    exact fun x ↦ RingHom.congr_fun hc x
  have hg : ∀ n, evalT1 (PowerSeries.coeff n (PowerSeries.mk fun n ↦ (if n = 1 then 1 else 0) +
      ∑ i ∈ range n, if 2 ^ (i + 1) = n then
        (MvPolynomial.X (Sum.inr i.succPNat) : MvPolynomial (ℕ+ ⊕ ℕ+) ℚ) else 0)) =
      PowerSeries.coeff n (PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) := by
    intro n
    rw [PowerSeries.coeff_mk, map_add, map_sum, map_add, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]
    congr 1
    · split_ifs <;> simp
    · rcases n with _ | n
      · simp
      rw [Finset.sum_eq_single 0]
      · have e1 : Nat.succPNat 0 = 1 := rfl
        simp only [e1]
        split_ifs <;> simp [evalT1] <;> omega
      · intro i _ hi
        have hne : i.succPNat ≠ 1 := fun h ↦ hi (by simpa using congrArg PNat.val h)
        split_ifs <;> simp [evalT1, hne]
      · simp
  have hVT : PowerSeries.map evalT1 (hazewinkelLogVT 2) = PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [hazewinkelLogVT]
    refine (map_fes evalT1 _ (σ' := RingHom.id ℚ) (s' := 0)
      (g' := (PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ)) hσ ?_ ?_).trans ?_
    · intro i; simp [evalT1]
    · intro n; simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hg (n + 1)
    · rw [fes_zero _ _ _ _ (by simp)]; simp
  have hV : PowerSeries.map evalT1 (PowerSeries.map (MvPolynomial.rename (R := ℚ)
      (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom (hazewinkelLogV 2)) = PowerSeries.X := by
    have hc : evalT1.comp (MvPolynomial.rename (R := ℚ) (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom =
        MvPolynomial.constantCoeff :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp [evalT1]) (fun i ↦ by simp [evalT1])
    rw [← RingHom.comp_apply (PowerSeries.map _) (PowerSeries.map _), ← PowerSeries.map_comp, hc,
      map_constantCoeff_hazewinkelLogV]
  have e0 := congrArg (PowerSeries.map evalT1) hα
  rw [hV, show PowerSeries.map evalT1 ((hazewinkelLogVT 2).subst a) =
    MvPowerSeries.map evalT1 ((hazewinkelLogVT 2).subst a) from rfl,
    PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ha0)] at e0
  change PowerSeries.subst b (PowerSeries.map evalT1 (hazewinkelLogVT 2)) = _ at e0
  have hbs := PowerSeries.HasSubst.of_constantCoeff_zero' hb0
  rw [hVT, ← PowerSeries.coe_substAlgHom hbs] at e0
  simp only [map_add, map_pow, PowerSeries.substAlgHom_X] at e0
  have c0 : PowerSeries.coeff 0 b = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hb0]
  have e1 := congrArg (PowerSeries.coeff 1) e0
  have e2 := congrArg (PowerSeries.coeff 2) e0
  simp [PowerSeries.coeff_mul, pow_two, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, c0, PowerSeries.coeff_X] at e1 e2
  exact ⟨e1, by linear_combination e2 - (PowerSeries.coeff 1 b + 1) * e1⟩

/-- Once `α_{V,T}` exists, its coefficient of `X` is `1` (`α(X) ≡ X` mod degree 2), for every
prime `p`: both `f_{V,T}` and `f_V` have linear coefficient `1`. -/
theorem coeff_one_hazewinkelAlpha (p : ℕ) [Fact p.Prime]
    (h : ∃ a : PowerSeries (MvPolynomial (ℕ+ ⊕ ℕ+) ℤ), a.constantCoeff = 0 ∧
      (hazewinkelLogVT p).subst (PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ)) a) =
        PowerSeries.map (MvPolynomial.rename (R := ℚ) (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom
          (hazewinkelLogV p)) :
    PowerSeries.coeff 1 (hazewinkelAlpha p) = 1 := by
  obtain ⟨h0, hα⟩ : (hazewinkelAlpha p).constantCoeff = 0 ∧
      (hazewinkelLogVT p).subst (PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ))
        (hazewinkelAlpha p)) = PowerSeries.map (MvPolynomial.rename (R := ℚ)
          (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom (hazewinkelLogV p) := Classical.epsilon_spec h
  set a := PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ)) (hazewinkelAlpha p) with ha
  have ha0 : a.constantCoeff = 0 := by
    rw [ha, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  have e := congrArg (PowerSeries.coeff 1) hα
  rw [PowerSeries.coeff_map, coeff_one_hazewinkelLogV, map_one,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ha0),
    finsum_eq_sum_of_support_subset (s := {1})] at e
  · rw [Finset.sum_singleton, coeff_one_hazewinkelLogVT, pow_one, one_smul, ha,
      PowerSeries.coeff_map] at e
    apply MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    rw [e, map_one]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hne
    apply hd
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · obtain rfl : d = 0 := by omega
      simp
    · rw [PowerSeries.coeff_of_lt_order (φ := a ^ d) 1 ?_, smul_zero]
      refine lt_of_lt_of_le ?_ (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d ha0)
      exact_mod_cast (by omega : 1 < d)

/-- The additive law `x +_F y = x + y` is `p`-typical (Goerss) for every `p`, over any
ring: `x + ζx + ⋯ + ζ^{ℓ-1}x = Φ_ℓ(ζ) x = 0`. -/
theorem isPTypical_Ga {A : Type*} [CommRing A] (p : ℕ) : FGL.IsPTypical p (⟨𝔾ₐ⟩ : FGL A) := by
  intro ℓ hℓ _
  have := Fact.mk hℓ
  have hG : ((FGL.baseChange (algebraMap A (AdjoinRoot (Polynomial.cyclotomic ℓ A)))).obj
      (⟨𝔾ₐ⟩ : FGL A)).toFormalGroup.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 := by
    change ((𝔾ₐ : FormalGroup A).map _).toPowerSeries = _
    simp [FormalGroup.map_toPowerSeries]
  have hS : (∑ i ∈ range ℓ, pt (⟨𝔾ₐ⟩ : FGL A) ℓ (AdjoinRoot.root _ ^ i)).val = 0 := by
    rw [val_sum_of_eq_add _ hG]
    simp only [pt_val]
    rw [← Finset.sum_mul, ← map_sum (PowerSeries.C (R := AdjoinRoot (Polynomial.cyclotomic ℓ A))),
      sum_root_pow, map_zero, zero_mul]
  rw [typicalSeries_eq, hS]
  split
  · exact PowerSeries.subst_zero_of_constantCoeff_zero
      (PowerSeries.constantCoeff_substInvOfIsUnit _ _)
  · rfl

/-- Non-instance: the multiplicative law `x + y + xy` over `ℚ` is not `2`-typical (Goerss):
`x +_F ζx +_F ζ²x = x³` over `ℚ(ζ₃)`, so `f₃(x) = [1/3]_F(x³) ≠ 0`. -/
theorem not_isPTypical_Gm : ¬ FGL.IsPTypical 2 (⟨𝔾ₘ⟩ : FGL ℚ) := by
  intro hP
  have h3 := hP 3 Nat.prime_three (by norm_num)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Nontrivial (AdjoinRoot (Polynomial.cyclotomic 3 ℚ)) :=
    AdjoinRoot.nontrivial (f := Polynomial.cyclotomic 3 ℚ)
      (Polynomial.degree_cyclotomic_pos 3 ℚ (by norm_num)).ne'
  have hζ := sum_root_pow (A := ℚ) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at hζ
  have hC := congrArg (PowerSeries.C (R := AdjoinRoot (Polynomial.cyclotomic 3 ℚ))) hζ
  simp only [map_add, map_one, map_pow, map_zero] at hC
  have hG : ((FGL.baseChange (algebraMap ℚ (AdjoinRoot (Polynomial.cyclotomic 3 ℚ)))).obj
      (⟨𝔾ₘ⟩ : FGL ℚ)).toFormalGroup.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    change ((𝔾ₘ : FormalGroup ℚ).map _).toPowerSeries = _
    simp [FormalGroup.map_toPowerSeries]
  have hsum : ∀ f : ℕ → ((FGL.baseChange (algebraMap ℚ
      (AdjoinRoot (Polynomial.cyclotomic 3 ℚ)))).obj (⟨𝔾ₘ⟩ : FGL ℚ)).toFormalGroup.Point Unit,
      (∑ i ∈ range 3, f i).val =
        (f 0).val + (f 1).val + (f 0).val * (f 1).val + (f 2).val +
          ((f 0).val + (f 1).val + (f 0).val * (f 1).val) * (f 2).val := fun f ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [val_add_of_eq_mul _ hG]
  have hsmul : ∀ x : ((FGL.baseChange (algebraMap ℚ
      (AdjoinRoot (Polynomial.cyclotomic 3 ℚ)))).obj (⟨𝔾ₘ⟩ : FGL ℚ)).toFormalGroup.Point Unit,
      (3 • x).val =
        x.val + x.val + x.val * x.val + x.val + (x.val + x.val + x.val * x.val) * x.val :=
    fun x ↦ by rw [succ_nsmul, two_nsmul]; simp only [val_add_of_eq_mul _ hG]
  rw [typicalSeries_eq, hsum, hsmul] at h3
  simp only [pt_val] at h3
  have hS := eq_zero_of_dite _ _ (by simp) (by simp) h3
  have hX : (PowerSeries.X : PowerSeries (AdjoinRoot (Polynomial.cyclotomic 3 ℚ))) ^ 3 = 0 := by
    rw [← hS]
    simp only [pow_zero, pow_one, map_one, map_pow, one_mul]
    linear_combination (-(PowerSeries.X + PowerSeries.C (AdjoinRoot.root
      (Polynomial.cyclotomic 3 ℚ)) * PowerSeries.X ^ 2 + (PowerSeries.C (AdjoinRoot.root
        (Polynomial.cyclotomic 3 ℚ)) - 1) * PowerSeries.X ^ 3)) * hC
  have := congrArg (PowerSeries.coeff 3) hX
  simp at this

/-- Once `F_V` exists, `𝔾ₐ` over `ℤ` is `p`-typical (Hazewinkel), via `φ : V ↦ 0`. -/
theorem isHazewinkelPTypical_Ga (p : ℕ) [Fact p.Prime]
    (h : ∃ F : FGL (MvPolynomial ℕ+ ℤ), (hazewinkelLogV p).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogV p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogV p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    FGL.IsHazewinkelPTypical p (⟨𝔾ₐ⟩ : FGL ℤ) :=
  ⟨MvPolynomial.constantCoeff, baseChange_constantCoeff_hazewinkelV p h⟩

/-- Non-instance: once `F_V` exists at `p = 3`, the multiplicative law `x + y + xy` over `ℤ` is
not `3`-typical (Hazewinkel): `f_V` has no `X²` term at odd `p`, so the coefficient of `XY` in
`F_V`, hence in every specialisation `φ_* F_V`, is `0`, while in `𝔾ₘ` it is `1`. -/
theorem not_isHazewinkelPTypical_Gm
    (h : ∃ F : FGL (MvPolynomial ℕ+ ℤ), (hazewinkelLogV 3).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogV 3).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogV 3).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    ¬ FGL.IsHazewinkelPTypical 3 (⟨𝔾ₘ⟩ : FGL ℤ) := by
  rintro ⟨φ, hφ⟩
  have h2 : PowerSeries.coeff 2 (hazewinkelLogV 3) = 0 := by
    simp [hazewinkelLogV, PowerSeries.functionalEquationSeries,
      PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, PowerSeries.coeff_X]
  have h0 : MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (FGL.hazewinkelV 3).toFormalGroup.toPowerSeries = 0 := by
    apply MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    rw [map_coeff_XY _ (coeff_one_hazewinkelLogV 3) (FGL.hazewinkelV 3)
      (Classical.epsilon_spec h), h2, mul_zero, map_zero]
  have e := congrArg (fun F : FGL ℤ ↦ MvPowerSeries.coeff
    (Finsupp.single 0 1 + Finsupp.single 1 1) F.toFormalGroup.toPowerSeries) hφ
  change MvPowerSeries.coeff _ ((FGL.hazewinkelV 3).toFormalGroup.map φ).toPowerSeries =
    MvPowerSeries.coeff _ (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      MvPowerSeries.X 0 * MvPowerSeries.X 1) at e
  rw [FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map, h0, map_zero,
    MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, map_add, map_add,
    MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial_same] at e
  have hx : ∀ i : Fin 2, (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠
      Finsupp.single i 1 := by
    intro i h0
    fin_cases i
    · simpa using congrArg (· 1) h0
    · simpa using congrArg (· 0) h0
  simp [hx] at e

/-- Degenerate case: over the zero ring every formal group law is `p`-typical (Hazewinkel). -/
theorem isHazewinkelPTypical_of_subsingleton {A : Type*} [CommRing A] [Subsingleton A] (p : ℕ)
    [Fact p.Prime] (F : FGL A) : FGL.IsHazewinkelPTypical p F :=
  ⟨(Int.castRingHom A).comp MvPolynomial.constantCoeff,
    fgl_ext (MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _)⟩

end FormalGroup.PTypicalSanity
