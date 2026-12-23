import Canon.RingTheory.FormalGroup.FormalAModule.InfiniteDimensional
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.MvPowerSeries.Inverse

noncomputable section

open MvPowerSeries InfiniteDimFormalAModule

universe u

namespace InfiniteDimFormalAModule.Sanity

/-- The family `j ↦ X (k, j)` is substitutable. -/
theorem hasSubst_X_pair {R I : Type*} [CommRing R] (k : Fin 2) :
    HasSubst fun i : I ↦ (X (k, i) : MvPowerSeries (Fin 2 × I) R) :=
  ⟨fun _ ↦ by simp, fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩

/-- The family `j ↦ X (k, j)` has compact support (any index type `κ`). -/
theorem hasSubst_X_prod {κ S B : Type*} [CommRing B] (k : κ) :
    HasSubst fun i : S ↦ (X (k, i) : MvPowerSeries (κ × S) B) :=
  ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
    fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩

/-- `X` is an `A`-logarithm of the additive formal `A`-module over any `R`-algebra `L`. -/
theorem isLogarithm_additive {A R L I : Type*} [CommRing A] [CommRing R] [CommRing L] [Algebra A R]
    [Algebra A L] [Algebra R L] [IsScalarTower A R L] :
    (additive A R I).IsLogarithm (L := L) X := by
  refine ⟨HasSubst.X, fun _ _ _ ↦ rfl, fun i ↦ ?_, fun a i ↦ ?_⟩
  · rw [subst_X ((additive A R I).hasSubst_law.map _), subst_X (hasSubst_X_pair 0),
      subst_X (hasSubst_X_pair 1)]
    simp [additive]
  · rw [subst_X (((additive A R I).hasSubst_smul a).map _)]
    simp only [additive, map_mul, map_C, map_X]
    rw [smul_eq_C_mul, ← IsScalarTower.algebraMap_apply]

/-- The curve with components `Σ c_n coeff_{s n}(γ_i) tⁿ`, for `s 0 = 0`. -/
def transformCurve {I : Type*} (c : ℕ → ℚ) (s : ℕ → ℕ) (hs : s 0 = 0)
    (γ : (additive ℤ ℚ I).Curve ℚ) : (additive ℤ ℚ I).Curve ℚ where
  toFun i := PowerSeries.mk fun n ↦ c n * PowerSeries.coeff (s n) (γ.toFun i)
  constantCoeff_toFun i := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hs,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_toFun, mul_zero]
  hasSubst := ⟨fun i ↦ by
      change IsNilpotent (PowerSeries.constantCoeff (PowerSeries.mk _))
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hs,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        γ.constantCoeff_toFun, mul_zero]
      exact IsNilpotent.zero,
    fun d ↦ by
      rw [Finsupp.unique_single d]
      refine (γ.hasSubst.coeff_zero (Finsupp.single () (s (d default)))).subset fun i hi h ↦ hi ?_
      change PowerSeries.coeff _ (PowerSeries.mk _) = 0
      rw [PowerSeries.coeff_mk]
      change c _ * PowerSeries.coeff _ (γ.toFun i) = 0
      rw [show PowerSeries.coeff (s (d default)) (γ.toFun i) = 0 from h, mul_zero]⟩

/-- Over `ℚ`, the identity presentation of the additive module realises any rule. -/
theorem isLogTransform_additive {I : Type} (c : ℕ → ℤ) (s : ℕ → ℕ) (hs : s 0 = 0)
    (γ : (additive ℤ ℚ I).Curve ℚ) :
    (additive ℤ ℚ I).IsLogTransform ℚ c s γ (transformCurve (fun n ↦ (c n : ℚ)) s hs γ) := by
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, additive ℤ ℚ I, X, RingHom.id ℚ, γ, transformCurve (fun n ↦ (c n : ℚ)) s hs γ,
    ⟨fun _ _ h ↦ h, fun _ ↦ rfl, fun _ ↦ rfl, isLogarithm_additive, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
    fun _ ↦ by simp [PowerSeries.map_id], fun _ ↦ by simp [PowerSeries.map_id], fun i ↦ ?_⟩
  have h1 := (transformCurve (fun n ↦ (c n : ℚ)) s hs γ).hasSubst
  have h2 := γ.hasSubst
  simp only [Algebra.algebraMap_self, PowerSeries.map_id, id]
  rw [subst_X h1, subst_X h2]
  rfl

/-- The ring `𝔽₂[T]`. -/
abbrev P2 : Type := Polynomial (ZMod 2)

/-- Non-instance (9.6.3): no formal `A`-module with index set `ℕ` has a monomial occurring in every
component `F(i)(X, Y)` (e.g. `F(i) = X_i + Y_i + X_0 Y_0`, associative and commutative but not a
formal group law with index set `ℕ`).
Catalogue: ht-def-formal-a-module-3. -/
theorem not_forall_coeff_law_ne_zero {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : InfiniteDimFormalAModule A B ℕ) (e : Fin 2 × ℕ →₀ ℕ) :
    ¬ ∀ i, coeff e (M.law i) ≠ 0 := fun h ↦
  Set.infinite_univ ((M.hasSubst_law.coeff_zero e).subset fun i _ ↦ h i)

/-- (9.6.2): the coefficient of `X_i` in `F(i)(X, Y)` is `1` (the linear part is `X + Y`).
Catalogue: ht-def-formal-a-module-3. -/
theorem coeff_law_single {A B I : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : InfiniteDimFormalAModule A B I) (i : I) :
    coeff (Finsupp.single (0, i) 1) (M.law i) = 1 := by
  classical
  have hne : Finsupp.single ((0 : Fin 2), i) 1 ≠ Finsupp.single (1, i) 1 := fun h ↦ by
    simpa using congrArg (· ((0 : Fin 2), i)) h
  rw [M.coeff_law i _ (by simp), map_add, coeff_X, coeff_X, if_pos rfl, if_neg hne, add_zero]

/-- In the additive formal `A`-module, `a · γ(t) = [a](γ(t)) = a γ(t)`.
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
theorem smul_additive_toFun {A R I : Type*} [CommRing A] [CommRing R] [Algebra A R] (a : A)
    (γ : (additive A R I).Curve R) (i : I) :
    (a • γ).toFun i = algebraMap A R a • γ.toFun i := by
  change (map (algebraMap R R) (C (algebraMap A R a) * X i)).subst γ.toFun = _
  rw [map_mul, map_C, map_X, subst_mul γ.hasSubst, subst_X γ.hasSubst, subst_C]
  exact (smul_eq_C_mul _ _).symm

/-- In the additive formal `A`-module, `γ +_F δ = γ + δ`.
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
theorem add_additive_toFun {A R I : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (γ δ : (additive A R I).Curve R) (i : I) : (γ + δ).toFun i = γ.toFun i + δ.toFun i := by
  change (map (algebraMap R R) (X (0, i) + X (1, i))).subst _ = _
  rw [map_add, map_X, map_X, ← MvPolynomial.coe_X, ← MvPolynomial.coe_X, ← MvPolynomial.coe_add,
    subst_coe]
  simp

/-- Non-instance: over `𝔽₂[T]` the Frobenius `X²` is an endomorphism of the additive formal group
law but not of the additive formal `𝔽₂[T]`-module (`(TX)² ≠ T X²`).
Catalogue: ht-def-category-of-formal-a-modules. -/
theorem not_hom_X_sq :
    ¬ ∃ α : Hom (additive (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) Unit)
        (additive (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) Unit),
      α.toFun = fun _ ↦ X () ^ 2 := by
  rintro ⟨α, hα⟩
  have h := congrFun (α.map_smul Polynomial.X) ()
  simp only [hα] at h
  change (X () ^ 2 : MvPowerSeries Unit P2).subst
      (fun j ↦ C (algebraMap P2 P2 Polynomial.X) * (X j : MvPowerSeries Unit P2)) =
    (C (algebraMap P2 P2 Polynomial.X) * (X () : MvPowerSeries Unit P2)).subst
      (fun _ : Unit ↦ (X () ^ 2 : MvPowerSeries Unit P2)) at h
  have hs : HasSubst fun _ : Unit ↦ (X () ^ 2 : MvPowerSeries Unit (Polynomial (ZMod 2))) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  have ht : HasSubst fun j : Unit ↦
      C (algebraMap P2 P2 Polynomial.X) * (X j : MvPowerSeries Unit P2) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  rw [subst_pow ht, subst_X ht, subst_mul hs, subst_C, subst_X hs] at h
  have h2 := congrArg (fun f ↦ Polynomial.coeff (coeff (Finsupp.single () 2) f) 2) h
  simp [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow, Polynomial.coeff_X] at h2
  exact absurd h2 (by decide)

/-- Degenerate case `π⁻¹ = 0` (`π = 0`): `w^A_q = X`, so `W^A_{q,∞}(X, Y)` is the additive law.
Catalogue: ht-con-the-infinite-dimensional-formal-a-module-w-a-q-x-y. -/
theorem wittModule_zero_law (q : ℕ) (i : ℕ) :
    (wittModule ℤ ℚ 0 q).law i = X (0, i) + X (1, i) := by
  have hw : wittLog (algebraMap ℤ ℚ 0) q = X := by
    funext n; simp [wittLog, Finset.sum_range_succ']
  have hW := @Classical.epsilon_spec _ (fun M : InfiniteDimFormalAModule ℤ ℤ ℕ ↦
    M.IsLogarithm (wittLog (algebraMap ℤ ℚ 0) q)) ⟨additive ℤ ℤ ℕ, hw ▸ isLogarithm_additive⟩
  change (wittModule ℤ ℚ 0 q).IsLogarithm _ at hW
  rw [hw] at hW
  have h := hW.2.2.1 i
  rw [subst_X ((wittModule ℤ ℚ 0 q).hasSubst_law.map _), subst_X (hasSubst_X_pair 0),
    subst_X (hasSubst_X_pair 1)] at h
  ext e
  have := congrArg (coeff e) h
  simp only [coeff_map, map_add] at this
  rw [← map_X (algebraMap ℤ ℚ), ← map_X (algebraMap ℤ ℚ), coeff_map, coeff_map] at this
  simp only [map_add]
  exact_mod_cast this

/-- Over `ℚ`, `e_2 γ` satisfies the torsion-free characterisation: `w(e_2 γ) = Σ x_{2ⁱ} t^{2ⁱ}` when
`w(γ) = Σ x_n tⁿ` (the coefficients at powers of `2` are kept, the others killed).
Catalogue: ht-con-q-typification. -/
theorem qTypification_isLogTransform {I : Type} (γ : (additive ℤ ℚ I).Curve ℚ) :
    (additive ℤ ℚ I).IsLogTransform ℚ (fun n ↦ if 2 ^ Nat.log 2 n = n then 1 else 0) id γ
      ((additive ℤ ℚ I).qTypification ℚ 2 γ) :=
  Classical.epsilon_spec ⟨_, isLogTransform_additive _ id rfl γ⟩

/-- If `a_s ∈ (tⁿ)` for all `s`, `n ≥ 1`, and `f ≡ g` modulo degree `2`, then
`f(a) ≡ g(a)` modulo `t^{n+1}`: only the linear parts contribute to the coefficient of `tⁿ`. -/
theorem coeff_subst_eq_of_coeff_eq {σ S : Type*} [CommRing S] {f g : MvPowerSeries σ S}
    {a : σ → PowerSeries S} (ha : HasSubst a) {n : ℕ} (hn : 0 < n)
    (hX : ∀ s, PowerSeries.X ^ n ∣ a s)
    (hfg : ∀ e : σ →₀ ℕ, e.degree < 2 → coeff e f = coeff e g) :
    PowerSeries.coeff n (f.subst a) = PowerSeries.coeff n (g.subst a) := by
  have hd (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
      coeff (Finsupp.single () n) (d.prod fun s e ↦ a s ^ e) = 0 := by
    have h : (PowerSeries.X ^ n) ^ d.degree ∣ d.prod fun s e ↦ a s ^ e := by
      rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ ↦ pow_dvd_pow_of_dvd (hX s) _
    rw [← pow_mul] at h
    exact PowerSeries.X_pow_dvd_iff.mp h n (by nlinarith)
  change coeff (Finsupp.single () n) _ = coeff (Finsupp.single () n) _
  rw [coeff_subst ha, coeff_subst ha]
  refine finsum_congr fun d ↦ ?_
  rcases lt_or_ge d.degree 2 with h | h
  · rw [hfg d h]
  · rw [hd d h, smul_zero, smul_zero]

/-- `g ≡ X` modulo degree `2` and `g(z) = 0` force `z = 0` (lowest coefficients). -/
theorem eq_zero_of_subst_eq_zero {σ S : Type*} [CommRing S] {g : σ → MvPowerSeries σ S}
    (hg : ∀ i e, e.degree < 2 → coeff e (g i) = coeff e (X i)) {z : σ → PowerSeries S}
    (hz : HasSubst z) (hz0 : ∀ i, PowerSeries.constantCoeff (z i) = 0)
    (h : ∀ i, (g i).subst z = 0) (i : σ) : z i = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hz0, map_zero]
  · have := coeff_subst_eq_of_coeff_eq hz hn
      (fun s ↦ PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ by rw [ih m hm s, map_zero]) (hg i)
    rw [h i, subst_X hz] at this
    exact this.symm

/-- A logarithmic transform with `c 1 = 1`, `s 1 = 1` keeps the linear term. -/
theorem coeff_one_of_isLogTransform {A R I : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [IsDomain A] {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    {M : InfiniteDimFormalAModule A R I} {B : Type u} [CommRing B] [Algebra R B] {c : ℕ → A}
    {s : ℕ → ℕ} (hc : c 1 = 1) (hs : s 1 = 1) {γ δ : M.Curve B}
    (h : M.IsLogTransform K c s γ δ) (i : I) :
    PowerSeries.coeff 1 (δ.toFun i) = PowerSeries.coeff 1 (γ.toFun i) := by
  obtain ⟨B', L, _, _, _, _, _, _, G, g, φ, γ', δ', hP, hγ, hδ, hg⟩ := h
  have key (z : G.Curve B') : PowerSeries.coeff 1
      ((g i).subst fun j ↦ PowerSeries.map (algebraMap B' L) (z.toFun j)) =
      algebraMap B' L (PowerSeries.coeff 1 (z.toFun i)) := by
    have hz : HasSubst fun j ↦ PowerSeries.map (algebraMap B' L) (z.toFun j) :=
      z.hasSubst.map _
    rw [coeff_subst_eq_of_coeff_eq hz one_pos (fun j ↦ PowerSeries.X_pow_dvd_iff.2
      fun m hm ↦ by rw [Nat.lt_one_iff.1 hm, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, z.constantCoeff_toFun, map_zero])
      (hP.2.2.2.1.2.1 i), subst_X hz, PowerSeries.coeff_map]
  have h1 := congrArg (PowerSeries.coeff 1) (hg i)
  rw [key, PowerSeries.coeff_mk, hc, hs, key, map_one, one_mul] at h1
  rw [← hγ i, ← hδ i, PowerSeries.coeff_map, PowerSeries.coeff_map, hP.1 h1]

/-- The curve `γ(t) = t` of the one-dimensional additive formal `ℤ`-module over `ℚ`. -/
def curveT : (additive ℤ ℚ Unit).Curve ℚ where
  toFun _ := PowerSeries.X
  constantCoeff_toFun _ := constantCoeff_X ()
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X ()

/-- Rule pin for `e_q`: for `q ≥ 2`, `q ^ Nat.log q n = n` says exactly that `n` is a power of `q`.
Catalogue: ht-con-q-typification. -/
theorem pow_log_eq_self_iff {q n : ℕ} (hq : 2 ≤ q) : q ^ Nat.log q n = n ↔ ∃ k, q ^ k = n :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨k, hk⟩ ↦ by rw [← hk, Nat.log_pow (by omega)]⟩

/-- Degenerate case: with an empty index set, `e_q` is the identity (there is one curve).
Catalogue: ht-con-q-typification. -/
theorem qTypification_of_isEmpty {A R I : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [IsDomain A] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] [IsEmpty I]
    (M : InfiniteDimFormalAModule A R I) {B : Type u} [CommRing B] [Algebra R B] (q : ℕ)
    (γ : M.Curve B) : M.qTypification K q γ = γ :=
  Curve.ext (funext isEmptyElim)

/-- Degenerate case: with an empty index set every curve is q-typical, `𝒞_q(F; B) = 𝒞(F; B)`.
Catalogue: ht-def-q-typical-curves. -/
theorem qTypicalCurves_eq_top_of_isEmpty {A R I : Type*} [CommRing A] [CommRing R]
    [Algebra A R] [IsDomain A] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [IsEmpty I] (M : InfiniteDimFormalAModule A R I) (B : Type u) [CommRing B] [Algebra R B]
    (q : ℕ) : M.qTypicalCurves K B q = ⊤ :=
  eq_top_iff.2 fun γ _ ↦ by
    rw [show γ = 0 from Curve.ext (funext isEmptyElim)]
    exact zero_mem _

/-- The zero curve is q-typical (`𝒞_q(F; B)` is a submodule).
Catalogue: ht-def-q-typical-curves. -/
theorem zero_mem_qTypicalCurves {I : Type} :
    (0 : (additive ℤ ℚ I).Curve ℚ) ∈ (additive ℤ ℚ I).qTypicalCurves ℚ ℚ 2 :=
  zero_mem _

/-- `𝒞_2` of the one-dimensional additive formal `ℤ`-module over `ℚ` is not `0`: `e_2(t)` keeps
the linear term `t`, and it lies in `𝒞_2`.
Catalogue: ht-def-q-typical-curves. -/
theorem qTypicalCurves_ne_bot : (additive ℤ ℚ Unit).qTypicalCurves ℚ ℚ 2 ≠ ⊥ := by
  intro h
  have hmem : (additive ℤ ℚ Unit).qTypification ℚ 2 curveT ∈
      (additive ℤ ℚ Unit).qTypicalCurves ℚ ℚ 2 := Submodule.subset_span ⟨curveT, rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  have h1 := coeff_one_of_isLogTransform (by simp) rfl (qTypification_isLogTransform curveT) ()
  rw [hmem] at h1
  change PowerSeries.coeff 1 0 = PowerSeries.coeff 1 PowerSeries.X at h1
  rw [map_zero, PowerSeries.coeff_one_X] at h1
  exact zero_ne_one h1

/-- The value of `e_2` on the curve `γ(t) = t` of the one-dimensional additive formal `ℤ`-module
over `ℚ`: the coefficient of `t` in `e_2(t)` is `1` (the linear term, `1 = 2⁰`, is kept).
Catalogue: ht-con-q-typification. -/
theorem coeff_one_qTypification_curveT :
    PowerSeries.coeff 1 (((additive ℤ ℚ Unit).qTypification ℚ 2 curveT).toFun ()) = 1 := by
  rw [coeff_one_of_isLogTransform (by simp) rfl (qTypification_isLogTransform curveT) ()]
  exact PowerSeries.coeff_one_X

/-- Base change of curves along the identity `B → B` is the identity.
Catalogue: ht-con-q-typification. -/
theorem curve_map_id {A R I B : Type*} [CommRing A] [CommRing R] [Algebra A R] [CommRing B]
    [Algebra R B] (M : InfiniteDimFormalAModule A R I) (γ : M.Curve B) :
    Curve.map (AlgHom.id R B) γ = γ :=
  Curve.ext (funext fun i ↦ PowerSeries.ext fun n ↦ by
    rw [show (Curve.map (AlgHom.id R B) γ).toFun i = PowerSeries.map (RingHom.id B) (γ.toFun i)
      from rfl, PowerSeries.coeff_map, RingHom.id_apply])

/-- The curve `γ(t) = 2t` of the one-dimensional additive formal `ℤ`-module over `ℤ`. -/
def curveTwoT : (additive ℤ ℤ Unit).Curve ℤ where
  toFun _ := PowerSeries.C 2 * PowerSeries.X
  constantCoeff_toFun _ := by rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ by
    rw [map_mul, show constantCoeff (PowerSeries.X : PowerSeries ℤ) = 0 from constantCoeff_X (),
      mul_zero]

/-- Base change along `ℤ → 𝔽₂` sends the curve `2t` to the zero curve.
Catalogue: ht-con-q-typification. -/
theorem curve_map_curveTwoT : Curve.map (Algebra.ofId ℤ (ZMod 2)) curveTwoT = 0 := by
  refine Curve.ext (funext fun i ↦ PowerSeries.ext fun n ↦ ?_)
  change PowerSeries.coeff n (PowerSeries.map (Int.castRingHom (ZMod 2))
    (PowerSeries.C 2 * PowerSeries.X)) = PowerSeries.coeff n 0
  rw [map_mul, PowerSeries.map_C, PowerSeries.map_X, PowerSeries.coeff_C_mul, map_ofNat,
    show (2 : ZMod 2) = 0 from rfl, zero_mul, map_zero]

/-- Over `ℚ`, `f_π γ` satisfies `w(f_π γ) = Σ π x_{qn} tⁿ` when `w(γ) = Σ x_n tⁿ`
(`π = 2`, `q = 3`).
Catalogue: ht-con-frobenius-operator-on-curves-of-an-infinite-dimensional-form. -/
theorem frobenius_isLogTransform {I : Type} (γ : (additive ℤ ℚ I).Curve ℚ) :
    (additive ℤ ℚ I).IsLogTransform ℚ (fun _ ↦ 2) (3 * ·) γ
      ((additive ℤ ℚ I).frobenius ℚ 2 3 γ) :=
  Classical.epsilon_spec ⟨_, isLogTransform_additive _ (3 * ·) rfl γ⟩

/-- `f_0 = 0` on the additive formal `ℤ`-module over `ℚ`: the rule `c ≡ 0` gives `g(δ') = 0`,
hence `δ' = 0` since `g ≡ X` and `B' → L` is injective.
Catalogue: ht-con-frobenius-operator-on-curves-of-an-infinite-dimensional-form. -/
theorem frobenius_zero {I : Type} (q : ℕ) (γ : (additive ℤ ℚ I).Curve ℚ) :
    (additive ℤ ℚ I).frobenius ℚ 0 q γ = 0 := by
  have hspec : (additive ℤ ℚ I).IsLogTransform ℚ (fun _ ↦ 0) (q * ·) γ
      ((additive ℤ ℚ I).frobenius ℚ 0 q γ) :=
    Classical.epsilon_spec ⟨_, isLogTransform_additive _ (q * ·) (mul_zero q) γ⟩
  obtain ⟨B', L, _, _, _, _, _, _, G, g, φ, γ', δ', hP, -, hδ, hg⟩ := hspec
  have hz := eq_zero_of_subst_eq_zero (z := fun j ↦ PowerSeries.map (algebraMap B' L) (δ'.toFun j))
    hP.2.2.2.1.2.1 (δ'.hasSubst.map (algebraMap B' L)) (fun j ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, δ'.constantCoeff_toFun, map_zero])
    (fun i ↦ by rw [hg i]; ext n; simp)
  refine Curve.ext (funext fun j ↦ ?_)
  have h0 : δ'.toFun j = 0 := PowerSeries.ext fun n ↦ hP.1 (by
    rw [← PowerSeries.coeff_map, hz j, map_zero, map_zero, map_zero])
  rw [← hδ j, h0, map_zero]
  rfl

/-- The additive formal `ℤ`-module over `ℚ` is A-typical (its logarithm `X` has only the
monomials `X_k = X_k^{q⁰}`).
Catalogue: ht-def-a-typical-formal-a-module. -/
theorem additive_isATypical (I : Type) (q : ℕ) : (additive ℤ ℚ I).IsATypical ℚ q := by
  classical
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, additive ℤ ℚ I, X, RingHom.id ℚ,
    ⟨fun _ _ h ↦ h, fun _ ↦ rfl, fun _ ↦ rfl, isLogarithm_additive, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
    fun j e he ↦ ⟨j, 0, ?_⟩⟩
  rw [coeff_X] at he
  simpa using (not_not.mp fun h ↦ he (if_neg h))

/-- The curve `γ₀(t) = (t, 0, 0, …)` of `W^ℤ_{2,∞}` over `ℤ` (29.1). -/
def gammaW : Curve (wittModule ℤ ℚ 2 2) ℤ where
  toFun i := if i = 0 then PowerSeries.X else 0
  constantCoeff_toFun i := by
    split_ifs
    · exact constantCoeff_X ()
    · exact map_zero _
  hasSubst :=
    ⟨fun i ↦ by
        split_ifs
        · rw [show constantCoeff (PowerSeries.X : PowerSeries ℤ) = 0 from constantCoeff_X ()]
          exact IsNilpotent.zero
        · rw [map_zero]; exact IsNilpotent.zero,
      fun d ↦ (Set.finite_singleton 0).subset fun i hi ↦ by
        by_contra h
        rw [Set.mem_singleton_iff] at h
        exact hi (by rw [if_neg h]; exact map_zero _)⟩

/-- Inhabitant: `γ₀(t) = (t, 0, 0, …)` is a curve in the infinite-dimensional `W^ℤ_{2,∞}`.
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
theorem nonempty_curve_wittModule : Nonempty (Curve (wittModule ℤ ℚ 2 2) ℤ) := ⟨gammaW⟩

/-- `(a + b)² = a² + b²` over `𝔽₂`. -/
theorem add_sq_zmod2 {σ : Type*} (a b : MvPowerSeries σ (ZMod 2)) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : MvPowerSeries σ (ZMod 2)) = 0 := by
    rw [show (2 : MvPowerSeries σ (ZMod 2)) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
      show (2 : ZMod 2) = 0 from rfl, map_zero]
  rw [add_sq, mul_assoc, h2, zero_mul, add_zero]

/-- `(X_j²)(g) = g_j²`. -/
theorem subst_X_sq_zmod2 {σ τ : Type*} (j : σ) (g : σ → MvPowerSeries τ (ZMod 2)) :
    (X j ^ 2 : MvPowerSeries σ (ZMod 2)).subst g = g j ^ 2 := by
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_pow, subst_coe]
  simp

/-- `(b X_j)(g) = b g_j`. -/
theorem subst_C_mul_X_zmod2 {σ τ : Type*} (b : ZMod 2) (j : σ)
    (g : σ → MvPowerSeries τ (ZMod 2)) :
    (C b * X j : MvPowerSeries σ (ZMod 2)).subst g = C b * g j := by
  rw [← MvPolynomial.coe_C, ← MvPolynomial.coe_X, ← MvPolynomial.coe_mul, subst_coe]
  simp [MvPowerSeries.algebraMap_apply]

/-- `(X + Y)(a, b) = a + b`. -/
theorem subst₂_add_zmod2 {τ : Type*} (j : ℕ) (a b : ℕ → MvPowerSeries τ (ZMod 2)) :
    subst₂ (fun i ↦ X (0, i) + X (1, i)) a b j = a j + b j := by
  rw [subst₂, ← MvPolynomial.coe_X, ← MvPolynomial.coe_X, ← MvPolynomial.coe_add, subst_coe]
  simp

/-- The Frobenius `X_j ↦ X_j²`, an endomorphism of the additive formal `ℤ`-module over
`𝔽₂` with index set `ℕ` (`(X + Y)² = X² + Y²`, `(aX)² = aX²`). -/
def frobeniusHom : Hom (additive ℤ (ZMod 2) ℕ) (additive ℤ (ZMod 2) ℕ) where
  toFun j := X j ^ 2
  constantCoeff_toFun j := by simp
  hasSubst := HasSubst.X_pow two_ne_zero
  map_add := by
    funext j
    change (X j ^ 2 : MvPowerSeries ℕ (ZMod 2)).subst (fun i ↦ X (0, i) + X (1, i)) =
      subst₂ (fun i ↦ X (0, i) + X (1, i)) _ _ j
    rw [subst₂_add_zmod2, subst_X_sq_zmod2, subst_X_sq_zmod2, subst_X_sq_zmod2, add_sq_zmod2]
  map_smul a := by
    funext j
    change (X j ^ 2 : MvPowerSeries ℕ (ZMod 2)).subst
        (fun i ↦ C (algebraMap ℤ (ZMod 2) a) * X i) =
      (C (algebraMap ℤ (ZMod 2) a) * X j : MvPowerSeries ℕ (ZMod 2)).subst fun i ↦ X i ^ 2
    have hc : ∀ c : ZMod 2, c ^ 2 = c := by decide
    rw [subst_X_sq_zmod2, subst_C_mul_X_zmod2, mul_pow, ← map_pow, hc]

/-- Inhabitant: the Frobenius `X ↦ X²` is an endomorphism of the additive formal `ℤ`-module over
`𝔽₂` with index set `ℕ`.
Catalogue: ht-def-category-of-formal-a-modules. -/
theorem nonempty_hom_frobenius :
    Nonempty (Hom (additive ℤ (ZMod 2) ℕ) (additive ℤ (ZMod 2) ℕ)) := ⟨frobeniusHom⟩

/-- The pushforward of a curve along the identity morphism of `FG^A_R` is the curve itself.
Catalogue: ht-def-q-typical-curves. -/
theorem mapCurve_id {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (M : FormalAModuleCat.{0} A R) {B : Type*} [CommRing B] [Algebra R B]
    (γ : M.toModule.Curve B) : Hom.mapCurve (CategoryTheory.CategoryStruct.id M) γ = γ := by
  refine Curve.ext (funext fun j ↦ ?_)
  change (map (algebraMap R B) (X j)).subst γ.toFun = γ.toFun j
  rw [map_X, subst_X γ.hasSubst]

/-- The pushforward along the Frobenius `X ↦ X²` over `𝔽₂` squares every component of a curve:
`(α_* γ)_j = γ_j²`.
Catalogue: ht-def-q-typical-curves. -/
theorem frobeniusHom_mapCurve_toFun (γ : (additive ℤ (ZMod 2) ℕ).Curve (ZMod 2)) (j : ℕ) :
    (frobeniusHom.mapCurve γ).toFun j = γ.toFun j ^ 2 := by
  change (map (algebraMap (ZMod 2) (ZMod 2)) (X j ^ 2)).subst γ.toFun = γ.toFun j ^ 2
  rw [map_pow, map_X, subst_pow γ.hasSubst, subst_X γ.hasSubst]

/-- The Frobenius homomorphism is not the identity `X` (its components are `X_j²`).
Catalogue: ht-def-category-of-formal-a-modules. -/
theorem frobeniusHom_toFun_ne_X : frobeniusHom.toFun ≠ X := fun h ↦ by
  have := congrArg (coeff (Finsupp.single 0 1)) (congrFun h 0)
  simp [frobeniusHom, coeff_X_pow, coeff_X] at this
  exact absurd (this fun h ↦ by simpa using congrArg (· 0) h) (by decide)

/-- For `I = Fin m`, the comparison keeps the law `F`.
Catalogue: ht-def-formal-a-module-3. -/
theorem toInfiniteDimFormalAModule_law {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {m : ℕ} (F : MvFormalAModule A B m) : F.toInfiniteDimFormalAModule.law = F.law.toFun :=
  rfl

/-- For `I = Fin m`, the comparison keeps the endomorphisms `[a]_F`.
Catalogue: ht-def-formal-a-module-3. -/
theorem toInfiniteDimFormalAModule_smul {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {m : ℕ} (F : MvFormalAModule A B m) : F.toInfiniteDimFormalAModule.smul = F.smul :=
  rfl

/-- Module axiom `1 · γ = γ` in `𝒞(F; B)` (`[1]_F(X) = X`).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
theorem one_smul_curve {A R I B : Type*} [CommRing A] [CommRing R] [Algebra A R] [CommRing B]
    [Algebra R B] (M : InfiniteDimFormalAModule A R I) (γ : M.Curve B) : (1 : A) • γ = γ :=
  one_smul A γ

/-- `w_0 = X_0`.
Catalogue: ht-con-the-infinite-dimensional-formal-a-module-w-a-q-x-y. -/
theorem wittLog_zero {K : Type*} [Field K] (π : K) (q : ℕ) : wittLog π q 0 = X 0 := by
  simp [wittLog]

/-- The functional equation `w_n(X) − π⁻¹ w_{n-1}(X^q) = X_n` of `w^A_q`.
Catalogue: ht-con-the-infinite-dimensional-formal-a-module-w-a-q-x-y. -/
theorem wittLog_succ_sub {K : Type*} [Field K] (π : K) {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    wittLog π q (n + 1) - π⁻¹ • (wittLog π q n).subst (fun j ↦ (X j : MvPowerSeries ℕ K) ^ q) =
      X (n + 1) := by
  have hq' : HasSubst fun j ↦ (X j : MvPowerSeries ℕ K) ^ q := HasSubst.X_pow hq
  have hs : (wittLog π q n).subst (fun j ↦ (X j : MvPowerSeries ℕ K) ^ q) =
      ∑ i ∈ Finset.range (n + 1), π⁻¹ ^ i • X (n - i) ^ q ^ (i + 1) := by
    rw [wittLog, ← coe_substAlgHom hq']
    simp only [map_sum, map_smul, map_pow, substAlgHom_X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, ← pow_succ']
  rw [hs, wittLog, Finset.sum_range_succ', Finset.smul_sum]
  simp only [smul_smul, ← pow_succ', Nat.add_sub_add_right, pow_zero, one_smul, Nat.sub_zero,
    pow_one]
  abel

/-- Conditional spec: if some formal `A`-module over `A` has `A`-logarithm `w^A_q` over the field
of fractions `K`, then `W^A_{q,∞}` has it.
Catalogue: ht-con-the-infinite-dimensional-formal-a-module-w-a-q-x-y. -/
theorem wittModule_isLogarithm {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (π : A) (q : ℕ)
    (h : ∃ G : InfiniteDimFormalAModule A A ℕ,
      G.IsLogarithm (L := K) (wittLog (algebraMap A K π) q)) :
    (wittModule A K π q).IsLogarithm (L := K) (wittLog (algebraMap A K π) q) :=
  Classical.epsilon_spec h

/-- Test (conditional on the existence given by the functional equation lemma):
`W^A_{q,∞}` is A-typical, through its own logarithm `w^A_q`, whose monomials are
`X_{n-i}^{qⁱ}`.
Catalogue: ht-def-a-typical-formal-a-module. -/
theorem wittModule_isATypical {A K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (π : A) (q : ℕ)
    (h : ∃ G : InfiniteDimFormalAModule A A ℕ,
      G.IsLogarithm (L := K) (wittLog (algebraMap A K π) q)) :
    (wittModule A K π q).IsATypical K q := by
  classical
  refine ⟨A, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, wittModule A K π q, wittLog (algebraMap A K π) q, RingHom.id A,
    ⟨IsFractionRing.injective A K, fun _ ↦ rfl, fun _ ↦ rfl, Classical.epsilon_spec h,
      fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun j e he ↦ ?_⟩
  simp only [wittLog, map_sum, MvPowerSeries.coeff_smul, coeff_X_pow] at he
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  by_cases hei : e = Finsupp.single (j - i) (q ^ i)
  · exact ⟨_, _, hei⟩
  · rw [if_neg hei, mul_zero] at hi
    exact absurd rfl hi

/-- Non-instance criterion: for `q = 1` an A-typical formal `A`-module has the additive law (its
logarithm has only linear monomials, so it is `X`); no law with a non-linear logarithm is
`IsATypical K 1`.
Catalogue: ht-def-a-typical-formal-a-module. -/
theorem law_eq_of_isATypical_one {A R I : Type u} [CommRing A] [IsDomain A] [CommRing R]
    [Algebra A R] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (M : InfiniteDimFormalAModule A R I) (h : M.IsATypical K 1) (i : I) :
    M.law i = X (0, i) + X (1, i) := by
  classical
  obtain ⟨B', L, _, _, _, _, _, _, G, g, φ, ⟨hι, -, -, hlog, hlaw, -⟩, hmono⟩ := h
  have hg : g = X := by
    funext j
    ext e
    by_cases hd : e.degree < 2
    · exact hlog.2.1 j e hd
    · have h0 : coeff e (g j) = 0 := by
        by_contra hne
        obtain ⟨k, n, rfl⟩ := hmono j e hne
        rw [one_pow, Finsupp.degree_single] at hd
        omega
      rw [h0, coeff_X, if_neg]
      rintro rfl
      rw [Finsupp.degree_single] at hd
      omega
  have h1 := hlog.2.2.1 i
  rw [hg, subst_X (G.hasSubst_law.map _), subst_X (hasSubst_X_prod 0),
    subst_X (hasSubst_X_prod 1)] at h1
  have hG : G.law i = X (0, i) + X (1, i) := by
    ext e
    apply hι
    rw [← coeff_map, ← coeff_map, h1]
    simp only [map_add, map_X]
  calc M.law i = map (algebraMap R R) (M.law i) := by
        ext e; rw [coeff_map]; rfl
    _ = map φ (G.law i) := (hlaw i).symm
    _ = _ := by rw [hG, map_add, map_X, map_X]

namespace GmPrep

/-- `1 + X_j`, a unit of `ℤ⟦X_k, k ∈ τ⟧` (its constant coefficient is `1`). -/
def onePlusX {τ : Type*} (j : τ) : (MvPowerSeries τ ℤ)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + X j : MvPowerSeries τ ℤ)).unit

/-- The value of `onePlusX j` is `1 + X_j`. -/
theorem coe_onePlusX {τ : Type*} (j : τ) :
    (onePlusX j : MvPowerSeries τ ℤ) = 1 + X j :=
  IsUnit.unit_spec _

/-- A ring map sending `X` to `s` sends `(1 + X)^a - 1` to `(1 + s)^a - 1`. -/
theorem map_zpow_sub_one {S : Type*} [CommRing S] (φ : MvPowerSeries Unit ℤ →+* S) (V : Sˣ)
    (hV : (V : S) = 1 + φ (X ())) (a : ℤ) :
    φ ((↑(onePlusX () ^ a) : MvPowerSeries Unit ℤ) - 1) = ↑(V ^ a) - 1 := by
  have h : Units.map φ.toMonoidHom (onePlusX ()) = V :=
    Units.ext (by rw [Units.coe_map, coe_onePlusX, hV]; simp)
  rw [map_sub, map_one, ← h, ← map_zpow, Units.coe_map]
  rfl

/-- The law `F(X, Y) = X + Y + XY` of `𝔾̂ₘ`. -/
def mulLaw : Unit → MvPowerSeries (Fin 2 × Unit) ℤ :=
  fun i ↦ X (0, i) + X (1, i) + X (0, i) * X (1, i)

/-- `F(a, b) = a + b + ab` for the law of `𝔾̂ₘ`. -/
theorem subst₂_mulLaw {τ : Type*} (a b : Unit → MvPowerSeries τ ℤ) :
    subst₂ mulLaw a b = fun i ↦ a i + b i + a i * b i := by
  funext i
  have h : mulLaw i = ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) +
      MvPolynomial.X (0, i) * MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Unit) ℤ) :
        MvPowerSeries (Fin 2 × Unit) ℤ) := by
    simp [mulLaw]
  rw [subst₂, h, subst_coe]
  simp

/-- `X_s X_t` has no monomial of total degree `< 2`. -/
theorem coeff_X_mul_X {σ : Type*} (e : σ →₀ ℕ) (he : e.degree < 2) (s t : σ) :
    coeff e (X s * X t : MvPowerSeries σ ℤ) = 0 := by
  classical
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, if_neg]
  rintro rfl
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at he
  omega

/-- The endomorphisms `[a](X) = (1 + X)^a - 1` of `𝔾̂ₘ`, `a ∈ ℤ`. -/
def mulSmul (a : ℤ) : Unit → MvPowerSeries Unit ℤ :=
  fun _ ↦ ↑(onePlusX () ^ a) - 1

/-- `[a](0) = 0`. -/
theorem constantCoeff_mulSmul (a : ℤ) (i : Unit) : constantCoeff (mulSmul a i) = 0 := by
  rw [mulSmul, map_zpow_sub_one constantCoeff 1 (by simp) a, one_zpow, Units.val_one, sub_self]

/-- `(1 + X)^a` has constant coefficient `1`. -/
theorem constantCoeff_onePlusX_zpow (a : ℤ) :
    constantCoeff (↑(onePlusX () ^ a) : MvPowerSeries Unit ℤ) = 1 := by
  have h := constantCoeff_mulSmul a ()
  rw [mulSmul, map_sub, map_one, sub_eq_zero] at h
  exact h

/-- `[a](X)` is substitutable. -/
theorem hasSubst_mulSmul (a : ℤ) : HasSubst (mulSmul a) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_mulSmul a)

/-- `[a](g) = V^a - 1` when `V = 1 + g` is a unit. -/
theorem subst_mulSmul {τ : Type*} {g : Unit → MvPowerSeries τ ℤ} (hg : HasSubst g)
    (V : (MvPowerSeries τ ℤ)ˣ) (hV : (V : MvPowerSeries τ ℤ) = 1 + g ()) (a : ℤ) (i : Unit) :
    (mulSmul a i).subst g = ↑(V ^ a) - 1 := by
  have h := map_zpow_sub_one (substAlgHom (R := ℤ) hg).toRingHom V
    (by rw [hV]; simp [subst_X hg]) a
  change (↑(onePlusX () ^ a) - 1 : MvPowerSeries Unit ℤ).subst g = _
  rw [← coe_substAlgHom hg]
  exact h

/-- The linear coefficient of `(1 + X)^a` is `a`. -/
theorem coeff_one_onePlusX_zpow (a : ℤ) :
    coeff (Finsupp.single () 1) (↑(onePlusX () ^ a) : MvPowerSeries Unit ℤ) = a := by
  have hstep (n : ℤ) :
      coeff (Finsupp.single () 1) (↑(onePlusX () ^ (n + 1)) : MvPowerSeries Unit ℤ) =
        coeff (Finsupp.single () 1) (↑(onePlusX () ^ n) : MvPowerSeries Unit ℤ) + 1 := by
    have hm := coeff_add_mul_monomial (m := 0) (n := Finsupp.single () 1)
      (φ := (↑(onePlusX () ^ n) : MvPowerSeries Unit ℤ)) (1 : ℤ)
    rw [zero_add, mul_one, coeff_zero_eq_constantCoeff_apply, constantCoeff_onePlusX_zpow]
      at hm
    rw [zpow_add_one, Units.val_mul, coe_onePlusX, mul_add, mul_one, map_add, X_def, hm]
  induction a using Int.induction_on with
  | zero => simp [coeff_one]
  | succ n ih => rw [hstep, ih]
  | pred n ih =>
    have h := hstep (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    linarith

/-- The family `j ↦ X (k, j)` over a point is substitutable. -/
theorem hasSubst_X_fst {τ : Type*} (k : τ) :
    HasSubst fun j : Unit ↦ (X (k, j) : MvPowerSeries (τ × Unit) ℤ) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _

end GmPrep

open GmPrep in
/-- Inhabitant: the multiplicative formal group `𝔾̂ₘ`, `F(X, Y) = X + Y + XY`, as a formal
`ℤ`-module over `ℤ` (index set a point) with `[a]_F(X) = (1 + X)^a - 1`; its law is not the
additive one.
Catalogue: ht-def-formal-a-module-3. -/
def multiplicative_prepWitness : InfiniteDimFormalAModule ℤ ℤ Unit where
  law := mulLaw
  coeff_law i e he := by rw [mulLaw, map_add, map_add, coeff_X_mul_X e he, add_zero]
  hasSubst_law := hasSubst_of_constantCoeff_zero fun i ↦ by simp [mulLaw]
  assoc := by
    simp only [subst₂_mulLaw]
    funext i
    ring
  comm := by
    rw [subst₂_mulLaw]
    funext i
    simp only [mulLaw]
    ring
  smul := mulSmul
  constantCoeff_smul := constantCoeff_mulSmul
  hasSubst_smul := hasSubst_mulSmul
  smul_map_add a := by
    funext i
    have hl : HasSubst mulLaw := hasSubst_of_constantCoeff_zero fun i ↦ by simp [mulLaw]
    rw [subst_mulSmul hl (onePlusX (0, ()) * onePlusX (1, ()))
      (by rw [Units.val_mul, coe_onePlusX, coe_onePlusX, mulLaw]; ring) a i, subst₂_mulLaw]
    simp only []
    rw [subst_mulSmul (hasSubst_X_fst 0) (onePlusX (0, ())) (coe_onePlusX _) a i,
      subst_mulSmul (hasSubst_X_fst 1) (onePlusX (1, ())) (coe_onePlusX _) a i, mul_zpow,
      Units.val_mul]
    ring
  smul_add a b := by
    rw [subst₂_mulLaw]
    funext i
    simp only [mulSmul]
    rw [zpow_add, Units.val_mul]
    ring
  smul_mul a b := by
    funext i
    rw [subst_mulSmul (hasSubst_mulSmul b) (onePlusX () ^ b) (by simp [mulSmul]) a i]
    simp only [mulSmul]
    rw [mul_comm a b, zpow_mul]
  smul_one := by
    funext ⟨⟩
    simp [mulSmul, coe_onePlusX]
  coeff_smul a i e he := by
    obtain ⟨⟩ := i
    rw [Finsupp.unique_single e] at he ⊢
    rw [Finsupp.degree_single] at he
    generalize e default = n at he ⊢
    interval_cases n
    · rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_mulSmul]
      simp
    · rw [mulSmul, map_sub, coeff_one_onePlusX_zpow, coeff_C_mul, coeff_X, if_pos rfl]
      simp [coeff_one]

/-- The law of `𝔾̂ₘ` is not additive: the coefficient of `X Y` in `F(X, Y)` is `1`.
Catalogue: ht-def-formal-a-module-3. -/
theorem multiplicative_prepWitness_coeff_XY :
    coeff (Finsupp.single (0, ()) 1 + Finsupp.single (1, ()) 1)
      (multiplicative_prepWitness.law ()) = 1 := by
  classical
  change coeff _ (X (0, ()) + X (1, ()) + X (0, ()) * X (1, ()) : MvPowerSeries _ ℤ) = 1
  rw [X_def, X_def, monomial_mul_monomial, map_add, map_add, coeff_monomial, coeff_monomial,
    coeff_monomial, if_pos rfl, if_neg, if_neg]
  · simp
  · intro h
    have := congrArg Finsupp.degree h
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at this
    omega
  · intro h
    have := congrArg Finsupp.degree h
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at this
    omega

/-- Inhabitant: the Frobenius `X_j ↦ X_j²`, a non-identity endomorphism of the additive formal
`ℤ`-module over `𝔽₂` with index set `ℕ` (`(X + Y)² = X² + Y²`, `(aX)² = aX²` over `𝔽₂`).
Catalogue: ht-def-category-of-formal-a-modules. -/
def frobeniusHom_prepWitness : Hom (additive ℤ (ZMod 2) ℕ) (additive ℤ (ZMod 2) ℕ) where
  toFun j := X j ^ 2
  constantCoeff_toFun j := by simp
  hasSubst := HasSubst.X_pow two_ne_zero
  map_add := by
    funext j
    change (X j ^ 2 : MvPowerSeries ℕ (ZMod 2)).subst (fun i ↦ X (0, i) + X (1, i)) =
      subst₂ (fun i ↦ X (0, i) + X (1, i)) _ _ j
    rw [subst₂_add_zmod2, subst_X_sq_zmod2, subst_X_sq_zmod2, subst_X_sq_zmod2, add_sq_zmod2]
  map_smul a := by
    funext j
    change (X j ^ 2 : MvPowerSeries ℕ (ZMod 2)).subst
        (fun i ↦ C (algebraMap ℤ (ZMod 2) a) * X i) =
      (C (algebraMap ℤ (ZMod 2) a) * X j : MvPowerSeries ℕ (ZMod 2)).subst fun i ↦ X i ^ 2
    have hc (c : ZMod 2) : c ^ 2 = c := by fin_cases c <;> rfl
    rw [subst_X_sq_zmod2, subst_C_mul_X_zmod2, mul_pow, ← map_pow, hc]

/-- Inhabitant: `𝔾̂ₘ` as an object of the category `FG^ℤ_ℤ` of formal `ℤ`-modules over `ℤ`.
Catalogue: ht-def-category-of-formal-a-modules. -/
def multiplicativeObj_prepWitness : FormalAModuleCat.{0} ℤ ℤ := ⟨Unit, multiplicative_prepWitness⟩

end InfiniteDimFormalAModule.Sanity
