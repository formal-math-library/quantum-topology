import Canon.RingTheory.AdicCompletion.Derived
import Canon.RingTheory.AdicCompletion.DerivedComplete
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

noncomputable section

open CategoryTheory

universe w u v

namespace Module

variable {A : Type u} [CommRing A]

/-- Degenerate case `J = 0`: `rlimTowerMap 0 = id`, so every module is derived `0`-complete.
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
theorem isDerivedComplete_bot (M : Type v) [AddCommGroup M] [Module A M] :
    IsDerivedComplete A (⊥ : Ideal A) M := by
  intro f hf
  rw [Ideal.mem_bot] at hf
  subst hf
  have h : rlimTowerMap (M := M) (0 : A) = LinearMap.id :=
    LinearMap.ext fun m => funext fun n => by
      simp only [rlimTowerMap_apply, zero_smul, sub_zero, LinearMap.id_coe, id_eq]
  rw [h]
  exact Function.bijective_id

/-- Helper (not a catalogued proposition): a module on which `f • f • x = 0` for every `f ∈ J`
is derived `J`-complete (the inverse of `rlimTowerMap f` is `(y_n) ↦ (y_n + f • y_{n+1})`). -/
theorem isDerivedComplete_of_smul_smul_eq_zero {M : Type v} [AddCommGroup M] [Module A M]
    (J : Ideal A) (h : ∀ f ∈ J, ∀ x : M, f • f • x = 0) : IsDerivedComplete A J M := by
  intro f hf
  refine ⟨(injective_iff_map_eq_zero _).2 fun m hm => funext fun n => ?_,
    fun y => ⟨fun n => y n + f • y (n + 1), funext fun n => ?_⟩⟩
  · have h1 := congrFun hm n
    have h2 := congrFun hm (n + 1)
    simp only [rlimTowerMap_apply, Pi.zero_apply, sub_eq_zero] at h1 h2
    rw [Pi.zero_apply, h1, h2, h f hf]
  · simp only [rlimTowerMap_apply, smul_add, h f hf, add_zero, add_sub_cancel_right]

/-- `ℤ/4` is a derived `2`-complete `ℤ`-module (`2` is nilpotent on it).
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
theorem isDerivedComplete_zmod_four : IsDerivedComplete ℤ (Ideal.span {(2 : ℤ)}) (ZMod 4) := by
  refine isDerivedComplete_of_smul_smul_eq_zero _ fun f hf x => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hf
  rw [smul_smul, show 2 * c * (2 * c) = ((4 : ℕ) : ℤ) * (c * c) by push_cast; ring, mul_smul,
    natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- `ℤ` is not derived `3`-complete: `lim¹(⋯ →3 ℤ →3 ℤ) = ℤ₃/ℤ ≠ 0`; the constant sequence `1`
is not of the form `m_n - 3 m_{n+1}` (that would force `2 m_0 + 1 = 0`).
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
theorem not_isDerivedComplete_int : ¬ IsDerivedComplete ℤ (Ideal.span {(3 : ℤ)}) ℤ := by
  intro h
  obtain ⟨m, hm⟩ := (h 3 (Ideal.mem_span_singleton_self 3)).2 (fun _ => 1)
  have hrec : ∀ n, m n = 1 + 3 * m (n + 1) := fun n => by
    have := congrFun hm n
    simp only [rlimTowerMap_apply, smul_eq_mul] at this
    linarith
  have key : ∀ k : ℕ, 2 * m 0 + 1 = 3 ^ k * (2 * m k + 1) := by
    intro k
    induction k with
    | zero => simp only [pow_zero, one_mul]
    | succ k ih => rw [ih, hrec k, pow_succ]; ring
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * m 0 + 1 := ⟨_, rfl⟩
  have hne : N ≠ 0 := by omega
  have hdvd : (3 : ℤ) ^ N.natAbs ∣ N := by subst hN; exact ⟨_, key _⟩
  have h3 := Int.natAbs_dvd_natAbs.2 hdvd
  rw [Int.natAbs_pow] at h3
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hne) h3
  have hlt : N.natAbs < 3 ^ N.natAbs := Nat.lt_pow_self (by norm_num)
  norm_num at hle
  omega

/-- `ℚ` is not derived `2`-complete over `ℤ`: `(2^{-n})_n` is a nonzero element of
`lim(⋯ →2 ℚ →2 ℚ)`.
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
theorem not_isDerivedComplete_rat : ¬ IsDerivedComplete ℤ (Ideal.span {(2 : ℤ)}) ℚ := by
  intro h
  have hm : rlimTowerMap (M := ℚ) (2 : ℤ) (fun n => (1 / 2 : ℚ) ^ n) = 0 := by
    funext n
    simp only [rlimTowerMap_apply, Pi.zero_apply, pow_succ, zsmul_eq_mul]
    ring
  have := congrFun ((h 2 (Ideal.mem_span_singleton_self 2)).1 (hm.trans (map_zero _).symm)) 0
  simp only [one_div, pow_zero, Pi.zero_apply, one_ne_zero] at this

open Polynomial in
/-- Helper (not a catalogued proposition): `lim(⋯ →f M →f M) = ker (rlimTowerMap f)` vanishes iff
`Hom_A(A_f, M) = 0`. A map `g : A_f → M` gives the sequence `(g(f^{-n}))_n` in the kernel; a
kernel sequence `(m_n)` gives the map `A_f ≅ A[X]/(fX - 1) → M`, `X^n ↦ m_n`. -/
theorem injective_rlimTowerMap_iff_forall_linearMap_eq_zero (M : Type v) [AddCommGroup M]
    [Module A M] (f : A) :
    Function.Injective (rlimTowerMap (M := M) f) ↔
      ∀ g : Localization.Away f →ₗ[A] M, g = 0 := by
  set S := Localization.Away f
  constructor
  · intro hinj g
    have hm : rlimTowerMap f (fun n => g (IsLocalization.Away.invSelf (S := S) f ^ n)) = 0 := by
      funext n
      have hs : algebraMap A S f * IsLocalization.Away.invSelf (S := S) f ^ (n + 1) =
          IsLocalization.Away.invSelf (S := S) f ^ n := by
        rw [pow_succ, mul_comm (_ ^ n), ← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
      rw [rlimTowerMap_apply, Pi.zero_apply, ← map_smul, ← map_sub, Algebra.smul_def, hs, sub_self,
        map_zero]
    have hz := hinj (hm.trans (map_zero _).symm)
    refine LinearMap.ext fun x => ?_
    obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj f x
    have : x = a • IsLocalization.Away.invSelf (S := S) f ^ n := by
      rw [Algebra.smul_def, ← hx, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow,
        mul_one]
    rw [this, map_smul, show g _ = 0 from congrFun hz n, smul_zero, LinearMap.zero_apply]
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    have hrec : ∀ n, m n = f • m (n + 1) := fun n => by
      simpa only [rlimTowerMap_apply, Pi.zero_apply, sub_eq_zero] using congrFun hm n
    let L : A[X] →ₗ[A] M := Polynomial.lsum fun n => LinearMap.toSpanSingleton A M (m n)
    have hL : ∀ n a, L (monomial n a) = a • m n := fun n a => by
      simp only [L, Polynomial.lsum_apply, LinearMap.toSpanSingleton_apply, zero_smul,
        Polynomial.sum_monomial_index]
    have hker : ∀ q : A[X], L (q * (C f * X - 1)) = 0 := fun q => by
      induction q using Polynomial.induction_on' with
      | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
      | monomial n a =>
        have hmon : monomial n a * (C f * X - 1) = monomial (n + 1) (a * f) - monomial n a := by
          rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, pow_succ]
          ring
        rw [hmon, map_sub, hL, hL, mul_smul, ← hrec, sub_self]
    let p : A[X] := C f * X - 1
    let π : A[X] →ₗ[A] AdjoinRoot p := (aeval (AdjoinRoot.root p)).toLinearMap
    have hπ : Function.Surjective π := fun y => by
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
      exact ⟨q, AdjoinRoot.aeval_eq q⟩
    have hle : LinearMap.ker π ≤ LinearMap.ker L := fun q hq => by
      obtain ⟨r, rfl⟩ := AdjoinRoot.mk_eq_zero.1 ((AdjoinRoot.aeval_eq q).symm.trans hq)
      rw [LinearMap.mem_ker, mul_comm]
      exact hker r
    let g : S →ₗ[A] M := (LinearMap.ker π).liftQ L hle ∘ₗ
      (π.quotKerEquivOfSurjective hπ).symm.toLinearMap ∘ₗ
      (Localization.awayEquivAdjoin f).toLinearEquiv.toLinearMap
    have hinv : Localization.awayEquivAdjoin f (IsLocalization.Away.invSelf (S := S) f) =
        AdjoinRoot.root p := by
      set e := Localization.awayEquivAdjoin f
      calc e (IsLocalization.Away.invSelf f)
          = e (IsLocalization.Away.invSelf f) * (AdjoinRoot.of p f * AdjoinRoot.root p) := by
            rw [AdjoinRoot.root_isInv, mul_one]
        _ = e (algebraMap A S f * IsLocalization.Away.invSelf f) * AdjoinRoot.root p := by
            rw [map_mul, AlgEquiv.commutes, ← AdjoinRoot.algebraMap_eq]; ring
        _ = AdjoinRoot.root p := by rw [IsLocalization.Away.mul_invSelf, map_one, one_mul]
    funext n
    have hg : g (IsLocalization.Away.invSelf (S := S) f ^ n) = m n := by
      have h1 : π (X ^ n) = AdjoinRoot.root p ^ n := by
        simp only [π, AlgHom.toLinearMap_apply, map_pow, aeval_X]
      have h2 : (π.quotKerEquivOfSurjective hπ).symm (AdjoinRoot.root p ^ n) =
          Submodule.Quotient.mk (X ^ n) := by
        rw [LinearEquiv.symm_apply_eq, ← h1]
        rfl
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
        map_pow, hinv, h2, Submodule.liftQ_apply, ← monomial_one_right_eq_X_pow, hL, one_smul]
    rw [← hg, h g, LinearMap.zero_apply, Pi.zero_apply]

/-- `Ext^0` half of the agreement with `DerivedCategory.IsDerivedComplete` of
`Canon.RingTheory.AdicCompletion.Derived` on `M[0]`: for `f : A`, `lim(⋯ →f M →f M) = 0` (the
injectivity half of `IsDerivedComplete`) iff `Hom_{D(A)}(A_f[0], M[0][0]) = 0` (the `n = 0`
clause of `DerivedCategory.IsDerivedComplete`); `singleFunctor 0` is fully faithful, so both say
`Hom_A(A_f, M) = 0`.
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
theorem injective_rlimTowerMap_iff_singleFunctor_hom_eq_zero
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] (M : Type u) [AddCommGroup M] [Module A M]
    (f : A) :
    Function.Injective (rlimTowerMap (M := M) f) ↔
      ∀ φ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (Localization.Away f)) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M))⟦(0 : ℤ)⟧,
        φ = 0 := by
  rw [injective_rlimTowerMap_iff_forall_linearMap_eq_zero]
  set F := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  set e := (shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).app (F.obj (ModuleCat.of A M))
  constructor
  · intro h φ
    rw [← cancel_mono e.hom, Limits.zero_comp]
    obtain ⟨g, hg⟩ := F.map_surjective (φ ≫ e.hom)
    rw [← hg, show g = 0 from ModuleCat.hom_ext (by rw [h g.hom, ModuleCat.hom_zero]),
      F.map_zero]
  · intro h g
    have h0 : F.map (ModuleCat.ofHom g) = 0 :=
      (cancel_mono e.inv).1 (by rw [h (F.map (ModuleCat.ofHom g) ≫ e.inv), Limits.zero_comp])
    have h1 : ModuleCat.ofHom g = 0 := F.map_injective (h0.trans (F.map_zero _ _).symm)
    rw [← ModuleCat.hom_ofHom g, h1, ModuleCat.hom_zero]

/-- `Ext^0` half of the agreement, on the definitions: a derived `J`-complete `A`-module `M`
satisfies the `n = 0` clause of `DerivedCategory.IsDerivedComplete J M[0]`,
`Hom_{D(A)}(A_f[0], M[0][0]) = 0` for every `f ∈ J`.
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
theorem IsDerivedComplete.singleFunctor_hom_eq_zero [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    {J : Ideal A} {M : Type u} [AddCommGroup M] [Module A M] (hM : IsDerivedComplete A J M)
    (f : A) (hf : f ∈ J)
    (φ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (Localization.Away f)) ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M))⟦(0 : ℤ)⟧) :
    φ = 0 :=
  (injective_rlimTowerMap_iff_singleFunctor_hom_eq_zero M f).1 (hM f hf).1 φ

end Module

namespace Algebra

/-- Degenerate case `n = 0`: the zero ring, the empty product, is an ind-(Zariski localization)
of every ring (the tuples need not generate the unit ideal).
Catalogue: nt-def-ind-zariski-localization. -/
theorem isIndZariskiLocalization_punit (A : Type u) [CommRing A] :
    IsIndZariskiLocalization A PUnit.{u + 1} := by
  have h : RingHom.IsZariskiLocalization (algebraMap A PUnit.{u + 1}) :=
    ⟨0, Fin.elim0,
      { toFun := fun _ => 0
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun x => funext fun i => i.elim0
        map_mul' := fun _ _ => funext fun i => i.elim0
        map_add' := fun _ _ => funext fun i => i.elim0 },
      RingHom.ext fun _ => funext fun i => i.elim0⟩
  exact MorphismProperty.le_ind _ _ h

/-- `ℤ → ℤ × ℤ = ℤ_1 × ℤ_1` is an ind-(Zariski localization): a product of two localizations,
not a single one (`ℤ × ℤ` is not a filtered colimit of the domains `ℤ_f` and `0`).
Catalogue: nt-def-ind-zariski-localization. -/
theorem isIndZariskiLocalization_int_prod : IsIndZariskiLocalization ℤ (ℤ × ℤ) := by
  let e₁ : ℤ ≃+* Localization.Away (1 : ℤ) :=
    (IsLocalization.atOne ℤ (Localization.Away (1 : ℤ))).toRingEquiv
  have h : RingHom.IsZariskiLocalization (algebraMap ℤ (ℤ × ℤ)) :=
    ⟨2, fun _ => 1,
      (RingEquiv.prodCongr e₁ e₁).trans
        (RingEquiv.piFinTwo fun _ => Localization.Away (1 : ℤ)).symm,
      RingHom.ext_int _ _⟩
  exact MorphismProperty.le_ind _ _ h

/-- Test (faithful flatness iff the tuples generate the unit ideal), concrete instance:
`ℤ[1/2] = ℤ_2` is an ind-(Zariski localization) of `ℤ`, presented by the tuple `(2)`, which
does not generate the unit ideal, and `ℤ[1/2]` is not faithfully flat over `ℤ`
(`2 · ℤ[1/2] = ℤ[1/2]`).
Catalogue: nt-def-ind-zariski-localization. -/
theorem isIndZariskiLocalization_away_two_not_faithfullyFlat :
    IsIndZariskiLocalization ℤ (Localization.Away (2 : ℤ)) ∧
      ¬ Module.FaithfullyFlat ℤ (Localization.Away (2 : ℤ)) := by
  refine ⟨?_, fun hff => ?_⟩
  · have h : RingHom.IsZariskiLocalization (algebraMap ℤ (Localization.Away (2 : ℤ))) :=
      ⟨1, fun _ => 2, (RingEquiv.piUnique fun _ : Fin 1 => Localization.Away (2 : ℤ)).symm,
        RingHom.ext_int _ _⟩
    exact MorphismProperty.le_ind _ _ h
  · have hI : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
      omega
    refine ((Module.FaithfullyFlat.iff_flat_and_proper_ideal ℤ _).1 hff).2 _ hI
      (Submodule.eq_top_iff'.2 fun x => ?_)
    have hx : x = (2 : ℤ) • (IsLocalization.Away.invSelf (2 : ℤ) * x) := by
      rw [zsmul_eq_mul, Int.cast_ofNat, ← mul_assoc]
      have := IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)
      rw [map_ofNat] at this
      rw [this, one_mul]
    rw [hx]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) Submodule.mem_top

/-- Non-instance: `ℤ → ℤ/2` is not an ind-(Zariski localization). If `2 = 0` in a filtered
colimit `B` of rings `D_j ≅ ∏ ℤ_{f_i}`, then `2 = 0` in some `D_k`, so every `f_i` is `0`, every
`ℤ_{f_i}` is `0`, `D_k = 0` and `B = 0`; but `ℤ/2 ≠ 0`.
Catalogue: nt-def-ind-zariski-localization. -/
theorem not_isIndZariskiLocalization_zmod_two : ¬ IsIndZariskiLocalization ℤ (ZMod 2) := by
  rintro ⟨J, _, _, D, t, s, hc, ht⟩
  have hc' := Limits.isColimitOfPreserves (forget CommRingCat) hc
  obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
  obtain ⟨k, g, hk⟩ := (Limits.Types.FilteredColimit.isColimit_eq_iff' hc' (2 : D.obj j) 0).1 (by
    change (s.app j).hom 2 = (s.app j).hom 0
    rw [map_ofNat, map_zero]
    rfl)
  have h2 : (2 : D.obj k) = 0 := by
    have : (D.map g).hom 2 = (D.map g).hom 0 := hk
    rwa [map_ofNat, map_zero] at this
  have hz : RingHom.IsZariskiLocalization (A := ℤ) (B := D.obj k) (t.app k).hom := (ht k).1
  obtain ⟨n, fs, e, -⟩ := hz
  have h1 : (1 : ∀ i, Localization.Away (fs i)) = 0 := funext fun i => by
    have h2i : algebraMap ℤ (Localization.Away (fs i)) 2 = 0 := by
      simpa only [map_ofNat, map_zero, Pi.ofNat_apply, Pi.zero_apply] using
        congrFun (congrArg e h2) i
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (fs i)) _ 2).1 h2i
    have hf : fs i = 0 := pow_eq_zero_iff'.1 ((mul_eq_zero.1 hm).resolve_right two_ne_zero) |>.1
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (fs i)) (fs i)
    have h0 := congrArg (algebraMap ℤ (Localization.Away (fs i))) hf
    rw [map_zero] at h0
    rw [h0] at hu
    simpa only [Pi.one_apply, Pi.zero_apply] using (isUnit_zero_iff.1 hu).symm
  have h1k : (1 : D.obj k) = 0 := e.injective (by rw [map_one, map_zero, h1])
  have : (s.app k).hom 1 = (s.app k).hom 0 := by rw [h1k]
  rw [map_one, map_zero] at this
  have h10 : (1 : ZMod 2) = 0 := this
  exact absurd h10 (by decide)

end Algebra
