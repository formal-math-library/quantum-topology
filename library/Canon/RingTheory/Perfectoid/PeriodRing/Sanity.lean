import Canon.Lemmas.ComplementaryLemmas.ACrysPerfect
import Canon.RingTheory.Perfectoid.PeriodRing
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.NumberTheory.Padics.Complex

universe u

open WittVector
open scoped ChangeOfRings

set_option backward.isDefEq.respectTransparency false

local notation "𝔇" R:max p:max => DividedPowerEnvelope (RingHom.ker (fontaineTheta R p))

local notation "𝔇ᶜ" R:max p:max hp:max => CompatibleDividedPowerEnvelope
  (RingHom.ker (fontaineTheta R p)) p (RingHom.mem_ker.mpr (Eq.trans (map_natCast _ p) hp))

noncomputable section

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- `θ([x]) = x♯` on Teichmüller lifts, in `R = R⁺[1/ϖ]`. -/
theorem fontaineThetaAwayTeichmuller_teichmuller (ϖ x : PreTilt R p) :
    fontaineThetaAwayTeichmuller R p ϖ (algebraMap _ _ (teichmuller p x)) =
      algebraMap R _ x.untilt := by
  rw [fontaineThetaAwayTeichmuller, Localization.awayLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, fontaineTheta_teichmuller]

/-- Degenerate case: for `ϖ♭ = 0` the ring `B_dR⁺(R)` is the zero ring. -/
theorem BDeRhamPlusTate.subsingleton_zero : Subsingleton (BDeRhamPlusTate R p 0) := by
  have h0 : algebraMap (WittVector p (PreTilt R p))
      (Localization.Away (teichmuller p (0 : PreTilt R p))) (teichmuller p 0) = 0 :=
    (congrArg (algebraMap _ _) (teichmuller_zero (p := p) (R := PreTilt R p))).trans (map_zero _)
  have hL : (0 : Localization.Away (teichmuller p (0 : PreTilt R p))) = 1 := by
    have := IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (teichmuller p (0 : PreTilt R p))) (teichmuller p (0 : PreTilt R p))
    rwa [h0, isUnit_zero_iff] at this
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (algebraMap (Localization.Away (teichmuller p (0 : PreTilt R p)))
    (BDeRhamPlusTate R p 0)), hL, map_one]

/-- Characterisation: `Fil⁰ B_dR⁺ = B_dR⁺` and `ker θ ⊆ Fil¹ B_dR⁺`. -/
theorem BDeRhamPlusTate.fil_zero_and_ker_le_fil_one (ϖ : PreTilt R p) :
    BDeRhamPlusTate.fil R p ϖ 0 = ⊤ ∧ ∀ x ∈ RingHom.ker (fontaineThetaAwayTeichmuller R p ϖ),
      algebraMap _ (BDeRhamPlusTate R p ϖ) x ∈ BDeRhamPlusTate.fil R p ϖ 1 :=
  ⟨by rw [BDeRhamPlusTate.fil, pow_zero, Ideal.one_eq_top], fun x hx => by
    rw [BDeRhamPlusTate.fil, pow_one]; exact Ideal.mem_map_of_mem _ hx⟩

namespace DividedPowerEnvelope

variable {A : Type u} [CommRing A] {I : Ideal A}

theorem algebraMap_eq_mk (a : A) :
    algebraMap A (DividedPowerEnvelope I) a =
      Ideal.Quotient.mk _ (algebraMap A (DividedPowerAlgebra A I) a) := rfl

theorem dpow_zero (x : I) : dpow 0 x = 1 := by
  rw [dpow, DividedPowerAlgebra.dp_zero, map_one]

theorem dpow_one (x : I) : dpow 1 x = algebraMap A (DividedPowerEnvelope I) x := by
  rw [dpow, algebraMap_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨x, rfl⟩

theorem dpow_mul (x : I) (n m : ℕ) :
    dpow n x * dpow m x = ((n + m).choose n : DividedPowerEnvelope I) * dpow (n + m) x := by
  rw [dpow, dpow, dpow, ← map_mul, DividedPowerAlgebra.dp_mul, nsmul_eq_mul, map_mul,
    map_natCast]

/-- Characterisation: `n! γ_n(x) = xⁿ` in `D_A(I)`. -/
theorem factorial_mul_dpow (x : I) (n : ℕ) :
    (n.factorial : DividedPowerEnvelope I) * dpow n x =
      algebraMap A (DividedPowerEnvelope I) x ^ n := by
  rw [← dpow_one, dpow, dpow, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, ← map_pow,
    DividedPowerAlgebra.natFactorial_mul_dp_eq]

/-- Characterisation: `D_A(I)` is a thickening of `A/I`: there is a map `D_A(I) → A/I` under `A`
killing every `γ_n(x)` with `n ≥ 1`. -/
theorem exists_toQuotient :
    ∃ f : DividedPowerEnvelope I →+* A ⧸ I,
      f.comp (algebraMap A (DividedPowerEnvelope I)) = Ideal.Quotient.mk I ∧
      ∀ (n : ℕ) (x : I), 0 < n → f (dpow n x) = 0 := by
  let g : DividedPowerAlgebra A I →ₐ[A] A ⧸ I := DividedPowerAlgebra.lift'
    (f := fun nm : ℕ × I => if nm.1 = 0 then 1 else 0) (fun _ => if_pos rfl)
    (fun n r x => by
      change (if n = 0 then (1 : A ⧸ I) else 0) = r ^ n • (if n = 0 then 1 else 0)
      split_ifs with h
      · rw [h, pow_zero, one_smul]
      · rw [smul_zero])
    (fun n m x => by
      change (if n = 0 then (1 : A ⧸ I) else 0) * (if m = 0 then 1 else 0) =
        (n + m).choose n • (if n + m = 0 then 1 else 0)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [if_pos rfl, Nat.choose_zero_right, one_smul, mul_one]
        · rw [if_neg hm.ne', if_neg (show 0 + m ≠ 0 by omega), mul_zero, smul_zero]
      · rw [if_neg hn.ne', if_neg (show n + m ≠ 0 by omega), zero_mul, smul_zero])
    (fun n x y => by
      change (if n = 0 then (1 : A ⧸ I) else 0) = ∑ k ∈ Finset.antidiagonal n,
        (if k.1 = 0 then 1 else 0) * (if k.2 = 0 then 1 else 0)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, if_pos rfl, mul_one]
      · rw [if_neg hn.ne']
        refine (Finset.sum_eq_zero fun k hk => ?_).symm
        rw [Finset.mem_antidiagonal] at hk
        split_ifs with ha hb <;> first | omega | rw [mul_zero] | rw [zero_mul])
  refine ⟨Ideal.Quotient.lift _ g.toRingHom fun r hr => ?_, RingHom.ext fun a => ?_,
    fun n x hn => ?_⟩
  · refine (Ideal.span_le (I := RingHom.ker _).mpr ?_) hr
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, DividedPowerAlgebra.lift'_apply_dp, AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr x.2, sub_zero]
    exact if_neg one_ne_zero
  · rw [RingHom.comp_apply, algebraMap_eq_mk, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
  · rw [dpow, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      DividedPowerAlgebra.lift'_apply_dp]
    exact if_neg hn.ne'

/-- Degenerate case: `D_A(0) = A`, i.e. `A → D_A(⊥)` is bijective. -/
theorem algebraMap_bot_bijective :
    Function.Bijective (algebraMap A (DividedPowerEnvelope (⊥ : Ideal A))) := by
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · obtain ⟨f, hf, -⟩ := exists_toQuotient (I := (⊥ : Ideal A))
    have h' := congrArg f h
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hf, Ideal.Quotient.eq, Ideal.mem_bot,
      sub_eq_zero] at h'
    exact h'
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction z using DividedPowerAlgebra.induction_on with
    | C a => exact ⟨a, rfl⟩
    | add f g hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
    | dp f n m hf =>
      obtain ⟨a, ha⟩ := hf
      obtain rfl : m = 0 := Subtype.ext (Ideal.mem_bot.mp m.2)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨a, by rw [ha, map_mul, DividedPowerAlgebra.dp_zero, map_one, mul_one]⟩
      · exact ⟨0, by rw [map_zero, map_mul, DividedPowerAlgebra.dp_null_of_ne_zero hn.ne',
          map_zero, mul_zero]⟩

theorem map_algebraMap (f : A →+* A) (hf : ∀ x ∈ I, f x ∈ I) (a : A) :
    map f hf (algebraMap A (DividedPowerEnvelope I) a) =
      algebraMap A (DividedPowerEnvelope I) (f a) := by
  rw [algebraMap_eq_mk, map, Ideal.Quotient.lift_mk]
  exact @AlgHom.commutes A (DividedPowerAlgebra A I) (DividedPowerEnvelope I) _ _ _ _
    ((algebraMap A (DividedPowerEnvelope I)).comp f).toAlgebra _ a

end DividedPowerEnvelope

theorem CompatibleDividedPowerEnvelope.algebraMap_eq_mk {A : Type u} [CommRing A]
    {I : Ideal A} {p : ℕ} {hpI : (p : A) ∈ I} (a : A) :
    algebraMap A (CompatibleDividedPowerEnvelope I p hpI) a =
      Ideal.Quotient.mk _ (algebraMap A (DividedPowerAlgebra A I) a) := rfl

theorem CompatibleDividedPowerEnvelope.map_algebraMap {A : Type u} [CommRing A] {I : Ideal A}
    {p : ℕ} {hpI : (p : A) ∈ I} (f : A →+* A) (hf : ∀ x ∈ I, f x ∈ I) (a : A) :
    CompatibleDividedPowerEnvelope.map f hf
        (algebraMap A (CompatibleDividedPowerEnvelope I p hpI) a) =
      algebraMap A (CompatibleDividedPowerEnvelope I p hpI) (f a) := by
  rw [CompatibleDividedPowerEnvelope.algebraMap_eq_mk, CompatibleDividedPowerEnvelope.map,
    Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.comp_apply,
    ← DividedPowerEnvelope.algebraMap_eq_mk, DividedPowerEnvelope.map_algebraMap,
    DividedPowerEnvelope.algebraMap_eq_mk, Ideal.Quotient.factor_mk]
  rfl

namespace CompatibleDividedPowerEnvelope

variable {A : Type u} [CommRing A] {I : Ideal A} {p : ℕ} {hpI : (p : A) ∈ I}

theorem mk_dpow (n : ℕ) (x : I) :
    mk I p hpI (DividedPowerEnvelope.dpow n x) = dpow n x := by
  rw [DividedPowerEnvelope.dpow, mk, Ideal.Quotient.factor_mk, dpow]

/-- Characterisation: the `p`-compatibility relations `u_n γ_n(p) = p^(n - v_p(n!))`,
`u_n = n!/p^(v_p(n!))`, hold in the compatible envelope. -/
theorem natCast_mul_dpow (n : ℕ) :
    ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : CompatibleDividedPowerEnvelope I p hpI) *
        dpow n ⟨(p : A), hpI⟩ =
      (p : CompatibleDividedPowerEnvelope I p hpI) ^ (n - padicValNat p n.factorial) := by
  have hmem : ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : DividedPowerAlgebra A I) *
        DividedPowerAlgebra.dp A n ⟨(p : A), hpI⟩ -
      (p : DividedPowerAlgebra A I) ^ (n - padicValNat p n.factorial) ∈
      (Ideal.span (Set.range fun n : ℕ =>
        ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : DividedPowerEnvelope I) *
            DividedPowerEnvelope.dpow n (⟨p, hpI⟩ : I) -
          (p : DividedPowerEnvelope I) ^ (n - padicValNat p n.factorial))).comap
        (Ideal.Quotient.mk _) := by
    rw [Ideal.mem_comap, map_sub, map_mul, map_natCast, map_pow, map_natCast]
    exact Ideal.subset_span ⟨n, rfl⟩
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_mul, map_natCast, map_pow, map_natCast, sub_eq_zero] at h
  exact h

/-- Characterisation: `γ_n(p) = pⁿ/n!`, i.e. `γ_n(p) = u_n⁻¹ p^(n - v_p(n!))`, in the compatible
envelope whenever `u_n = n!/p^(v_p(n!))` is a unit of `A`. -/
theorem dpow_self_eq (n : ℕ)
    (hu : IsUnit ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : A)) :
    dpow n ⟨(p : A), hpI⟩ = algebraMap A (CompatibleDividedPowerEnvelope I p hpI)
      (↑hu.unit⁻¹ * (p : A) ^ (n - padicValNat p n.factorial)) := by
  rw [map_mul, map_pow, map_natCast, ← natCast_mul_dpow, ← mul_assoc,
    ← map_natCast (algebraMap A (CompatibleDividedPowerEnvelope I p hpI))
      (n.factorial / p ^ padicValNat p n.factorial), ← map_mul, hu.val_inv_mul, map_one,
    one_mul]

end CompatibleDividedPowerEnvelope

/-- Characterisation: `(p - 1)! γ_p(p) = p^(p - 1)` in `A_crys(S)` for `pS = 0` (the relation
`u_p γ_p(p) = p^(p - v_p(p!))` at `n = p`; `γ_p(p) = p^(p-1)/(p-1)!`). -/
theorem ACrysCompatible.factorial_pred_mul_dpow_self (hp : (p : R) = 0) :
    ((p - 1).factorial : ACrysCompatible R p hp) *
        algebraMap (𝔇ᶜ R p hp) (ACrysCompatible R p hp) (CompatibleDividedPowerEnvelope.dpow p
          ⟨(p : WittVector p (PreTilt R p)),
            RingHom.mem_ker.mpr (Eq.trans (map_natCast _ p) hp)⟩) =
      (p : ACrysCompatible R p hp) ^ (p - 1) := by
  have hv : padicValNat p p.factorial = 1 := by
    have h := padicValNat_factorial_mul (p := p) 1
    rwa [mul_one, Nat.factorial_one, padicValNat_one_right, zero_add] at h
  have hu : p.factorial / p ^ padicValNat p p.factorial = (p - 1).factorial := by
    rw [hv, pow_one, ← Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero,
      Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  have h : ((p - 1).factorial : 𝔇ᶜ R p hp) * CompatibleDividedPowerEnvelope.dpow p
      ⟨(p : WittVector p (PreTilt R p)), RingHom.mem_ker.mpr (Eq.trans (map_natCast _ p) hp)⟩ =
      (p : 𝔇ᶜ R p hp) ^ (p - 1) := by
    have h := CompatibleDividedPowerEnvelope.natCast_mul_dpow
      (I := RingHom.ker (fontaineTheta R p))
      (hpI := RingHom.mem_ker.mpr (Eq.trans (map_natCast _ p) hp)) p
    rw [hu, hv] at h
    exact h
  rw [← map_natCast (algebraMap (𝔇ᶜ R p hp) (ACrysCompatible R p hp)) (p - 1).factorial,
    ← map_mul, h, map_pow]
  exact congrArg (· ^ (p - 1)) (map_natCast _ p)

/-- Characterisation: `A_crys(R)` is `p`-adically complete. -/
theorem ACrys.isAdicComplete : IsAdicComplete (Ideal.span {(p : ACrys R p)}) (ACrys R p) :=
  inferInstance

/-- Characterisation: `xⁿ ∈ n! A_crys(R)` for `x ∈ ker θ` (e.g. `ξᵖ/p!` exists in `A_crys(R)`). -/
theorem ACrys.exists_factorial_mul_eq_pow (x : WittVector p (PreTilt R p))
    (hx : x ∈ RingHom.ker (fontaineTheta R p)) (n : ℕ) :
    ∃ y : ACrys R p, (n.factorial : ACrys R p) * y =
      algebraMap (𝔇 R p) (ACrys R p) (algebraMap _ (𝔇 R p) x) ^ n :=
  ⟨algebraMap (DividedPowerEnvelope (RingHom.ker (fontaineTheta R p))) (ACrys R p)
    (DividedPowerEnvelope.dpow n ⟨x, hx⟩), by
    rw [← map_natCast (algebraMap (𝔇 R p) (ACrys R p)), ← map_mul,
      DividedPowerEnvelope.factorial_mul_dpow, map_pow]⟩

theorem AdicCompletion.mapRingHom_algebraMap {D : Type u} [CommRing D] (J : Ideal D)
    (f : D →+* D) (hf : J.map f ≤ J) (d : D) :
    AdicCompletion.mapRingHom J f hf (algebraMap D _ d) = algebraMap D _ (f d) :=
  AdicCompletion.ext_evalₐ fun n => by
    rw [AdicCompletion.mapRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
      ← AdicCompletion.factor_eval_eq_evalₐ J _ (le_of_eq (Ideal.mul_top _))]
    simp only [smul_eq_mul, eval, liftRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_comp,
      RingHom.coe_coe, Function.comp_apply, Submodule.mapQ_eq_factor, Submodule.factor_eq_factor,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      evalₐ_of, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk, LinearMap.coe_mk, AddHom.coe_mk,
      RingHomCompTriple.comp_apply]

/-- Characterisation: the Frobenius of `B_crys⁺` raises Teichmüller lifts to the `p`-th power,
`φ([x]) = [x]^p = [x^p]`. -/
theorem BCrysPlus.frobenius_teichmuller (hp : (p : R) = 0) (x : PreTilt R p) :
    BCrysPlus.frobenius R p hp (algebraMap (ACrysCompatible R p hp) (BCrysPlus R p hp)
      (algebraMap (𝔇ᶜ R p hp) (ACrysCompatible R p hp)
        (algebraMap _ (𝔇ᶜ R p hp) (teichmuller p x)))) =
    algebraMap (ACrysCompatible R p hp) (BCrysPlus R p hp)
      (algebraMap (𝔇ᶜ R p hp) (ACrysCompatible R p hp)
        (algebraMap _ (𝔇ᶜ R p hp) (teichmuller p x))) ^ p := by
  have hF : WittVector.frobenius (teichmuller p x) = teichmuller p (x ^ p) := by
    ext n
    rw [coeff_frobenius_charP]
    rcases n with _ | n
    · rw [teichmuller_coeff_zero (p := p), teichmuller_coeff_zero (p := p)]
    · rw [teichmuller_coeff_pos (p := p) x (n + 1) n.succ_pos,
        teichmuller_coeff_pos (p := p) (x ^ p) (n + 1) n.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]
  simp only [BCrysPlus.frobenius, Localization.awayLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, ACrysCompatible.frobenius, AdicCompletion.mapRingHom_algebraMap,
    CompatibleDividedPowerEnvelope.map_algebraMap, hF, map_pow]

/-- Characterisation: `φ_M` gives a `φ`-semilinear map `m ↦ φ_M(1 ⊗ m)` of `M`. -/
theorem DieudonneModule.frob_one_tmul_smul {B : Type u} [CommRing B] {φ : B →+* B}
    (M : DieudonneModule φ) (b : B) (m : M.carrier) :
    M.frob.hom.hom (TensorProduct.tmul B
        (show (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) from (1 : B)) (b • m)) =
      φ b • M.frob.hom.hom (TensorProduct.tmul B
        (show (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) from (1 : B)) m) := by
  rw [← (M.frob.hom.hom).map_smul]
  congr 1
  rw [← TensorProduct.smul_tmul]
  rfl

/-- Characterisation: a morphism `f : M ⟶ N` of Dieudonné modules commutes with the semilinear
Frobenius maps, `f(φ_M(1 ⊗ m)) = φ_N(1 ⊗ f(m))`. -/
theorem DieudonneModule.Hom.hom_frob_one_tmul {B : Type u} [CommRing B] {φ : B →+* B}
    {M N : DieudonneModule φ} (f : M ⟶ N) (m : M.carrier) :
    f.hom.hom (M.frob.hom.hom (TensorProduct.tmul B
        (show (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) from (1 : B)) m)) =
      N.frob.hom.hom (TensorProduct.tmul B
        (show (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) from (1 : B)) (f.hom.hom m)) :=
  congrArg (fun g => g.hom (TensorProduct.tmul B
    (show (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) from (1 : B)) m)) f.comm

/-- Characterisation: the forgetful functor from Dieudonné modules to `B`-modules is faithful. -/
theorem DieudonneModule.Hom.hom_injective {B : Type u} [CommRing B] {φ : B →+* B}
    {M N : DieudonneModule φ} : Function.Injective fun f : M ⟶ N => f.hom := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ (rfl : f = g)
  rfl

/-- Degenerate case: the zero module, with the zero isomorphism `φ^*0 ≅ 0`, is a Dieudonné
module over any `(B, φ)`. -/
theorem DieudonneModule.exists_subsingleton {B : Type u} [CommRing B] (φ : B →+* B) :
    ∃ M : DieudonneModule φ, Subsingleton M.carrier :=
  ⟨{ carrier := ModuleCat.of B PUnit
     finite := inferInstance
     projective := inferInstance
     frob := CategoryTheory.Limits.IsZero.iso
       ((ModuleCat.extendScalars φ).map_isZero (ModuleCat.isZero_of_subsingleton _))
       (ModuleCat.isZero_of_subsingleton _) }, inferInstanceAs (Subsingleton PUnit)⟩

section Inhabitant

open CategoryTheory MonoidalCategory

/-- The rank-one Dieudonné module `(B, u·φ)`: `M = B` with `φ_M(s ⊗ c) = u s φ(c)`, the
linearisation of the `φ`-semilinear map `c ↦ u φ(c)`, for a unit `u` of `B`. -/
def DieudonneModule.rankOne {B : Type u} [CommRing B] (φ : B →+* B) (u : Bˣ) :
    DieudonneModule φ where
  carrier := 𝟙_ (ModuleCat.{u} B)
  finite := inferInstanceAs (Module.Finite B B)
  projective := inferInstanceAs (Module.Projective B B)
  frob := (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).symm ≪≫
    (LinearEquiv.smulOfUnit u).toModuleIso

/-- Characterisation: `φ_M(1 ⊗ m) = u φ(m)` on the rank-one Dieudonné module `(B, u·φ)`. -/
theorem DieudonneModule.rankOne_frob_one_tmul {B : Type u} [CommRing B] (φ : B →+* B)
    (u : Bˣ) (m : B) :
    (DieudonneModule.rankOne φ u).frob.hom.hom (TensorProduct.tmul B
        (show (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) from (1 : B))
        (show (DieudonneModule.rankOne φ u).carrier from m)) = (u * φ m : B) := by
  simp only [DieudonneModule.rankOne, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_inv, ModuleCat.extendScalars_η]
  change (u : B) • ((φ m : B) • (1 : B)) = _
  rw [smul_eq_mul, smul_eq_mul, mul_one]

/-- The source's `O_C/p` for `C = ℂ_q`: `𝓞_ℂ_q / q`. -/
abbrev OCModP (q : ℕ) [Fact q.Prime] : Type := 𝓞_ℂ_[q] ⧸ Ideal.span {(q : 𝓞_ℂ_[q])}

theorem OCModP.natCast_eq_zero (q : ℕ) [Fact q.Prime] : (q : OCModP q) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- `q` is not a unit of `𝓞_ℂ_q`: its valuation is `1/q < 1`. -/
theorem OCModP.not_isUnit_natCast_int (q : ℕ) [Fact q.Prime] : ¬IsUnit (q : 𝓞_ℂ_[q]) := by
  rintro ⟨u, hu⟩
  have hb : Valued.v ((u⁻¹ : 𝓞_ℂ_[q]ˣ) : ℂ_[q]) ≤ 1 := (u⁻¹ : 𝓞_ℂ_[q]ˣ).val.2
  have h : Valued.v ((q : ℂ_[q]) * ((u⁻¹ : 𝓞_ℂ_[q]ˣ) : ℂ_[q])) = 1 := by
    rw [← (Valued.v : Valuation ℂ_[q] NNReal).map_one]
    congr 1
    have := congrArg (fun x : 𝓞_ℂ_[q] => (x : ℂ_[q])) u.mul_inv
    simpa only [hu, MulMemClass.coe_mul, SubringClass.coe_natCast, OneMemClass.coe_one] using
      this
  rw [map_mul, PadicComplex.valuation_p] at h
  have hq : (1 : NNReal) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  rw [one_div, inv_mul_eq_iff_eq_mul₀ (by positivity), mul_one] at h
  exact not_le.mpr hq (h ▸ hb)

instance OCModP.instFactNotIsUnit (q : ℕ) [Fact q.Prime] : Fact ¬IsUnit (q : OCModP q) := ⟨by
  rw [OCModP.natCast_eq_zero, isUnit_zero_iff]
  intro h
  exact OCModP.not_isUnit_natCast_int q
    (Ideal.span_singleton_eq_top.mp (Ideal.Quotient.zero_eq_one_iff.mp h))⟩

instance OCModP.instIsAdicComplete (q : ℕ) [Fact q.Prime] :
    IsAdicComplete (Ideal.span {(q : OCModP q)}) (OCModP q) := by
  rw [OCModP.natCast_eq_zero, Ideal.span_singleton_eq_bot.mpr rfl]
  infer_instance

/-- Inhabitant: the Dieudonné module `(B_crys⁺, p·φ)` over `B_crys⁺ = B_crys⁺(O_C/p)`,
`C = ℂ_p`, `p = 3` (`p` is a unit of `B_crys⁺ = A_crys[1/p]`): free of rank one, with
`φ_M(1 ⊗ m) = p φ(m)`, a Tate twist of the unit object `(B_crys⁺, φ)`. -/
def bCrysTwist :
    DieudonneModule (BCrysPlus.frobenius (OCModP 3) 3 (OCModP.natCast_eq_zero 3)) :=
  DieudonneModule.rankOne _
    (IsLocalization.Away.algebraMap_isUnit
      (S := BCrysPlus (OCModP 3) 3 (OCModP.natCast_eq_zero 3))
      (3 : ACrysCompatible (OCModP 3) 3 (OCModP.natCast_eq_zero 3))).unit

end Inhabitant

/-! ### Rings with `pR = 0`

The source remarks on p. 158 that the divided powers of `p` are then new elements of `A_crys(R)`. -/

namespace ComplementaryLemmas.PeriodRing

/-- If `pR = 0` and `R` is reduced, the ring `A_crys(R)` has `p`-torsion. -/
theorem acrys_exists_torsion [IsReduced R] (hp : (p : R) = 0) :
    ∃ x : ACrys R p, x ≠ 0 ∧ (p : ACrys R p) * x = 0 :=
  ACrysPerfect.exists_ne_zero_natCast_mul_eq_zero R hp

/-- If `pR = 0` and `R` is reduced, a homomorphism `A_crys(R) → W(R♭)`, the identity on `W(R♭)`,
sends each divided power of `p` to the usual one. -/
theorem acrys_exists_section [IsReduced R] (hp : (p : R) = 0) :
    ∃ s : ACrys R p →ₐ[WittVector p (PreTilt R p)] WittVector p (PreTilt R p),
      ∀ (n : ℕ) (x : RingHom.ker (fontaineTheta R p)), (x : WittVector p (PreTilt R p)) = p →
        (n.factorial : WittVector p (PreTilt R p)) *
          s (algebraMap _ (ACrys R p) (DividedPowerEnvelope.dpow n x)) = p ^ n :=
  ACrysPerfect.exists_section R hp

/-- If `pR = 0` and `R` is reduced, the ring made with the usual divided powers of `p` is
`W(R♭)`. -/
theorem acrysCompatible_bijective [IsReduced R] (hp : (p : R) = 0) :
    Function.Bijective (algebraMap (WittVector p (PreTilt R p)) (ACrysCompatible R p hp)) :=
  ACrysPerfect.algebraMap_acrysCompatible_bijective R hp

/-- `q` is not a unit in the field with `q` elements. -/
instance instFactNotIsUnitZMod (q : ℕ) [Fact q.Prime] : Fact ¬IsUnit (q : ZMod q) :=
  ⟨by rw [CharP.cast_eq_zero]; exact not_isUnit_zero⟩

/-- The field with `q` elements is complete for the `q`-adic topology. -/
instance instIsAdicCompleteZMod (q : ℕ) [Fact q.Prime] :
    IsAdicComplete (Ideal.span {(q : ZMod q)}) (ZMod q) := by
  rw [CharP.cast_eq_zero, Ideal.span_singleton_eq_bot.mpr rfl]
  infer_instance

/-- An example: the crystalline period ring of the field with two elements has `2`-torsion. -/
theorem acrys_zmod_two_exists_torsion :
    ∃ x : ACrys (ZMod 2) 2, x ≠ 0 ∧ (2 : ACrys (ZMod 2) 2) * x = 0 :=
  acrys_exists_torsion (ZMod 2) 2 (CharP.cast_eq_zero _ _)

end ComplementaryLemmas.PeriodRing
