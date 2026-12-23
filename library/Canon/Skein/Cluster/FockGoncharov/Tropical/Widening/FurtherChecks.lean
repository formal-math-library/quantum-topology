import Canon.Skein.Cluster.FockGoncharov.Tropical
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Algebra.Ring.WithZero


noncomputable section

namespace TropicalFurtherChecks

open AlgebraicGeometry ClusterAlgebra TensorProduct

universe w

theorem cocharacterPointsMap_id (H : PositiveTorus) (P : Type w) [CoefficientSemifield P] :
    PositiveTorus.cocharacterPointsMap (AddMonoidHom.id H.Λ) P = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem cocharacterPointsMap_comp {H₁ H₂ H₃ : PositiveTorus} (f : H₂.Λ →+ H₁.Λ)
    (g : H₃.Λ →+ H₂.Λ) (P : Type w) [CoefficientSemifield P] :
    PositiveTorus.cocharacterPointsMap (f.comp g) P =
      (PositiveTorus.cocharacterPointsMap g P).comp (PositiveTorus.cocharacterPointsMap f P) :=
  AddMonoidHom.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem cocharacterPoints_gm (P : Type w) [CoefficientSemifield P] :
    ∃ e : ({ Λ := ℤ } : PositiveTorus).cocharacterPoints P ≃+ Additive P,
      ∀ (a : Module.Dual ℤ ℤ) (p : P), e (a ⊗ₜ Additive.ofMul p) = Additive.ofMul (p ^ a 1) :=
  ⟨(TensorProduct.congr (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ) (LinearEquiv.refl ℤ _) ≪≫ₗ
    TensorProduct.lid ℤ _).toAddEquiv, fun a p => by
      change a 1 • Additive.ofMul p = _
      rw [← ofMul_zpow]⟩

def homEquiv (H : PositiveTorus) (P : Type w) [CoefficientSemifield P] :
    H.cocharacterPoints P ≃+ (H.Λ →+ Additive P) :=
  (dualTensorHomEquiv ℤ H.Λ (Additive P)).toAddEquiv.trans
    (addMonoidHomLequivInt (B := Additive P) ℤ).symm.toAddEquiv

theorem homEquiv_tmul (H : PositiveTorus) (P : Type w) [CoefficientSemifield P]
    (a : Module.Dual ℤ H.Λ) (p : P) (v : H.Λ) :
    homEquiv H P (a ⊗ₜ Additive.ofMul p) v = Additive.ofMul (p ^ a v) := by
  change a v • Additive.ofMul p = _
  rw [← ofMul_zpow]

theorem homEquiv_cocharacterPointsMap {H₁ H₂ : PositiveTorus} (f : H₂.Λ →+ H₁.Λ)
    (P : Type w) [CoefficientSemifield P] (z : H₁.cocharacterPoints P) :
    homEquiv H₂ P (PositiveTorus.cocharacterPointsMap f P z) = (homEquiv H₁ P z).comp f := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, AddMonoidHom.zero_comp]
  | tmul a q => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, AddMonoidHom.add_comp]

def characterValues (H : PositiveTorus) (P : Type w) [CoefficientSemifield P] (l : H.Point P) :
    H.Λ →+ Additive P :=
  AddMonoidHom.mk' (fun v => Additive.ofMul (l.toFun (H.character v))) fun v v' => by
    rw [← ofMul_mul]
    congr 1
    apply l.map_mul'
    change algebraMap _ _ (AddMonoidAlgebra.single (v + v') (1 : ℚ)) =
      algebraMap _ _ (AddMonoidAlgebra.single v (1 : ℚ)) *
        algebraMap _ _ (AddMonoidAlgebra.single v' (1 : ℚ))
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem characterValues_map_monomialIso {H₁ H₂ : PositiveTorus} (e : H₂.Λ ≃+ H₁.Λ)
    (P : Type w) [CoefficientSemifield P] (l : H₁.Point P) :
    characterValues H₂ P (PositiveTorus.Point.map (PositiveTorus.monomialIso e) l) =
      (characterValues H₁ P l).comp e.toAddMonoidHom := by
  ext v
  change Additive.ofMul (l.toFun _) = Additive.ofMul (l.toFun _)
  congr 2
  apply Subtype.ext
  change latticeTorus.monomialPullback e (algebraMap _ _ (AddMonoidAlgebra.single v (1 : ℚ))) =
    algebraMap _ _ (AddMonoidAlgebra.single (e v) (1 : ℚ))
  rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]

theorem cocharacterPointsMap_characterValues_monomialIso {H₁ H₂ : PositiveTorus}
    (e : H₂.Λ ≃+ H₁.Λ) (P : Type w) [CoefficientSemifield P] (l : H₁.Point P) :
    (homEquiv H₂ P).symm
        (characterValues H₂ P (PositiveTorus.Point.map (PositiveTorus.monomialIso e) l)) =
      PositiveTorus.cocharacterPointsMap e.toAddMonoidHom P
        ((homEquiv H₁ P).symm (characterValues H₁ P l)) := by
  apply (homEquiv H₂ P).injective
  rw [AddEquiv.apply_symm_apply, homEquiv_cocharacterPointsMap, AddEquiv.apply_symm_apply,
    characterValues_map_monomialIso]

abbrev castN (Λ : Type) [AddCommGroup Λ] : AddMonoidAlgebra ℕ Λ →+* AddMonoidAlgebra ℚ Λ :=
  AddMonoidAlgebra.mapRingHom Λ (Nat.castRingHom ℚ)

theorem castN_injective (Λ : Type) [AddCommGroup Λ] : Function.Injective (castN Λ) :=
  AddMonoidAlgebra.map_injective _ Nat.cast_injective

theorem coeff_castN_nonneg {Λ : Type} [AddCommGroup Λ] (A : AddMonoidAlgebra ℕ Λ) (v : Λ) :
    0 ≤ (castN Λ A).coeff v := by
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  exact Nat.cast_nonneg _

theorem exists_castN_eq_nsmul {Λ : Type} [AddCommGroup Λ] (a : AddMonoidAlgebra ℚ Λ)
    (ha : ∀ v, 0 ≤ a.coeff v) :
    ∃ (N : ℕ) (A : AddMonoidAlgebra ℕ Λ), N ≠ 0 ∧ castN Λ A = N • a := by
  classical
  induction a using AddMonoidAlgebra.induction with
  | zero => exact ⟨1, 0, one_ne_zero, by rw [map_zero, smul_zero]⟩
  | single_add m r x hm hr ih =>
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
      by_cases hv : v = m
      · rw [hv, hxm]
      · have h := ha v
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, if_neg (Ne.symm hv), zero_add] at h
    have hr0 : 0 ≤ r := by
      have h := ha m
      rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, hxm, add_zero] at h
    obtain ⟨N, A, hN, hA⟩ := ih hx
    have hnum : ((r.num.toNat : ℕ) : ℚ) = r.den • r := by
      rw [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num, ← Int.cast_natCast,
        Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr0)]
    refine ⟨N * r.den, N • AddMonoidAlgebra.single m r.num.toNat + r.den • A,
      mul_ne_zero hN r.den_nz, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hA, AddMonoidAlgebra.mapRingHom_single,
      Nat.coe_castRingHom, hnum, ← AddMonoidAlgebra.smul_single, smul_add, mul_smul,
      smul_comm r.den N x, mul_smul]

def posOfNat (H : PositiveTorus) (A : AddMonoidAlgebra ℕ H.Λ) (hA : A ≠ 0) :
    H.positiveFunctions :=
  ⟨algebraMap _ _ (castN H.Λ A), castN H.Λ A, 1,
    fun h => hA (castN_injective H.Λ (h.trans (map_zero _).symm)), one_ne_zero,
    coeff_castN_nonneg A, fun v => by rw [← map_one (castN H.Λ)]; exact coeff_castN_nonneg 1 v,
    by rw [map_one, mul_one]⟩

theorem exists_nat_rep (H : PositiveTorus) (f : H.positiveFunctions) :
    ∃ A B : AddMonoidAlgebra ℕ H.Λ, A ≠ 0 ∧ B ≠ 0 ∧
      (f : (torusScheme ℚ H.Λ).functionField) * algebraMap _ _ (castN H.Λ B) =
        algebraMap _ _ (castN H.Λ A) := by
  obtain ⟨a, b, ha0, hb0, ha, hb, h⟩ := f.2
  obtain ⟨Na, A, hNa, hA⟩ := exists_castN_eq_nsmul a ha
  obtain ⟨Nb, B, hNb, hB⟩ := exists_castN_eq_nsmul b hb
  have hne : ∀ (N : ℕ) (C : AddMonoidAlgebra ℕ H.Λ) (c : AddMonoidAlgebra ℚ H.Λ), N ≠ 0 →
      c ≠ 0 → castN H.Λ C = N • c → C ≠ 0 := fun N C c hN hc hC h0 => by
    rw [h0, map_zero, eq_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at hC
    exact hC.elim (fun h => hN (Nat.cast_eq_zero.mp h)) hc
  refine ⟨Nb • A, Na • B,
    hne (Nb * Na) (Nb • A) a (mul_ne_zero hNb hNa) ha0 (by rw [map_nsmul, hA, mul_smul]),
    hne (Na * Nb) (Na • B) b (mul_ne_zero hNa hNb) hb0 (by rw [map_nsmul, hB, mul_smul]), ?_⟩
  simp only [map_nsmul, hA, hB]
  rw [mul_smul_comm, mul_smul_comm, h, smul_comm Na Nb]

theorem characterValues_injective (H : PositiveTorus) (P : Type w) [CoefficientSemifield P] :
    Function.Injective (characterValues H P) := by
  intro l l' hl
  have hc : ∀ v, l.toFun (H.character v) = l'.toFun (H.character v) := fun v =>
    Additive.ofMul.injective (DFunLike.congr_fun hl v)
  have hsingle : ∀ (m : H.Λ) (r : ℕ), r ≠ 0 → ∀ f : H.positiveFunctions,
      (f : (torusScheme ℚ H.Λ).functionField) =
        algebraMap _ _ (castN H.Λ (AddMonoidAlgebra.single m r)) → l.toFun f = l'.toFun f := by
    intro m r
    induction r with
    | zero => exact fun h => absurd rfl h
    | succ k ih =>
      intro _ f hf
      by_cases hk : k = 0
      · have : f = H.character m := by
          apply Subtype.ext
          rw [hf, hk, zero_add, AddMonoidAlgebra.mapRingHom_single, map_one]
          rfl
        rw [this]; exact hc m
      · have hk' : AddMonoidAlgebra.single m k ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr hk
        have e : (f : (torusScheme ℚ H.Λ).functionField) =
            (posOfNat H _ hk' : (torusScheme ℚ H.Λ).functionField) + H.character m := by
          rw [hf, AddMonoidAlgebra.single_add, map_add, map_add,
            AddMonoidAlgebra.mapRingHom_single _ m 1, map_one]
          rfl
        rw [l.map_add' _ _ _ e, l'.map_add' _ _ _ e, ih hk _ rfl, hc m]
  have key : ∀ A : AddMonoidAlgebra ℕ H.Λ, A ≠ 0 → ∀ f : H.positiveFunctions,
      (f : (torusScheme ℚ H.Λ).functionField) = algebraMap _ _ (castN H.Λ A) →
        l.toFun f = l'.toFun f := by
    intro A
    induction A using AddMonoidAlgebra.induction with
    | zero => exact fun h => absurd rfl h
    | single_add m r x _ hr ih =>
      intro _ f hf
      by_cases hx : x = 0
      · rw [hx, add_zero] at hf
        exact hsingle m r hr f hf
      · have hs : AddMonoidAlgebra.single m r ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr hr
        have e : (f : (torusScheme ℚ H.Λ).functionField) =
            (posOfNat H _ hs : (torusScheme ℚ H.Λ).functionField) + posOfNat H x hx := by
          rw [hf, map_add, map_add]; rfl
        rw [l.map_add' _ _ _ e, l'.map_add' _ _ _ e, hsingle m r hr _ rfl, ih hx _ rfl]
  apply PositiveTorus.Point.ext
  funext f
  obtain ⟨A, B, hA, hB, h⟩ := exists_nat_rep H f
  have e : ((posOfNat H A hA : H.positiveFunctions) : (torusScheme ℚ H.Λ).functionField) =
      f * (posOfNat H B hB : H.positiveFunctions) := h.symm
  have h1 := l.map_mul' _ _ _ e
  have h2 := l'.map_mul' _ _ _ e
  rw [key A hA _ rfl, key B hB (posOfNat H B hB) rfl, h2] at h1
  exact (mul_right_cancel h1).symm

section Extension

variable {P : Type w} [CoefficientSemifield P]

local instance rightDistribClass : RightDistribClass P := ⟨CoefficientSemifield.add_mul⟩

local instance leftDistribClass : LeftDistribClass P :=
  ⟨fun a b c => by rw [mul_comm, CoefficientSemifield.add_mul, mul_comm b, mul_comm c]⟩

local instance withZeroSemifield : Semifield (WithZero P) where
  __ := (inferInstance : CommGroupWithZero (WithZero P))
  __ := (inferInstance : AddCommMonoid (WithZero P))
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  nnqsmul := _

theorem withZero_add_ne_zero (x y : WithZero P) (hx : x ≠ 0) : x + y ≠ 0 := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a =>
    cases y with
    | zero => rw [add_zero]; exact hx
    | coe b => rw [← WithZero.coe_add]; exact WithZero.coe_ne_zero

theorem withZero_natCast_ne_zero (n : ℕ) (hn : n ≠ 0) : (n : WithZero P) ≠ 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    rw [Nat.cast_succ, add_comm]
    exact withZero_add_ne_zero _ _ one_ne_zero

def evalNat (H : PositiveTorus) (χ : H.Λ →+ Additive P) :
    AddMonoidAlgebra ℕ H.Λ →+* WithZero P :=
  AddMonoidAlgebra.liftNCRingHom (Nat.castRingHom _)
    { toFun := fun v => ((Additive.toMul (χ v.toAdd) : P) : WithZero P)
      map_one' := by rw [toAdd_one, map_zero, toMul_zero, WithZero.coe_one]
      map_mul' := fun a b => by rw [toAdd_mul, map_add, toMul_add, WithZero.coe_mul] }
    fun _ _ => Commute.all _ _

theorem evalNat_single (H : PositiveTorus) (χ : H.Λ →+ Additive P) (v : H.Λ) (n : ℕ) :
    evalNat H χ (AddMonoidAlgebra.single v n) =
      (n : WithZero P) * ((Additive.toMul (χ v) : P) : WithZero P) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

theorem evalNat_ne_zero (H : PositiveTorus) (χ : H.Λ →+ Additive P)
    (A : AddMonoidAlgebra ℕ H.Λ) (hA : A ≠ 0) : evalNat H χ A ≠ 0 := by
  induction A using AddMonoidAlgebra.induction with
  | zero => exact absurd rfl hA
  | single_add m r x _ hr _ =>
    rw [map_add, evalNat_single]
    exact withZero_add_ne_zero _ _
      (mul_ne_zero (withZero_natCast_ne_zero r hr) WithZero.coe_ne_zero)

def IsNatRep (H : PositiveTorus) (f : H.positiveFunctions) (A B : AddMonoidAlgebra ℕ H.Λ) :
    Prop :=
  A ≠ 0 ∧ B ≠ 0 ∧ (f : (torusScheme ℚ H.Λ).functionField) * algebraMap _ _ (castN H.Λ B) =
    algebraMap _ _ (castN H.Λ A)

def extendValue (H : PositiveTorus) (χ : H.Λ →+ Additive P) (f : H.positiveFunctions) :
    WithZero P :=
  evalNat H χ (exists_nat_rep H f).choose / evalNat H χ (exists_nat_rep H f).choose_spec.choose

theorem extendValue_eq (H : PositiveTorus) (χ : H.Λ →+ Additive P) (f : H.positiveFunctions)
    (A B : AddMonoidAlgebra ℕ H.Λ) (h : IsNatRep H f A B) :
    extendValue H χ f = evalNat H χ A / evalNat H χ B := by
  obtain ⟨hA₀, hB₀, h₀⟩ := (exists_nat_rep H f).choose_spec.choose_spec
  set A₀ := (exists_nat_rep H f).choose
  set B₀ := (exists_nat_rep H f).choose_spec.choose
  obtain ⟨_, hB, h⟩ := h
  have hq : castN H.Λ (A₀ * B) = castN H.Λ (A * B₀) := by
    apply IsFractionRing.injective (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
    rw [map_mul, map_mul, map_mul, map_mul, ← h₀, ← h]
    ring
  have hp := congrArg (evalNat H χ) (castN_injective H.Λ hq)
  rw [map_mul, map_mul] at hp
  change evalNat H χ A₀ / evalNat H χ B₀ = _
  rw [div_eq_div_iff (evalNat_ne_zero H χ B₀ hB₀) (evalNat_ne_zero H χ B hB), hp]

theorem extendValue_ne_zero (H : PositiveTorus) (χ : H.Λ →+ Additive P)
    (f : H.positiveFunctions) : extendValue H χ f ≠ 0 := by
  obtain ⟨hA₀, hB₀, _⟩ := (exists_nat_rep H f).choose_spec.choose_spec
  exact div_ne_zero (evalNat_ne_zero H χ _ hA₀) (evalNat_ne_zero H χ _ hB₀)

def extendPoint (H : PositiveTorus) (χ : H.Λ →+ Additive P) : H.Point P where
  toFun f := WithZero.unzero (extendValue_ne_zero H χ f)
  map_add' f g h e := by
    apply WithZero.coe_injective
    rw [WithZero.coe_add, WithZero.coe_unzero, WithZero.coe_unzero, WithZero.coe_unzero]
    obtain ⟨Af, Bf, hAf, hBf, hf⟩ := exists_nat_rep H f
    obtain ⟨Ag, Bg, hAg, hBg, hg⟩ := exists_nat_rep H g
    have eBf := evalNat_ne_zero H χ _ hBf
    have eBg := evalNat_ne_zero H χ _ hBg
    have eAf := evalNat_ne_zero H χ _ hAf
    have hden : Bf * Bg ≠ 0 := fun h0 => mul_ne_zero eBf eBg (by rw [← map_mul, h0, map_zero])
    have hnum : Af * Bg + Ag * Bf ≠ 0 := fun h0 =>
      withZero_add_ne_zero _ (evalNat H χ Ag * evalNat H χ Bf) (mul_ne_zero eAf eBg)
        (by rw [← map_mul, ← map_mul, ← map_add, h0, map_zero])
    rw [extendValue_eq H χ f Af Bf ⟨hAf, hBf, hf⟩, extendValue_eq H χ g Ag Bg ⟨hAg, hBg, hg⟩,
      extendValue_eq H χ h (Af * Bg + Ag * Bf) (Bf * Bg) ⟨hnum, hden, by
        rw [e]
        simp only [map_mul, map_add]
        rw [← hf, ← hg]
        ring⟩,
      div_add_div _ _ eBf eBg, map_add, map_mul, map_mul, map_mul, mul_comm (evalNat H χ Ag)]
  map_mul' f g h e := by
    apply WithZero.coe_injective
    rw [WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero, WithZero.coe_unzero]
    obtain ⟨Af, Bf, hAf, hBf, hf⟩ := exists_nat_rep H f
    obtain ⟨Ag, Bg, hAg, hBg, hg⟩ := exists_nat_rep H g
    have eBf := evalNat_ne_zero H χ _ hBf
    have eBg := evalNat_ne_zero H χ _ hBg
    have eAf := evalNat_ne_zero H χ _ hAf
    have eAg := evalNat_ne_zero H χ _ hAg
    have hden : Bf * Bg ≠ 0 := fun h0 => mul_ne_zero eBf eBg (by rw [← map_mul, h0, map_zero])
    have hnum : Af * Ag ≠ 0 := fun h0 => mul_ne_zero eAf eAg (by rw [← map_mul, h0, map_zero])
    rw [extendValue_eq H χ f Af Bf ⟨hAf, hBf, hf⟩, extendValue_eq H χ g Ag Bg ⟨hAg, hBg, hg⟩,
      extendValue_eq H χ h (Af * Ag) (Bf * Bg) ⟨hnum, hden, by
        rw [e]
        simp only [map_mul]
        rw [← hf, ← hg]
        ring⟩,
      map_mul, map_mul, mul_div_mul_comm]

theorem characterValues_extendPoint (H : PositiveTorus) (χ : H.Λ →+ Additive P) :
    characterValues H P (extendPoint H χ) = χ := by
  ext v
  have h1 : (1 : AddMonoidAlgebra ℕ H.Λ) ≠ 0 := one_ne_zero
  have hv : AddMonoidAlgebra.single v 1 ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  have key := extendValue_eq H χ (H.character v) (AddMonoidAlgebra.single v 1) 1 ⟨hv, h1, by
    rw [map_one, map_one, mul_one, AddMonoidAlgebra.mapRingHom_single, map_one]
    rfl⟩
  rw [map_one, div_one, evalNat_single, Nat.cast_one, one_mul] at key
  change Additive.ofMul (WithZero.unzero (extendValue_ne_zero H χ (H.character v))) = χ v
  rw [← Additive.toMul.injective.eq_iff, toMul_ofMul]
  apply WithZero.coe_injective
  rw [WithZero.coe_unzero, key]

end Extension

def pointEquiv (H : PositiveTorus) (P : Type w) [CoefficientSemifield P] :
    H.Point P ≃ H.cocharacterPoints P :=
  Equiv.ofBijective (fun l => (homEquiv H P).symm (characterValues H P l))
    ⟨(homEquiv H P).symm.injective.comp (characterValues_injective H P), fun z =>
      ⟨extendPoint H (homEquiv H P z), by
        change (homEquiv H P).symm (characterValues H P (extendPoint H (homEquiv H P z))) = z
        rw [characterValues_extendPoint, AddEquiv.symm_apply_apply]⟩⟩

theorem homEquiv_pointEquiv (H : PositiveTorus) (P : Type w) [CoefficientSemifield P]
    (l : H.Point P) (v : H.Λ) :
    homEquiv H P (pointEquiv H P l) v = Additive.ofMul (l.toFun (H.character v)) := by
  change homEquiv H P ((homEquiv H P).symm (characterValues H P l)) v = _
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem pointEquiv_map_monomialIso {H₁ H₂ : PositiveTorus} (e : H₂.Λ ≃+ H₁.Λ) (P : Type w)
    [CoefficientSemifield P] (l : H₁.Point P) :
    pointEquiv H₂ P (PositiveTorus.Point.map (PositiveTorus.monomialIso e) l) =
      PositiveTorus.cocharacterPointsMap e.toAddMonoidHom P (pointEquiv H₁ P l) :=
  cocharacterPointsMap_characterValues_monomialIso e P l

theorem pointEquiv_mapPos_of_monomial {H₁ H₂ : PositiveTorus} (φ : PositiveMap H₁ H₂)
    (f : H₂.Λ →+ H₁.Λ) (hφ : ∀ v, φ.pullback (H₂.character v) = H₁.character (f v))
    (P : Type w) [CoefficientSemifield P] (l : H₁.Point P) :
    pointEquiv H₂ P (PositiveTorus.Point.mapPos φ l) =
      PositiveTorus.cocharacterPointsMap f P (pointEquiv H₁ P l) := by
  apply (homEquiv H₂ P).injective
  rw [homEquiv_cocharacterPointsMap]
  ext v
  rw [homEquiv_pointEquiv, AddMonoidHom.comp_apply, homEquiv_pointEquiv]
  change Additive.ofMul (l.toFun (φ.pullback (H₂.character v))) = _
  rw [hφ]
  rfl

theorem pointEquiv_pointsFunctor_map_of_monomial {H₁ H₂ : PositiveTorus} (φ : H₁ ⟶ H₂)
    (f : H₂.Λ →+ H₁.Λ)
    (hφ : ∀ v, PositiveMap.pullback φ (H₂.character v) = H₁.character (f v))
    (P : Type w) [CoefficientSemifield P] (l : H₁.Point P) :
    pointEquiv H₂ P ((PositiveTorus.pointsFunctor P).map φ l) =
      PositiveTorus.cocharacterPointsMap f P (pointEquiv H₁ P l) :=
  pointEquiv_mapPos_of_monomial φ f hφ P l

end TropicalFurtherChecks
