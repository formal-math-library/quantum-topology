import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral
import Canon.RingTheory.WeylAlgebra.QHolonomic.Sanity


open QWeylAlgebra
noncomputable section


namespace QHolonomicRecoversSource

open Polynomial
open scoped Pointwise

def qX : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

def toRatFunc : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) qX

theorem toRatFunc_toLaurent (f : ℤ[X]) :
    toRatFunc (toLaurent f) = algebraMap ℚ[X] (RatFunc ℚ) (f.map (Int.castRingHom ℚ)) := by
  rw [toRatFunc, LaurentPolynomial.eval₂_toLaurent]
  change (eval₂RingHom (Int.castRingHom (RatFunc ℚ)) (qX : RatFunc ℚ)) f =
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))) f
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp [qX, RatFunc.algebraMap_X]

theorem toRatFunc_injective : Function.Injective toRatFunc := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  have h1 : toRatFunc (toLaurent f') = 0 := by rw [hf', map_mul, hf, zero_mul]
  rw [toRatFunc_toLaurent, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ),
    Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at h1
  rw [h1, map_zero] at hf'
  have hu : IsUnit (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial ℤ) :=
    LaurentPolynomial.isUnit_T _
  exact (hu.mul_left_eq_zero).1 hf'.symm

abbrev algRatFunc : Algebra (LaurentPolynomial ℤ) (RatFunc ℚ) := toRatFunc.toAlgebra

attribute [local instance] algRatFunc

theorem isFractionRing_ratFunc : IsFractionRing (LaurentPolynomial ℤ) (RatFunc ℚ) := by
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · exact ((map_ne_zero_iff _ toRatFunc_injective).2 (nonZeroDivisors.ne_zero y.2)).isUnit
  · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors ℚ[X]) z
    obtain ⟨ca, hca0, hca⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
    obtain ⟨cb, hcb0, hcb⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (b : ℚ[X])
    set Na := IsLocalization.integerNormalization (nonZeroDivisors ℤ) a
    set Nb := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (b : ℚ[X])
    rw [algebraMap_int_eq] at hca hcb
    have hNb : Nb ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hcb
      exact smul_ne_zero (nonZeroDivisors.ne_zero hcb0) (nonZeroDivisors.ne_zero b.2) hcb.symm
    have hs : toLaurent (C ca * Nb) ≠ 0 := by
      rw [Polynomial.toLaurent_ne_zero]
      exact mul_ne_zero (by simpa using nonZeroDivisors.ne_zero hca0) hNb
    refine ⟨⟨toLaurent (C cb * Na), ⟨_, mem_nonZeroDivisors_of_ne_zero hs⟩⟩, ?_⟩
    simp only [RingHom.algebraMap_toAlgebra]
    rw [toRatFunc_toLaurent, toRatFunc_toLaurent, Polynomial.map_mul, Polynomial.map_mul, hca,
      hcb, Polynomial.map_C, Polynomial.map_C, map_mul, map_mul, map_zsmul, map_zsmul,
      zsmul_eq_mul, zsmul_eq_mul]
    simp only [eq_intCast, map_intCast]
    linear_combination ((ca : RatFunc ℚ) * (cb : RatFunc ℚ)) * hab
  · exact ⟨1, by rw [toRatFunc_injective h]⟩

theorem finrank_span_image {V W : Type*} [AddCommGroup V] [Module (LaurentPolynomial ℤ) V]
    [AddCommGroup W] [Module (RatFunc ℚ) W] [Module (LaurentPolynomial ℤ) W]
    [IsScalarTower (LaurentPolynomial ℤ) (RatFunc ℚ) W]
    (j : V →ₗ[LaurentPolynomial ℤ] W) (hj : Function.Injective j) (X : Set V) :
    Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ) (j '' X)) =
      Module.finrank (LaurentPolynomial ℤ) (Submodule.span (LaurentPolynomial ℤ) X) := by
  have := isFractionRing_ratFunc
  have hmem : ∀ x ∈ Submodule.span (LaurentPolynomial ℤ) X,
      j x ∈ Submodule.span (RatFunc ℚ) (j '' X) := fun x hx => by
    have := Submodule.mem_map_of_mem (f := j) hx
    rw [Submodule.map_span] at this
    exact Submodule.span_le_restrictScalars (LaurentPolynomial ℤ) (RatFunc ℚ) _ this
  let g : Submodule.span (LaurentPolynomial ℤ) X →ₗ[LaurentPolynomial ℤ]
      Submodule.span (RatFunc ℚ) (j '' X) :=
    { toFun := fun x => ⟨j x, hmem x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add j (x : V) y)
      map_smul' := fun r x => Subtype.ext (map_smul j r (x : V)) }
  have hloc : IsLocalizedModule (nonZeroDivisors (LaurentPolynomial ℤ)) g :=
    { map_units := fun s => by
        have hc : algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) s ≠ 0 :=
          (map_ne_zero_iff _ toRatFunc_injective).2 (nonZeroDivisors.ne_zero s.2)
        rw [Module.End.isUnit_iff]
        refine ⟨fun y1 y2 h => ?_, fun y =>
          ⟨(algebraMap _ (RatFunc ℚ) (s : LaurentPolynomial ℤ))⁻¹ • y, ?_⟩⟩
        · simp only [Module.algebraMap_end_apply] at h
          rw [← algebraMap_smul (RatFunc ℚ) (s : LaurentPolynomial ℤ) y1,
            ← algebraMap_smul (RatFunc ℚ) (s : LaurentPolynomial ℤ) y2] at h
          exact smul_right_injective _ hc h
        · simp only [Module.algebraMap_end_apply]
          rw [← algebraMap_smul (RatFunc ℚ) (s : LaurentPolynomial ℤ), smul_smul,
            mul_inv_cancel₀ hc, one_smul]
      surj := fun y => by
        obtain ⟨y, hy⟩ := y
        suffices h : ∃ x ∈ Submodule.span (LaurentPolynomial ℤ) X,
            ∃ s ∈ nonZeroDivisors (LaurentPolynomial ℤ), s • y = j x by
          obtain ⟨x, hx, s, hs, e⟩ := h
          exact ⟨(⟨x, hx⟩, ⟨s, hs⟩), Subtype.ext e⟩
        induction hy using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨v, hv, rfl⟩ := hw
          exact ⟨v, Submodule.subset_span hv, 1, one_mem _, one_smul _ _⟩
        | zero => exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
        | add w1 w2 _ _ h1 h2 =>
          obtain ⟨x1, hx1, s1, hs1, e1⟩ := h1
          obtain ⟨x2, hx2, s2, hs2, e2⟩ := h2
          refine ⟨s2 • x1 + s1 • x2, add_mem (Submodule.smul_mem _ _ hx1)
            (Submodule.smul_mem _ _ hx2), s1 * s2, mul_mem hs1 hs2, ?_⟩
          rw [smul_add, map_add, map_smul, map_smul, ← e1, ← e2, smul_smul, smul_smul,
            mul_comm s2 s1]
        | smul k w _ h =>
          obtain ⟨x, hx, s, hs, e⟩ := h
          obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (LaurentPolynomial ℤ)) k
          refine ⟨a • x, Submodule.smul_mem _ _ hx, s * b, mul_mem hs b.2, ?_⟩
          rw [map_smul, ← e, ← algebraMap_smul (RatFunc ℚ) (s * b : LaurentPolynomial ℤ),
            smul_smul, ← algebraMap_smul (RatFunc ℚ) a, ← algebraMap_smul (RatFunc ℚ) s,
            smul_smul, ← hab, map_mul]
          congr 1
          ring
      exists_of_eq := fun {x1 x2} h =>
        ⟨1, by rw [one_smul, one_smul]; exact Subtype.ext (hj (congrArg Subtype.val h))⟩ }
  have hbc := (isLocalizedModule_iff_isBaseChange (nonZeroDivisors _) (RatFunc ℚ) g).1 hloc
  have : FaithfulSMul (LaurentPolynomial ℤ) (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 toRatFunc_injective
  exact hbc.finrank_eq

theorem toRatFunc_qUnit_pow (k : ℕ) :
    toRatFunc ((QHolonomicSanity.qUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      ((qX ^ k : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [Units.val_pow_eq_pow_val, map_pow, Units.val_pow_eq_pow_val]
  congr 1
  rw [QHolonomicSanity.qUnit_val, toRatFunc, LaurentPolynomial.eval₂_T, zpow_one]

theorem finrank_map_mkQ_eq {S V W : Type*} [Ring S] [AddCommGroup V] [Module S V]
    [AddCommGroup W] [Module S W] (ev : V →ₗ[S] W) (N F : Submodule S V)
    (hN : N = LinearMap.ker ev) :
    Module.finrank S (F.map N.mkQ) = Module.finrank S (F.map ev) := by
  have hinj := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' N ev hN)
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (F.map N.mkQ)),
    ← Submodule.map_comp, Submodule.liftQ_mkQ]

variable {ι : Type*} [DecidableEq ι]

abbrev castF : ((ι → ℕ) → LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] ((ι → ℕ) → RatFunc ℚ) :=
  LinearMap.compLeft (Algebra.linearMap (LaurentPolynomial ℤ) (RatFunc ℚ)) (ι → ℕ)

theorem act_castF_Q (i : ι) (h : (ι → ℕ) → LaurentPolynomial ℤ) :
    actNat (RatFunc ℚ) (Q i : QWeylAlgebra (RatFunc ℚ) qX ι) (castF h) =
      castF (actNat (LaurentPolynomial ℤ)
        (Q i : QWeylAlgebra (LaurentPolynomial ℤ) QHolonomicSanity.qUnit ι) h) := by
  funext n
  simp only [actNat, actOn, Q, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, ops,
    powersHom_apply, toAdd_ofAdd, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval, LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
    smul_eq_mul, map_mul, RingHom.algebraMap_toAlgebra]
  rw [toRatFunc_qUnit_pow]

theorem act_castF_E (i : ι) (h : (ι → ℕ) → LaurentPolynomial ℤ) :
    actNat (RatFunc ℚ) (E i : QWeylAlgebra (RatFunc ℚ) qX ι) (castF h) =
      castF (actNat (LaurentPolynomial ℤ)
        (E i : QWeylAlgebra (LaurentPolynomial ℤ) QHolonomicSanity.qUnit ι) h) := by
  funext n
  simp only [actNat, actOn, E, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, ops,
    LinearMap.funLeft_apply, LinearMap.compLeft_apply, Function.comp_apply]

abbrev gensR : Set (QWeylAlgebra (LaurentPolynomial ℤ) QHolonomicSanity.qUnit ι) :=
  {1} ∪ (Set.range Q ∪ Set.range E)

abbrev gensK : Set (QWeylAlgebra (RatFunc ℚ) qX ι) := {1} ∪ (Set.range Q ∪ Set.range E)

theorem words_match (m : ℕ) :
    (∀ P ∈ (gensK (ι := ι)) ^ m, ∃ P' ∈ (gensR (ι := ι)) ^ m, ∀ h,
      actNat (RatFunc ℚ) P (castF h) = castF (actNat (LaurentPolynomial ℤ) P' h)) ∧
    (∀ P' ∈ (gensR (ι := ι)) ^ m, ∃ P ∈ (gensK (ι := ι)) ^ m, ∀ h,
      actNat (RatFunc ℚ) P (castF h) = castF (actNat (LaurentPolynomial ℤ) P' h)) := by
  induction m with
  | zero =>
    refine ⟨fun P hP => ?_, fun P hP => ?_⟩ <;> rw [pow_zero, Set.mem_one] at hP <;> subst hP <;>
      exact ⟨1, by rw [pow_zero, Set.mem_one], fun h => by simp⟩
  | succ m ih =>
    refine ⟨fun P hP => ?_, fun P hP => ?_⟩ <;> rw [pow_succ', Set.mem_mul] at hP <;>
      obtain ⟨a, ha, b, hb, rfl⟩ := hP
    · obtain ⟨b', hb', hbb⟩ := ih.1 b hb
      have hgen : ∃ a' ∈ gensR (ι := ι), ∀ h, actNat (RatFunc ℚ) a (castF h) =
          castF (actNat (LaurentPolynomial ℤ) a' h) := by
        rcases ha with ha | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [Set.mem_singleton_iff] at ha
          subst ha
          exact ⟨1, Or.inl rfl, fun h => by simp⟩
        · exact ⟨Q i, Or.inr (Or.inl ⟨i, rfl⟩), act_castF_Q i⟩
        · exact ⟨E i, Or.inr (Or.inr ⟨i, rfl⟩), act_castF_E i⟩
      obtain ⟨a', ha', haa⟩ := hgen
      refine ⟨a' * b', by rw [pow_succ']; exact Set.mul_mem_mul ha' hb', fun h => ?_⟩
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hbb, haa]
    · obtain ⟨b', hb', hbb⟩ := ih.2 b hb
      have hgen : ∃ a' ∈ gensK (ι := ι), ∀ h, actNat (RatFunc ℚ) a' (castF h) =
          castF (actNat (LaurentPolynomial ℤ) a h) := by
        rcases ha with ha | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [Set.mem_singleton_iff] at ha
          subst ha
          exact ⟨1, Or.inl rfl, fun h => by simp⟩
        · exact ⟨Q i, Or.inr (Or.inl ⟨i, rfl⟩), act_castF_Q i⟩
        · exact ⟨E i, Or.inr (Or.inr ⟨i, rfl⟩), act_castF_E i⟩
      obtain ⟨a', ha', haa⟩ := hgen
      refine ⟨a' * b', by rw [pow_succ']; exact Set.mul_mem_mul ha' hb', fun h => ?_⟩
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hbb, haa]

theorem finrank_filtration_eq (f : (ι → ℕ) → LaurentPolynomial ℤ) (m : ℕ) :
    Module.finrank (RatFunc ℚ) ((degFiltration (p := qX) (ι := ι) m).map
      ((annihilatorIdeal (actNat (q := qX) (RatFunc ℚ)) (fun n => toRatFunc (f n))).restrictScalars
        (RatFunc ℚ)).mkQ) =
    Module.finrank (LaurentPolynomial ℤ)
      (((1 ⊔ Submodule.span (LaurentPolynomial ℤ)
        (Set.range (Q : ι → QWeylAlgebra (LaurentPolynomial ℤ) QHolonomicSanity.qUnit ι) ∪
          Set.range E)) ^ m).map
        ((annihilatorIdeal (actNat (q := QHolonomicSanity.qUnit) (LaurentPolynomial ℤ))
          f).restrictScalars (LaurentPolynomial ℤ)).mkQ) := by
  let evK := (LinearMap.applyₗ (R := RatFunc ℚ) (castF f)).comp
    (actNat (q := qX) (ι := ι) (RatFunc ℚ)).toLinearMap
  let evR := (LinearMap.applyₗ (R := LaurentPolynomial ℤ) f).comp
    (actNat (q := QHolonomicSanity.qUnit) (ι := ι) (LaurentPolynomial ℤ)).toLinearMap
  have h1 := finrank_map_mkQ_eq evK ((annihilatorIdeal (actNat (q := qX) (RatFunc ℚ))
    (fun n => toRatFunc (f n))).restrictScalars (RatFunc ℚ)) (degFiltration m)
    (Submodule.ext fun P => Iff.rfl)
  have h2 := finrank_map_mkQ_eq evR ((annihilatorIdeal
    (actNat (q := QHolonomicSanity.qUnit) (LaurentPolynomial ℤ)) f).restrictScalars
      (LaurentPolynomial ℤ)) ((1 ⊔ Submodule.span (LaurentPolynomial ℤ)
        (Set.range (Q : ι → QWeylAlgebra (LaurentPolynomial ℤ) QHolonomicSanity.qUnit ι) ∪
          Set.range E)) ^ m)
    (Submodule.ext fun P => Iff.rfl)
  rw [h1, h2]
  unfold degFiltration
  rw [Submodule.one_eq_span, Submodule.one_eq_span, ← Submodule.span_union,
    ← Submodule.span_union, Submodule.span_pow, Submodule.span_pow, Submodule.map_span,
    Submodule.map_span]
  have himg : evK '' (gensK (ι := ι)) ^ m = castF '' (evR '' (gensR (ι := ι)) ^ m) := by
    ext w
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨P', hP', e⟩ := (words_match m).1 P hP
      exact ⟨evR P', ⟨P', hP', rfl⟩, (e f).symm⟩
    · rintro ⟨_, ⟨P', hP', rfl⟩, rfl⟩
      obtain ⟨P, hP, e⟩ := (words_match m).2 P' hP'
      exact ⟨P, hP, e f⟩
  rw [himg]
  exact finrank_span_image castF (fun h1 h2 h => funext fun n => toRatFunc_injective
    (congrFun h n)) _

theorem isQHolonomic_ratFunc_iff_source [Finite ι] (f : (ι → ℕ) → LaurentPolynomial ℤ) :
    IsQHolonomic qX (fun n => toRatFunc (f n)) ↔
      (⨅ (P : ℚ[X]) (_ : ∀ᶠ m : ℕ in Filter.atTop, (Module.finrank (LaurentPolynomial ℤ)
          (((1 ⊔ Submodule.span (LaurentPolynomial ℤ)
            (Set.range (Q : ι → QWeylAlgebra (LaurentPolynomial ℤ) QHolonomicSanity.qUnit ι) ∪
              Set.range E)) ^ m).map
            ((annihilatorIdeal (actNat (q := QHolonomicSanity.qUnit) (LaurentPolynomial ℤ))
              f).restrictScalars (LaurentPolynomial ℤ)).mkQ) : ℚ) = P.eval (m : ℚ)),
        P.degree.map ((↑) : ℕ → ℕ∞)) ≤ (Nat.card ι : WithBot ℕ∞) := by
  unfold IsQHolonomic homologicalDimension
  simp only [finrank_filtration_eq f]

end QHolonomicRecoversSource

end
