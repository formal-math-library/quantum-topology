import Canon.RepresentationTheory.GeometricLanglands.Conventions.Actions
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Canon.RepresentationTheory.GeometricLanglands.Conventions.Actions.Sanity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.Convolution


noncomputable section

open CategoryTheory LieAlgebra

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Conventions.Actions

section Distributions

abbrev IndCohZ2 : Type 1 := ModuleCat.{0} ℚ × ModuleCat.{0} ℚ

def supportedAtUnit : ObjectProperty IndCohZ2 := fun F => Limits.IsZero F.2

abbrev zeroMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ PUnit

lemma isZero_zeroMod : Limits.IsZero zeroMod := ModuleCat.isZero_of_subsingleton _

@[simps]
def completionObjZ2 : IndCohZ2 ⥤ IndCohZ2 where
  obj F := (F.1, zeroMod)
  map f := (f.1, 𝟙 zeroMod)

def completionZ2 : IndCohZ2 ⥤ supportedAtUnit.FullSubcategory :=
  supportedAtUnit.lift completionObjZ2 (fun _ => isZero_zeroMod)

def adjZ2 : supportedAtUnit.ι ⊣ completionZ2 :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun S => ObjectProperty.homMk ((𝟙 S.obj.1, 0) : S.obj ⟶ (S.obj.1, zeroMod))
          naturality := fun _ _ f => ObjectProperty.hom_ext _
            (Prod.hom_ext (by change f.hom.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.1; simp)
              (isZero_zeroMod.eq_of_tgt _ _)) }
      counit :=
        { app := fun F => ((𝟙 F.1, 0) : (F.1, zeroMod) ⟶ F)
          naturality := fun _ _ f => Prod.hom_ext
            (by change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1; simp)
            (by change 𝟙 zeroMod ≫ 0 = 0 ≫ f.2; simp) }
      left_triangle := NatTrans.ext (funext fun S => Prod.hom_ext
        (by change 𝟙 S.obj.1 ≫ 𝟙 S.obj.1 ≫ 𝟙 S.obj.1 = 𝟙 S.obj.1; simp)
        (S.property.eq_of_src _ _))
      right_triangle := NatTrans.ext (funext fun F => ObjectProperty.hom_ext _ (Prod.hom_ext
        (by change 𝟙 F.1 ≫ 𝟙 F.1 = 𝟙 F.1; simp)
        (isZero_zeroMod.eq_of_tgt _ _))) }

def pushZ2 : IndCohZ2 ⥤ ModuleCat.{0} ℚ where
  obj F := ModuleCat.of ℚ (F.1 × F.2)
  map f := ModuleCat.ofHom (f.1.hom.prodMap f.2.hom)

def distAtUnitZ2 : AlgebraicGeometry.DistributionsAtUnit IndCohZ2 (ModuleCat.{0} ℚ) where
  supported := supportedAtUnit
  completion := completionZ2
  adj := adjZ2
  push := pushZ2
  omega := (ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ)
  mon := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (ℚ × PUnit.{1}))

theorem distAtUnitZ2_omega_not_supported :
    ¬ distAtUnitZ2.supported distAtUnitZ2.omega := by
  intro h
  have hs : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.1 h
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

end Distributions

section DistributionsGa

open MonoidalCategory Polynomial

def gaTorsionAtZero (M : Type*) [AddCommGroup M] [Module ℚ[X] M] : Submodule ℚ[X] M where
  carrier := {m | ∃ n : ℕ, (X ^ n : ℚ[X]) • m = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [smul_add, pow_add, mul_smul, smul_comm, hm, mul_smul, hn, smul_zero, smul_zero, add_zero]
  smul_mem' := by
    rintro c m ⟨n, hn⟩
    exact ⟨n, by rw [smul_comm, hn, smul_zero]⟩

def gaSupportedAtZero : ObjectProperty (ModuleCat.{0} ℚ[X]) :=
  fun M => ∀ m : M, ∃ n : ℕ, (X ^ n : ℚ[X]) • m = 0

@[simps]
def gaGammaZeroObj : ModuleCat.{0} ℚ[X] ⥤ ModuleCat.{0} ℚ[X] where
  obj M := ModuleCat.of ℚ[X] (gaTorsionAtZero M)
  map f := ModuleCat.ofHom
    (f.hom.restrict fun _ ⟨n, hn⟩ => ⟨n, by rw [← map_smul, hn, map_zero]⟩)

def gaGammaZero : ModuleCat.{0} ℚ[X] ⥤ gaSupportedAtZero.FullSubcategory :=
  gaSupportedAtZero.lift gaGammaZeroObj fun _ m => by
    obtain ⟨n, hn⟩ := m.2
    exact ⟨n, Subtype.ext hn⟩

def gaGammaZeroAdj : gaSupportedAtZero.ι ⊣ gaGammaZero :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun S => ObjectProperty.homMk (ModuleCat.ofHom
            (LinearMap.codRestrict (gaTorsionAtZero S.obj) LinearMap.id fun m => S.property m)) }
      counit :=
        { app := fun M => ModuleCat.ofHom (gaTorsionAtZero M).subtype } }

abbrev gaDDel : ℚ[X] →ₗ[ℚ] ℚ[X] := derivative

abbrev GaOmega : Type := Module.AEval' gaDDel

abbrev gaPush : ModuleCat.{0} ℚ[X] ⥤ ModuleCat.{0} ℚ :=
  ModuleCat.restrictScalars (algebraMap ℚ ℚ[X])

lemma gaOmega_torsion (p : ℚ[X]) :
    (X ^ (p.natDegree + 1) : ℚ[X]) • Module.AEval'.of gaDDel p = 0 := by
  rw [Module.AEval'.X_pow_smul_of, Module.End.smul_def, Module.End.pow_apply]
  show (Module.AEval'.of gaDDel) (derivative^[p.natDegree + 1] p) = 0
  rw [iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero]

abbrev gaOmegaObj : ModuleCat.{0} ℚ[X] := ModuleCat.of ℚ[X] GaOmega

def gaDistEquiv : ℚ[X] ≃ₗ[ℚ] gaPush.obj (gaGammaZero.obj gaOmegaObj).obj where
  toFun p := (⟨Module.AEval'.of gaDDel p, ⟨_, gaOmega_torsion p⟩⟩ : gaTorsionAtZero GaOmega)
  invFun x := (Module.AEval'.of gaDDel).symm (x : gaTorsionAtZero GaOmega).1
  map_add' p q := Subtype.ext (map_add (Module.AEval'.of gaDDel) p q)
  map_smul' r p := by
    apply Subtype.ext
    change Module.AEval'.of gaDDel (r • p) = (algebraMap ℚ ℚ[X] r) • Module.AEval'.of gaDDel p
    rw [← Module.AEval.of_aeval_smul, Polynomial.algebraMap_eq, aeval_C]
    rfl
  left_inv p := by simp
  right_inv x := rfl

@[instance_reducible]
def monObjOfIso {C : Type*} [Category C] [MonoidalCategory C] {X Y : C} (e : X ≅ Y)
    [MonObj X] : MonObj Y where
  one := MonObj.one ≫ e.hom
  mul := (e.inv ⊗ₘ e.inv) ≫ MonObj.mul ≫ e.hom
  one_mul := by
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
      hom_inv_whiskerRight_assoc]
    rw [← whisker_exchange_assoc, MonObj.one_mul_assoc, leftUnitor_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  mul_one := by
    simp only [tensorHom_def', whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
    rw [whisker_exchange_assoc, MonObj.mul_one_assoc, rightUnitor_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  mul_assoc := by
    rw [← tensorHom_id, ← id_tensorHom]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
    have hl : ((e.inv ⊗ₘ e.inv) ≫ MonObj.mul) ⊗ₘ e.inv =
        ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ (MonObj.mul ⊗ₘ 𝟙 X) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    have hr : e.inv ⊗ₘ ((e.inv ⊗ₘ e.inv) ≫ MonObj.mul) =
        (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) ≫ (𝟙 X ⊗ₘ MonObj.mul) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    rw [hl, hr, Category.assoc, Category.assoc, tensorHom_id, MonObj.mul_assoc_assoc,
      id_tensorHom, associator_naturality_assoc]

abbrev gaDistAlgMon : MonObj (ModuleCat.of ℚ ℚ[X]) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ ℚ[X])

def gaDistIso : ModuleCat.of ℚ ℚ[X] ≅ gaPush.obj (gaGammaZero.obj gaOmegaObj).obj :=
  gaDistEquiv.toModuleIso

def distAtUnitGa :
    AlgebraicGeometry.DistributionsAtUnit (ModuleCat.{0} ℚ[X]) (ModuleCat.{0} ℚ) where
  supported := gaSupportedAtZero
  completion := gaGammaZero
  adj := gaGammaZeroAdj
  push := gaPush
  omega := gaOmegaObj
  mon := letI := gaDistAlgMon; monObjOfIso gaDistIso

def gaDistMul (x y : gaPush.obj (gaGammaZero.obj gaOmegaObj).obj) :
    gaPush.obj (gaGammaZero.obj gaOmegaObj).obj :=
  (distAtUnitGa.mon.mul).hom (x ⊗ₜ[ℚ] y)

def gaDistOne : gaPush.obj (gaGammaZero.obj gaOmegaObj).obj :=
  (distAtUnitGa.mon.one).hom (1 : ℚ)

lemma gaDistMul_distEquiv (p q : ℚ[X]) :
    gaDistMul (gaDistEquiv p) (gaDistEquiv q) = gaDistEquiv (p * q) := by
  change gaDistEquiv (gaDistEquiv.symm (gaDistEquiv p) * gaDistEquiv.symm (gaDistEquiv q)) = _
  simp

lemma gaX_smul_distEquiv (p : ℚ[X]) :
    (X : ℚ[X]) • gaDistEquiv p = gaDistEquiv (derivative p) :=
  Subtype.ext (Module.AEval'.X_smul_of gaDDel p)

theorem distAtUnitGa_omega_supported : distAtUnitGa.supported distAtUnitGa.omega := fun m => by
  obtain ⟨p, rfl⟩ := (Module.AEval'.of gaDDel).surjective m
  exact ⟨_, gaOmega_torsion p⟩

theorem distAtUnitGa_completion_structureSheaf_isZero :
    Limits.IsZero (distAtUnitGa.completion.obj (ModuleCat.of ℚ[X] ℚ[X])).obj := by
  have : Subsingleton (gaGammaZeroObj.obj (ModuleCat.of ℚ[X] ℚ[X])) := ⟨fun a b => by
    obtain ⟨a, n, ha⟩ := a
    obtain ⟨b, k, hb⟩ := b
    rw [smul_eq_mul, mul_eq_zero] at ha hb
    have hX : ∀ j : ℕ, (X : ℚ[X]) ^ j ≠ 0 := fun j => pow_ne_zero _ X_ne_zero
    obtain rfl := ha.resolve_left (hX n)
    obtain rfl := hb.resolve_left (hX k)
    rfl⟩
  exact ModuleCat.isZero_of_subsingleton (gaGammaZeroObj.obj (ModuleCat.of ℚ[X] ℚ[X]))

theorem distAtUnitGa_X_smul_one : (X : ℚ[X]) • gaDistOne = 0 := by
  change (X : ℚ[X]) • gaDistEquiv 1 = 0
  rw [gaX_smul_distEquiv, derivative_one, map_zero]

theorem distAtUnitGa_leibniz (x y : gaPush.obj (gaGammaZero.obj gaOmegaObj).obj) :
    (X : ℚ[X]) • gaDistMul x y =
      gaDistMul ((X : ℚ[X]) • x) y + gaDistMul x ((X : ℚ[X]) • y) := by
  obtain ⟨p, rfl⟩ := gaDistEquiv.surjective x
  obtain ⟨q, rfl⟩ := gaDistEquiv.surjective y
  simp only [gaDistMul_distEquiv, gaX_smul_distEquiv, derivative_mul, map_add]

def gaDistPairing (p f : ℚ[X]) : ℚ :=
  ∑ n ∈ Finset.range (p.natDegree + 1), (n.factorial : ℚ) * p.coeff n * f.coeff n

lemma gaDistPairing_X_pow (p : ℚ[X]) (m : ℕ) :
    gaDistPairing p (X ^ m) = (m.factorial : ℚ) * p.coeff m := by
  simp only [gaDistPairing, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

theorem distAtUnitGa_convolution (p q : ℚ[X]) (m : ℕ) :
    gaDistPairing (p * q) (X ^ m) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
      (m.choose ij.1 : ℚ) * gaDistPairing p (X ^ ij.1) * gaDistPairing q (X ^ ij.2) := by
  simp only [gaDistPairing_X_pow, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  subst hij
  have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right ij.1 ij.2)
  rw [Nat.add_sub_cancel_left] at this
  rw [← this]
  push_cast
  ring

end DistributionsGa

section DistributionsMu6

open MonoidalCategory

variable {R : Type} [CommRing R] (I : Ideal R)

def idealTorsion (M : Type*) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {m | ∃ n : ℕ, ∀ a ∈ I ^ n, a • m = 0}
  zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, fun c hc => ?_⟩
    rw [smul_add, hm c (Ideal.pow_le_pow_right (Nat.le_add_right m n) hc),
      hn c (Ideal.pow_le_pow_right (Nat.le_add_left n m) hc), add_zero]
  smul_mem' := by
    rintro c m ⟨n, hn⟩
    exact ⟨n, fun a ha => by rw [smul_comm, hn a ha, smul_zero]⟩

def idealSupported : ObjectProperty (ModuleCat.{0} R) :=
  fun M => ∀ m : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • m = 0

@[simps]
def idealGammaObj : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (idealTorsion I M)
  map f := ModuleCat.ofHom
    (f.hom.restrict fun _ ⟨n, hn⟩ => ⟨n, fun a ha => by rw [← map_smul, hn a ha, map_zero]⟩)

def idealGamma : ModuleCat.{0} R ⥤ (idealSupported I).FullSubcategory :=
  (idealSupported I).lift (idealGammaObj I) fun _ m => by
    obtain ⟨n, hn⟩ := m.2
    exact ⟨n, fun a ha => Subtype.ext (hn a ha)⟩

def idealGammaAdj : (idealSupported I).ι ⊣ idealGamma I :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun S => ObjectProperty.homMk (ModuleCat.ofHom
            (LinearMap.codRestrict (idealTorsion I S.obj) LinearMap.id fun m => S.property m)) }
      counit :=
        { app := fun M => ModuleCat.ofHom (idealTorsion I M).subtype } }


abbrev K2 : Type := ZMod 2
abbrev Mu6Alg : Type := MonoidAlgebra K2 (Multiplicative (ZMod 6))

def mu6Aug : Ideal Mu6Alg := RingHom.ker (Bialgebra.counitAlgHom K2 Mu6Alg)

def Mu6Omega : Type := Mu6Alg →ₗ[K2] K2

instance : AddCommGroup Mu6Omega := inferInstanceAs (AddCommGroup (Mu6Alg →ₗ[K2] K2))

def Mu6Omega.lin (f : Mu6Omega) : Mu6Alg →ₗ[K2] K2 := f

instance : Module Mu6Alg Mu6Omega where
  smul a f := f.lin ∘ₗ LinearMap.mulLeft K2 a
  one_smul f := LinearMap.ext fun x => by
    change f.lin (1 * x) = _; rw [one_mul]; rfl
  mul_smul a b f := LinearMap.ext fun x => by
    change f.lin (a * b * x) = f.lin (b * (a * x))
    rw [mul_comm a b, mul_assoc]
  smul_zero a := rfl
  smul_add a f g := rfl
  add_smul a b f := LinearMap.ext fun x => by
    change f.lin ((a + b) * x) = f.lin (a * x) + f.lin (b * x)
    rw [add_mul, map_add]
  zero_smul f := LinearMap.ext fun x => by
    change f.lin (0 * x) = 0; rw [zero_mul, map_zero]

lemma mu6Omega_smul_lin (a : Mu6Alg) (f : Mu6Omega) (x : Mu6Alg) :
    (a • f).lin x = f.lin (a * x) := rfl

abbrev mu6S (j : ZMod 6) : Mu6Alg := MonoidAlgebra.single (Multiplicative.ofAdd j) 1

lemma mu6S_mul (i j : ZMod 6) : mu6S i * mu6S j = mu6S (i + j) := by
  simp [mu6S, MonoidAlgebra.single_mul_single, ← ofAdd_add]

def mu6E : Mu6Alg := mu6S 0 + mu6S 2 + mu6S 4

lemma mu6Two_eq_zero : (2 : Mu6Alg) = 0 := by
  rw [← Nat.cast_ofNat (R := Mu6Alg) (n := 2), ← map_natCast (algebraMap K2 Mu6Alg),
    show ((2 : ℕ) : K2) = 0 from rfl, map_zero]

lemma mu6E_mul_S (j : ZMod 6) : mu6E * mu6S j = mu6S j + mu6S (2 + j) + mu6S (4 + j) := by
  simp only [mu6E, add_mul, mu6S_mul, zero_add]

lemma mu6E_mul_S2 : mu6E * mu6S 2 = mu6E := by
  rw [mu6E_mul_S, show (2 + 2 : ZMod 6) = 4 from rfl, show (4 + 2 : ZMod 6) = 0 from rfl, mu6E]
  abel

lemma mu6E_mul_S4 : mu6E * mu6S 4 = mu6E := by
  rw [show (4 : ZMod 6) = 2 + 2 from rfl, ← mu6S_mul, ← mul_assoc, mu6E_mul_S2, mu6E_mul_S2]

lemma mu6E_idem : mu6E * mu6E = mu6E := by
  calc mu6E * mu6E = mu6E * mu6S 0 + mu6E * mu6S 2 + mu6E * mu6S 4 := by
        rw [← mul_add, ← mul_add]; rfl
    _ = mu6E := by
        rw [show mu6S 0 = 1 from rfl, mul_one, mu6E_mul_S2, mu6E_mul_S4, add_assoc,
          show mu6E + mu6E = 0 by rw [← two_mul, mu6Two_eq_zero, zero_mul], add_zero]

lemma mu6E_mul_S_cases (j : ZMod 6) : mu6E * mu6S j = mu6E ∨ mu6E * mu6S j = mu6E * mu6S 1 := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · left; rw [show mu6S 0 = 1 from rfl, mul_one]
  · right; rfl
  · left; exact mu6E_mul_S2
  · right; rw [show (3 : ZMod 6) = 2 + 1 from rfl, ← mu6S_mul, ← mul_assoc, mu6E_mul_S2]
  · left; exact mu6E_mul_S4
  · right; rw [show (5 : ZMod 6) = 4 + 1 from rfl, ← mu6S_mul, ← mul_assoc, mu6E_mul_S4]

lemma counit_mu6S (j : ZMod 6) : Bialgebra.counitAlgHom K2 Mu6Alg (mu6S j) = 1 := by
  simp [mu6S]

lemma counit_mu6E : Bialgebra.counitAlgHom K2 Mu6Alg mu6E = 1 := by
  simp only [mu6E, map_add, counit_mu6S]; rfl

def mu6X : Mu6Alg := mu6E * mu6S 1 - mu6E

lemma mu6X_sq : mu6X * mu6X = 0 := by
  have h : mu6X * mu6X = mu6E * mu6E * (mu6S 1 * mu6S 1) - 2 * (mu6E * mu6E * mu6S 1) +
      mu6E * mu6E := by rw [mu6X]; ring
  rw [h, mu6E_idem, mu6S_mul, show (1 + 1 : ZMod 6) = 2 from rfl, mu6E_mul_S2, mu6Two_eq_zero,
    zero_mul, sub_zero, ← two_mul, mu6Two_eq_zero, zero_mul]

lemma mu6E_mul_sub_mem (a : Mu6Alg) :
    mu6E * a - Bialgebra.counitAlgHom K2 Mu6Alg a • mu6E ∈ K2 ∙ mu6X := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, add_smul, mul_add, add_sub_add_comm]; exact add_mem ha hb
  | single m r =>
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective m
    have hs : MonoidAlgebra.single (Multiplicative.ofAdd j) r = r • mu6S j := by
      simp [mu6S]
    rw [hs, map_smul, counit_mu6S, mul_smul_comm, smul_eq_mul, mul_one, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    rcases mu6E_mul_S_cases j with h | h
    · rw [h, sub_self]; exact zero_mem _
    · rw [h]; exact Submodule.mem_span_singleton_self _

lemma mu6E_mul_aug_mul (a b : Mu6Alg) (ha : a ∈ mu6Aug) (hb : b ∈ mu6Aug) : mu6E * (a * b) = 0 := by
  have ha' := mu6E_mul_sub_mem a
  have hb' := mu6E_mul_sub_mem b
  rw [mu6Aug, RingHom.mem_ker] at ha hb
  rw [ha, zero_smul, sub_zero] at ha'
  rw [hb, zero_smul, sub_zero] at hb'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha'
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hb'
  calc mu6E * (a * b) = (mu6E * a) * (mu6E * b) := by
        rw [mul_mul_mul_comm, mu6E_idem]
    _ = 0 := by rw [← hc, ← hd, smul_mul_smul_comm, mu6X_sq, smul_zero]

lemma mu6E_mul_aug_sq (a : Mu6Alg) (ha : a ∈ mu6Aug ^ 2) : mu6E * a = 0 := by
  have : mu6Aug ^ 2 ≤ LinearMap.ker (LinearMap.mulLeft Mu6Alg mu6E) := by
    rw [pow_two]
    exact Ideal.mul_le.2 fun r hr t ht => mu6E_mul_aug_mul r t hr ht
  exact this ha

lemma one_sub_mu6E_mem_pow (n : ℕ) : 1 - mu6E ∈ mu6Aug ^ n := by
  rcases n with _ | n
  · simp
  · have h1 : 1 - mu6E ∈ mu6Aug := by
      rw [mu6Aug, RingHom.mem_ker, map_sub, map_one, counit_mu6E, sub_self]
    have hid : (1 - mu6E) ^ (n + 1) = 1 - mu6E := by
      induction n with
      | zero => rw [pow_one]
      | succ n ih => rw [pow_succ, ih, mul_sub, mul_one, sub_mul, one_mul, mu6E_idem]; abel
    rw [← hid]; exact Ideal.pow_mem_pow h1 _


open TensorProduct in
lemma mu6E_tmul_mul_comul : (mu6E ⊗ₜ[K2] mu6E) * Bialgebra.comulAlgHom K2 Mu6Alg mu6E =
    mu6E ⊗ₜ[K2] mu6E := by
  have hc : ∀ j, Bialgebra.comulAlgHom K2 Mu6Alg (mu6S j) = mu6S j ⊗ₜ[K2] mu6S j := fun j => by
    simp [mu6S]
  have h2 : mu6E ⊗ₜ[K2] mu6E + mu6E ⊗ₜ[K2] mu6E = 0 := by
    rw [← add_tmul, ← two_mul, mu6Two_eq_zero, zero_mul, zero_tmul]
  rw [show mu6E = mu6S 0 + mu6S 2 + mu6S 4 from rfl, map_add, map_add, hc, hc, hc]
  rw [← show mu6E = mu6S 0 + mu6S 2 + mu6S 4 from rfl, mul_add, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, show mu6S 0 = 1 from rfl, mul_one, mu6E_mul_S2,
    mu6E_mul_S4, h2, zero_add]

lemma mu6_mem_torsion_iff (f : Mu6Omega) :
    f ∈ idealTorsion mu6Aug Mu6Omega ↔ (1 - mu6E) • f = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    exact hn _ (one_sub_mu6E_mem_pow n)
  · intro h
    refine ⟨2, fun a ha => ?_⟩
    have : a = a * (1 - mu6E) := by
      rw [mul_sub, mul_one, mul_comm, mu6E_mul_aug_sq a ha, sub_zero]
    rw [this, mul_smul, h, smul_zero]

lemma mu6_apply_eq_apply_mul (φ : Mu6Alg →ₗ[K2] K2) (hφ : ∀ x, φ ((1 - mu6E) * x) = 0)
    (y : Mu6Alg) : φ y = φ (mu6E * y) := by
  have := hφ y
  rw [sub_mul, one_mul, map_sub, sub_eq_zero] at this
  exact this

open TensorProduct in
lemma mu6_map_eq_map_mul (φ ψ : Mu6Alg →ₗ[K2] K2) (hφ : ∀ x, φ ((1 - mu6E) * x) = 0)
    (hψ : ∀ x, ψ ((1 - mu6E) * x) = 0) (z : Mu6Alg ⊗[K2] Mu6Alg) :
    TensorProduct.map φ ψ z = TensorProduct.map φ ψ ((mu6E ⊗ₜ[K2] mu6E) * z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [mul_zero]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, map_tmul, map_tmul,
      ← mu6_apply_eq_apply_mul φ hφ, ← mu6_apply_eq_apply_mul ψ hψ]
  | add z w hz hw => rw [map_add, hz, hw, mul_add, map_add]

def mu6Dist : Subalgebra K2 (WithConv (Mu6Alg →ₗ[K2] K2)) where
  carrier := {φ | ∀ x, φ ((1 - mu6E) * x) = 0}
  mul_mem' {φ ψ} hφ hψ x := by
    rw [LinearMap.convMul_apply, ← Bialgebra.comulAlgHom_apply, map_mul,
      mu6_map_eq_map_mul _ _ hφ hψ, ← mul_assoc,
      map_sub, map_one, mul_sub, mul_one, mu6E_tmul_mul_comul, sub_self, zero_mul, map_zero,
      map_zero]
  add_mem' {φ ψ} hφ hψ x := by
    change φ.ofConv _ + ψ.ofConv _ = 0
    rw [show φ.ofConv _ = 0 from hφ x, show ψ.ofConv _ = 0 from hψ x, add_zero]
  algebraMap_mem' c x := by
    rw [LinearMap.convAlgebraMap_apply, ← Bialgebra.counitAlgHom_apply, map_mul, map_sub,
      map_one, counit_mu6E, sub_self, zero_mul, map_zero, smul_zero]

abbrev mu6OmegaObj : ModuleCat.{0} Mu6Alg := ModuleCat.of Mu6Alg Mu6Omega

abbrev mu6Push : ModuleCat.{0} Mu6Alg ⥤ ModuleCat.{0} K2 :=
  ModuleCat.restrictScalars (algebraMap K2 Mu6Alg)

def mu6Val (t : mu6Push.obj ((idealGamma mu6Aug).obj mu6OmegaObj).obj) : Mu6Omega :=
  (show idealTorsion mu6Aug Mu6Omega from t).1

lemma mu6Omega_ext {f g : Mu6Omega} (h : ∀ x, f.lin x = g.lin x) : f = g := LinearMap.ext h

def mu6DistEquiv : mu6Dist ≃ₗ[K2] mu6Push.obj ((idealGamma mu6Aug).obj mu6OmegaObj).obj where
  toFun φ := (⟨(φ.1.ofConv : Mu6Omega), (mu6_mem_torsion_iff _).2
    (mu6Omega_ext fun x => φ.2 x)⟩ : idealTorsion mu6Aug Mu6Omega)
  invFun t := ⟨WithConv.toConv (mu6Val t).lin, fun x =>
    congrArg (fun f : Mu6Omega => f.lin x) ((mu6_mem_torsion_iff _).1 t.2)⟩
  map_add' _ _ := rfl
  map_smul' c φ := Subtype.ext (mu6Omega_ext fun x => by
    change (c • φ.1).ofConv x = φ.1.ofConv (algebraMap K2 Mu6Alg c * x)
    rw [← Algebra.smul_def, map_smul]; rfl)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev mu6DistMon : MonObj (ModuleCat.of K2 mu6Dist) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of K2 mu6Dist)

def mu6DistIso :
    ModuleCat.of K2 mu6Dist ≅ mu6Push.obj ((idealGamma mu6Aug).obj mu6OmegaObj).obj :=
  mu6DistEquiv.toModuleIso

def distAtUnitMu6 :
    AlgebraicGeometry.DistributionsAtUnit (ModuleCat.{0} Mu6Alg) (ModuleCat.{0} K2) where
  supported := idealSupported mu6Aug
  completion := idealGamma mu6Aug
  adj := idealGammaAdj mu6Aug
  push := mu6Push
  omega := mu6OmegaObj
  mon := letI := mu6DistMon; monObjOfIso mu6DistIso

lemma distAtUnitMu6_mul_distEquiv (φ ψ : mu6Dist) :
    (distAtUnitMu6.mon.mul).hom (mu6DistEquiv φ ⊗ₜ[K2] mu6DistEquiv ψ) =
      mu6DistEquiv (φ * ψ) := by
  change mu6DistEquiv (mu6DistEquiv.symm (mu6DistEquiv φ) *
    mu6DistEquiv.symm (mu6DistEquiv ψ)) = _
  simp

theorem distAtUnitMu6_mul_apply (μ ν : mu6Push.obj ((idealGamma mu6Aug).obj mu6OmegaObj).obj)
    (a : Mu6Alg) :
    (mu6Val ((distAtUnitMu6.mon.mul).hom (μ ⊗ₜ[K2] ν))).lin a =
      LinearMap.mul' K2 K2 (TensorProduct.map (mu6Val μ).lin (mu6Val ν).lin
        (Coalgebra.comul a)) := by
  obtain ⟨φ, rfl⟩ := mu6DistEquiv.surjective μ
  obtain ⟨ψ, rfl⟩ := mu6DistEquiv.surjective ν
  rw [distAtUnitMu6_mul_distEquiv]
  rfl

theorem distAtUnitMu6_one_apply (a : Mu6Alg) :
    (mu6Val ((distAtUnitMu6.mon.one).hom (1 : K2))).lin a =
      Bialgebra.counitAlgHom K2 Mu6Alg a := by
  change (algebraMap K2 (WithConv (Mu6Alg →ₗ[K2] K2)) 1) a = _
  rw [LinearMap.convAlgebraMap_apply, one_smul]
  rfl

theorem distAtUnitMu6_omega_not_supported :
    ¬ distAtUnitMu6.supported distAtUnitMu6.omega := by
  intro h
  let f : Mu6Omega := Finsupp.lapply (Multiplicative.ofAdd (2 : ZMod 6)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K2).toLinearMap
  obtain ⟨n, hn⟩ := h f
  have h1 := congrArg (fun g : Mu6Omega => g.lin 1) (hn _ (one_sub_mu6E_mem_pow n))
  change ((1 - mu6E) * 1).coeff (Multiplicative.ofAdd (2 : ZMod 6)) = 0 at h1
  simp [mu6E, mu6S, MonoidAlgebra.one_def, Finsupp.single_apply] at h1
  revert h1
  decide

end DistributionsMu6

section BRST

attribute [local instance 100] LieRing.ofAssociativeRing

def cliffordScalar : CliffordAlgebra (QuadraticForm.dualProd ℚ ℚ) →ₗ[ℚ] ℚ :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ (CliffordAlgebra.equivExterior _).toLinearMap

lemma cliffordScalar_one : cliffordScalar 1 = 1 := by
  simp [cliffordScalar, CliffordAlgebra.changeFormEquiv, CliffordAlgebra.changeForm_one]

lemma brstFlat_comm (p : ℚ × CliffordAlgebra (QuadraticForm.dualProd ℚ ℚ))
    (hp : p ∈ brstFlat ℚ ℚ) (d : CliffordAlgebra (QuadraticForm.dualProd ℚ ℚ)) :
    p.2 * d = d * p.2 := by
  have had : ∀ x : ℚ, ad ℚ ℚ x = 0 := fun x => by
    ext; simp [LieRing.of_associative_ring_bracket, mul_comm]
  have hι : ∀ v, p.2 * CliffordAlgebra.ι _ v = CliffordAlgebra.ι _ v * p.2 := fun v => by
    have hv : brstCoadAd ℚ ℚ p.1 v = 0 := by
      rw [brstCoadAd_apply, had]
      ext <;> simp [LieRing.of_associative_ring_bracket, mul_comm]
    have := hp v
    rw [hv, map_zero, LieRing.of_associative_ring_bracket] at this
    exact sub_eq_zero.1 this
  have : d ∈ Subalgebra.centralizer ℚ {p.2} := by
    have hle : Algebra.adjoin ℚ (Set.range (CliffordAlgebra.ι (QuadraticForm.dualProd ℚ ℚ))) ≤
        Subalgebra.centralizer ℚ {p.2} := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨v, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro g rfl
      exact hι v
    exact hle (by rw [CliffordAlgebra.adjoin_range_ι]; trivial)
  exact (Subalgebra.mem_centralizer_iff ℚ).1 this p.2 rfl

def brstLLinear : ℚ × CliffordAlgebra (QuadraticForm.dualProd ℚ ℚ) →ₗ[ℚ] Polynomial ℚ :=
  Polynomial.monomial 1 ∘ₗ LinearMap.fst ℚ _ _ -
    Algebra.linearMap ℚ (Polynomial ℚ) ∘ₗ cliffordScalar ∘ₗ LinearMap.snd ℚ _ _

def brstDataAbelian : QuantumBRSTData ℚ ℚ (Polynomial ℚ) where
  l :=
    { toLinearMap := brstLLinear ∘ₗ (brstFlat ℚ ℚ).incl.toLinearMap
      map_lie' := by
        intro a b
        have h2 : ⁅a.1.2, b.1.2⁆ = 0 := by
          rw [LieRing.of_associative_ring_bracket, brstFlat_comm a.1 a.2, sub_self]
        have h1 : ⁅a.1.1, b.1.1⁆ = 0 := by
          rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
        rw [LieRing.of_associative_ring_bracket (A := Polynomial ℚ), mul_comm, sub_self]
        simp [brstLLinear, h1, h2] }
  l_one h := by
    change brstLLinear ((0 : ℚ), (1 : CliffordAlgebra (QuadraticForm.dualProd ℚ ℚ))) = -1
    simp [brstLLinear, cliffordScalar_one]

end BRST

section ClassicalBRST

open MvPolynomial

abbrev SymplPlane : Type := MvPolynomial (Fin 2) ℚ

lemma pderiv_pderiv_comm (i j : Fin 2) (f : SymplPlane) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have hX : ∀ a b c : Fin 2, pderiv a (pderiv b (X c : SymplPlane)) = 0 := by
    intro a b c
    by_cases h : c = b
    · subst h; rw [pderiv_X_self, pderiv_one]
    · rw [pderiv_X_of_ne h, map_zero]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f c hf =>
    simp only [pderiv_mul, map_add, hX, mul_zero, add_zero, hf]
    ring

def symplBracket : SymplPlane →ₗ[ℚ] SymplPlane →ₗ[ℚ] SymplPlane :=
  (LinearMap.mul ℚ SymplPlane).compl₁₂ (pderiv 0).toLinearMap (pderiv 1).toLinearMap -
    (LinearMap.mul ℚ SymplPlane).compl₁₂ (pderiv 1).toLinearMap (pderiv 0).toLinearMap

lemma symplBracket_apply (f g : SymplPlane) :
    symplBracket f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := rfl

def heisMoment : ActionsSanity.Heis →ₗ[ℚ] SymplPlane where
  toFun u := C (u 0) * X 0 + C (u 1) * X 1 + C (u 2)
  map_add' u v := by
    change C ((u 0 + v 0 : ℚ)) * X 0 + C (u 1 + v 1) * X 1 + C (u 2 + v 2) = _
    simp only [map_add]; ring
  map_smul' c u := by
    change C ((c * u 0 : ℚ)) * X 0 + C (c * u 1) * X 1 + C (c * u 2) = _
    simp only [map_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul]; ring

def classicalHeisData : ClassicalBRSTData ℚ ActionsSanity.Heis SymplPlane where
  bracket := symplBracket
  bracket_swap r s := by simp only [symplBracket_apply]; ring
  leibniz r s t := by simp only [symplBracket_apply, pderiv_mul]; ring
  jacobi r s t := by
    simp only [symplBracket_apply]
    simp only [pderiv_mul, map_sub, pderiv_pderiv_comm 1 0]
    ring
  lc := heisMoment
  lc_lie x y := by
    change heisMoment (ActionsSanity.heisBracket x y) = _
    simp only [heisMoment, LinearMap.coe_mk, AddHom.coe_mk]
    rw [symplBracket_apply]
    simp only [map_add, pderiv_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), ActionsSanity.heisBracket]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_zero,
      Matrix.head_cons, Matrix.tail_cons, map_sub, map_mul]
    ring

theorem symplBracket_p_q : symplBracket (X 0) (X 1) = 1 := by
  simp [symplBracket_apply, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

end ClassicalBRST

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Conventions.Actions
