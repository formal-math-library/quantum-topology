import Canon.Lemmas.ClassicalLanglands.Exponential.Polynomial
import Canon.Lemmas.LanglandsStatement.StandardModules
import Canon.Lemmas.FurtherNotions.WeylModules.Holonomic
import Canon.RingTheory.WeylAlgebra.Holonomic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

open CategoryTheory

namespace ModuleCat

/-- A field is a module of finite length (length one) over itself. -/
theorem isFiniteLength_of_field (k : Type) [Field k] :
    isFiniteLength k (ModuleCat.of k k) :=
  isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩

/-- `ℤ` is a finitely generated `ℤ`-module that is not of finite length (it is not artinian). -/
theorem not_isFiniteLength_int : ¬ isFiniteLength ℤ (ModuleCat.of ℤ ℤ) := fun h => by
  have : IsArtinianRing ℤ := (isFiniteLength_iff_isNoetherian_isArtinian.1 h).2
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- A module of finite length is finitely generated: `M_fl(A)` is a full subcategory of
`M_fg(A)`. -/
theorem isFiniteLength_le_isFG (A : Type) [Ring A] :
    (isFiniteLength A : ObjectProperty (ModuleCat.{0} A)) ≤ isFG A := fun M h => by
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 h).1
  exact (isFG_iff M).2 inferInstance

end ModuleCat

namespace WeylAlgebra

open Polynomial

variable {k : Type} [Field k]

/-- The zero module is holonomic. -/
theorem isHolonomic_punit (ι : Type) [Fintype ι] : IsHolonomic k ι PUnit := by
  refine ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, fun S => ⟨0, fun p => ?_⟩⟩
  rw [rank_subsingleton']
  exact zero_le

/-- `x ↦ x·`, `∂ ↦ d/dx` on `k[x]`. -/
def polyAct (k : Type) [Field k] : WeylAlgebra k Unit →ₐ[k] Module.End k k[X] :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
    (Sum.elim (fun _ => LinearMap.mulLeft k (Polynomial.X : k[X])) fun _ => derivative), by
    rintro _ _ (⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩, h⟩ | ⟨⟨⟩⟩)
    · rfl
    · rfl
    · exact absurd rfl h
    · refine LinearMap.ext fun f => ?_
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
        LinearMap.mulLeft_apply, derivative_mul, derivative_X, one_mul]
      ring⟩

instance polyModule : Module (WeylAlgebra k Unit) k[X] :=
  Module.compHom k[X] (polyAct k).toRingHom

theorem poly_smul (a : WeylAlgebra k Unit) (f : k[X]) : a • f = polyAct k a f := rfl

instance : IsScalarTower k (WeylAlgebra k Unit) k[X] :=
  ⟨fun c a f => by simp only [poly_smul, map_smul, LinearMap.smul_apply]⟩

theorem polyAct_X : polyAct k (X ()) = LinearMap.mulLeft k (Polynomial.X : k[X]) := by
  simp only [polyAct, WeylAlgebra.X, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, Sum.elim_inl]

theorem polyAct_D : polyAct k (D ()) = (derivative : k[X] →ₗ[k] k[X]) := by
  simp only [polyAct, WeylAlgebra.D, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, Sum.elim_inr]

theorem mem_degreeLT_iff' {N : ℕ} {f : k[X]} :
    f ∈ degreeLT k N ↔ ∀ m, N ≤ m → f.coeff m = 0 := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]

/-- The operators raising the degree by at most `q`. -/
def degRaise (q : ℕ) : Submodule k (WeylAlgebra k Unit) where
  carrier := {a | ∀ N (f : k[X]), f ∈ degreeLT k N → polyAct k a f ∈ degreeLT k (N + q)}
  add_mem' ha hb N f hf := by
    rw [map_add, LinearMap.add_apply]; exact add_mem (ha N f hf) (hb N f hf)
  zero_mem' N f _ := by rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  smul_mem' c a ha N f hf := by
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (ha N f hf)

theorem bernsteinFiltration_le_degRaise (p : ℕ) :
    bernsteinFiltration k Unit p ≤ degRaise p := by
  induction p with
  | zero =>
    rw [bernsteinFiltration, pow_zero, Submodule.one_le]
    intro N f hf
    rwa [map_one, Module.End.one_apply]
  | succ p ih =>
    rw [bernsteinFiltration, pow_succ]
    refine (mul_le_mul' ih (?_ : _ ≤ degRaise 1)).trans (Submodule.mul_le.2 fun a ha b hb N f hf => ?_)
    · refine Submodule.span_le.2 ?_
      rintro a (rfl | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩) N f hf
      · rw [map_one, Module.End.one_apply]; exact degreeLT_mono (Nat.le_succ N) hf
      · rw [polyAct_X, LinearMap.mulLeft_apply, mem_degreeLT_iff']
        rw [mem_degreeLT_iff'] at hf
        rintro (_ | m) hm
        · omega
        · rw [coeff_X_mul]; exact hf m (by omega)
      · rw [polyAct_D, mem_degreeLT_iff']
        rw [mem_degreeLT_iff'] at hf
        intro m hm
        rw [coeff_derivative, hf (m + 1) (by omega), zero_mul]
    · have := ha (N + 1) _ (hb N f hf)
      rwa [map_mul, Module.End.mul_apply, show N + (p + 1) = N + 1 + p by omega]

/-- `k[x]`, with `x` acting by multiplication and `∂` by differentiation, is a holonomic
`D(1)`-module: `F_p D(1) · S` lies in the polynomials of degree `< N + p`. -/
theorem isHolonomic_polynomial : IsHolonomic k Unit k[X] := by
  refine ⟨⟨⟨{1}, Submodule.eq_top_iff'.2 fun f => ?_⟩⟩, fun S => ⟨S.sup natDegree + 2, fun p => ?_⟩⟩
  · rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a + b, add_smul a b 1⟩
    | monomial n c =>
      refine ⟨c • X () ^ n, ?_⟩
      have hX : ∀ n : ℕ, (X () ^ n : WeylAlgebra k Unit) • (1 : k[X]) = Polynomial.X ^ n := by
        intro n
        induction n with
        | zero => rw [pow_zero, one_smul, pow_zero]
        | succ n ih =>
          rw [pow_succ', mul_smul, ih, poly_smul, polyAct_X, LinearMap.mulLeft_apply, pow_succ']
      rw [smul_assoc, hX, ← C_mul', C_mul_X_pow_eq_monomial]
  · set N := S.sup natDegree + 1
    have hle : Submodule.span k (Set.image2 (· • ·)
        (bernsteinFiltration k Unit p : Set (WeylAlgebra k Unit)) (S : Set k[X])) ≤ degreeLT k (N + p) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, s, hs, rfl⟩
      refine bernsteinFiltration_le_degRaise p ha N s (mem_degreeLT_iff'.2 fun m hm => ?_)
      exact coeff_eq_zero_of_natDegree_lt ((Finset.le_sup (f := natDegree) hs).trans_lt hm)
    refine (Submodule.rank_mono hle).trans ?_
    rw [(degreeLTEquiv k (N + p)).rank_eq, rank_fin_fun, Fintype.card_unit, pow_one]
    exact_mod_cast (show N + p ≤ (N + 1) * (p + 1) by nlinarith)

/-- `x ↦ x·`, `∂ ↦ ∂/∂x + y·` on `k[x, y]` (`x = X 0`, `y = X 1`): the free `D(1)`-module
of rank one, `x^a ∂^b · 1 = x^a y^b`. -/
def twistAct (k : Type) [Field k] :
    WeylAlgebra k Unit →ₐ[k] Module.End k (MvPolynomial (Fin 2) k) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
    (Sum.elim (fun _ => LinearMap.mulLeft k (MvPolynomial.X 0))
      fun _ => (MvPolynomial.pderiv 0).toLinearMap + LinearMap.mulLeft k (MvPolynomial.X 1)), by
    rintro _ _ (⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩, h⟩ | ⟨⟨⟩⟩)
    · rfl
    · rfl
    · exact absurd rfl h
    · refine LinearMap.ext fun f => ?_
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz,
        MvPolynomial.pderiv_X_self, smul_eq_mul, map_add]
      ring⟩

instance twistModule : Module (WeylAlgebra k Unit) (MvPolynomial (Fin 2) k) :=
  Module.compHom _ (twistAct k).toRingHom

theorem twist_smul (a : WeylAlgebra k Unit) (f : MvPolynomial (Fin 2) k) :
    a • f = twistAct k a f := rfl

instance : IsScalarTower k (WeylAlgebra k Unit) (MvPolynomial (Fin 2) k) :=
  ⟨fun c a f => by simp only [twist_smul, map_smul, LinearMap.smul_apply]⟩

theorem monomial_mem_image (p a b : ℕ) (hab : a + b ≤ p) :
    MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (1 : k) ∈
      Set.image2 (· • ·) (bernsteinFiltration k Unit p : Set (WeylAlgebra k Unit))
        ({1} : Set (MvPolynomial (Fin 2) k)) := by
  have hF : 1 ≤ Submodule.span k (insert 1 (Set.range X ∪ Set.range D) :
      Set (WeylAlgebra k Unit)) :=
    Submodule.one_le.2 (Submodule.subset_span (Set.mem_insert _ _))
  have hXm : (X () : WeylAlgebra k Unit) ∈
      Submodule.span k (insert 1 (Set.range X ∪ Set.range D)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨(), rfl⟩))
  have hDm : (D () : WeylAlgebra k Unit) ∈
      Submodule.span k (insert 1 (Set.range X ∪ Set.range D)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨(), rfl⟩))
  refine ⟨X () ^ a * D () ^ b, pow_le_pow_right' hF hab ?_, 1, rfl, ?_⟩
  · rw [pow_add]; exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hXm a)
      (Submodule.pow_mem_pow _ hDm b)
  · have hD : ∀ b : ℕ, (D () ^ b : WeylAlgebra k Unit) • (1 : MvPolynomial (Fin 2) k) =
        MvPolynomial.X 1 ^ b := by
      intro b
      induction b with
      | zero => rw [pow_zero, one_smul, pow_zero]
      | succ b ih =>
        rw [pow_succ', mul_smul, ih, twist_smul]
        simp only [twistAct, WeylAlgebra.D, RingQuot.liftAlgHom_mkAlgHom_apply,
          FreeAlgebra.lift_ι_apply, Sum.elim_inr, LinearMap.add_apply,
          Derivation.coeFn_coe, Derivation.leibniz_pow,
          MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_zero, zero_add,
          LinearMap.mulLeft_apply, pow_succ']
    have hX : ∀ (a : ℕ) (g : MvPolynomial (Fin 2) k),
        (X () ^ a : WeylAlgebra k Unit) • g = MvPolynomial.X 0 ^ a * g := by
      intro a g
      induction a with
      | zero => rw [pow_zero, one_smul, pow_zero, one_mul]
      | succ a ih =>
        rw [pow_succ', mul_smul, ih, twist_smul]
        simp only [twistAct, WeylAlgebra.X, RingQuot.liftAlgHom_mkAlgHom_apply,
          FreeAlgebra.lift_ι_apply, Sum.elim_inl, LinearMap.mulLeft_apply, pow_succ', mul_assoc]
    show (X () ^ a * D () ^ b : WeylAlgebra k Unit) • (1 : MvPolynomial (Fin 2) k) = _
    rw [mul_smul, hD, hX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul]

/-- The free `D(1)`-module of rank one (modelled on `k[x, y]`, `∂ ↦ ∂/∂x + y`) is not
holonomic: `F_p D(1) · 1` contains the `(m + 1)^2` monomials `x^a y^b`, `a, b ≤ m`, `p = 2m`,
so its dimension is not `O(p)`. -/
theorem not_isHolonomic_twist : ¬ IsHolonomic k Unit (MvPolynomial (Fin 2) k) := by
  rintro ⟨-, h⟩
  obtain ⟨c, hc⟩ := h {1}
  set m := 2 * c
  let g : Fin (m + 1) × Fin (m + 1) → (Fin 2 →₀ ℕ) :=
    fun ab => Finsupp.single 0 (ab.1 : ℕ) + Finsupp.single 1 (ab.2 : ℕ)
  have hg : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    have h0 := congrArg (· 0) hab
    have h1 := congrArg (· 1) hab
    simp only [g, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero, zero_add] at h0 h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  have hv := (MvPolynomial.basisMonomials (Fin 2) k).linearIndependent.comp g hg
  have hsub : Set.range ((MvPolynomial.basisMonomials (Fin 2) k) ∘ g) ⊆
      Set.image2 (· • ·) (bernsteinFiltration k Unit (2 * m) : Set (WeylAlgebra k Unit))
        (({1} : Finset (MvPolynomial (Fin 2) k)) : Set (MvPolynomial (Fin 2) k)) := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    rw [Finset.coe_singleton]
    exact monomial_mem_image (2 * m) a b (by omega)
  have hr := (rank_span hv).symm.trans_le
    ((Submodule.rank_mono (Submodule.span_mono hsub)).trans (hc (2 * m)))
  rw [Cardinal.mk_range_eq _ hv.injective, Cardinal.mk_fintype, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit, pow_one, Nat.cast_le] at hr
  have hm : m = 2 * c := rfl
  rw [hm] at hr
  nlinarith

/-- On a module with a compatible `k`-structure, the property `holonomic` of the object of
`ModuleCat D(n)` is the predicate `IsHolonomic` for that `k`-structure. -/
theorem holonomic_of_iff (ι : Type) [Fintype ι] (M : Type) [AddCommGroup M]
    [iM : Module k M] [Module (WeylAlgebra k ι) M] [IsScalarTower k (WeylAlgebra k ι) M] :
    holonomic k ι (ModuleCat.of (WeylAlgebra k ι) M) ↔ IsHolonomic k ι M := by
  have h : Module.restrictScalars k (WeylAlgebra k ι) M = iM :=
    Module.ext' _ _ fun c m => algebraMap_smul (WeylAlgebra k ι) c m
  unfold holonomic
  show @IsHolonomic k _ ι _ M _ (Module.restrictScalars k (WeylAlgebra k ι) M) _
    (IsScalarTower.restrictScalars k (WeylAlgebra k ι) M) ↔ _
  subst h
  exact Iff.rfl

/-- The zero object of `ModuleCat D(n)` lies in `Hol(D(n))`. -/
theorem holonomic_punit (ι : Type) [Fintype ι] :
    holonomic k ι (ModuleCat.of (WeylAlgebra k ι) PUnit.{1}) :=
  (holonomic_of_iff (k := k) ι PUnit).2 (isHolonomic_punit ι)

/-- The free `D(1)`-module of rank one is an object of `M_fg(D(1))` outside `Hol(D(1))`. -/
theorem not_holonomic_twist :
    ¬ holonomic k Unit (ModuleCat.of (WeylAlgebra k Unit) (MvPolynomial (Fin 2) k)) :=
  fun h => not_isHolonomic_twist ((holonomic_of_iff Unit _).1 h)

/-- In any number of variables the polynomial ring, with `x_i` acting by multiplication and `∂_i`
by `∂/∂x_i`, is holonomic: the growth allowed is of degree the number of variables. -/
theorem isHolonomic_mvPolynomial (ι : Type) [Fintype ι] :
    letI : Module (WeylAlgebra k ι) (MvPolynomial ι k) :=
      Module.compHom _ (Monodromic.Weyl.standardAction (k := k) fun _ : ι => true).toRingHom
    haveI : IsScalarTower k (WeylAlgebra k ι) (MvPolynomial ι k) := ⟨fun c a f => by
      change Monodromic.Weyl.standardAction _ (c • a) f = c • Monodromic.Weyl.standardAction _ a f
      rw [map_smul, LinearMap.smul_apply]⟩
    IsHolonomic k ι (MvPolynomial ι k) := by
  letI : Module (WeylAlgebra k ι) (MvPolynomial ι k) :=
    Module.compHom _ (Monodromic.Weyl.standardAction (k := k) fun _ : ι => true).toRingHom
  haveI : IsScalarTower k (WeylAlgebra k ι) (MvPolynomial ι k) := ⟨fun c a f => by
      change Monodromic.Weyl.standardAction _ (c • a) f = c • Monodromic.Weyl.standardAction _ a f
      rw [map_smul, LinearMap.smul_apply]⟩
  have hsmul : ∀ (a : WeylAlgebra k ι) (f : MvPolynomial ι k),
      a • f = Monodromic.Weyl.standardAction (fun _ => true) a f := fun _ _ => rfl
  refine ExponentialOperator.isHolonomic_of_degree ⟨⟨{1}, Submodule.eq_top_iff'.2 fun f => ?_⟩⟩
    (fun i f => ?_) (fun i f => ?_)
  · rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨algebraMap k _ c, by
        rw [algebraMap_smul, MvPolynomial.smul_eq_C_mul, mul_one]⟩
    | add f g hf hg =>
      obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a + b, add_smul a b 1⟩
    | mul_X f i hf =>
      obtain ⟨a, rfl⟩ := hf
      refine ⟨X i * a, ?_⟩
      rw [mul_smul, hsmul (X i), Monodromic.Weyl.standardAction_X]
      simp [Monodromic.Weyl.standardX, mul_comm]
  · rw [hsmul, Monodromic.Weyl.standardAction_X]
    simpa [Monodromic.Weyl.standardX, add_comm] using
      (MvPolynomial.totalDegree_mul (MvPolynomial.X i) f).trans
        (Nat.add_le_add_right (MvPolynomial.totalDegree_X i).le _)
  · rw [hsmul, Monodromic.Weyl.standardAction_D]
    simp only [Monodromic.Weyl.standardD, if_true, Derivation.coeFn_coe]
    by_cases h : MvPolynomial.pderiv i f = 0
    · simp [h]
    · exact (ExponentialOperator.totalDegree_pderiv_lt h).le.trans (Nat.le_succ _)

/-- The structure sheaf of affine space, `k[x_1,…,x_n]` with the derivatives, is an object of
`Hol(D(n))`, in any number of variables. -/
theorem holonomic_mvPolynomial (ι : Type) [Fintype ι] :
    letI : Module (WeylAlgebra k ι) (MvPolynomial ι k) :=
      Module.compHom _ (Monodromic.Weyl.standardAction (k := k) fun _ : ι => true).toRingHom
    holonomic k ι (ModuleCat.of (WeylAlgebra k ι) (MvPolynomial ι k)) := by
  let : Module (WeylAlgebra k ι) (MvPolynomial ι k) :=
    Module.compHom _ (Monodromic.Weyl.standardAction (k := k) fun _ : ι => true).toRingHom
  have : IsScalarTower k (WeylAlgebra k ι) (MvPolynomial ι k) := ⟨fun c a f => by
      change Monodromic.Weyl.standardAction _ (c • a) f = c • Monodromic.Weyl.standardAction _ a f
      rw [map_smul, LinearMap.smul_apply]⟩
  exact (holonomic_of_iff ι _).2 (isHolonomic_mvPolynomial ι)

/-- A quotient of a holonomic module is holonomic. -/
theorem isHolonomic_of_surjective (ι : Type) [Fintype ι] {M N : Type} [AddCommGroup M] [Module k M]
    [Module (WeylAlgebra k ι) M] [IsScalarTower k (WeylAlgebra k ι) M] [AddCommGroup N] [Module k N]
    [Module (WeylAlgebra k ι) N] [IsScalarTower k (WeylAlgebra k ι) N]
    (f : M →ₗ[WeylAlgebra k ι] N) (hf : Function.Surjective f) (h : IsHolonomic k ι M) :
    IsHolonomic k ι N := by
  classical
  have := h.1
  refine ⟨Module.Finite.of_surjective f hf, fun S => ?_⟩
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  obtain ⟨c, hc⟩ := h.2 (S.image g)
  refine ⟨c, fun p => ((Submodule.rank_mono ?_).trans
    (rank_map_le (f.restrictScalars k) _)).trans (hc p)⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, s, hs, rfl⟩
  exact ⟨a • g s, Submodule.subset_span ⟨a, ha, g s, Finset.mem_coe.2 (Finset.mem_image_of_mem g hs), rfl⟩,
    by simp [hg s]⟩

/-- `D(1)` as a module over itself is not holonomic: its dimension is two. -/
theorem not_holonomic_self (k : Type) [Field k] :
    ¬ holonomic k Unit (ModuleCat.of (WeylAlgebra k Unit) (WeylAlgebra k Unit)) := fun h => by
  refine not_isHolonomic_twist (k := k) ?_
  refine isHolonomic_of_surjective Unit
    (LinearMap.toSpanSingleton (WeylAlgebra k Unit) (MvPolynomial (Fin 2) k) 1) ?_
    ((holonomic_of_iff Unit _).1 h)
  intro f
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    obtain ⟨a, -, s, rfl, ha⟩ := monomial_mem_image (k := k) (d 0 + d 1) (d 0) (d 1) le_rfl
    refine ⟨c • a, ?_⟩
    rw [LinearMap.toSpanSingleton_apply, smul_assoc]
    have hd : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
      ext i; fin_cases i <;> simp
    rw [show a • (1 : MvPolynomial (Fin 2) k) = _ from ha, hd, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ a b⟩

section Closure

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- In characteristic zero the submodules, the quotients and the extensions of holonomic modules are
holonomic, and holonomic modules have finite length. -/
theorem isSerreClass_holonomic_and_le_isFiniteLength :
    (holonomic k (Fin n) : ObjectProperty (ModuleCat.{0} (WeylAlgebra k (Fin n)))).IsSerreClass ∧
      (holonomic k (Fin n) : ObjectProperty (ModuleCat.{0} (WeylAlgebra k (Fin n)))) ≤
        ModuleCat.isFiniteLength (WeylAlgebra k (Fin n)) :=
  ⟨FurtherNotions.isSerreClass_holonomic, FurtherNotions.holonomic_le_isFiniteLength⟩

/-- In characteristic zero a nonzero module with the generators `S` is holonomic exactly when its
dimension, the least `d` such that the filtration `F_p D(n) · S` grows at most like `p ^ d`, is the
number `n` of the variables. -/
theorem isHolonomic_iff_isLeast {M : Type} [AddCommGroup M] [Module k M]
    [Module (WeylAlgebra k (Fin n)) M] [IsScalarTower k (WeylAlgebra k (Fin n)) M] [Nontrivial M]
    {S : Finset M} (hS : Submodule.span (WeylAlgebra k (Fin n)) (S : Set M) = ⊤) :
    IsHolonomic k (Fin n) M ↔ IsLeast {d : ℕ | ∃ c : ℕ, ∀ p, Module.rank k (Submodule.span k
      (Set.image2 (· • ·) (bernsteinFiltration k (Fin n) p : Set (WeylAlgebra k (Fin n)))
        (S : Set M))) ≤ (c * (p + 1) ^ d : ℕ)} n := by
  refine ⟨fun h => ⟨?_, fun d ⟨c, hc⟩ => FurtherNotions.le_of_rank_span_le hS hc⟩,
    fun ⟨⟨c, hc⟩, _⟩ => ?_⟩
  · simpa using h.2 S
  · exact WeylAction.isHolonomic_ofModule_iff.1 ⟨_, c, WeylAction.isFiltration_span hS fun p =>
      Module.rank_lt_aleph0_iff.1 ((hc p).trans_lt Cardinal.natCast_lt_aleph0),
      fun p => Module.finrank_le_of_rank_le (hc p)⟩

end Closure

end WeylAlgebra

end
