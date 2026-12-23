import Canon.Skein.Module.Specialization
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.NormNum

noncomputable section

open LaurentPolynomial
open scoped Pointwise Manifold ContDiff

namespace LaurentPolynomial.Sanity

variable (V : Type*) [AddCommGroup V] [Module ℂ[T;T⁻¹] V] (ξ : ℂˣ)

/-- The projection of `V` onto its specialization at `ξ`. -/
def proj : V →ₗ[ℂ[T;T⁻¹]] specialization V ξ :=
  Submodule.mkQ _

/-- Every element of the specialization is the class of an element of `V`. -/
theorem proj_surjective : Function.Surjective (proj V ξ) :=
  Submodule.mkQ_surjective _

/-- The class of `v` vanishes exactly when `v` is a multiple `(t - ξ) w`. -/
theorem proj_eq_zero_iff (v : V) :
    proj V ξ v = 0 ↔ ∃ w : V, v = (T 1 - C (ξ : ℂ) : ℂ[T;T⁻¹]) • w := by
  rw [proj, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, -, h⟩
    exact ⟨w, h.symm⟩
  · rintro ⟨w, h⟩
    exact ⟨w, Submodule.mem_top, h.symm⟩

/-- In the specialization at `ξ` the variable `t` acts as the scalar `ξ`. -/
theorem T_smul_eq (x : specialization V ξ) :
    (T 1 : ℂ[T;T⁻¹]) • x = (C (ξ : ℂ) : ℂ[T;T⁻¹]) • x := by
  obtain ⟨v, rfl⟩ := proj_surjective V ξ x
  rw [← sub_eq_zero, ← sub_smul, ← map_smul, proj_eq_zero_iff]
  exact ⟨v, rfl⟩

/-- The universal property: a linear map out of `V` on whose values `t` acts as `ξ` factors
uniquely through the specialization at `ξ`. -/
theorem existsUnique_lift {W : Type*} [AddCommGroup W] [Module ℂ[T;T⁻¹] W] (f : V →ₗ[ℂ[T;T⁻¹]] W)
    (hf : ∀ v, (T 1 : ℂ[T;T⁻¹]) • f v = (C (ξ : ℂ) : ℂ[T;T⁻¹]) • f v) :
    ∃! g : specialization V ξ →ₗ[ℂ[T;T⁻¹]] W, ∀ v, g (proj V ξ v) = f v := by
  have hker : (T 1 - C (ξ : ℂ) : ℂ[T;T⁻¹]) • (⊤ : Submodule ℂ[T;T⁻¹] V) ≤ LinearMap.ker f := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv
    rw [LinearMap.mem_ker, map_smul, sub_smul, hf, sub_self]
  refine ⟨Submodule.liftQ _ f hker, fun v => Submodule.liftQ_apply _ f v, fun g hg => ?_⟩
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := proj_surjective V ξ x
  rw [hg]
  exact (Submodule.liftQ_apply _ f v).symm

/-- The action of the quotient ring `R_ξ = R/(t - ξ)` on the specialization is induced from the
action of `R`. -/
theorem quotient_smul (f : ℂ[T;T⁻¹]) (x : specialization V ξ) :
    Ideal.Quotient.mk (Ideal.span {(T 1 - C (ξ : ℂ) : ℂ[T;T⁻¹])}) f • x = f • x :=
  rfl

/-- Evaluation of a Laurent polynomial at the nonzero number `ξ`. -/
def evalAt : ℂ[T;T⁻¹] →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) ξ

theorem evalAt_T_one : evalAt ξ (T 1) = ξ := by
  rw [evalAt, eval₂_T, zpow_one]

theorem evalAt_C (a : ℂ) : evalAt ξ (C a) = a := by
  rw [evalAt, eval₂_C, RingHom.id_apply]

/-- The factor theorem for Laurent polynomials: one that vanishes at `ξ` is a multiple of
`t - ξ`. -/
theorem exists_eq_mul_of_evalAt_eq_zero (f : ℂ[T;T⁻¹]) (h : evalAt ξ f = 0) :
    ∃ g : ℂ[T;T⁻¹], f = (T 1 - C (ξ : ℂ)) * g := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  have hroot : p.IsRoot (ξ : ℂ) := by
    have h1 : evalAt ξ (Polynomial.toLaurent p) = 0 := by rw [hp, map_mul, h, zero_mul]
    rw [evalAt, eval₂_toLaurent, Polynomial.eval₂_id] at h1
    exact h1
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  refine ⟨Polynomial.toLaurent q * T (-(n : ℤ)), ?_⟩
  have h2 : f = f * T n * T (-(n : ℤ)) := by
    rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
  rw [h2, ← hp, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, mul_assoc]

/-- Evaluation at `ξ` on classes modulo `t - ξ`. -/
def groundEval : specialization ℂ[T;T⁻¹] ξ →ₛₗ[evalAt ξ] ℂ :=
  Submodule.liftQ _ (evalAt ξ).toSemilinearMap (by
    intro f hf
    obtain ⟨g, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hf
    show evalAt ξ ((T 1 - C (ξ : ℂ)) * g) = 0
    rw [map_mul, map_sub, evalAt_T_one, evalAt_C, sub_self, zero_mul])

theorem groundEval_proj (f : ℂ[T;T⁻¹]) : groundEval ξ (proj ℂ[T;T⁻¹] ξ f) = evalAt ξ f :=
  rfl

/-- The ground ring specialised at `ξ` is a copy of `ℂ`: the class of `f` goes to the value
`f(ξ)`. -/
def groundEquiv : specialization ℂ[T;T⁻¹] ξ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := groundEval ξ
      map_add' := map_add _
      map_smul' := fun a x => by
        obtain ⟨f, rfl⟩ := proj_surjective ℂ[T;T⁻¹] ξ x
        rw [← LinearMap.map_smul_of_tower, groundEval_proj, groundEval_proj, smul_eq_C_mul,
          map_mul, evalAt_C, RingHom.id_apply, smul_eq_mul] }
    ⟨by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨f, rfl⟩ := proj_surjective ℂ[T;T⁻¹] ξ x
      obtain ⟨g, rfl⟩ := exists_eq_mul_of_evalAt_eq_zero ξ f hx
      exact (proj_eq_zero_iff _ ξ _).2 ⟨g, rfl⟩,
    fun a => ⟨proj ℂ[T;T⁻¹] ξ (C a), evalAt_C ξ a⟩⟩

theorem groundEquiv_proj (f : ℂ[T;T⁻¹]) : groundEquiv ξ (proj ℂ[T;T⁻¹] ξ f) = evalAt ξ f :=
  rfl

/-- Two Laurent polynomials have the same class modulo `t - ξ` exactly when they take the same
value at `ξ`. -/
theorem proj_eq_proj_iff (f g : ℂ[T;T⁻¹]) :
    proj ℂ[T;T⁻¹] ξ f = proj ℂ[T;T⁻¹] ξ g ↔ evalAt ξ f = evalAt ξ g := by
  rw [← groundEquiv_proj, ← groundEquiv_proj, (groundEquiv ξ).injective.eq_iff]

/-- Computed value: modulo `t - 2` the class of `t` is the class of the constant `2`. -/
theorem mk_T_eq_mk_C_two :
    (Submodule.Quotient.mk (T 1) : specialization ℂ[T;T⁻¹] (Units.mk0 2 two_ne_zero)) =
      Submodule.Quotient.mk (C 2) :=
  (proj_eq_proj_iff _ _ _).2 (by rw [evalAt_T_one, evalAt_C, Units.val_mk0])

/-- Computed value: modulo `t - 2` the class of `t²` is the class of the constant `4`. -/
theorem mk_T_two_eq_mk_C_four :
    (Submodule.Quotient.mk (T 2) : specialization ℂ[T;T⁻¹] (Units.mk0 2 two_ne_zero)) =
      Submodule.Quotient.mk (C 4) :=
  (proj_eq_proj_iff _ _ _).2 (by
    rw [evalAt, eval₂_T, eval₂_C, RingHom.id_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    norm_num)

/-- Computed value: modulo `t - 2` the class of `t⁻¹` is the class of the constant `1/2`. -/
theorem mk_T_neg_one_eq_mk_C_half :
    (Submodule.Quotient.mk (T (-1)) : specialization ℂ[T;T⁻¹] (Units.mk0 2 two_ne_zero)) =
      Submodule.Quotient.mk (C (1 / 2)) :=
  (proj_eq_proj_iff _ _ _).2 (by
    rw [evalAt, eval₂_T, eval₂_C, RingHom.id_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    norm_num)

/-- Modulo `t - 2` the class of `t` is not the class of the constant `3`: the specialization
remembers the point `ξ`. -/
theorem mk_T_ne_mk_C_three :
    (Submodule.Quotient.mk (T 1) : specialization ℂ[T;T⁻¹] (Units.mk0 2 two_ne_zero)) ≠
      Submodule.Quotient.mk (C 3) := fun h => by
  have h1 := (proj_eq_proj_iff _ _ _).1 h
  rw [evalAt_T_one, evalAt_C, Units.val_mk0] at h1
  norm_num at h1

/-- At `ξ = -1` the class of `t² ` is the class of `1`, while the class of `t` is not. -/
theorem mk_T_two_eq_one_at_neg_one :
    (Submodule.Quotient.mk (T 2) : specialization ℂ[T;T⁻¹] (-1)) = Submodule.Quotient.mk 1 ∧
      (Submodule.Quotient.mk (T 1) : specialization ℂ[T;T⁻¹] (-1)) ≠ Submodule.Quotient.mk 1 := by
  refine ⟨(proj_eq_proj_iff _ _ _).2 ?_, fun h => ?_⟩
  · rw [evalAt, eval₂_T, map_one, Units.val_zpow_eq_zpow_val]
    norm_num
  · have h1 := (proj_eq_proj_iff _ _ _).1 h
    rw [evalAt_T_one, map_one] at h1
    norm_num at h1

/-- The ground ring specialised at any `ξ` is not the zero module. -/
theorem nontrivial_ground : Nontrivial (specialization ℂ[T;T⁻¹] ξ) :=
  (groundEquiv ξ).toEquiv.nontrivial

/-- Specialising twice at two different points leaves nothing: on `V_ξ` the element `t - ξ'`
acts as the nonzero scalar `ξ - ξ'`. -/
theorem subsingleton_specialization_specialization (ξ' : ℂˣ) (h : ξ ≠ ξ') :
    Subsingleton (specialization (specialization V ξ) ξ') := by
  refine ⟨fun a b => ?_⟩
  suffices hz : ∀ y : specialization (specialization V ξ) ξ', y = 0 by rw [hz a, hz b]
  intro y
  obtain ⟨x, rfl⟩ := proj_surjective (specialization V ξ) ξ' y
  have hne : (ξ : ℂ) - ξ' ≠ 0 := sub_ne_zero.2 fun h' => h (Units.ext h')
  refine (proj_eq_zero_iff _ ξ' x).2 ⟨(C ((ξ : ℂ) - ξ')⁻¹ : ℂ[T;T⁻¹]) • x, ?_⟩
  rw [smul_comm, sub_smul, T_smul_eq, ← sub_smul, ← map_sub, smul_smul, ← map_mul,
    inv_mul_cancel₀ hne, map_one, one_smul]

/-- The complex numbers as a module over the Laurent polynomials on which `t` acts as
multiplication by the nonzero number `a`. -/
abbrev pointModule (a : ℂˣ) : Module ℂ[T;T⁻¹] ℂ :=
  Module.compHom ℂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) a)

theorem pointModule_smul (a : ℂˣ) (f : ℂ[T;T⁻¹]) (z : ℂ) :
    (pointModule a).smul f z = LaurentPolynomial.eval₂ (RingHom.id ℂ) a f * z :=
  rfl

/-- Specialising at the point where `t` already acts leaves the module `ℂ_2` nonzero. -/
theorem nontrivial_pointModule_two :
    Nontrivial (@specialization ℂ _ (pointModule (Units.mk0 2 two_ne_zero))
      (Units.mk0 2 two_ne_zero)) := by
  let _ := pointModule (Units.mk0 2 two_ne_zero)
  refine Submodule.Quotient.nontrivial_iff.2 fun h => ?_
  have h1 : (1 : ℂ) ∈ (T 1 - C ((Units.mk0 2 two_ne_zero : ℂˣ) : ℂ) : ℂ[T;T⁻¹]) •
      (⊤ : Submodule ℂ[T;T⁻¹] ℂ) := by rw [h]; exact Submodule.mem_top
  obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h1
  have h2 : LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)
      (T 1 - C ((Units.mk0 2 two_ne_zero : ℂˣ) : ℂ)) * w = 1 := hw
  rw [map_sub, eval₂_T, eval₂_C, zpow_one, RingHom.id_apply, sub_self, zero_mul] at h2
  exact zero_ne_one h2

/-- Specialising the module `ℂ_2` at the other point `3` leaves nothing. -/
theorem subsingleton_pointModule_two_three :
    Subsingleton (@specialization ℂ _ (pointModule (Units.mk0 2 two_ne_zero))
      (Units.mk0 3 three_ne_zero)) := by
  let _ := pointModule (Units.mk0 2 two_ne_zero)
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun z _ => ?_)
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨-z, Submodule.mem_top, ?_⟩
  show LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)
      (T 1 - C ((Units.mk0 3 three_ne_zero : ℂˣ) : ℂ)) * -z = z
  rw [map_sub, eval₂_T, eval₂_C, zpow_one, RingHom.id_apply, Units.val_mk0, Units.val_mk0]
  ring

/-- The skein module specialised at `ξ`, the case `V = S(M)`: there `t` acts as `ξ`. -/
theorem skeinModuleAt_T_smul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)
    (x : Kauffman.skeinModuleAt M o ξ) :
    (T 1 : ℂ[T;T⁻¹]) • x = (C (ξ : ℂ) : ℂ[T;T⁻¹]) • x :=
  T_smul_eq _ ξ x

end LaurentPolynomial.Sanity

end
