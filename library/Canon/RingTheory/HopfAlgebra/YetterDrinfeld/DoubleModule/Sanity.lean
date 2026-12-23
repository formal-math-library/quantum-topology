import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleModule
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld
import Canon.Models.DrinfeldDouble.Twisted
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.FurtherTheory.TwistedDoubleTheta
import Canon.Lemmas.TwistedQuantumDouble.CenterEquivalence
import Canon.Lemmas.TwistedQuantumDouble.Cocycle
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the modules over the twisted quantum double

* In every module the elements `e (g, 1)` split the space into degrees, and `e (g, x)` kills the
  degree `a` unless `g = x a x⁻¹`; two basis elements act as their product, with the factor `θ`.
* The source's parametrisation: conjugate degrees are isomorphic by `e (x a x⁻¹, x)` and the
  centraliser of `a` acts on the degree `a` projectively, with the multiplier `θ_a`.
* For the trivial cocycle and any finite group, the functions on `G` form a module of dimension
  `|G|`: `e (g, x)` moves the point `a` to `g = x a x⁻¹`.
* Every double acts on itself, by a faithful module of dimension `|G| ^ 2`.
* For the trivial cocycle the modules are the Yetter–Drinfeld modules over `G`, and the modules
  over the Drinfeld double `D(G)`.
* A projective representation of the centralizer of `a` induces a module of dimension the size of
  the class times its degree, simple when it is irreducible, and every simple module is one.
* The twist `∑ e (g, g)` is central; on a simple module it is a scalar, the quotient of the
  character at `a` and at `1`, with the power of the order of `a` fixed by the cocycle. For the
  group of order 55 and an inflated cocycle its values are `η ν`.
* For the non-trivial cocycle of the group with two elements there is a one-dimensional module in
  the degree of the generator, the semion, on which the square of the generator is `-1`; none has
  square `1`.
-/

namespace TwistedQuantumDouble

namespace RepObjSanity

open groupCohomology TensorCat.VecG

noncomputable section

variable {k : Type} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

/-- Two basis elements act as their product. -/
theorem obj_comp (X : RepObj ω hω) (g x h y : G) (v : X.carrier) :
    X.ρ (e ω (g, x)) (X.ρ (e ω (h, y)) v) =
      if g = x * h * x⁻¹ then (theta ω g x y : k) • X.ρ (e ω (g, x * y)) v else 0 := by
  rw [← Module.End.mul_apply, ← X.map_mul]
  simp only [mul, Module.Basis.constr_basis]
  split_ifs
  · rw [map_smul]; rfl
  · rw [map_zero]; rfl

/-- The idempotents `e (g, 1)` sum to the identity and are orthogonal. -/
theorem obj_degrees (X : RepObj ω hω) (v : X.carrier) :
    ∑ g : G, X.ρ (e ω (g, 1)) v = v ∧ ∀ g h : G,
      X.ρ (e ω (g, 1)) (X.ρ (e ω (h, 1)) v) = if g = h then X.ρ (e ω (h, 1)) v else 0 := by
  constructor
  · have h := LinearMap.congr_fun X.map_unit v
    rw [unit, map_sum, LinearMap.sum_apply] at h
    exact h
  · intro g h
    rw [obj_comp, theta_one_fst hω]
    simp only [Units.val_one, one_smul, one_mul, inv_one, mul_one]
    split_ifs with hgh
    · rw [hgh]
    · rfl

/-- On the degree `a` the element `e (g, x)` vanishes unless `g = x a x⁻¹`: the modules are left
modules, and `x` moves the degrees by conjugation. -/
theorem obj_conjugation {k : Type} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}
    (X : RepObj ω hω) {a g x : G} {v : X.carrier} (hv : X.ρ (e ω (a, 1)) v = v)
    (h : g ≠ x * a * x⁻¹) : X.ρ (e ω (g, x)) v = 0 := by
  rw [← hv, obj_comp, if_neg h]

/-- The parametrisation by a class and a centraliser. The element `e (x a x⁻¹, x)` carries the
degree `a` into the degree `x a x⁻¹` and is undone by `e (a, x⁻¹)` up to the factor `θ`; on the
degree `a` the centraliser of `a` acts projectively, with the multiplier `θ_a`. -/
theorem obj_class_centralizer (X : RepObj ω hω) {a : G} {v : X.carrier}
    (hv : X.ρ (e ω (a, 1)) v = v) (x y : G) :
    X.ρ (e ω (x * a * x⁻¹, 1)) (X.ρ (e ω (x * a * x⁻¹, x)) v) = X.ρ (e ω (x * a * x⁻¹, x)) v ∧
      X.ρ (e ω (a, x⁻¹)) (X.ρ (e ω (x * a * x⁻¹, x)) v) = (theta ω a x⁻¹ x : k) • v ∧
      (x * a = a * x → X.ρ (e ω (a, x)) (X.ρ (e ω (a, y)) v) =
        (theta ω a x y : k) • X.ρ (e ω (a, x * y)) v) := by
  refine ⟨?_, ?_, fun hx => ?_⟩
  · rw [obj_comp, if_pos (by group), theta_one_fst hω, Units.val_one, one_smul, one_mul]
  · rw [obj_comp, if_pos (by group), inv_mul_cancel, hv]
  · rw [obj_comp, if_pos (by rw [hx, mul_inv_cancel_right])]

omit [Fintype G] [DecidableEq G] in
/-- The trivial cocycle is normalized. -/
theorem one_normalized :
    IsNormalizedMulCocycle₃ fun a b c => (fun _ : G × G × G => (1 : kˣ)) (a, b, c) :=
  ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩

/-- Example. For the trivial cocycle the functions on `G`, with `x` moving `a` to `x a x⁻¹`. -/
def fluxModule (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    RepObj (fun _ : G × G × G => (1 : kˣ)) one_normalized where
  carrier := G →₀ k
  ρ := (e _).constr k fun p => Finsupp.linearCombination k fun a =>
    if p.1 = p.2 * a * p.2⁻¹ then Finsupp.single p.1 (1 : k) else 0
  map_mul := by
    intro s t
    refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
      (mul fun _ : G × G × G => (1 : kˣ)).compr₂ ((e _).constr k fun p =>
          Finsupp.linearCombination k fun a =>
            if p.1 = p.2 * a * p.2⁻¹ then Finsupp.single p.1 (1 : k) else 0) =
        (LinearMap.mul k (Module.End k (G →₀ k))).compl₁₂ ((e _).constr k fun p =>
            Finsupp.linearCombination k fun a =>
              if p.1 = p.2 * a * p.2⁻¹ then Finsupp.single p.1 (1 : k) else 0)
          ((e _).constr k fun p => Finsupp.linearCombination k fun a =>
            if p.1 = p.2 * a * p.2⁻¹ then Finsupp.single p.1 (1 : k) else 0)) s) t
    refine (e _).ext fun p => (e _).ext fun q => Finsupp.lhom_ext fun a c => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨h, y⟩ := q
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      Module.End.mul_apply, mul, Module.Basis.constr_basis, theta, mul_one, inv_one,
      Units.val_one, one_smul, Finsupp.linearCombination_single]
    by_cases hh : h = y * a * y⁻¹
    · subst hh
      by_cases hg : g = x * (y * a * y⁻¹) * x⁻¹
      · rw [if_pos hg, Module.Basis.constr_basis, Finsupp.linearCombination_single, if_pos rfl,
          if_pos (by rw [hg]; group), map_smul, Finsupp.linearCombination_single, if_pos hg,
          one_smul]
      · rw [if_neg hg, map_zero, LinearMap.zero_apply, if_pos rfl, map_smul,
          Finsupp.linearCombination_single, if_neg hg, smul_zero, smul_zero]
    · rw [if_neg hh, smul_zero, map_zero]
      split_ifs with hg
      · rw [Module.Basis.constr_basis, Finsupp.linearCombination_single,
          if_neg (fun h' => hh (mul_left_cancel (mul_right_cancel (b := x⁻¹) (a := x * h)
            (c := x * (y * a * y⁻¹)) (hg.symm.trans
              ((show g = x * y * a * (x * y)⁻¹ from h').trans (by group)))))), smul_zero]
      · rw [map_zero, LinearMap.zero_apply]
  map_unit := by
    refine Finsupp.lhom_ext fun a c => ?_
    simp [unit, map_sum, LinearMap.sum_apply, smul_ite, Finsupp.smul_single]

/-- Value. The action on that module, whose dimension is the order of the group. -/
theorem fluxModule_values (g x a : G) :
    (fluxModule k G).ρ (e _ (g, x)) (Finsupp.single a 1) =
        (if g = x * a * x⁻¹ then Finsupp.single g 1 else 0 : G →₀ k) ∧
      Module.finrank k (fluxModule k G).carrier = Fintype.card G := by
  refine ⟨?_, Module.finrank_finsupp_self k⟩
  change ((e _).constr k fun p => Finsupp.linearCombination k fun a =>
    if p.1 = p.2 * a * p.2⁻¹ then Finsupp.single p.1 (1 : k) else 0) (e _ (g, x)) _ = _
  simp

/-- The non-trivial cocycle of the group with two elements. -/
def semionOmega : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
    ℂˣ :=
  fun p => semion.1.1 p.1 p.2.1 p.2.2

/-- It is a normalized 3-cocycle. -/
theorem semionOmega_normalized :
    IsNormalizedMulCocycle₃ fun a b c => semionOmega (a, b, c) :=
  ⟨semion.2.1, fun _ _ => if_neg fun e => one_ne_genTwo e.2.1⟩

/-- `θ` of the semion cocycle at the generator: `-1` on the pair of generators. -/
theorem theta_semionOmega (g x y : Multiplicative (ZMod 2)) :
    theta semionOmega g x y = if g = genTwo ∧ x = genTwo ∧ y = genTwo then -1 else 1 := by
  rcases eq_one_or_eq_genTwo x with rfl | rfl <;> rcases eq_one_or_eq_genTwo y with rfl | rfl <;>
    rcases eq_one_or_eq_genTwo g with rfl | rfl <;>
    simp [theta, semionOmega, semion, one_ne_genTwo, genTwo_inv, genTwo_mul_genTwo]

/-- Example and value. The semion: a line in the degree of the generator on which the generator
acts by `i`. -/
theorem exists_semion :
    ∃ X : RepObj semionOmega semionOmega_normalized, Module.finrank ℂ X.carrier = 1 ∧
      X.ρ (e semionOmega (genTwo, 1)) = 1 ∧
      X.ρ (e semionOmega (genTwo, genTwo)) = Complex.I • 1 := by
  let f : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℂ := fun p =>
    if p.1 = genTwo then if p.2 = genTwo then Complex.I else 1 else 0
  refine ⟨{ carrier := ℂ
            ρ := (LinearMap.lsmul ℂ ℂ) ∘ₗ (e semionOmega).constr ℂ f
            map_mul := fun s t => ?_
            map_unit := ?_ }, Module.finrank_self ℂ, ?_, ?_⟩
  · refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
      (mul semionOmega).compr₂ ((LinearMap.lsmul ℂ ℂ) ∘ₗ (e semionOmega).constr ℂ f) =
        (LinearMap.mul ℂ (Module.End ℂ ℂ)).compl₁₂
          ((LinearMap.lsmul ℂ ℂ) ∘ₗ (e semionOmega).constr ℂ f)
          ((LinearMap.lsmul ℂ ℂ) ∘ₗ (e semionOmega).constr ℂ f)) s) t
    refine (e _).ext fun p => (e _).ext fun q => LinearMap.ext fun c => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨h, y⟩ := q
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      Module.End.mul_apply, LinearMap.comp_apply, mul, Module.Basis.constr_basis,
      LinearMap.lsmul_apply, smul_eq_mul, theta_semionOmega, mul_inv_cancel_comm]
    rcases eq_one_or_eq_genTwo g with rfl | rfl <;> rcases eq_one_or_eq_genTwo h with rfl | rfl <;>
      rcases eq_one_or_eq_genTwo x with rfl | rfl <;>
      rcases eq_one_or_eq_genTwo y with rfl | rfl <;>
      simp only [f, one_ne_genTwo, one_ne_genTwo.symm, genTwo_mul_genTwo, one_mul, mul_one,
        and_true, and_false, if_true, if_false, LinearMap.map_smul, map_zero, smul_eq_mul,
        Module.Basis.constr_basis, Units.val_one, Units.val_neg] <;>
      ring_nf <;> simp [Complex.I_sq]
  · refine LinearMap.ext fun c => ?_
    rw [unit, map_sum, LinearMap.sum_apply, Finset.sum_eq_single genTwo]
    · rw [LinearMap.comp_apply, Module.Basis.constr_basis]
      simp [f, one_ne_genTwo]
    · intro x _ hx
      rw [LinearMap.comp_apply, Module.Basis.constr_basis]
      simp [f, hx]
    · simp
  · refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis]
    simp [f, one_ne_genTwo]
  · refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis]
    simp [f]

/-- Non-example. In no module does the generator act on its own degree with square `1`: the
square is `-1`. -/
theorem semion_sq (X : RepObj semionOmega semionOmega_normalized) (v : X.carrier)
    (hv : X.ρ (e semionOmega (genTwo, 1)) v = v) :
    X.ρ (e semionOmega (genTwo, genTwo)) (X.ρ (e semionOmega (genTwo, genTwo)) v) = -v := by
  rw [obj_comp, if_pos (by group), theta_semionOmega, if_pos ⟨rfl, rfl, rfl⟩, genTwo_mul_genTwo,
    hv]
  simp


/-! ### Consequences of the axioms -/

/-- Property. On the centralizer of a degree the action is projective with the source's 2-cocycle
`(x, y) ↦ ω(a, x, y) ω(x, y, a) / ω(x, a, y)`. -/
theorem obj_projective_source {k : Type} [Field k] {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {ω : G × G × G → kˣ}
    {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)} (X : RepObj ω hω) {a x y : G}
    (hx : x * a = a * x) (hy : y * a = a * y) (v : X.carrier) :
    X.ρ (e ω (a, x)) (X.ρ (e ω (a, y)) v) =
      ((ω (a, x, y) * ω (x, y, a) * (ω (x, a, y))⁻¹ : kˣ) : k) • X.ρ (e ω (a, x * y)) v := by
  rw [obj_comp, if_pos (by rw [hx, mul_inv_cancel_right]),
    FurtherTheory.TwistedDouble.theta_centralizer hx hy]

/-- Property. An endomorphism of a module that is injective is bijective, as in every category of
finite-dimensional modules. -/
theorem obj_injective_endomorphism_bijective {k : Type} [Field k] {G : Type} [Group G]
    [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
    {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)} (X : RepObj ω hω)
    (f : X.carrier →ₗ[k] X.carrier) (_hf : ∀ a, f ∘ₗ X.ρ a = X.ρ a ∘ₗ f)
    (hinj : Function.Injective f) : Function.Bijective f :=
  ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- A linear map that commutes with the basis elements commutes with the action. -/
theorem comm_of_basis (X Y : RepObj ω hω) (f : X.carrier →ₗ[k] Y.carrier)
    (h : ∀ g x v, f (X.ρ (e ω (g, x)) v) = Y.ρ (e ω (g, x)) (f v))
    (a : TwistedQuantumDouble k G ω) : f ∘ₗ X.ρ a = Y.ρ a ∘ₗ f := by
  have key : (LinearMap.llcomp k _ _ _ f) ∘ₗ X.ρ = (LinearMap.lcomp k _ f) ∘ₗ Y.ρ :=
    (e ω).ext fun p => LinearMap.ext fun v => h p.1 p.2 v
  exact LinearMap.congr_fun key a

/-- A subspace stable under the basis elements is stable under the action. -/
theorem mem_of_basis (X : RepObj ω hω) (U : Submodule k X.carrier)
    (h : ∀ g x, ∀ v ∈ U, X.ρ (e ω (g, x)) v ∈ U) (a : TwistedQuantumDouble k G ω)
    {v : X.carrier} (hv : v ∈ U) : X.ρ a v ∈ U := by
  rw [← (e ω).sum_repr a, map_sum, LinearMap.sum_apply]
  exact U.sum_mem fun p _ => by
    rw [map_smul, LinearMap.smul_apply]
    exact U.smul_mem _ (h p.1 p.2 v hv)

/-- A module given by the operators of the basis elements. -/
def ofOps {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ω : G × G × G → kˣ) (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c))
    (op : G → G → Module.End k V)
    (hmul : ∀ g x h y v, op g x (op h y v) =
      if g = x * h * x⁻¹ then (theta ω g x y : k) • op g (x * y) v else 0)
    (hunit : ∀ v, ∑ g, op g 1 v = v) : RepObj ω hω where
  carrier := V
  ρ := (e ω).constr k fun p => op p.1 p.2
  map_mul := by
    intro s t
    refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
      (mul ω).compr₂ ((e ω).constr k fun p => op p.1 p.2) =
        (LinearMap.mul k (Module.End k V)).compl₁₂ ((e ω).constr k fun p => op p.1 p.2)
          ((e ω).constr k fun p => op p.1 p.2)) s) t
    refine (e ω).ext fun p => (e ω).ext fun q => LinearMap.ext fun v => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      Module.End.mul_apply, mul, Module.Basis.constr_basis, hmul]
    split_ifs <;> simp
  map_unit := LinearMap.ext fun v => by
    simp only [unit, map_sum, LinearMap.sum_apply, Module.Basis.constr_basis, hunit,
      Module.End.one_apply]

/-- The basis elements act on it by the given operators. -/
theorem ofOps_action {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (op : G → G → Module.End k V) (hmul hunit) (g x : G) (v : V) :
    (ofOps ω hω op hmul hunit).ρ (e ω (g, x)) v = op g x v := by
  change ((e ω).constr k fun p => op p.1 p.2) (e ω (g, x)) v = _
  rw [Module.Basis.constr_basis]

/-- Example. For every cocycle the double acts on itself from the left. -/
def regular (ω : G × G × G → kˣ) (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) :
    RepObj ω hω :=
  haveI : Module.Finite k (TwistedQuantumDouble k G ω) := Module.Finite.of_basis (e ω)
  ofOps ω hω (fun g x => mul ω (e ω (g, x)))
    (fun g x h y v => by
      have key : (mul ω (e ω (g, x))) ∘ₗ mul ω (e ω (h, y)) =
          if g = x * h * x⁻¹ then (theta ω g x y : k) • mul ω (e ω (g, x * y)) else 0 := by
        refine (e ω).ext fun q => ?_
        obtain ⟨l, z⟩ := q
        simp only [LinearMap.comp_apply, mul, Module.Basis.constr_basis]
        by_cases hh : h = y * l * y⁻¹
        · subst hh
          by_cases hg : g = x * (y * l * y⁻¹) * x⁻¹
          · subst hg
            rw [if_pos rfl, if_pos rfl, map_smul, LinearMap.smul_apply,
              Module.Basis.constr_basis, Module.Basis.constr_basis]
            rw [if_pos rfl, if_pos (by group), smul_smul, smul_smul]
            have ht := congrArg Units.val (FurtherTheory.TwistedDouble.theta_assoc hω
              (x * (y * l * y⁻¹) * x⁻¹) x y z)
            simp only [Units.val_mul,
              show x⁻¹ * (x * (y * l * y⁻¹) * x⁻¹) * x = y * l * y⁻¹ by group] at ht
            rw [mul_assoc x y z, ht]
          · rw [if_pos rfl, if_neg hg, map_smul, Module.Basis.constr_basis, if_neg hg]
            simp
        · rw [if_neg hh, map_zero]
          by_cases hg : g = x * h * x⁻¹
          · rw [if_pos hg, LinearMap.smul_apply]
            simp only [Module.Basis.constr_basis]
            rw [if_neg, smul_zero]
            intro h'
            exact hh (mul_left_cancel (mul_right_cancel (b := x⁻¹) (a := x * h)
              (c := x * (y * l * y⁻¹)) (hg.symm.trans (h'.trans (by group)))))
          · rw [if_neg hg, LinearMap.zero_apply]
      refine (LinearMap.congr_fun key v).trans ?_
      split_ifs <;> rfl)
    (fun v => by
      have key : ∑ g, mul ω (e ω (g, 1)) = LinearMap.id := by
        refine (e ω).ext fun q => ?_
        obtain ⟨l, z⟩ := q
        rw [LinearMap.sum_apply, Finset.sum_eq_single l]
        · simp only [mul, Module.Basis.constr_basis, theta_one_fst hω, Units.val_one, one_smul,
            one_mul, inv_one, mul_one, if_true, LinearMap.id_apply]
        · intro g _ hg
          simp only [mul, Module.Basis.constr_basis, one_mul, inv_one, mul_one, if_neg hg]
        · simp
      refine Eq.trans ?_ (LinearMap.congr_fun key v)
      rw [LinearMap.sum_apply])

/-- Value. The regular module has dimension `|G| ^ 2`, and a non-zero element of the double does
not act on it as zero. -/
theorem regular_values :
    Module.finrank k (regular ω hω).carrier = Fintype.card G ^ 2 ∧
      ∀ a, (regular ω hω).ρ a = 0 → a = 0 := by
  refine ⟨?_, fun a ha => ?_⟩
  · change Module.finrank k (TwistedQuantumDouble k G ω) = _
    rw [Module.finrank_eq_card_basis (e ω), Fintype.card_prod, sq]
  · have key : ((regular ω hω).ρ.flip (unit ω) :
        TwistedQuantumDouble k G ω →ₗ[k] TwistedQuantumDouble k G ω) = LinearMap.id := by
      refine (e ω).ext fun p => ?_
      obtain ⟨g, x⟩ := p
      change (regular ω hω).ρ (e ω (g, x)) (unit ω) = e ω (g, x)
      have : Module.Finite k (TwistedQuantumDouble k G ω) := Module.Finite.of_basis (e ω)
      refine (ofOps_action _ _ _ g x _).trans ?_
      rw [unit, map_sum, Finset.sum_eq_single (x⁻¹ * g * x)]
      · simp only [mul, Module.Basis.constr_basis]
        rw [if_pos (by group), FurtherTheory.TwistedDouble.theta_one_snd hω, Units.val_one,
          one_smul, mul_one]
      · intro l _ hl
        simp only [mul, Module.Basis.constr_basis]
        exact if_neg fun h => hl (by rw [h]; group)
      · simp
    have h := LinearMap.congr_fun key a
    change (regular ω hω).ρ a (unit ω) = a at h
    rw [ha] at h
    exact h.symm


/-! ### The trivial cocycle: the Drinfeld double `D(G)` -/

/-- For the trivial cocycle a module determines, and is determined by, a Yetter–Drinfeld module
over `G` on the same space: `e (g, x)` is `x` followed by the projection to the degree `g`. -/
theorem trivial_yetterDrinfeld (X : RepObj (fun _ : G × G × G => (1 : kˣ)) one_normalized) :
    ∃! Y : YetterDrinfeldRepresentation k G X.carrier,
      ∀ g x v, X.ρ (e _ (g, x)) v = Y.coaction (Y.ρ x v) g := by
  have hmul : ∀ g x h y v, X.ρ (e _ (g, x)) (X.ρ (e _ (h, y)) v) =
      if g = x * h * x⁻¹ then X.ρ (e _ (g, x * y)) v else 0 := fun g x h y v => by
    rw [obj_comp]
    simp [theta]
  let π : Representation k G X.carrier :=
    { toFun := fun x => ∑ g, X.ρ (e _ (g, x))
      map_one' := LinearMap.ext fun v => by
        rw [LinearMap.sum_apply]
        exact (obj_degrees X v).1
      map_mul' := fun x y => LinearMap.ext fun v => by
        simp only [Module.End.mul_apply, LinearMap.sum_apply, map_sum, hmul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (x⁻¹ * g * x), if_pos (by group)]
        · intro h _ hh
          exact if_neg fun hg => hh (by rw [hg]; group)
        · simp }
  let δ : X.carrier →ₗ[k] G →₀ X.carrier :=
    (Finsupp.linearEquivFunOnFinite k X.carrier G).symm.toLinearMap ∘ₗ
      LinearMap.pi fun g => X.ρ (e _ (g, 1))
  have hδ : ∀ v g, δ v g = X.ρ (e _ (g, 1)) v := fun _ _ => rfl
  have hπ : ∀ g x v, X.ρ (e _ (g, x)) v = δ (π x v) g := by
    intro g x v
    change _ = X.ρ (e _ (g, 1)) ((∑ a, X.ρ (e _ (a, x))) v)
    rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single g]
    · rw [hmul, if_pos (by group), one_mul]
    · intro a _ ha
      rw [hmul, if_neg fun h => ha (by rw [h]; group)]
    · simp
  refine ⟨⟨π, δ, fun v => ?_, fun v g => ?_, fun g h v => ?_⟩, hπ, fun Y hY => ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (obj_degrees X v).1
  · refine Finsupp.ext fun a => ?_
    rw [hδ, hδ, (obj_degrees X v).2 a g, Finsupp.single_apply]
    by_cases hag : a = g
    · rw [if_pos hag, if_pos hag.symm]
    · rw [if_neg hag, if_neg (Ne.symm hag)]
  · rw [← hπ, hδ]
    change _ = (∑ a, X.ρ (e _ (a, g))) (X.ρ (e _ (h, 1)) v)
    rw [LinearMap.sum_apply, Finset.sum_eq_single (g * h * g⁻¹)]
    · rw [hmul, if_pos rfl, mul_one]
    · intro a _ ha
      rw [hmul, if_neg ha]
    · simp
  · have e₁ : Y.ρ = π := DFunLike.ext _ _ fun x => LinearMap.ext fun v => by
      change _ = (∑ g, X.ρ (e _ (g, x))) v
      rw [LinearMap.sum_apply]
      simp only [hY]
      exact ((Y.sum_coaction (Y.ρ x v)).symm.trans (Finsupp.sum_fintype _ _ fun _ => rfl))
    have e₂ : Y.coaction = δ := LinearMap.ext fun v => Finsupp.ext fun g => by
      rw [hδ, hY, map_one, Module.End.one_apply]
    obtain ⟨ρY, δY, _, _, _⟩ := Y
    subst e₁ e₂
    rfl

/-- Every finite-dimensional Yetter–Drinfeld module over `G` occurs. -/
def ofYetterDrinfeld {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (Y : YetterDrinfeldRepresentation k G V) :
    RepObj (fun _ : G × G × G => (1 : kˣ)) one_normalized :=
  ofOps _ one_normalized (fun g x => Finsupp.lapply g ∘ₗ Y.coaction ∘ₗ Y.ρ x)
    (fun g x h y v => by
      simp only [LinearMap.comp_apply, Finsupp.lapply_apply, theta, one_mul, inv_one,
        Units.val_one, one_smul]
      have hg : g = x * (x⁻¹ * g * x) * x⁻¹ := by group
      conv_lhs => rw [hg, Y.coaction_ρ, Y.coaction_coaction]
      rw [Finsupp.single_apply]
      by_cases hh : h = x⁻¹ * g * x
      · rw [if_pos hh, if_pos (by rw [hh]; group), hh, ← Y.coaction_ρ, ← hg, map_mul,
          Module.End.mul_apply]
      · rw [if_neg hh, map_zero, if_neg fun h' => hh (by rw [h']; group)])
    (fun v => by
      refine Eq.trans ?_ (Y.sum_coaction v)
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp)

/-- The action of the module of a Yetter–Drinfeld module. -/
theorem ofYetterDrinfeld_action {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (Y : YetterDrinfeldRepresentation k G V) (g x : G) (v : V) :
    (ofYetterDrinfeld Y).ρ (e _ (g, x)) v = Y.coaction (Y.ρ x v) g :=
  ofOps_action _ _ _ g x v

open HopfAlgebra in
/-- For the trivial cocycle a module is a module over the Drinfeld double `D(G)`. -/
theorem trivial_groupDouble (X : RepObj (fun _ : G × G × G => (1 : kˣ)) one_normalized) :
    ∃! f : GroupDouble k G →ₐ[k] Module.End k X.carrier,
      ∀ a b, f (GroupDouble.single k a b) = X.ρ (e _ (a, b)) := by
  let l : GroupDouble k G →ₗ[k] Module.End k X.carrier :=
    X.ρ ∘ₗ (GroupDouble.toTwisted k G).toLinearMap
  have hl : ∀ a b, l (GroupDouble.single k a b) = X.ρ (e _ (a, b)) := fun a b =>
    congrArg X.ρ (GroupDouble.toTwisted_single a b)
  refine ⟨AlgHom.ofLinearMap l ?_ fun x y => ?_, hl, fun f hf => ?_⟩
  · exact (congrArg X.ρ GroupDouble.toTwisted_one).trans X.map_unit
  · exact (congrArg X.ρ (GroupDouble.toTwisted_mul x y)).trans (X.map_mul _ _)
  · exact AlgHom.toLinearMap_injective
      (GroupDouble.linearMap_ext fun a b => (hf a b).trans (hl a b).symm)

open HopfAlgebra in
/-- Conversely every finite-dimensional module over `D(G)` is one for the trivial cocycle. -/
theorem groupDouble_trivial {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : GroupDouble k G →ₐ[k] Module.End k V) :
    ∃ X : RepObj (fun _ : G × G × G => (1 : kˣ)) one_normalized, ∃ ψ : X.carrier ≃ₗ[k] V,
      ∀ a b v, ψ (X.ρ (e _ (a, b)) v) = f (GroupDouble.single k a b) (ψ v) := by
  refine ⟨ofOps _ one_normalized (fun g x => f (GroupDouble.single k g x))
    (fun g x h y v => ?_) (fun v => ?_), LinearEquiv.refl k V,
    fun a b v => ofOps_action (V := V) _ _ _ a b v⟩
  · rw [← Module.End.mul_apply, ← map_mul, GroupDouble.single_mul_single]
    split_ifs <;> simp [theta]
  · rw [← LinearMap.sum_apply, ← map_sum, ← GroupDouble.one_eq_sum, map_one, Module.End.one_apply]


/-! ### Degrees and the twist -/

/-- The sum of the `e (g, g)`, which gives the twist of a module. -/
def twistMap (X : RepObj ω hω) : Module.End k X.carrier := ∑ g, X.ρ (e ω (g, g))

/-- The vectors of degree `a`. -/
def degree (X : RepObj ω hω) (a : G) : Submodule k X.carrier :=
  LinearMap.range (X.ρ (e ω (a, 1)))

/-- The vectors of degree `a` are those fixed by `e (a, 1)`. -/
theorem mem_degree (X : RepObj ω hω) {a : G} {v : X.carrier} :
    v ∈ degree X a ↔ X.ρ (e ω (a, 1)) v = v := by
  refine ⟨?_, fun h => ⟨v, h⟩⟩
  rintro ⟨w, rfl⟩
  rw [(obj_degrees X w).2, if_pos rfl]

/-- The elements `e (g, x)` end in the degree `g`. -/
theorem mem_degree_action (X : RepObj ω hω) (g x : G) (v : X.carrier) :
    X.ρ (e ω (g, x)) v ∈ degree X g := by
  rw [mem_degree, obj_comp, if_pos (by group), theta_one_fst hω, Units.val_one, one_smul, one_mul]

/-- The degree `a` is carried isomorphically to the degree `x a x⁻¹`. -/
theorem degree_dim_conj (X : RepObj ω hω) (a x : G) :
    Module.finrank k (degree X (x * a * x⁻¹)) = Module.finrank k (degree X a) := by
  have key : ∀ b y, Module.finrank k (degree X b) ≤ Module.finrank k (degree X (y * b * y⁻¹)) := by
    intro b y
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((X.ρ (e ω (y * b * y⁻¹, y))) ∘ₗ (degree X b).subtype).codRestrict _
        fun v => mem_degree_action X _ _ v.1) fun v w h => Subtype.ext ?_
    have h' := congrArg (fun u => X.ρ (e ω (b, y⁻¹)) u.1) h
    change X.ρ (e ω (b, y⁻¹)) (X.ρ (e ω (y * b * y⁻¹, y)) v.1) =
      X.ρ (e ω (b, y⁻¹)) (X.ρ (e ω (y * b * y⁻¹, y)) w.1) at h'
    rw [(obj_class_centralizer X ((mem_degree X).1 v.2) y y).2.1,
      (obj_class_centralizer X ((mem_degree X).1 w.2) y y).2.1] at h'
    exact (smul_right_injective X.carrier (Units.ne_zero (theta ω b y⁻¹ y))) h'
  refine le_antisymm ?_ (key a x)
  have h := key (x * a * x⁻¹) x⁻¹
  rwa [show x⁻¹ * (x * a * x⁻¹) * x⁻¹⁻¹ = a by group] at h

/-- A module is the sum of its degrees. -/
theorem finrank_eq_sum (X : RepObj ω hω) :
    Module.finrank k X.carrier = ∑ g, Module.finrank k (degree X g) := by
  rw [← Module.finrank_pi_fintype k]
  refine LinearEquiv.finrank_eq
    { toFun := fun v g => (⟨X.ρ (e ω (g, 1)) v, v, rfl⟩ : degree X g)
      map_add' := fun v w => funext fun g => Subtype.ext (map_add _ v w)
      map_smul' := fun c v => funext fun g => Subtype.ext (map_smul _ c v)
      invFun := fun f => ∑ g, (f g).1
      left_inv := fun v => (obj_degrees X v).1
      right_inv := fun f => funext fun g => Subtype.ext ?_ }
  change X.ρ (e ω (g, 1)) (∑ h, (f h).1) = (f g).1
  rw [map_sum, Finset.sum_eq_single g]
  · exact (mem_degree X).1 (f g).2
  · intro h _ hh
    rw [← (mem_degree X).1 (f h).2, (obj_degrees X _).2, if_neg (Ne.symm hh)]
  · simp

/-- Property. A module whose degrees lie in one class has dimension the size of the class times
that of one degree. -/
theorem finrank_of_class (X : RepObj ω hω) (a : G)
    (h : ∀ g, degree X g ≠ ⊥ → ∃ x, g = x * a * x⁻¹) :
    Module.finrank k X.carrier =
      (Finset.univ.image fun x => x * a * x⁻¹).card * Module.finrank k (degree X a) := by
  rw [finrank_eq_sum, ← Finset.sum_subset (Finset.subset_univ _),
    Finset.sum_congr rfl fun g hg => ?_, Finset.sum_const, smul_eq_mul]
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    exact degree_dim_conj X a x
  · intro g _ hg
    have h0 : degree X g = ⊥ := by
      by_contra h0
      obtain ⟨x, rfl⟩ := h g h0
      exact hg (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
    rw [h0, finrank_bot]

/-- On the degree `a` the twist is the action of `a`. -/
theorem twist_degree (X : RepObj ω hω) {a : G} {v : X.carrier} (hv : v ∈ degree X a) :
    twistMap X v = X.ρ (e ω (a, a)) v := by
  rw [twistMap, LinearMap.sum_apply, Finset.sum_eq_single a]
  · intro g _ hg
    exact obj_conjugation X ((mem_degree X).1 hv) fun h => hg (by
      calc g = g⁻¹ * g * g := by group
        _ = g⁻¹ * (g * a * g⁻¹) * g := by rw [← h]
        _ = a := by group)
  · simp

/-- Property. The twist commutes with the action. -/
theorem twist_comm (X : RepObj ω hω) (b : TwistedQuantumDouble k G ω) :
    twistMap X ∘ₗ X.ρ b = X.ρ b ∘ₗ twistMap X := by
  refine comm_of_basis X X _ (fun g x v => ?_) b
  rw [twist_degree X (mem_degree_action X g x v), obj_comp, if_pos (by group), twistMap,
    LinearMap.sum_apply, map_sum, Finset.sum_eq_single (x⁻¹ * g * x)]
  · rw [obj_comp, if_pos (by group), FurtherTheory.TwistedDouble.theta_self_comm,
      show x * (x⁻¹ * g * x) = g * x by group]
  · intro h _ hh
    rw [obj_comp, if_neg fun h' => hh (by rw [h']; group)]
  · simp

/-- Value. On the degree `a` the `n`-th power of the twist is the action of `a ^ n` times
`∏_{i < n} ω(a, a ^ i, a)`. -/
theorem twist_pow (X : RepObj ω hω) {a : G} {v : X.carrier} (hv : v ∈ degree X a) (n : ℕ) :
    ((X.ρ (e ω (a, a))) ^ n) v =
      ((∏ i ∈ Finset.range n, ω (a, a ^ i, a) : kˣ) : k) • X.ρ (e ω (a, a ^ n)) v := by
  induction n with
  | zero => simp [(mem_degree X).1 hv]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, obj_comp,
      if_pos (mul_inv_cancel_right a a).symm, smul_smul, Finset.prod_range_succ, Units.val_mul,
      FurtherTheory.TwistedDouble.theta_self_pow, pow_succ' a n]

/-- Property. The twist is invertible. -/
theorem twist_injective (X : RepObj ω hω) : Function.Injective (twistMap X) := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
  rw [← (obj_degrees X v).1]
  refine Finset.sum_eq_zero fun g _ => ?_
  have hg : X.ρ (e ω (g, 1)) v ∈ degree X g := ⟨v, rfl⟩
  have h0 : X.ρ (e ω (g, g)) (X.ρ (e ω (g, 1)) v) = 0 := by
    rw [← twist_degree X hg, ← LinearMap.comp_apply, twist_comm, LinearMap.comp_apply, hv, map_zero]
  have hp := twist_pow X hg (orderOf g)
  rw [pow_orderOf_eq_one, (mem_degree X).1 hg] at hp
  refine (smul_eq_zero.1 (hp.symm.trans ?_)).resolve_left (Units.ne_zero _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  rw [hm, pow_succ, Module.End.mul_apply, h0, map_zero]

/-- A module is simple when it is not zero and has no other stable subspace but zero and all. -/
def IsSimpleObj (X : RepObj ω hω) : Prop :=
  Nontrivial X.carrier ∧ ∀ U : Submodule k X.carrier,
    (∀ b, ∀ v ∈ U, X.ρ b v ∈ U) → U = ⊥ ∨ U = ⊤

/-- Property (Schur). Over an algebraically closed field an endomorphism of a simple module is a
scalar. -/
theorem obj_schur [IsAlgClosed k] (X : RepObj ω hω) (hX : IsSimpleObj X)
    (f : Module.End k X.carrier) (hf : ∀ b, f ∘ₗ X.ρ b = X.ρ b ∘ₗ f) : ∃ c : k, f = c • 1 := by
  have := hX.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  refine ⟨c, ?_⟩
  rcases hX.2 (Module.End.eigenspace f c) (fun b v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply, hv, map_smul]) with h | h
  · exact absurd h hc
  · refine LinearMap.ext fun v => ?_
    have hv : v ∈ Module.End.eigenspace f c := h ▸ Submodule.mem_top
    rw [LinearMap.smul_apply, Module.End.one_apply]
    exact Module.End.mem_eigenspace_iff.1 hv

/-- Value: the entries of the `T`-matrix. A simple module has a twist scalar `c`; in each degree
`a` it is the character of that degree at `a` over its value at `1`, and its power of the order
of `a` is `∏ ω(a, a ^ i, a)`. -/
theorem twist_value [IsAlgClosed k] (X : RepObj ω hω) (hX : IsSimpleObj X) :
    ∃ c : k, c ≠ 0 ∧ twistMap X = c • 1 ∧
      (∀ a, LinearMap.trace k _ (X.ρ (e ω (a, a))) =
        c * LinearMap.trace k _ (X.ρ (e ω (a, 1)))) ∧
      ∀ a, ∀ v ∈ degree X a, v ≠ 0 →
        c ^ orderOf a = ((∏ i ∈ Finset.range (orderOf a), ω (a, a ^ i, a) : kˣ) : k) := by
  obtain ⟨c, hc⟩ := obj_schur X hX _ (twist_comm X)
  have happ : ∀ a, X.ρ (e ω (a, a)) = c • X.ρ (e ω (a, 1)) := fun a => LinearMap.ext fun v => by
    have h := congrArg (fun f : Module.End k X.carrier => f (X.ρ (e ω (a, 1)) v)) hc
    simp only [LinearMap.smul_apply, Module.End.one_apply,
      twist_degree X (mem_degree_action X a 1 v)] at h
    rw [obj_comp, if_pos (mul_inv_cancel_right a a).symm,
      FurtherTheory.TwistedDouble.theta_one_snd hω, Units.val_one, one_smul, mul_one] at h
    exact h
  refine ⟨c, ?_, hc, fun a => by rw [happ, map_smul, smul_eq_mul], fun a v hv hv0 => ?_⟩
  · rintro rfl
    have := hX.1
    obtain ⟨v, hv⟩ := exists_ne (0 : X.carrier)
    exact hv (twist_injective X (by rw [hc]; simp))
  · have hp := twist_pow X hv (orderOf a)
    rw [pow_orderOf_eq_one, (mem_degree X).1 hv, happ, smul_pow, LinearMap.smul_apply] at hp
    have hi : ∀ n, ((X.ρ (e ω (a, 1))) ^ n) v = v := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, Module.End.mul_apply, (mem_degree X).1 hv, ih]
    rw [hi] at hp
    exact smul_left_injective k hv0 hp


/-! ### The parametrisation by a class and a projective representation of the centralizer -/

/-- Operators on `W` that on the centralizer of `a` form a projective representation with the
source's 2-cocycle of `a`. -/
def IsProjective {W : Type} [AddCommGroup W] [Module k W] (ω : G × G × G → kˣ) (a : G)
    (π : G → Module.End k W) : Prop :=
  π 1 = 1 ∧ ∀ x y, x * a = a * x → y * a = a * y →
    π x * π y = ((ω (a, x, y) * ω (x, y, a) * (ω (x, a, y))⁻¹ : kˣ) : k) • π (x * y)

/-- Such a representation is irreducible when the centralizer leaves no subspace stable but zero
and all. -/
def IsIrreducibleAt {W : Type} [AddCommGroup W] [Module k W] (a : G) (π : G → Module.End k W) :
    Prop :=
  Nontrivial W ∧ ∀ U : Submodule k W,
    (∀ x, x * a = a * x → ∀ w ∈ U, π x w ∈ U) → U = ⊥ ∨ U = ⊤

variable {W : Type} [AddCommGroup W] [Module k W] {a : G} {π : G → Module.End k W}

/-- The space of the induced module. -/
def inducedSpace (ω : G × G × G → kˣ) (a : G) (π : G → Module.End k W) : Submodule k (G → W) where
  carrier := {f | ∀ c x, c * a = a * c → (theta ω a c x : k) • f (c * x) = π c (f x)}
  add_mem' {f f'} hf hf' c x h := by simp [hf c x h, hf' c x h]
  zero_mem' c x _ := by simp
  smul_mem' r f hf c x h := by
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_comm, hf c x h]

/-- Example. For every `a` and every projective representation of its centralizer, the module
induced from it. -/
def induced (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) [Module.Finite k W]
    (a : G) (π : G → Module.End k W) : RepObj ω hω :=
  ofOps (V := inducedSpace ω a π) ω hω
    (fun g y =>
      { toFun := fun f => ⟨fun x =>
            if x * g * x⁻¹ = a then (theta ω a x y : k) • f.1 (x * y) else 0, fun c x hc => by
          have hcond : c * x * g * (c * x)⁻¹ = a ↔ x * g * x⁻¹ = a := by
            rw [show c * x * g * (c * x)⁻¹ = c * (x * g * x⁻¹) * c⁻¹ by group]
            refine ⟨fun h => ?_, fun h => by rw [h, hc, mul_inv_cancel_right]⟩
            calc x * g * x⁻¹ = c⁻¹ * (c * (x * g * x⁻¹) * c⁻¹) * c := by group
              _ = a := by rw [h, mul_assoc, ← hc, inv_mul_cancel_left]
          dsimp only
          simp only [hcond]
          split_ifs
          · have ht := congrArg Units.val
              (FurtherTheory.TwistedDouble.theta_assoc hω a c x y)
            simp only [Units.val_mul,
              show c⁻¹ * a * c = a by rw [mul_assoc, ← hc, inv_mul_cancel_left]] at ht
            rw [smul_smul, ht, map_smul, mul_assoc c x y, ← smul_smul, f.2 c (x * y) hc]
          · simp⟩
        map_add' := fun f f' => Subtype.ext (funext fun x => by
          simp only [Submodule.coe_add, Pi.add_apply]
          split_ifs <;> simp)
        map_smul' := fun r f => Subtype.ext (funext fun x => by
          simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
          split_ifs <;> simp [smul_comm r]) })
    (fun g x h y f => Subtype.ext (funext fun z => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hg : g = x * h * x⁻¹
      · subst hg
        rw [if_pos rfl]
        simp only [SetLike.val_smul, Pi.smul_apply]
        by_cases hz : z * (x * h * x⁻¹) * z⁻¹ = a
        · have hzg : z⁻¹ * a * z = x * h * x⁻¹ := by rw [← hz]; group
          rw [if_pos hz, if_pos (by rw [← hz]; group), if_pos hz]
          have ht := congrArg Units.val
            (FurtherTheory.TwistedDouble.theta_assoc hω a z x y)
          simp only [Units.val_mul, hzg] at ht
          rw [smul_smul, smul_smul, ht, mul_assoc z x y]
        · rw [if_neg hz, if_neg hz, smul_zero]
      · rw [if_neg hg]
        simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
        split_ifs with h₁ h₂
        · exact absurd (mul_left_cancel (mul_right_cancel (b := z⁻¹) (a := z * g)
            (c := z * (x * h * x⁻¹)) (h₁.trans (h₂.symm.trans (by group))))) hg
        · rw [smul_zero]
        · rfl))
    (fun f => Subtype.ext (funext fun z => by
      simp only [Submodule.coe_sum, Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (z⁻¹ * a * z), if_pos (by group),
        FurtherTheory.TwistedDouble.theta_one_snd hω, Units.val_one, one_smul, mul_one]
      · intro g _ hg
        exact if_neg fun h => hg (by rw [← h]; group)
      · simp))

/-- The action on the induced module. -/
theorem induced_action [Module.Finite k W] (g y : G) (f : inducedSpace ω a π) (x : G) :
    (((induced hω a π).ρ (e ω (g, y)) f : inducedSpace ω a π)).1 x =
      if x * g * x⁻¹ = a then (theta ω a x y : k) • f.1 (x * y) else 0 :=
  congrArg (fun u : inducedSpace ω a π => u.1 x)
    (ofOps_action (V := inducedSpace ω a π) _ _ _ g y f)

/-- A vector of degree `a` of the induced module lives on the centralizer. -/
theorem induced_degree_apply [Module.Finite k W] {f : inducedSpace ω a π}
    (hf : f ∈ degree (induced hω a π) a) (x : G) (hx : ¬x * a = a * x) : f.1 x = 0 := by
  rw [← (mem_degree (induced hω a π)).1 hf, induced_action,
    if_neg fun h => hx (mul_inv_eq_iff_eq_mul.1 h)]

/-- Property. The degree `a` of the induced module is the projective representation that it is
induced from: evaluation at `1` is bijective there and carries the action of `x` to `π x`. -/
theorem induced_degree [Module.Finite k W] (hπ : IsProjective ω a π) :
    (∀ w, ∃! f : inducedSpace ω a π, f ∈ degree (induced hω a π) a ∧ f.1 1 = w) ∧
      ∀ x, x * a = a * x → ∀ f : inducedSpace ω a π, f ∈ degree (induced hω a π) a →
        ((induced hω a π).ρ (e ω (a, x)) f : inducedSpace ω a π).1 1 = π x (f.1 1) := by
  refine ⟨fun w => ?_, fun x hx f _ => ?_⟩
  · have hw : (fun x => if x * a = a * x then π x w else 0) ∈ inducedSpace ω a π := by
      intro c x hc
      have hcx : c * x * a = a * (c * x) ↔ x * a = a * x := by
        rw [mul_assoc c x a, ← mul_assoc a c x, ← hc, mul_assoc c a x, mul_right_inj]
      dsimp only
      simp only [hcx]
      split_ifs with hx
      · rw [← Module.End.mul_apply, hπ.2 c x hc hx,
          FurtherTheory.TwistedDouble.theta_centralizer hc hx]
        rfl
      · simp
    refine ⟨⟨_, hw⟩, ⟨(mem_degree (induced hω a π)).2 (Subtype.ext (funext fun x => ?_)), ?_⟩,
      fun f hf => Subtype.ext (funext fun x => ?_)⟩
    · rw [induced_action, FurtherTheory.TwistedDouble.theta_one_snd hω, Units.val_one, one_smul,
        mul_one]
      simp only [mul_inv_eq_iff_eq_mul]
      split_ifs <;> rfl
    · change (if (1 : G) * a = a * 1 then π 1 w else 0) = w
      rw [if_pos (by rw [one_mul, mul_one]), hπ.1, Module.End.one_apply]
    · change f.1 x = if x * a = a * x then π x w else 0
      split_ifs with hx
      · have h := f.2 x 1 hx
        rwa [FurtherTheory.TwistedDouble.theta_one_snd hω, Units.val_one, one_smul, mul_one,
          hf.2] at h
      · exact induced_degree_apply hf.1 x hx
  · rw [induced_action, if_pos (by group), theta_one_fst hω, Units.val_one, one_smul, one_mul]
    have h := f.2 x 1 hx
    rwa [FurtherTheory.TwistedDouble.theta_one_snd hω, Units.val_one, one_smul, mul_one] at h

/-- The degrees of the induced module lie in the class of `a`. -/
theorem induced_class [Module.Finite k W] (g : G) (hg : degree (induced hω a π) g ≠ ⊥) :
    ∃ x, g = x * a * x⁻¹ := by
  by_contra h
  refine hg ((Submodule.eq_bot_iff _).2 fun f hf => ?_)
  rw [← (mem_degree (induced hω a π)).1 hf]
  refine Subtype.ext (funext fun x => ?_)
  refine (induced_action g 1 f x).trans (if_neg fun hx => h ⟨x⁻¹, ?_⟩)
  rw [← hx]; group

/-- Value. The dimension is the size of the class times the degree of the representation. -/
theorem induced_finrank [Module.Finite k W] (hπ : IsProjective ω a π) :
    Module.finrank k (induced hω a π).carrier =
      (Finset.univ.image fun x => x * a * x⁻¹).card * Module.finrank k W := by
  rw [finrank_of_class _ a fun g hg => induced_class g hg]
  refine congrArg _ (LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    (((LinearMap.proj 1) ∘ₗ (inducedSpace ω a π).subtype) ∘ₗ
      (degree (induced hω a π) a).subtype) ⟨fun f f' h => Subtype.ext ?_, fun w => ?_⟩))
  · exact ((induced_degree hπ).1 _).unique ⟨f.2, rfl⟩ ⟨f'.2, h.symm⟩
  · obtain ⟨f, ⟨hf, hfw⟩, -⟩ := (induced_degree (hω := hω) hπ).1 w
    exact ⟨⟨f, hf⟩, hfw⟩

/-- A module whose degrees lie in the class of `a` is generated by its degree `a`. -/
theorem eq_top_of_degree_le (X : RepObj ω hω)
    (h : ∀ g, degree X g ≠ ⊥ → ∃ x, g = x * a * x⁻¹) {U : Submodule k X.carrier}
    (hU : ∀ b, ∀ v ∈ U, X.ρ b v ∈ U) (ha : degree X a ≤ U) : U = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← (obj_degrees X v).1]
  refine U.sum_mem fun g _ => ?_
  by_cases h0 : degree X g = ⊥
  · have hv : X.ρ (e ω (g, 1)) v ∈ degree X g := ⟨v, rfl⟩
    rw [h0, Submodule.mem_bot] at hv
    rw [hv]
    exact U.zero_mem
  · obtain ⟨x, rfl⟩ := h g h0
    have h1 := (obj_class_centralizer X
      ((mem_degree X).1 (mem_degree_action X (x * a * x⁻¹) 1 v)) x⁻¹ 1).2.1
    simp only [inv_inv, show x⁻¹ * (x * a * x⁻¹) * x = a by group] at h1
    have h2 := hU (e ω (x * a * x⁻¹, x)) _
      (ha (mem_degree_action X a x⁻¹ (X.ρ (e ω (x * a * x⁻¹, 1)) v)))
    rwa [h1, U.smul_mem_iff (Units.ne_zero _)] at h2

/-- Property. The module induced from an irreducible representation is simple. -/
theorem induced_simple [Module.Finite k W] (hπ : IsProjective ω a π) (hirr : IsIrreducibleAt a π) :
    IsSimpleObj (induced hω a π) := by
  refine ⟨?_, fun U hU => ?_⟩
  · have := hirr.1
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨f, ⟨-, hfw⟩, -⟩ := (induced_degree (hω := hω) hπ).1 w
    have hf0 : f ≠ 0 := fun hf0 => hw (by rw [← hfw, hf0]; rfl)
    change Nontrivial (inducedSpace ω a π)
    exact ⟨⟨f, 0, hf0⟩⟩
  · let U₁ : Submodule k W := (U ⊓ degree (induced hω a π) a).map
      ((LinearMap.proj 1) ∘ₗ (inducedSpace ω a π).subtype)
    rcases hirr.2 U₁ (by
      rintro x hx - ⟨f, ⟨hfU, hfa⟩, rfl⟩
      exact ⟨_, ⟨hU (e ω (a, x)) f hfU, mem_degree_action (induced hω a π) a x f⟩,
        (induced_degree hπ).2 x hx f hfa⟩) with h₁ | h₁
    · left
      refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
      rw [← (obj_degrees (induced hω a π) f).1]
      refine Finset.sum_eq_zero fun g _ => ?_
      by_cases h0 : degree (induced hω a π) g = ⊥
      · have hv : (induced hω a π).ρ (e ω (g, 1)) f ∈ degree (induced hω a π) g := ⟨f, rfl⟩
        rw [h0, Submodule.mem_bot] at hv
        exact hv
      obtain ⟨x, rfl⟩ := induced_class g h0
      have hm := mem_degree_action (induced hω a π) a x⁻¹
        ((induced hω a π).ρ (e ω (x * a * x⁻¹, 1)) f)
      have hz : (induced hω a π).ρ (e ω (a, x⁻¹))
          ((induced hω a π).ρ (e ω (x * a * x⁻¹, 1)) f) = 0 := by
        refine ((induced_degree hπ).1 0).unique ⟨hm, ?_⟩ ⟨Submodule.zero_mem _, rfl⟩
        exact (Submodule.eq_bot_iff U₁).1 h₁ _ ⟨_, ⟨hU _ _ (hU _ f hf), hm⟩, rfl⟩
      have h1 := (obj_class_centralizer (induced hω a π) ((mem_degree (induced hω a π)).1
        (mem_degree_action (induced hω a π) (x * a * x⁻¹) 1 f)) x⁻¹ 1).2.1
      simp only [inv_inv, show x⁻¹ * (x * a * x⁻¹) * x = a by group, hz, map_zero] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left (Units.ne_zero _)
    · right
      refine eq_top_of_degree_le _ (fun g hg => induced_class g hg) hU fun f hf => ?_
      obtain ⟨f', ⟨hU', ha'⟩, hff'⟩ : f.1 1 ∈ U₁ := h₁ ▸ Submodule.mem_top
      rwa [((induced_degree hπ).1 _).unique ⟨hf, rfl⟩ ⟨ha', hff'⟩]

/-- Value. Where `π a` is a scalar `c`, the twist of the induced module is `c`, and `c` times the
degree of the representation is its character at `a`: the source's `T`-matrix. -/
theorem induced_twist [Module.Finite k W] (hπ : IsProjective ω a π) {c : k}
    (hc : π a = c • 1) :
    twistMap (induced hω a π) = c • 1 ∧
      LinearMap.trace k W (π a) = c * (Module.finrank k W : k) := by
  refine ⟨?_, by rw [hc, map_smul, LinearMap.trace_one, smul_eq_mul]⟩
  let U := LinearMap.ker (twistMap (induced hω a π) - c • 1)
  have hU : U = ⊤ := by
    refine eq_top_of_degree_le _ (fun g hg => induced_class g hg) (fun b v hv => ?_) fun f hf => ?_
    · have hcomm : twistMap (induced hω a π) ((induced hω a π).ρ b v) =
          (induced hω a π).ρ b (twistMap (induced hω a π) v) :=
        LinearMap.congr_fun (twist_comm _ b) v
      simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, sub_eq_zero] at hv ⊢
      rw [hcomm, hv, map_smul]
    · simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, sub_eq_zero, twist_degree _ hf]
      refine ((induced_degree hπ).1 _).unique ⟨mem_degree_action _ a a f, rfl⟩
        ⟨Submodule.smul_mem _ c hf, ?_⟩
      refine Eq.trans ?_ ((induced_degree hπ).2 a rfl f hf).symm
      rw [hc]
      rfl
  exact sub_eq_zero.1 (LinearMap.ker_eq_top.1 hU)

/-- Property. A simple module is induced from its degree `a`, where that is not zero: the map
`v ↦ (x ↦ e (a, x) v)` is a bijective intertwiner, and the degree `a` is irreducible. -/
theorem simple_parametrisation (X : RepObj ω hω) (hX : IsSimpleObj X) {a : G}
    (ha : degree X a ≠ ⊥) :
    ∃ π : G → Module.End k (degree X a),
      IsProjective ω a π ∧ IsIrreducibleAt a π ∧
      (∀ x (v : degree X a), x * a = a * x → (π x v).1 = X.ρ (e ω (a, x)) v.1) ∧
      ∃ φ : X.carrier →ₗ[k] inducedSpace ω a π, Function.Bijective φ ∧
        ∀ g x v, φ (X.ρ (e ω (g, x)) v) = (induced hω a π).ρ (e ω (g, x)) (φ v) := by
  let π : G → Module.End k (degree X a) := fun x =>
    ((X.ρ (e ω (a, x))) ∘ₗ (degree X a).subtype).codRestrict _
      fun v => mem_degree_action X a x v.1
  have hπv : ∀ x (v : degree X a), (π x v).1 = X.ρ (e ω (a, x)) v.1 := fun _ _ => rfl
  have hclass : ∀ g, degree X g ≠ ⊥ → ∃ x, g = x * a * x⁻¹ := by
    intro g hg
    let U : Submodule k X.carrier := ⨅ x : G, LinearMap.ker (X.ρ (e ω (a, x)))
    by_contra h
    rcases hX.2 U (fun b v hv => mem_of_basis X U (fun g' x w hw => (Submodule.mem_iInf _).2
      fun y => by
        rw [LinearMap.mem_ker, obj_comp]
        split_ifs
        · rw [LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hw (y * x)), smul_zero]
        · rfl) b hv) with hU | hU
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
      refine hv0 ((Submodule.eq_bot_iff U).1 hU v ((Submodule.mem_iInf _).2 fun y => ?_))
      exact obj_conjugation X ((mem_degree X).1 hv) fun h' => h ⟨y⁻¹, by rw [h']; group⟩
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
      exact hv0 (((mem_degree X).1 hv).symm.trans
        ((Submodule.mem_iInf _).1 (hU ▸ Submodule.mem_top : v ∈ U) 1))
  have hirr : IsIrreducibleAt a π := by
    refine ⟨Submodule.nontrivial_iff_ne_bot.2 ha, fun U hU => ?_⟩
    let U' : Submodule k X.carrier :=
      ⨅ x : G, (U.map (degree X a).subtype).comap (X.ρ (e ω (a, x)))
    rcases hX.2 U' (fun b v hv => mem_of_basis X U' (fun g x w hw => (Submodule.mem_iInf _).2
      fun y => by
        rw [Submodule.mem_comap, obj_comp]
        split_ifs
        · exact Submodule.smul_mem _ _ ((Submodule.mem_iInf _).1 hw (y * x))
        · exact Submodule.zero_mem _) b hv) with h | h
    · left
      refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_
      refine (Submodule.eq_bot_iff U').1 h u.1 ((Submodule.mem_iInf _).2 fun x => ?_)
      rw [Submodule.mem_comap]
      by_cases hx : x * a = a * x
      · exact ⟨π x u, hU x hx u hu, hπv x u⟩
      · rw [obj_conjugation X ((mem_degree X).1 u.2) fun h' =>
          hx (mul_inv_eq_iff_eq_mul.1 h'.symm)]
        exact Submodule.zero_mem _
    · right
      refine eq_top_iff.2 fun u _ => ?_
      obtain ⟨u', hu', he⟩ := (Submodule.mem_iInf _).1 (h ▸ Submodule.mem_top : u.1 ∈ U') 1
      rw [(mem_degree X).1 u.2] at he
      rwa [← Subtype.ext (a1 := u') (a2 := u) he]
  have hproj : IsProjective ω a π :=
    ⟨LinearMap.ext fun v => Subtype.ext ((mem_degree X).1 v.2),
      fun x y hx hy => LinearMap.ext fun v => Subtype.ext (obj_projective_source X hx hy v.1)⟩
  let φ : X.carrier →ₗ[k] inducedSpace ω a π :=
    { toFun := fun v => ⟨fun x => ⟨X.ρ (e ω (a, x)) v, mem_degree_action X a x v⟩,
        fun c x hc => Subtype.ext (by
          change (theta ω a c x : k) • X.ρ (e ω (a, c * x)) v =
            X.ρ (e ω (a, c)) (X.ρ (e ω (a, x)) v)
          rw [obj_comp, if_pos (by rw [hc, mul_inv_cancel_right])])⟩
      map_add' := fun v w => Subtype.ext (funext fun x => Subtype.ext (map_add _ v w))
      map_smul' := fun r v => Subtype.ext (funext fun x => Subtype.ext (map_smul _ r v)) }
  have hint : ∀ g x v, φ (X.ρ (e ω (g, x)) v) = (induced hω a π).ρ (e ω (g, x)) (φ v) := by
    intro g x v
    refine Subtype.ext (funext fun y => Eq.trans (Subtype.ext ?_) (induced_action g x (φ v) y).symm)
    change X.ρ (e ω (a, y)) (X.ρ (e ω (g, x)) v) = _
    rw [obj_comp]
    by_cases hc : a = y * g * y⁻¹
    · rw [if_pos hc, if_pos hc.symm]; rfl
    · rw [if_neg hc, if_neg (Ne.symm hc)]; rfl
  have hinj : Function.Injective φ := by
    refine LinearMap.ker_eq_bot.1 ?_
    refine (hX.2 _ fun b v hv => mem_of_basis X _
      (fun g x w hw => ?_) b hv).resolve_right fun h => ?_
    · rw [LinearMap.mem_ker] at hw ⊢
      rw [hint, hw]
      exact map_zero _
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
      refine hv0 (((mem_degree X).1 hv).symm.trans ?_)
      exact congrArg (fun f : inducedSpace ω a π => (f.1 1).1)
        (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : v ∈ LinearMap.ker φ))
  refine ⟨π, hproj, hirr, fun x v _ => hπv x v, φ, ⟨hinj, ?_⟩, hint⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
  rw [finrank_of_class X a hclass]
  exact (induced_finrank (hω := hω) hproj).symm


/-! ### Values: the group of order 55 with an inflated cocycle -/

open scoped SemidirectProduct

/-- The action of `ℤ/5` on `ℤ/11` by the powers of `3`. -/
def act55 : Multiplicative (ZMod 5) →* MulAut (Multiplicative (ZMod 11)) where
  toFun t := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod 11)
    ((Units.mk (3 : ZMod 11) 4 (by decide) (by decide)) ^ t.toAdd.val))
  map_one' := by
    refine MulEquiv.ext fun z => ?_
    revert z
    decide
  map_mul' s t := by
    refine MulEquiv.ext fun z => ?_
    revert s t z
    decide

/-- The non-abelian group of order 55. -/
abbrev Group55 : Type := Multiplicative (ZMod 11) ⋊[act55] Multiplicative (ZMod 5)

local instance fintype55 : Fintype Group55 :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

local instance decidableEq55 : DecidableEq Group55 := fun g h =>
  decidable_of_iff (g.left = h.left ∧ g.right = h.right) SemidirectProduct.ext_iff.symm

/-- The source's representative `κ(j, k, l) = η ^ ([l] ([j] + [k] - [j + k]))` for `η ^ 25 = 1`,
inflated to the group of order 55. -/
def omega55 (η : kˣ) : Group55 × Group55 × Group55 → kˣ := fun p =>
  η ^ (p.2.2.right.toAdd.val * (p.1.right.toAdd.val + p.2.1.right.toAdd.val -
    (p.1.right * p.2.1.right).toAdd.val))

omit [Fintype G] [DecidableEq G] in
/-- The carries of the addition of residues modulo `5`. -/
theorem carry55 (a b : Multiplicative (ZMod 5)) :
    a.toAdd.val + b.toAdd.val - (a * b).toAdd.val = 5 * ((a.toAdd.val + b.toAdd.val) / 5) := by
  have := groupCohomology.val_toAdd_mul a b
  omega

/-- It is a normalized 3-cocycle. -/
theorem omega55_normalized (η : kˣ) (hη : η ^ (5 * 5) = 1) :
    IsNormalizedMulCocycle₃ fun a b c => omega55 η (a, b, c) := by
  refine ⟨fun a b c d => ?_, fun a b => ?_⟩
  · simp only [omega55, carry55, SemidirectProduct.mul_right, ← pow_add]
    have hcd := groupCohomology.val_toAdd_mul c.right d.right
    have hcarry := groupCohomology.carry_add_carry a.right b.right c.right
    refine (groupCohomology.pow_eq_pow_of_eq_add hη
      (((c.right.toAdd.val + d.right.toAdd.val) / 5) *
        ((a.right.toAdd.val + b.right.toAdd.val) / 5)) ?_).symm
    linear_combination (5 * d.right.toAdd.val) * hcarry.symm +
      (5 * ((a.right.toAdd.val + b.right.toAdd.val) / 5)) * hcd.symm
  · simp [omega55]

/-- Value: entries of the `T`-matrix of the double of order 55. For every `ν` with `ν ^ 5 = 1`
the element `b` of the quotient degree `1` carries a simple module of dimension `11` on which
the twist is `η ν`: for `η = exp (2πi u / 25)` it depends on the cocycle. -/
theorem order55_simple (η ν : kˣ) (hη : η ^ (5 * 5) = 1) (hν : ν ^ 5 = 1) :
    ∃ X : RepObj (omega55 η) (omega55_normalized η hη),
      IsSimpleObj X ∧ Module.finrank k X.carrier = 11 ∧ twistMap X = ((η * ν : kˣ) : k) • 1 := by
  let b : Group55 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let π : Group55 → Module.End k k := fun x => (((η * ν) ^ x.right.toAdd.val : kˣ) : k) • 1
  have hπ : IsProjective (omega55 η) b π := by
    refine ⟨by simp [π], fun x y _ _ => ?_⟩
    simp only [π, smul_mul_smul_comm, mul_one, smul_smul, ← Units.val_mul]
    congr 2
    have hb : b.right.toAdd.val = 1 := rfl
    have hr : omega55 η (b, x, y) * omega55 η (x, y, b) * (omega55 η (x, b, y))⁻¹ =
        η ^ (5 * ((x.right.toAdd.val + y.right.toAdd.val) / 5)) := by
      simp only [omega55, carry55, hb, one_mul]
      rw [mul_comm b.right x.right, add_comm (1 : ℕ), mul_right_comm, mul_inv_cancel, one_mul]
    have key := groupCohomology.val_toAdd_mul x.right y.right
    rw [hr, SemidirectProduct.mul_right, ← pow_add]
    generalize (x.right.toAdd.val + y.right.toAdd.val) / 5 = c at key ⊢
    rw [← key, pow_add, pow_mul (η * ν) 5, show (η * ν) ^ 5 = η ^ 5 by rw [mul_pow, hν, mul_one],
      ← pow_mul, mul_comm]
  refine ⟨induced _ b π, induced_simple hπ ⟨inferInstance, fun U _ => ?_⟩, ?_, ?_⟩
  · exact eq_bot_or_eq_top U
  · rw [induced_finrank hπ, Module.finrank_self, mul_one]
    decide +kernel
  · refine (induced_twist hπ (c := ((η * ν : kˣ) : k)) ?_).1
    change (((η * ν) ^ 1 : kˣ) : k) • 1 = _
    rw [pow_one]

/-! ### The centre of `Vec_G^ω` -/

open CategoryTheory TensorCat in
/-- Property. The modules are, as a braided category, the Drinfeld centre of `Vec_G^ω`. -/
theorem repObj_equivalent_centre (ω : mulCocycles₃ G kˣ)
    (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c) :
    IsBraidedEquivalent k (RepObj (fun p => ω.1 p.1 p.2.1 p.2.2) hω)
      (DrinfeldCenter (VecG k ω)) :=
  isBraidedEquivalent_rep_drinfeldCenter hω

end

end RepObjSanity

end TwistedQuantumDouble
