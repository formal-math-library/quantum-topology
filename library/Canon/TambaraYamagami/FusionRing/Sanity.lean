/-
Tests for the Tambara–Yamagami fusion ring.
-/
import Canon.TambaraYamagami.FusionRing
import Canon.Lemmas.PerronFrobenius.ZPlusRing
import Canon.Lemmas.ZPlusRing.Basic
import Canon.RingTheory.ZPlusRing
import Canon.TambaraYamagami.FSymbol
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Tests for the Tambara–Yamagami fusion ring

* The multiplication table of `TY_G` in its basis: `g h = gh`, `g X = X g = X`,
  `X X = ∑ g`, so that `X X X = |G| X`, and the unit is the unit of `G`.
* Its structure constants are the Tambara–Yamagami fusion rules
  `TambaraYamagami.fusion`.
* Its involution is `g ↦ g⁻¹`, `X ↦ X`, and no other map of the basis qualifies.
* `TY_G` is a fusion ring in the sense of `Canon.RingTheory.ZPlusRing`, and it extends the
  group ring of `G`.
* `TY_G` has rank `|G| + 1`, and it is commutative exactly when `G` is.
* A ring homomorphism to `ℝ` with value `1` on `G` has value `± √|G|` on `X`, and there is
  one with value `√|G|`.
* The Frobenius–Perron dimensions: `FPdim g = 1`, `FPdim X = √|G|`, and the dimension of the
  ring is `2 |G|`.
* For the trivial group `X X = 1`; for a group with two elements `X X = 1 + g`, the Ising
  rule; for a non-trivial group `X` is not invertible.
-/

namespace TambaraYamagami

namespace FusionRing

universe u

section Table

variable (G : Type u) [Group G] [Finite G]

/-- The group element `g` of `TY_G` is the pair `(g, 0)`. -/
theorem basis_some_eq (g : G) :
    (FusionRing G).basis (some g) = ((MonoidAlgebra.of ℤ G g, 0) : Carrier G) :=
  Carrier.basis_some G g

/-- The element `X` of `TY_G` is the pair `(0, 1)`. -/
theorem basis_none_eq : (FusionRing G).basis none = ((0, 1) : Carrier G) :=
  Carrier.basis_none G

/-- The product of two group elements of `TY_G` is their product in `G`. -/
theorem basis_some_mul_some (g h : G) :
    (FusionRing G).basis (some g) * (FusionRing G).basis (some h) =
      (FusionRing G).basis (some (g * h)) :=
  Carrier.basis_some_mul_some G g h

/-- `g X = X` in `TY_G`. -/
theorem basis_some_mul_none (g : G) :
    (FusionRing G).basis (some g) * (FusionRing G).basis none = (FusionRing G).basis none :=
  Carrier.basis_some_mul_none G g

/-- `X g = X` in `TY_G`. -/
theorem basis_none_mul_some (g : G) :
    (FusionRing G).basis none * (FusionRing G).basis (some g) = (FusionRing G).basis none :=
  Carrier.basis_none_mul_some G g

/-- `X * X` is the sum of all group elements in `TY_G`. -/
theorem basis_none_mul_none :
    (FusionRing G).basis none * (FusionRing G).basis none =
      ∑ᶠ g : G, (FusionRing G).basis (some g) :=
  Carrier.basis_none_mul_none G

/-- `X * X * X = |G| X` in `TY_G`: the sum of all group elements multiplies `X` by the order
of `G`. -/
theorem basis_none_mul_none_mul_none :
    (FusionRing G).basis none * (FusionRing G).basis none * (FusionRing G).basis none =
      Nat.card G • (FusionRing G).basis none := by
  cases nonempty_fintype G
  rw [basis_none_mul_none, finsum_eq_sum_of_fintype, Finset.sum_mul,
    Finset.sum_congr rfl fun g _ => basis_some_mul_none G g, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- The unit of `TY_G` is the unit of `G`. -/
theorem basis_some_one : (FusionRing G).basis (some 1) = 1 :=
  Carrier.basis_some_one G

/-- The structure constants of `TY_G` in its basis are the Tambara–Yamagami fusion rules:
the coefficient of `u` in the product of `s` and `t` is `1` if `u` occurs in `s ⊗ t` and `0`
otherwise. -/
theorem repr_basis_mul_basis [DecidableEq G] (s t u : Option G) :
    (FusionRing G).basis.repr ((FusionRing G).basis s * (FusionRing G).basis t) u =
      if fusion s t u then 1 else 0 := by
  cases s with
  | some g =>
    cases t with
    | some h =>
      rw [basis_some_mul_some, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr (by rw [fusion, eq_comm]) rfl rfl
    | none =>
      rw [basis_some_mul_none, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr (by rw [fusion, eq_comm]) rfl rfl
  | none =>
    cases t with
    | some h =>
      rw [basis_none_mul_some, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr (by rw [fusion, eq_comm]) rfl rfl
    | none =>
      rw [basis_none_mul_none]
      exact (Carrier.repr_finsum_basis_some G u).trans (by cases u <;> simp [fusion])

/-- `TY_G` extends the group ring `ℤG`: the map `a ↦ a + 0 X` is an injective ring
homomorphism from `ℤG` that sends the group element `g` to the basis element `g` of `TY_G`. -/
theorem exists_ringHom_groupRing :
    ∃ f : MonoidAlgebra ℤ G →+* (FusionRing G).carrier, Function.Injective f ∧
      ∀ g : G, f (MonoidAlgebra.of ℤ G g) = (FusionRing G).basis (some g) := by
  refine ⟨{ toFun := fun a => ((a, 0) : Carrier G)
            map_one' := rfl
            map_mul' := fun a b => Prod.ext ?_ ?_
            map_zero' := rfl
            map_add' := fun a b => Prod.ext rfl ?_ }, fun a b h => congrArg Prod.fst h,
    fun g => (basis_some_eq G g).symm⟩
  · change a * b = a * b + ((0 : ℤ) * 0) • norm G
    rw [mul_zero, zero_smul, add_zero]
  · change (0 : ℤ) = aug G a * 0 + 0 * aug G b
    rw [mul_zero, zero_mul, add_zero]
  · change (0 : ℤ) = 0 + 0
    rw [add_zero]

end Table

section BasedRing

variable (G : Type u) [Group G] [Finite G]

/-- The involution of `TY_G` inverts the group elements. -/
theorem star_some (g : G) : (FusionRing G).star (some g) = some g⁻¹ :=
  rfl

/-- The involution of `TY_G` fixes `X`. -/
theorem star_none : (FusionRing G).star none = none :=
  rfl

/-- The only basis element occurring in the unit of `TY_G` is the unit of `G`. -/
theorem unitIndices_eq : ZPlusRingB.unitIndices (FusionRing G).basis = {some 1} :=
  Carrier.unitIndices_basis G

/-- The map `τ` of `TY_G` takes the value `1` at the unit of `G` and `0` at the other basis
elements. -/
theorem tau_basis [DecidableEq G] (o : Option G) :
    ZPlusRingB.tau (FusionRing G).basis ((FusionRing G).basis o) = if o = some 1 then 1 else 0 :=
  Carrier.tau_basis G o

/-- The value of `τ` on a product of two basis elements of `TY_G`: it is `1` exactly when the
two are a group element and its inverse, or both are `X`. -/
theorem tau_basis_mul_basis [DecidableEq G] (s t : Option G) :
    ZPlusRingB.tau (FusionRing G).basis ((FusionRing G).basis s * (FusionRing G).basis t) =
      if s = t.map (·⁻¹) then 1 else 0 :=
  Carrier.tau_basis_mul_basis G s t

/-- The additive map of `TY_G` induced by its involution sends `g` to `g⁻¹`, fixes `X`, and
reverses products: `(x y)* = y* x*`. -/
theorem constr_star_mul (x y : (FusionRing G).carrier) :
    (FusionRing G).basis.constr ℤ (fun o => (FusionRing G).basis ((FusionRing G).star o)) (x * y) =
      (FusionRing G).basis.constr ℤ (fun o => (FusionRing G).basis ((FusionRing G).star o)) y *
        (FusionRing G).basis.constr ℤ (fun o => (FusionRing G).basis ((FusionRing G).star o)) x :=
  (FusionRing G).star_mul x y

/-- `TY_G` with its basis is a based ring in the sense of `IsBasedRing`. -/
theorem isBasedRing : IsBasedRing (FusionRing G).basis :=
  (FusionRing G).isBasedRing

/-- `TY_G` with its basis is a fusion ring. -/
theorem isFusionRing : IsFusionRing (FusionRing G).basis :=
  ⟨isBasedRing G, ⟨some 1, basis_some_one G⟩, inferInstanceAs (Finite (Option G))⟩

/-- The involution of the based ring `TY_G` is forced to be `g ↦ g⁻¹`, `X ↦ X`: it is the
only map `star` of the index set with `τ (b (star j) * b j) = 1` for all `j`. -/
theorem star_eq (star : Option G → Option G)
    (h : ∀ j, ZPlusRingB.tau (FusionRing G).basis
      ((FusionRing G).basis (star j) * (FusionRing G).basis j) = 1) :
    star = Option.map (·⁻¹) := by
  classical
  funext j
  have := h j
  rw [tau_basis_mul_basis] at this
  by_contra hne
  rw [if_neg hne] at this
  exact zero_ne_one this

/-- The identity map of the basis is the involution of `TY_G` only when every element of `G`
is its own inverse. -/
theorem star_eq_id_iff : (FusionRing G).star = id ↔ ∀ g : G, g⁻¹ = g := by
  constructor
  · intro h g
    have := congrFun h (some g)
    rwa [star_some, id, Option.some_inj] at this
  · intro h
    funext o
    cases o with
    | none => rfl
    | some g => rw [star_some, h, id]

end BasedRing

section Properties

variable (G : Type u) [Group G] [Finite G]

/-- `TY_G` is free of rank `|G| + 1` over `ℤ`. -/
theorem finrank_eq : Module.finrank ℤ (FusionRing G).carrier = Nat.card G + 1 := by
  rw [Module.finrank_eq_nat_card_basis (FusionRing G).basis]
  exact Finite.card_option

/-- `TY_G` is commutative exactly when `G` is. -/
theorem mul_comm_iff :
    (∀ x y : (FusionRing G).carrier, x * y = y * x) ↔ ∀ g h : G, g * h = h * g := by
  constructor
  · intro hc g h
    have := hc ((FusionRing G).basis (some g)) ((FusionRing G).basis (some h))
    rw [basis_some_mul_some, basis_some_mul_some] at this
    exact Option.some_injective _ ((FusionRing G).basis.injective this)
  · intro hc x y
    have key : LinearMap.mul ℤ (FusionRing G).carrier =
        (LinearMap.mul ℤ (FusionRing G).carrier).flip := by
      refine (FusionRing G).basis.ext fun s => (FusionRing G).basis.ext fun t => ?_
      rw [LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.mul_apply']
      cases s with
      | some g =>
        cases t with
        | some h => rw [basis_some_mul_some, basis_some_mul_some, hc]
        | none => rw [basis_some_mul_none, basis_none_mul_some]
      | none =>
        cases t with
        | some h => rw [basis_some_mul_none, basis_none_mul_some]
        | none => rfl
    simpa using LinearMap.congr_fun₂ key x y

/-- For the symmetric group on three letters `TY_G` is not commutative. -/
theorem not_mul_comm_perm :
    ¬ ∀ x y : (FusionRing (Equiv.Perm (Fin 3))).carrier, x * y = y * x := by
  rw [mul_comm_iff]
  intro h
  exact absurd (h (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

/-- A ring homomorphism from `TY_G` with value `1` on the elements of `G` sends `X` to a
square root of the order of `G`. -/
theorem sq_map_basis_none {R : Type*} [Ring R] (d : (FusionRing G).carrier →+* R)
    (h : ∀ g, d ((FusionRing G).basis (some g)) = 1) :
    d ((FusionRing G).basis none) ^ 2 = Nat.card G := by
  cases nonempty_fintype G
  rw [sq, ← map_mul, basis_none_mul_none, finsum_eq_sum_of_fintype, map_sum]
  simp [h, Nat.card_eq_fintype_card]

/-- An additive map from a ring with a basis over `ℤ` to a ring is multiplicative as soon as
it is multiplicative on the basis elements. -/
theorem map_mul_of_basis {ι A B : Type*} [Ring A] [Ring B] (b : Module.Basis ι ℤ A)
    (φ : A →ₗ[ℤ] B) (h : ∀ i j, φ (b i * b j) = φ (b i) * φ (b j)) (x y : A) :
    φ (x * y) = φ x * φ y := by
  have key : (LinearMap.mul ℤ A).compr₂ φ = ((LinearMap.mul ℤ B).compl₁₂ φ φ) := by
    refine b.ext fun i => b.ext fun j => ?_
    simpa using h i j
  simpa using LinearMap.congr_fun₂ key x y

/-- The Frobenius–Perron dimension of `TY_G`: there is a ring homomorphism to `ℝ` with
value `1` on the elements of `G` and `√|G|` on `X`. -/
theorem exists_ringHom_real :
    ∃ d : (FusionRing G).carrier →+* ℝ, (∀ g, d ((FusionRing G).basis (some g)) = 1) ∧
      d ((FusionRing G).basis none) = Real.sqrt (Nat.card G) := by
  cases nonempty_fintype G
  let L : (FusionRing G).carrier →ₗ[ℤ] ℝ :=
    (FusionRing G).basis.constr ℤ fun o : Option G => o.elim (Real.sqrt (Nat.card G)) fun _ => 1
  have hsome : ∀ g, L ((FusionRing G).basis (some g)) = 1 := fun g => by
    simp only [L, Module.Basis.constr_basis, Option.elim_some]
  have hnone : L ((FusionRing G).basis none) = Real.sqrt (Nat.card G) := by
    simp only [L, Module.Basis.constr_basis, Option.elim_none]
  have hmul : ∀ x y, L (x * y) = L x * L y := by
    refine map_mul_of_basis (FusionRing G).basis L fun s t => ?_
    cases s with
    | some g =>
      cases t with
      | some h => rw [basis_some_mul_some, hsome, hsome, hsome, mul_one]
      | none => rw [basis_some_mul_none, hsome, hnone, one_mul]
    | none =>
      cases t with
      | some h => rw [basis_none_mul_some, hsome, hnone, mul_one]
      | none =>
        rw [basis_none_mul_none, finsum_eq_sum_of_fintype, map_sum, hnone,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp [hsome, Nat.card_eq_fintype_card]
  refine ⟨{ toFun := L, map_one' := ?_, map_mul' := hmul, map_zero' := map_zero L,
            map_add' := map_add L }, hsome, hnone⟩
  rw [← basis_some_one, hsome]

/-- For the trivial group, `X * X = 1`. -/
theorem basis_none_mul_none_of_subsingleton [Subsingleton G] :
    (FusionRing G).basis none * (FusionRing G).basis none = 1 := by
  let _ : Unique G := ⟨⟨1⟩, fun a => Subsingleton.elim a 1⟩
  rw [basis_none_mul_none, finsum_unique]
  exact basis_some_one G

/-- The Ising rule: for a group with two elements `1` and `g`, `X * X = 1 + g`. -/
theorem basis_none_mul_none_of_two (g : G) (hg : g ≠ 1) (hG : ∀ x : G, x = 1 ∨ x = g) :
    (FusionRing G).basis none * (FusionRing G).basis none = 1 + (FusionRing G).basis (some g) := by
  classical
  rw [basis_none_mul_none, finsum_eq_sum_of_support_subset (s := {1, g}) _
    (by intro x _; rcases hG x with rfl | rfl <;> simp), Finset.sum_pair hg.symm, basis_some_one]

/-- The Ising fusion ring is `TY_G` for the group with two elements. -/
theorem basis_none_mul_none_zmod_two :
    (FusionRing (Multiplicative (ZMod 2))).basis none *
        (FusionRing (Multiplicative (ZMod 2))).basis none =
      1 + (FusionRing (Multiplicative (ZMod 2))).basis (some (Multiplicative.ofAdd 1)) :=
  basis_none_mul_none_of_two _ _ (by decide) (by decide)

/-- For a non-trivial group, `X` is a zero divisor of `TY_G`, hence not invertible. -/
theorem not_isUnit_basis_none [Nontrivial G] : ¬ IsUnit ((FusionRing G).basis none) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro hu
  have h0 : ((FusionRing G).basis (some g) - 1) * (FusionRing G).basis none = 0 := by
    rw [sub_mul, basis_some_mul_none, one_mul, sub_self]
  rw [hu.mul_left_eq_zero, sub_eq_zero, ← basis_some_one] at h0
  exact hg (Option.some_injective _ ((FusionRing G).basis.injective h0))

/-- For a non-trivial group, `X * X` is not the unit of `TY_G`. -/
theorem basis_none_mul_none_ne_one [Nontrivial G] :
    (FusionRing G).basis none * (FusionRing G).basis none ≠ 1 :=
  fun h => not_isUnit_basis_none G
    ⟨⟨(FusionRing G).basis none, (FusionRing G).basis none, h, h⟩, rfl⟩

end Properties

section FrobeniusPerron

variable (G : Type u) [Group G] [Finite G]

/-- A ring homomorphism from `TY_G` to `ℝ` with value `1` on the elements of `G` and `√|G|`
on `X` is the Frobenius–Perron dimension. -/
theorem FPdim_eq_of_ringHom (d : (FusionRing G).carrier →+* ℝ)
    (h1 : ∀ g, d ((FusionRing G).basis (some g)) = 1)
    (h2 : d ((FusionRing G).basis none) = Real.sqrt (Nat.card G)) (x : (FusionRing G).carrier) :
    ZPlusRingB.FPdim (FusionRing G).basis x = d x := by
  refine ZPlusRingB.FPdim_eq_of_ringHom_pos (FusionRing G).basis (FusionRing G).isBasedRing.1.1 d
    (fun o => ?_) x
  cases o with
  | some g => rw [h1]; exact one_pos
  | none => rw [h2]; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)

/-- The Frobenius–Perron dimension of a group element of `TY_G` is `1`. -/
theorem FPdim_basis_some (g : G) :
    ZPlusRingB.FPdim (FusionRing G).basis ((FusionRing G).basis (some g)) = 1 := by
  obtain ⟨d, h1, h2⟩ := exists_ringHom_real G
  rw [FPdim_eq_of_ringHom G d h1 h2, h1]

/-- The Frobenius–Perron dimension of `X` is the square root of the order of `G`. -/
theorem FPdim_basis_none :
    ZPlusRingB.FPdim (FusionRing G).basis ((FusionRing G).basis none) =
      Real.sqrt (Nat.card G) := by
  obtain ⟨d, h1, h2⟩ := exists_ringHom_real G
  rw [FPdim_eq_of_ringHom G d h1 h2, h2]

/-- The Frobenius–Perron dimension of the ring `TY_G` is twice the order of `G`. -/
theorem FPdimRing_eq : ZPlusRingB.FPdimRing (FusionRing G).basis = 2 * Nat.card G := by
  cases nonempty_fintype G
  rw [ZPlusRingB.FPdimRing, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_option _).trans ?_
  rw [FPdim_basis_none, Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_congr rfl fun g _ => by rw [FPdim_basis_some, one_pow], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  ring

/-- For the group with two elements, the Ising fusion ring, the Frobenius–Perron dimension
of `X` is `√2`. -/
theorem FPdim_basis_none_zmod_two :
    ZPlusRingB.FPdim (FusionRing (Multiplicative (ZMod 2))).basis
        ((FusionRing (Multiplicative (ZMod 2))).basis none) = Real.sqrt 2 := by
  rw [FPdim_basis_none]
  simp [Nat.card_eq_fintype_card]

end FrobeniusPerron

end FusionRing

end TambaraYamagami
