/-
The Tambara–Yamagami fusion ring of a finite group.
-/
import Canon.Lemmas.ZPlusRing.Examples
import Canon.RingTheory.BundledBasedRing
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Tambara–Yamagami fusion ring

For a finite group `G` the ring `TY_G` is free as an abelian group on `G` and one further
element `X`; its product extends the product of `G` and satisfies `g X = X g = X` and
`X ^ 2 = ∑ g`.  With the basis `G ∪ {X}` and the involution `g ↦ g⁻¹`, `X ↦ X` it is a based
ring.

* `TambaraYamagami.FusionRing G`: the based ring `TY_G`: the ring, its basis, indexed by
  `Option G` with `some g` the group element `g` and `none` the element `X`, and its
  involution.

An element `a + n X` is stored as the pair `(a, n)` of a group ring element and an integer.
-/

universe u

namespace TambaraYamagami

namespace FusionRing

variable (G : Type u) [Group G]

/-- The underlying type of `TY_G`: pairs `(a, n)`, read as `a + n X`, of an element `a` of
the integral group ring of `G` and an integer `n`. -/
def Carrier : Type u := MonoidAlgebra ℤ G × ℤ

/-- The sum of all elements of `G` in the integral group ring. -/
noncomputable def norm : MonoidAlgebra ℤ G := ∑ᶠ g : G, MonoidAlgebra.of ℤ G g

/-- The augmentation of the integral group ring: the ring homomorphism to `ℤ` that sends
every element of `G` to `1`. -/
noncomputable def aug : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom

variable {G}

theorem aug_of (g : G) : aug G (MonoidAlgebra.of ℤ G g) = 1 := by
  simp [aug]

theorem aug_smul (r : ℤ) (a : MonoidAlgebra ℤ G) : aug G (r • a) = r * aug G a := by
  simp [aug]

theorem norm_eq_sum [Fintype G] : norm G = ∑ g : G, MonoidAlgebra.of ℤ G g := by
  rw [norm, finsum_eq_sum_of_fintype]

section Finite

variable [Finite G]

theorem of_mul_norm (g : G) : MonoidAlgebra.of ℤ G g * norm G = norm G := by
  cases nonempty_fintype G
  rw [norm_eq_sum, Finset.mul_sum]
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

theorem norm_mul_of (g : G) : norm G * MonoidAlgebra.of ℤ G g = norm G := by
  cases nonempty_fintype G
  rw [norm_eq_sum, Finset.sum_mul]
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

theorem mul_norm (a : MonoidAlgebra ℤ G) : a * norm G = aug G a • norm G := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [of_mul_norm, aug_of, one_smul]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | smul r x hx => rw [smul_mul_assoc, hx, smul_smul, aug_smul]

theorem norm_mul (a : MonoidAlgebra ℤ G) : norm G * a = aug G a • norm G := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [norm_mul_of, aug_of, one_smul]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
  | smul r x hx => rw [mul_smul_comm, hx, smul_smul, aug_smul]

theorem aug_norm : aug G (norm G) = Nat.card G := by
  cases nonempty_fintype G
  rw [norm_eq_sum, map_sum]
  simp only [aug_of]
  simp [Nat.card_eq_fintype_card]

end Finite

variable (G)

namespace Carrier

/-- Addition in `TY_G` is componentwise: `(a + m X) + (b + n X) = (a + b) + (m + n) X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (Carrier G) :=
  inferInstanceAs (AddCommGroup (MonoidAlgebra ℤ G × ℤ))

/-- The product of `TY_G`:
`(a + m X) (b + n X) = (a b + m n N) + (ε(a) n + m ε(b)) X`, with `N` the sum of all
elements of `G` and `ε` the augmentation. So `g X = X g = X` for `g` in `G`, and
`X * X = N`. -/
noncomputable instance instMul : Mul (Carrier G) :=
  ⟨fun a b => (a.1 * b.1 + (a.2 * b.2) • norm G, aug G a.1 * b.2 + a.2 * aug G b.1)⟩

/-- The unit of `TY_G` is the unit of the group ring, `1 + 0 X`. -/
noncomputable instance instOne : One (Carrier G) :=
  ⟨(1, 0)⟩

variable {G}

theorem mul_fst (a b : Carrier G) : (a * b).1 = a.1 * b.1 + (a.2 * b.2) • norm G :=
  rfl

theorem mul_snd (a b : Carrier G) : (a * b).2 = aug G a.1 * b.2 + a.2 * aug G b.1 :=
  rfl

theorem add_fst (a b : Carrier G) : (a + b).1 = a.1 + b.1 :=
  rfl

omit [Group G] in
theorem add_snd (a b : Carrier G) : (a + b).2 = a.2 + b.2 :=
  rfl

theorem zero_fst : (0 : Carrier G).1 = 0 :=
  rfl

omit [Group G] in
theorem zero_snd : (0 : Carrier G).2 = 0 :=
  rfl

theorem one_fst : (1 : Carrier G).1 = 1 :=
  rfl

theorem one_snd : (1 : Carrier G).2 = 0 :=
  rfl

protected theorem mul_assoc [Finite G] (a b c : Carrier G) : a * b * c = a * (b * c) := by
  refine Prod.ext ?_ ?_
  · simp only [mul_fst, mul_snd]
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, norm_mul, mul_norm, mul_assoc]
    module
  · simp only [mul_fst, mul_snd, map_add, map_mul, aug_smul, aug_norm]
    ring

protected theorem one_mul (a : Carrier G) : 1 * a = a := by
  refine Prod.ext ?_ ?_
  · simp only [mul_fst, one_fst, one_snd, one_mul, zero_mul, zero_smul, add_zero]
  · simp only [mul_snd, one_fst, one_snd, map_one, one_mul, zero_mul, add_zero]

protected theorem mul_one (a : Carrier G) : a * 1 = a := by
  refine Prod.ext ?_ ?_
  · simp only [mul_fst, one_fst, one_snd, mul_one, mul_zero, zero_smul, add_zero]
  · simp only [mul_snd, one_fst, one_snd, map_one, mul_one, mul_zero, zero_add]

protected theorem left_distrib (a b c : Carrier G) : a * (b + c) = a * b + a * c := by
  refine Prod.ext ?_ ?_
  · simp only [mul_fst, add_fst, add_snd]
    rw [mul_add]
    module
  · simp only [mul_snd, add_fst, add_snd, map_add]
    ring

protected theorem right_distrib (a b c : Carrier G) : (a + b) * c = a * c + b * c := by
  refine Prod.ext ?_ ?_
  · simp only [mul_fst, add_fst, add_snd]
    rw [add_mul]
    module
  · simp only [mul_snd, add_fst, add_snd, map_add]
    ring

protected theorem zero_mul (a : Carrier G) : 0 * a = 0 := by
  refine Prod.ext ?_ ?_
  · simp only [mul_fst, zero_fst, zero_snd, zero_mul, zero_smul, add_zero]
  · simp only [mul_snd, zero_fst, zero_snd, map_zero, zero_mul, add_zero]

protected theorem mul_zero (a : Carrier G) : a * 0 = 0 := by
  refine Prod.ext ?_ ?_
  · simp only [mul_fst, zero_fst, zero_snd, mul_zero, zero_smul, add_zero]
  · simp only [mul_snd, zero_fst, zero_snd, map_zero, mul_zero, add_zero]

variable (G) [Finite G]

/-- The ring structure of `TY_G`, with the componentwise addition, the product and the unit
given above. -/
noncomputable instance instRing : Ring (Carrier G) :=
  { instAddCommGroup G, instMul G, instOne G with
    mul_assoc := Carrier.mul_assoc
    one_mul := Carrier.one_mul
    mul_one := Carrier.mul_one
    left_distrib := Carrier.left_distrib
    right_distrib := Carrier.right_distrib
    zero_mul := Carrier.zero_mul
    mul_zero := Carrier.mul_zero }

/-- The coordinates of an element `a + n X` of `TY_G`, as a function on `Option G`: the
value at `some g` is the coefficient of `g` in `a`, and the value at `none` is `n`. -/
noncomputable def equivFun : Carrier G ≃ₗ[ℤ] (Option G → ℤ) where
  toFun p o := o.elim p.2 fun g => p.1.coeff g
  invFun f := (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => f (some g)), f none)
  map_add' p q := by
    funext o
    cases o <;> rfl
  map_smul' n p := by
    funext o
    cases o <;> rfl
  left_inv p := by
    refine Prod.ext ?_ rfl
    exact MonoidAlgebra.ext (Finsupp.ext fun g => rfl)
  right_inv f := by
    funext o
    cases o <;> rfl

/-- The basis of `TY_G` formed by the elements of `G` and the element `X`. It is indexed by
`Option G`: `some g` is the group element `g` and `none` is `X`. -/
noncomputable def basis : Module.Basis (Option G) ℤ (Carrier G) :=
  Module.Basis.ofEquivFun (equivFun G)

/-- The group element `g` of `TY_G` is the pair `(g, 0)`. -/
theorem basis_some (g : G) : basis G (some g) = ((MonoidAlgebra.of ℤ G g, 0) : Carrier G) := by
  classical
  rw [basis, Module.Basis.coe_ofEquivFun]
  refine Prod.ext ?_ ?_
  · refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
    change (Pi.single (some g) (1 : ℤ) : Option G → ℤ) (some h) = (MonoidAlgebra.of ℤ G g).coeff h
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, Pi.single_apply]
    simp [eq_comm]
  · rfl

/-- The element `X` of `TY_G` is the pair `(0, 1)`. -/
theorem basis_none : basis G none = ((0, 1) : Carrier G) := by
  classical
  rw [basis, Module.Basis.coe_ofEquivFun]
  refine Prod.ext ?_ ?_
  · refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
    rfl
  · rfl

/-- The product of two group elements of `TY_G` is their product in `G`. -/
theorem basis_some_mul_some (g h : G) :
    basis G (some g) * basis G (some h) = basis G (some (g * h)) := by
  rw [basis_some, basis_some, basis_some]
  refine Prod.ext ?_ ?_
  · change MonoidAlgebra.of ℤ G g * MonoidAlgebra.of ℤ G h + ((0 : ℤ) * 0) • norm G
      = MonoidAlgebra.of ℤ G (g * h)
    simp
  · change aug G (MonoidAlgebra.of ℤ G g) * 0 + 0 * aug G (MonoidAlgebra.of ℤ G h) = 0
    simp

/-- `g X = X` in `TY_G`. -/
theorem basis_some_mul_none (g : G) : basis G (some g) * basis G none = basis G none := by
  rw [basis_some, basis_none]
  refine Prod.ext ?_ ?_
  · change MonoidAlgebra.of ℤ G g * 0 + ((0 : ℤ) * 1) • norm G = 0
    simp
  · change aug G (MonoidAlgebra.of ℤ G g) * 1 + 0 * aug G 0 = 1
    rw [aug_of, map_zero, mul_one, mul_zero, add_zero]

/-- `X g = X` in `TY_G`. -/
theorem basis_none_mul_some (g : G) : basis G none * basis G (some g) = basis G none := by
  rw [basis_some, basis_none]
  refine Prod.ext ?_ ?_
  · change 0 * MonoidAlgebra.of ℤ G g + ((1 : ℤ) * 0) • norm G = 0
    simp
  · change aug G 0 * 0 + 1 * aug G (MonoidAlgebra.of ℤ G g) = 1
    rw [aug_of, map_zero, mul_one, mul_zero, zero_add]

/-- The sum of the group elements of `TY_G` is the pair `(N, 0)`, with `N` the sum of all
elements of `G` in the group ring. -/
theorem finsum_basis_some : ∑ᶠ g : G, basis G (some g) = ((norm G, 0) : Carrier G) := by
  cases nonempty_fintype G
  rw [finsum_eq_sum_of_fintype, norm_eq_sum]
  refine (Finset.sum_congr rfl fun g _ => basis_some G g).trans ?_
  have h : ∀ s : Finset G, (∑ g ∈ s, ((MonoidAlgebra.of ℤ G g, 0) : Carrier G))
      = ((∑ g ∈ s, MonoidAlgebra.of ℤ G g, 0) : Carrier G) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      refine Prod.ext rfl ?_
      change (0 : ℤ) + 0 = 0
      simp
  exact h Finset.univ

/-- `X * X` is the sum of all group elements in `TY_G`. -/
theorem basis_none_mul_none : basis G none * basis G none = ∑ᶠ g : G, basis G (some g) := by
  rw [finsum_basis_some, basis_none]
  refine Prod.ext ?_ ?_
  · change (0 : MonoidAlgebra ℤ G) * 0 + ((1 : ℤ) * 1) • norm G = norm G
    simp
  · change aug G 0 * 1 + 1 * aug G 0 = 0
    simp

/-- The unit of `TY_G` is the unit of `G`. -/
theorem basis_some_one : basis G (some 1) = 1 := by
  rw [basis_some]
  rfl

/-- The coordinates of the sum of all group elements: `1` at each group element, `0` at `X`. -/
theorem repr_finsum_basis_some (u : Option G) :
    (basis G).repr (∑ᶠ g : G, basis G (some g)) u = if u = none then 0 else 1 := by
  classical
  cases nonempty_fintype G
  rw [finsum_eq_sum_of_fintype, map_sum, Finsupp.finsetSum_apply]
  simp_rw [Module.Basis.repr_self, Finsupp.single_apply]
  cases u with
  | none => simp
  | some k => simp

/-- The products of the basis elements of `TY_G` have non-negative coordinates. -/
theorem repr_mul_nonneg (s t u : Option G) : 0 ≤ (basis G).repr (basis G s * basis G t) u := by
  classical
  cases s with
  | some g =>
    cases t with
    | some h =>
      rw [basis_some_mul_some, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    | none =>
      rw [basis_some_mul_none, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
  | none =>
    cases t with
    | some h =>
      rw [basis_none_mul_some, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    | none =>
      rw [basis_none_mul_none, repr_finsum_basis_some]
      split_ifs <;> norm_num

/-- The unit of `TY_G` has non-negative coordinates. -/
theorem repr_one_nonneg (u : Option G) : 0 ≤ (basis G).repr 1 u := by
  classical
  rw [← basis_some_one, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The only basis element occurring in the unit of `TY_G` is the unit of `G`. -/
theorem unitIndices_basis : ZPlusRingB.unitIndices (basis G) = {some 1} := by
  classical
  ext o
  rw [ZPlusRingB.unitIndices, Set.mem_ofPred_eq, ← basis_some_one, Module.Basis.repr_self,
    Finsupp.single_apply, Set.mem_singleton_iff]
  simp [eq_comm]

/-- The map `τ` of `TY_G` takes the value `1` at the unit of `G` and `0` at the other basis
elements. -/
theorem tau_basis [DecidableEq G] (o : Option G) :
    ZPlusRingB.tau (basis G) (basis G o) = if o = some 1 then 1 else 0 := by
  rw [ZPlusRingB.tau, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, unitIndices_basis,
    Set.indicator_apply]
  simp

/-- The map `τ` of `TY_G` sends the sum of all group elements to `1`. -/
theorem tau_finsum_basis_some : ZPlusRingB.tau (basis G) (∑ᶠ g : G, basis G (some g)) = 1 := by
  classical
  cases nonempty_fintype G
  rw [finsum_eq_sum_of_fintype, map_sum, Finset.sum_congr rfl fun g _ => tau_basis G (some g)]
  simp

/-- The value of `τ` on a product of two basis elements of `TY_G`: it is `1` exactly when the
two are a group element and its inverse, or both are `X`. -/
theorem tau_basis_mul_basis [DecidableEq G] (s t : Option G) :
    ZPlusRingB.tau (basis G) (basis G s * basis G t) = if s = t.map (·⁻¹) then 1 else 0 := by
  cases s with
  | some g =>
    cases t with
    | some h =>
      rw [basis_some_mul_some, tau_basis]
      refine if_congr ?_ rfl rfl
      rw [Option.map_some, Option.some_inj, Option.some_inj, mul_eq_one_iff_eq_inv]
    | none => rw [basis_some_mul_none, tau_basis]; simp
  | none =>
    cases t with
    | some h => rw [basis_none_mul_some, tau_basis]; simp
    | none => rw [basis_none_mul_none, tau_finsum_basis_some]; simp

/-- The additive map of `TY_G` that inverts the group elements and fixes `X` reverses
products. -/
theorem constr_star_mul (x y : Carrier G) :
    (basis G).constr ℤ (fun o : Option G => basis G (o.map (·⁻¹))) (x * y)
      = (basis G).constr ℤ (fun o : Option G => basis G (o.map (·⁻¹))) y
        * (basis G).constr ℤ (fun o : Option G => basis G (o.map (·⁻¹))) x := by
  refine (basis G).map_mul_rev_of_basis _ (fun s t => ?_) x y
  cases s with
  | some g =>
    cases t with
    | some h =>
      rw [basis_some_mul_some]
      simp only [Module.Basis.constr_basis, Option.map_some, mul_inv_rev]
      exact (basis_some_mul_some G _ _).symm
    | none =>
      rw [basis_some_mul_none]
      simp only [Module.Basis.constr_basis, Option.map_some, Option.map_none]
      exact (basis_none_mul_some G _).symm
  | none =>
    cases t with
    | some h =>
      rw [basis_none_mul_some]
      simp only [Module.Basis.constr_basis, Option.map_some, Option.map_none]
      exact (basis_some_mul_none G _).symm
    | none =>
      cases nonempty_fintype G
      simp only [Module.Basis.constr_basis, Option.map_none]
      rw [basis_none_mul_none, finsum_eq_sum_of_fintype, map_sum]
      simp only [Module.Basis.constr_basis, Option.map_some]
      exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)

/-- The ring `TY_G` with its basis is a based ring: the involution inverts the group elements
and fixes `X`. -/
theorem isBasedRing_basis : IsBasedRing (basis G) :=
  ⟨⟨repr_mul_nonneg G, repr_one_nonneg G⟩, Option.map (·⁻¹), fun o => by cases o <;> simp,
    constr_star_mul G,
    fun j => by
      classical
      rw [tau_basis_mul_basis, if_pos rfl],
    fun i j h => by
      classical
      rw [tau_basis_mul_basis, if_neg h]⟩

end Carrier

end FusionRing

variable (G : Type u) [Group G] [Finite G]

/-- The Tambara–Yamagami fusion ring `TY_G` of a finite group `G`, as a based ring.

* Its underlying abelian group is `ℤ[G] × ℤ`, the pair `(a, n)` standing for `a + n X` with
  `X` the new basis element. The product is
  `(a + m X) (b + n X) = (a b + m n N) + (ε(a) n + m ε(b)) X`, where `N` is the sum of all
  elements of `G` and `ε` the augmentation; that is, it extends the product of `G` and has
  `g X = X g = X` and `X * X = N`. The unit is the unit of `G`.
* Its basis is indexed by `Option G`: `some g` is the group element `g` and `none` is `X`.
* Its involution inverts the group elements and fixes `X`.

See more: egno-tensor-categories p.96 -/
noncomputable abbrev FusionRing : BundledBasedRing.{u} where
  carrier := FusionRing.Carrier G
  Index := Option G
  basis := FusionRing.Carrier.basis G
  isBasedRing := FusionRing.Carrier.isBasedRing_basis G
  star := Option.map (·⁻¹)
  star_involutive o := by cases o <;> simp
  star_mul := FusionRing.Carrier.constr_star_mul G
  tau_star_mul j := by
    classical
    rw [FusionRing.Carrier.tau_basis_mul_basis, if_pos rfl]
  tau_mul_of_ne i j h := by
    classical
    rw [FusionRing.Carrier.tau_basis_mul_basis, if_neg h]

end TambaraYamagami
