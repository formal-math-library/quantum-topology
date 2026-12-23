/-
Tests for twisted centralisers.
-/
import Canon.Published3.GroupTheory.TwistedCentralizer
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Tests for `Published3.twistedCentralizer`

* The elements of the twisted centraliser are those with `x δ = δ σ(x)`; it is the stabiliser under
  twisted conjugation, and twisted conjugate elements have conjugate twisted centralisers.
* Without a twist it is the centraliser, and for `δ = 1` it consists of the fixed points of `σ`.
* For the conjugation by `g` it is the centraliser of `δ g`.
* If `σⁿ` is the identity, it lies in the centraliser of the norm `δ σ(δ) ⋯ σⁿ⁻¹(δ)`, and for the
  exchange of the factors of `G × G` it is a copy of the centraliser of the norm `c d` of `(c, d)`.
* Example: in the symmetric group on three letters, for the conjugation by a transposition, the
  twisted centraliser of a rotation has two elements.
-/

namespace Published3.TwistedCentralizerSanity

variable {G : Type*} [Group G] (σ : G →* G) (δ : G)

/-- Property. The elements `x` of the twisted centraliser are those with `x δ = δ σ(x)`. -/
theorem mem_iff (x : G) : x ∈ twistedCentralizer σ δ ↔ x * δ = δ * σ x := by
  change x⁻¹ * δ * σ x = δ ↔ _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

/-- Property. Twisted conjugation is an action of the group on itself, and the twisted centraliser
of `δ` is the stabiliser of `δ`. -/
theorem exists_action : ∃ a : MulAction G G, (∀ x δ, a.smul x δ = x * δ * (σ x)⁻¹) ∧
    ∀ δ, @MulAction.stabilizer G G _ a δ = twistedCentralizer σ δ := by
  let a : MulAction G G :=
    { smul := fun x δ => x * δ * (σ x)⁻¹
      one_smul := fun δ => by
        change 1 * δ * (σ 1)⁻¹ = δ
        simp
      mul_smul := fun x y δ => by
        change x * y * δ * (σ (x * y))⁻¹ = x * (y * δ * (σ y)⁻¹) * (σ x)⁻¹
        simp [mul_assoc] }
  refine ⟨a, fun _ _ => rfl, fun δ => Subgroup.ext fun x => ?_⟩
  rw [mem_iff]
  exact mul_inv_eq_iff_eq_mul

/-- Property. Twisted conjugate elements have conjugate twisted centralisers. -/
theorem conj (g : G) : twistedCentralizer σ (g * δ * (σ g)⁻¹) =
    (twistedCentralizer σ δ).map (MulAut.conj g).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_map, mem_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro h
    refine ⟨g⁻¹ * x * g, ?_, by group⟩
    have h1 := congrArg (fun z => g⁻¹ * z * σ g) h
    simpa [mul_assoc] using h1
  · rintro ⟨y, hy, rfl⟩
    simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc y, hy, mul_assoc]

/-- Property. Without a twist, the twisted centraliser is the centraliser. -/
theorem id : twistedCentralizer (MonoidHom.id G) δ = Subgroup.centralizer {δ} := by
  ext x
  rw [mem_iff, Subgroup.mem_centralizer_singleton_iff, MonoidHom.id_apply, eq_comm]

/-- Property. The twisted centraliser of the unit consists of the fixed points of `σ`. -/
theorem mem_one_iff (x : G) : x ∈ twistedCentralizer σ 1 ↔ σ x = x := by
  rw [mem_iff, mul_one, one_mul, eq_comm]

/-- Property. For an inner automorphism, the twisted centraliser is the centraliser of another
element. -/
theorem inner (g : G) :
    twistedCentralizer (MulAut.conj g).toMonoidHom δ = Subgroup.centralizer {δ * g} := by
  ext x
  rw [mem_iff, Subgroup.mem_centralizer_singleton_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq, mul_assoc, eq_comm]

/-- Property. If the `n`-th power of `σ` is the identity, the elements of the twisted centraliser
commute with the norm `δ σ(δ) ⋯ σⁿ⁻¹(δ)`. -/
theorem mul_norm {n : ℕ} (hσ : ∀ x, σ^[n] x = x) {x : G} (hx : x ∈ twistedCentralizer σ δ) :
    x * ((List.range n).map fun i => σ^[i] δ).prod =
      ((List.range n).map fun i => σ^[i] δ).prod * x := by
  have key : ∀ n : ℕ, x * ((List.range n).map fun i => σ^[i] δ).prod =
      ((List.range n).map fun i => σ^[i] δ).prod * σ^[n] x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ← mul_assoc, ih, mul_assoc, mul_assoc]
      congr 1
      simp only [List.map_cons, List.map_nil, List.prod_singleton]
      rw [← iterate_map_mul, (mem_iff σ δ x).1 hx, iterate_map_mul, Function.iterate_succ_apply]
  rw [key n, hσ]

/-- Property. For the exchange of the factors of `G × G` the twisted centraliser of `(c, d)` is a
copy of the centraliser of `c d`. -/
theorem mem_prodComm_iff (a b c d : G) :
    (a, b) ∈ twistedCentralizer (MulEquiv.prodComm : G × G ≃* G × G).toMonoidHom (c, d) ↔
      b = c⁻¹ * a * c ∧ a ∈ Subgroup.centralizer {c * d} := by
  rw [mem_iff, Subgroup.mem_centralizer_singleton_iff]
  change (a * c, b * d) = (c * b, d * a) ↔ _
  rw [Prod.mk_inj]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : b = c⁻¹ * a * c := by rw [mul_assoc, h1, inv_mul_cancel_left]
    exact ⟨h3, by rw [mul_assoc, ← h2, ← mul_assoc, ← mul_assoc, h1]⟩
  · rintro ⟨rfl, h⟩
    refine ⟨by simp [mul_assoc], ?_⟩
    rw [mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc c, h]

/-- Example. In the symmetric group on three letters, for the conjugation by a transposition, the
twisted centraliser of a rotation has two elements. -/
theorem perm (x : Equiv.Perm (Fin 3)) :
    x ∈ twistedCentralizer (MulAut.conj (Equiv.swap 0 1)).toMonoidHom (finRotate 3) ↔
      x = 1 ∨ x = Equiv.swap 0 2 := by
  rw [mem_iff]
  revert x
  decide

end Published3.TwistedCentralizerSanity
