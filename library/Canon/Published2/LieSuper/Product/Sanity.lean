/-
Tests for products of Lie superalgebras.
-/
import Canon.Published2.LieSuper.Product
import Canon.LieSuper.DirectSum.Sanity

/-!
# Tests for products of Lie superalgebras

The product is the one of the library, it has the universal property of a product, for a finite
family it is the sum of its members, which are ideals that bracket trivially with each other, and
for Lie algebras it is the direct sum of Mathlib. The product of two copies of `osp(1|2)` is not
simple.
-/

namespace Published2.LieSuper.ProductSanity

open LieSuperalgebraB LieSuperalgebraB.Sanity LieSuperalgebraB.DirectSumSanity

section General

variable {R : Type*} [CommRing R] {ι : Type*} {V : ι → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module R (V k)] (s : ∀ k, LieSuperalgebraB R (V k))

/-- The product is the product of the library. -/
theorem product_eq_pi : product s = LieSuperalgebraB.pi s :=
  rfl

/-- The bracket of a product is taken componentwise. -/
theorem product_bracket_apply (x y : ∀ k, V k) (k : ι) :
    (product s).bracket x y k = (s k).bracket (x k) (y k) :=
  rfl

/-- A family is homogeneous of degree `i` exactly when all its members are. -/
theorem mem_product_part (i : ZMod 2) (x : ∀ k, V k) :
    x ∈ (product s).part i ↔ ∀ k, x k ∈ (s k).part i :=
  mem_pi_part s i x

/-- The universal property: homomorphisms `f k` from a Lie superalgebra `g` to the members of the
family come from exactly one homomorphism from `g` to their product. -/
theorem existsUnique_lift {L : Type*} [AddCommGroup L] [Module R L] (g : LieSuperalgebraB R L)
    (f : ∀ k, L →ₗ[R] V k) (hf : ∀ k i x, x ∈ g.part i → f k x ∈ (s k).part i)
    (hb : ∀ k x y, f k (g.bracket x y) = (s k).bracket (f k x) (f k y)) :
    ∃! F : L →ₗ[R] ∀ k, V k, (∀ i x, x ∈ g.part i → F x ∈ (product s).part i) ∧
      (∀ x y, F (g.bracket x y) = (product s).bracket (F x) (F y)) ∧ ∀ k x, F x k = f k x := by
  refine ⟨LinearMap.pi f, ⟨fun i x hx => (mem_product_part s i _).2 fun k => hf k i x hx,
    fun x y => funext fun k => hb k x y, fun _ _ => rfl⟩, fun F hF => ?_⟩
  exact LinearMap.ext fun x => funext fun k => hF.2.2 k x

/-- Each member of the family is an ideal of the product. -/
theorem isIdeal_range_single [DecidableEq ι] (k : ι) :
    (product s).IsIdeal (LinearMap.range (LinearMap.single R V k)) :=
  DirectSumSanity.isIdeal_range_single s k

/-- Different members bracket trivially with each other. -/
theorem product_bracket_single [DecidableEq ι] {k l : ι} (hkl : k ≠ l) (x : V k) (y : V l) :
    (product s).bracket (Pi.single k x) (Pi.single l y) = 0 :=
  pi_bracket_single s hkl x y

/-- Each member keeps its own bracket. -/
theorem product_bracket_single_single [DecidableEq ι] (k : ι) (x y : V k) :
    (product s).bracket (Pi.single k x) (Pi.single k y) = Pi.single k ((s k).bracket x y) :=
  pi_bracket_single_single s k x y

end General

/-- For Lie algebras, seen as Lie superalgebras, the product carries the bracket of the direct sum
of Mathlib. -/
theorem product_ofLie_bracket (R : Type*) [CommRing R] {ι : Type*} (L : ι → Type*)
    [∀ k, LieRing (L k)] [∀ k, LieAlgebra R (L k)] (x y : DirectSum ι L) (k : ι) :
    (product fun k => ofLie R (L k)).bracket (fun k => x k) (fun k => y k) k = ⁅x, y⁆ k :=
  pi_ofLie_bracket R L x y k

/-- In `osp(1|2) ⊕ osp(1|2)` the odd elements `(q₁, q₁)` and `(q₂, 0)` have the bracket `(h, 0)`. -/
theorem product_osp12_bracket :
    (product fun _ : Fin 2 => osp12).bracket ![![0, 0, 0, 1, 0], ![0, 0, 0, 1, 0]]
      ![![0, 0, 0, 0, 1], 0] = ![![1, 0, 0, 0, 0], 0] := by
  funext k
  rw [product_bracket_apply]
  fin_cases k
  · exact osp12_bracket_q₁_q₂
  · exact map_zero (osp12.bracket ![0, 0, 0, 1, 0])

/-- The direct sum `osp(1|2) ⊕ osp(1|2)` of two simple Lie superalgebras is not simple. -/
theorem product_osp12_not_isSimple : ¬(product fun _ : Fin 2 => osp12).IsSimple := by
  intro h
  rcases h.2 _ (isIdeal_range_single (fun _ : Fin 2 => osp12) 0) with h0 | h1
  · have : Pi.single 0 ![1, 0, 0, 0, 0] ∈ (⊥ : Submodule ℚ (Fin 2 → Fin 5 → ℚ)) :=
      h0 ▸ ⟨![1, 0, 0, 0, 0], rfl⟩
    simpa using congrFun (congrFun ((Submodule.mem_bot ℚ).1 this) 0) 0
  · have : (fun _ => ![1, 0, 0, 0, 0]) ∈
        LinearMap.range (LinearMap.single ℚ (fun _ : Fin 2 => Fin 5 → ℚ) 0) :=
      h1 ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := this
    simpa using congrFun (congrFun hx 1) 0

end Published2.LieSuper.ProductSanity
