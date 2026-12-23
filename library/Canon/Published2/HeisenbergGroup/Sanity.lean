/-
Tests for the Heisenberg group of a bilinear form.
-/
import Canon.Published2.HeisenbergGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the Heisenberg group

The law and the central extension, the commutators and the centre, the relation between the
monomials of the quantum torus, the group of unitriangular matrices, the lattice of rank two and its
reductions modulo `n`.
-/

namespace Published2.HeisenbergGroupSanity

section General

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V)

/-- The pair `(v, s)` as an element of the Heisenberg group. -/
def elt (v : V) (s : R) : HeisenbergGroup B :=
  (v, s)

/-- Every element is one pair. -/
theorem elt_bijective : Function.Bijective fun p : V × R => elt B p.1 p.2 :=
  Function.bijective_id

/-- The law of the group. -/
theorem elt_mul_elt (v w : V) (s t : R) :
    elt B v s * elt B w t = elt B (v + w) (s + t + B v w) :=
  rfl

/-- Property. The group is a central extension of the additive group of the vectors by the additive
group of the scalars. -/
theorem exists_central_extension :
    ∃ (i : Multiplicative R →* HeisenbergGroup B) (p : HeisenbergGroup B →* Multiplicative V),
      (∀ s, i (Multiplicative.ofAdd s) = elt B 0 s) ∧
      (∀ v s, p (elt B v s) = Multiplicative.ofAdd v) ∧ Function.Injective i ∧
      Function.Surjective p ∧ i.range = p.ker ∧ i.range ≤ Subgroup.center (HeisenbergGroup B) := by
  refine ⟨⟨⟨fun s => elt B 0 s.toAdd, rfl⟩, fun s t => ?_⟩,
    ⟨⟨fun x => Multiplicative.ofAdd x.1, rfl⟩, fun x y => rfl⟩, fun s => rfl, fun v s => rfl,
    fun s t h => congrArg Prod.snd h, fun v => ⟨elt B v.toAdd 0, rfl⟩, ?_, ?_⟩
  · change elt B 0 (s.toAdd + t.toAdd) = elt B (0 + 0) (s.toAdd + t.toAdd + B 0 0)
    rw [map_zero, add_zero, add_zero]
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      rfl
    · intro h
      exact ⟨Multiplicative.ofAdd x.2, Prod.ext (Eq.symm h) rfl⟩
  · rintro _ ⟨s, rfl⟩
    refine Subgroup.mem_center_iff.2 fun x => ?_
    change elt B (x.1 + 0) (x.2 + s.toAdd + B x.1 0) = elt B (0 + x.1) (s.toAdd + x.2 + B 0 x.1)
    rw [map_zero, map_zero, LinearMap.zero_apply, add_comm x.1, add_comm x.2]

/-- Value. The commutator of `(v, s)` and `(w, t)` is the central element `(0, B v w - B w v)`. -/
theorem commutator_elt (v w : V) (s t : R) :
    elt B v s * elt B w t = elt B 0 (B v w - B w v) * (elt B w t * elt B v s) := by
  change elt B (v + w) (s + t + B v w) =
    elt B (0 + (w + v)) (B v w - B w v + (t + s + B w v) + B 0 (w + v))
  rw [map_zero, LinearMap.zero_apply, zero_add, add_comm w]
  congr 1
  ring

/-- Property. A pair `(v, s)` is central exactly when `B v w = B w v` for all vectors `w`. -/
theorem elt_mem_center_iff (v : V) (s : R) :
    elt B v s ∈ Subgroup.center (HeisenbergGroup B) ↔ ∀ w, B v w = B w v := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h w
    have h1 := congrArg Prod.snd (h (elt B w 0))
    change 0 + s + B w v = s + 0 + B v w at h1
    linear_combination -h1
  · rintro h x
    have h1 : x = elt B x.1 x.2 := rfl
    rw [h1, commutator_elt, h, sub_self]
    exact one_mul _

/-- Property. The elements `X v = (v, 0)` and the central element `q = (0, 1)` satisfy the relation
`q ^ (-(v, w)) X v X w = X (v + w)` of the quantum torus. -/
theorem quantumTorus_relation (v w : V) :
    elt B 0 (-B v w) * (elt B v 0 * elt B w 0) = elt B (v + w) 0 := by
  change elt B (0 + (v + w)) (-B v w + (0 + 0 + B v w) + B 0 (v + w)) = elt B (v + w) 0
  rw [map_zero, LinearMap.zero_apply, zero_add]
  congr 1
  ring

end General

section Unitriangular

/-- The form `(a, b), (a', b') ↦ a b'` on pairs of integers. -/
def productForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun p q => p.1 * q.2) (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _) fun _ _ _ => mul_left_comm _ _ _

/-- Example. For the form `(a, b), (a', b') ↦ a b'` the group is that of the unitriangular integer
matrices of size three. -/
theorem exists_unitriangular :
    ∃ φ : HeisenbergGroup productForm →* Matrix (Fin 3) (Fin 3) ℤ, Function.Injective φ ∧
      ∀ a b c, φ (elt productForm (a, b) c) = !![1, a, c; 0, 1, b; 0, 0, 1] := by
  let f : ℤ × ℤ → ℤ → Matrix (Fin 3) (Fin 3) ℤ := fun v c => !![1, v.1, c; 0, 1, v.2; 0, 0, 1]
  refine ⟨⟨⟨fun x => f x.1 x.2, ?_⟩, fun x y => ?_⟩, fun x y h => ?_, fun a b c => rfl⟩
  · change f 0 0 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · change f (x.1 + y.1) (x.2 + y.2 + x.1.1 * y.1.2) = f x.1 x.2 * f y.1 y.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · have h1 : x.1.1 = y.1.1 := congrFun (congrFun h 0) 1
    have h2 : x.1.2 = y.1.2 := congrFun (congrFun h 1) 2
    exact Prod.ext (Prod.ext h1 h2) (congrFun (congrFun h 0) 2)

end Unitriangular

section Lattice

/-- The skew-symmetric form on the lattice of rank two with value `1` on the standard basis. -/
def skewForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (R × R) :=
  LinearMap.mk₂ R (fun p q => p.1 * q.2 - p.2 * q.1)
    (fun p p' q => by
      change (p.1 + p'.1) * q.2 - (p.2 + p'.2) * q.1 = _
      ring)
    (fun c p q => by
      change c * p.1 * q.2 - c * p.2 * q.1 = c * (p.1 * q.2 - p.2 * q.1)
      ring)
    (fun p q q' => by
      change p.1 * (q.2 + q'.2) - p.2 * (q.1 + q'.1) = _
      ring)
    fun c p q => by
      change p.1 * (c * q.2) - p.2 * (c * q.1) = c * (p.1 * q.2 - p.2 * q.1)
      ring

/-- Value. On the lattice of rank two the basis elements commute up to the square of the central
element `q = (0, 1)`, in this order: `X Y = q ^ 2 Y X`. -/
theorem basis_commutation :
    elt (skewForm ℤ) (1, 0) 0 * elt (skewForm ℤ) (0, 1) 0 =
      elt (skewForm ℤ) 0 2 * (elt (skewForm ℤ) (0, 1) 0 * elt (skewForm ℤ) (1, 0) 0) :=
  commutator_elt _ _ _ _ _

/-- Value. The centre of the Heisenberg group of the lattice of rank two consists of the scalars. -/
theorem mem_center_lattice_iff (v : ℤ × ℤ) (s : ℤ) :
    elt (skewForm ℤ) v s ∈ Subgroup.center (HeisenbergGroup (skewForm ℤ)) ↔ v = 0 := by
  rw [elt_mem_center_iff]
  constructor
  · intro h
    have h1 : v.1 * 1 - v.2 * 0 = 0 * v.2 - 1 * v.1 := h (0, 1)
    have h2 : v.1 * 0 - v.2 * 1 = 1 * v.2 - 0 * v.1 := h (1, 0)
    refine Prod.ext ?_ ?_
    · change v.1 = 0
      omega
    · change v.2 = 0
      omega
  · rintro rfl w
    rw [map_zero, map_zero, LinearMap.zero_apply]

/-- Failure. The Heisenberg group of the lattice of rank two is not commutative. -/
theorem not_commutative_lattice : ¬ ∀ x y : HeisenbergGroup (skewForm ℤ), x * y = y * x := by
  intro h
  have h1 := (mem_center_lattice_iff (1, 0) 0).1 (Subgroup.mem_center_iff.2 fun x => h x _)
  exact one_ne_zero (congrArg Prod.fst h1)

/-- Value. Modulo two the skew-symmetric form is symmetric, and the group is commutative. -/
theorem commutative_two (x y : HeisenbergGroup (skewForm (ZMod 2))) : x * y = y * x := by
  have h : ∀ v w : ZMod 2 × ZMod 2, skewForm (ZMod 2) v w = skewForm (ZMod 2) w v := by decide
  exact (Subgroup.mem_center_iff.1 ((elt_mem_center_iff _ y.1 y.2).2 (h y.1)) x)

/-- Value. Modulo `n` the Heisenberg group of the lattice of rank two has `n ^ 3` elements. -/
theorem card_modulo (n : ℕ) [NeZero n] : Nat.card (HeisenbergGroup (skewForm (ZMod n))) = n ^ 3 := by
  change Nat.card ((ZMod n × ZMod n) × ZMod n) = n ^ 3
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

end Lattice

end Published2.HeisenbergGroupSanity
