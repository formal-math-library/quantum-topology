import Canon.Lemmas.Soergel.Internal
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The zigzag algebra of type A

`ZigzagAlgebra k m` is the algebra `A_m` of the chain with `m` vertices: it has the basis of the
`m` idempotents `e i`, the `2 (m - 1)` arrows `(j | i)` between neighbours and the `m` loops
`X i`; the product of an arrow and the opposite one is the loop at its start, and every other
product of two arrows or loops is zero. `ZigzagAlgebra.grading` puts these in degrees 0, 1, 2.
-/

open scoped BigOperators

universe u

/-- The arrows of the doubled chain on `m` vertices: ordered pairs of neighbours. -/
abbrev ZigzagArrow (m : ℕ) : Type :=
  {p : Fin m × Fin m // (p.1 : ℕ) + 1 = p.2 ∨ (p.2 : ℕ) + 1 = p.1}

/-- The zigzag algebra `A_m` of the chain with `m` vertices over `k`: an element is given by its
coordinates on the basis of idempotents `e_i`, arrows `(j | i)` and loops `X_i`. The product has
`e_j (j | i) e_i = (j | i)`, `e_i X_i e_i = X_i`, `(i | j) (j | i) = X_i` for neighbours `i`, `j`,
orthogonal idempotents with sum one, and all other products of the basis zero. For `m = 1` it is
`k[X]/(X²)`.

See more: khovanov-functor-valued-tangles p.69
Convention: the vertices are counted from zero; the arrow at the pair `(j, i)` is `(j | i)`; the algebra is `A(Γ)` of the chain, with `k[X]/(X²)` for one vertex; any commutative ring of scalars. -/
@[ext]
structure ZigzagAlgebra (k : Type u) (m : ℕ) where
  /-- The coordinates on the idempotents. -/
  idem : Fin m → k
  /-- The coordinates on the arrows. -/
  arrow : ZigzagArrow m → k
  /-- The coordinates on the loops. -/
  loop : Fin m → k

namespace ZigzagAlgebra

variable {k : Type u} {m : ℕ}

/-- An element of the zigzag algebra is its three rows of coordinates. -/
def equivProd : ZigzagAlgebra k m ≃ (Fin m → k) × (ZigzagArrow m → k) × (Fin m → k) where
  toFun a := (a.idem, a.arrow, a.loop)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩

variable [CommRing k]

instance : AddCommGroup (ZigzagAlgebra k m) :=
  equivProd.addCommGroup

instance : Module k (ZigzagAlgebra k m) :=
  equivProd.module k

@[simp] theorem add_idem (a b : ZigzagAlgebra k m) : (a + b).idem = a.idem + b.idem := rfl
@[simp] theorem add_arrow (a b : ZigzagAlgebra k m) : (a + b).arrow = a.arrow + b.arrow := rfl
@[simp] theorem add_loop (a b : ZigzagAlgebra k m) : (a + b).loop = a.loop + b.loop := rfl
@[simp] theorem smul_idem (c : k) (a : ZigzagAlgebra k m) : (c • a).idem = c • a.idem := rfl
@[simp] theorem smul_arrow (c : k) (a : ZigzagAlgebra k m) : (c • a).arrow = c • a.arrow := rfl
@[simp] theorem smul_loop (c : k) (a : ZigzagAlgebra k m) : (c • a).loop = c • a.loop := rfl
@[simp] theorem zero_idem : (0 : ZigzagAlgebra k m).idem = 0 := rfl
@[simp] theorem zero_arrow : (0 : ZigzagAlgebra k m).arrow = 0 := rfl
@[simp] theorem zero_loop : (0 : ZigzagAlgebra k m).loop = 0 := rfl

/-- The coordinate on `(j | i)`, zero when `i` and `j` are no neighbours. -/
def arrowAt (a : ZigzagAlgebra k m) (j i : Fin m) : k :=
  if h : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then a.arrow ⟨(j, i), h⟩ else 0

@[simp] theorem arrowAt_zero (j i : Fin m) : (0 : ZigzagAlgebra k m).arrowAt j i = 0 := by
  simp [arrowAt]

@[simp] theorem arrowAt_add (a b : ZigzagAlgebra k m) (j i : Fin m) :
    (a + b).arrowAt j i = a.arrowAt j i + b.arrowAt j i := by
  unfold arrowAt
  split <;> simp

@[simp] theorem arrowAt_smul (c : k) (a : ZigzagAlgebra k m) (j i : Fin m) :
    (c • a).arrowAt j i = c * a.arrowAt j i := by
  unfold arrowAt
  split <;> simp

instance : One (ZigzagAlgebra k m) :=
  ⟨⟨1, 0, 0⟩⟩

instance : Mul (ZigzagAlgebra k m) :=
  ⟨fun a b =>
    { idem := a.idem * b.idem
      arrow := fun p => a.idem p.1.1 * b.arrow p + a.arrow p * b.idem p.1.2
      loop := fun i => a.idem i * b.loop i + a.loop i * b.idem i +
        ∑ j, a.arrowAt i j * b.arrowAt j i }⟩

@[simp] theorem one_idem : (1 : ZigzagAlgebra k m).idem = 1 := rfl
@[simp] theorem one_arrow : (1 : ZigzagAlgebra k m).arrow = 0 := rfl
@[simp] theorem one_loop : (1 : ZigzagAlgebra k m).loop = 0 := rfl
@[simp] theorem mul_idem (a b : ZigzagAlgebra k m) : (a * b).idem = a.idem * b.idem := rfl
@[simp] theorem mul_arrow (a b : ZigzagAlgebra k m) (p : ZigzagArrow m) :
    (a * b).arrow p = a.idem p.1.1 * b.arrow p + a.arrow p * b.idem p.1.2 := rfl
@[simp] theorem mul_loop (a b : ZigzagAlgebra k m) (i : Fin m) :
    (a * b).loop i = a.idem i * b.loop i + a.loop i * b.idem i +
      ∑ j, a.arrowAt i j * b.arrowAt j i := rfl

@[simp] theorem arrowAt_mul (a b : ZigzagAlgebra k m) (j i : Fin m) :
    (a * b).arrowAt j i = a.idem j * b.arrowAt j i + a.arrowAt j i * b.idem i := by
  unfold arrowAt
  split <;> simp

@[simp] theorem arrowAt_one (j i : Fin m) : (1 : ZigzagAlgebra k m).arrowAt j i = 0 := by
  simp [arrowAt]

instance : Ring (ZigzagAlgebra k m) where
  __ := (inferInstance : AddCommGroup (ZigzagAlgebra k m))
  left_distrib a b c := by
    ext <;> simp [mul_add, Finset.sum_add_distrib] <;> ring
  right_distrib a b c := by
    ext <;> simp [add_mul, Finset.sum_add_distrib] <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by
    ext i
    · simp [mul_assoc]
    · simp; ring
    · simp only [mul_loop, mul_idem, Pi.mul_apply, arrowAt_mul, add_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      simp only [mul_assoc, mul_comm, mul_left_comm]
      ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

instance : Algebra k (ZigzagAlgebra k m) :=
  Algebra.ofModule
    (fun c a b => by
      ext <;> simp [mul_assoc, Finset.mul_sum, mul_add])
    (fun c a b => by
      ext <;> simp [mul_left_comm, Finset.mul_sum, mul_add])

/-- The idempotent `e_i` of the vertex `i`. -/
def e (i : Fin m) : ZigzagAlgebra k m :=
  ⟨Pi.single i 1, 0, 0⟩

/-- The loop `X_i` at the vertex `i`. -/
def X (i : Fin m) : ZigzagAlgebra k m :=
  ⟨0, 0, Pi.single i 1⟩

/-- The arrow `(j | i)` of a pair of neighbours. -/
def path (p : ZigzagArrow m) : ZigzagAlgebra k m :=
  ⟨0, Pi.single p 1, 0⟩

variable (k m)

/-- The grading of the zigzag algebra: the idempotents span degree `0`, the arrows degree `1`,
the loops degree `2`, and the other degrees are zero.

See more: khovanov-functor-valued-tangles p.69
Convention: the grading is by path length. -/
def grading (n : ℤ) : Submodule k (ZigzagAlgebra k m) where
  carrier := {a | (n ≠ 0 → a.idem = 0) ∧ (n ≠ 1 → a.arrow = 0) ∧ (n ≠ 2 → a.loop = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  add_mem' ha hb :=
    ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2.1 h, hb.2.1 h],
      fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
  smul_mem' c a ha :=
    ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2.1 h], fun h => by simp [ha.2.2 h]⟩

variable {k m}

theorem mem_grading {n : ℤ} {a : ZigzagAlgebra k m} :
    a ∈ grading k m n ↔
      (n ≠ 0 → a.idem = 0) ∧ (n ≠ 1 → a.arrow = 0) ∧ (n ≠ 2 → a.loop = 0) :=
  Iff.rfl

/-- The part of degree `n` of an element. -/
def component (n : ℤ) : ZigzagAlgebra k m →ₗ[k] ZigzagAlgebra k m where
  toFun a := ⟨if n = 0 then a.idem else 0, if n = 1 then a.arrow else 0,
    if n = 2 then a.loop else 0⟩
  map_add' a b := by ext <;> simp <;> split <;> simp
  map_smul' c a := by ext <;> simp <;> split <;> simp

theorem isInternal_grading : DirectSum.IsInternal (grading k m) := by
  refine Soergel.Internal.isInternal_of_proj _ ?_ component ?_ ?_
  · rw [eq_top_iff]
    intro a _
    have ha : a = component 0 a + component 1 a + component 2 a := by
      ext <;> simp [component]
    rw [ha]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mem_iSup_of_mem 0
        ⟨fun h => absurd rfl h, fun _ => by simp [component], fun _ => by simp [component]⟩
    · exact Submodule.mem_iSup_of_mem 1
        ⟨fun _ => by simp [component], fun h => absurd rfl h, fun _ => by simp [component]⟩
    · exact Submodule.mem_iSup_of_mem 2
        ⟨fun _ => by simp [component], fun _ => by simp [component], fun h => absurd rfl h⟩
  · intro n a ha
    refine ZigzagAlgebra.ext ?_ ?_ ?_
    · by_cases h : n = 0 <;> simp [component, h, ha.1]
    · by_cases h : n = 1 <;> simp [component, h, ha.2.1]
    · by_cases h : n = 2 <;> simp [component, h, ha.2.2]
  · intro n n' hne a ha
    refine ZigzagAlgebra.ext ?_ ?_ ?_
    · by_cases h : n = 0
      · simp [component, h, ha.1 (fun h' => hne (h.trans h'.symm))]
      · simp [component, h]
    · by_cases h : n = 1
      · simp [component, h, ha.2.1 (fun h' => hne (h.trans h'.symm))]
      · simp [component, h]
    · by_cases h : n = 2
      · simp [component, h, ha.2.2 (fun h' => hne (h.trans h'.symm))]
      · simp [component, h]

instance : SetLike.GradedMonoid (grading k m) where
  one_mem := ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩
  mul_mem i j a b ha hb := by
    have harrow : ∀ (c : ZigzagAlgebra k m), c.arrow = 0 → ∀ s t, c.arrowAt s t = 0 :=
      fun c hc s t => by simp [arrowAt, hc]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · by_cases hi : i = 0
      · simp [hb.1 (by omega)]
      · simp [ha.1 hi]
    · funext p
      by_cases hi : a.idem = 0
      · by_cases hj : b.idem = 0
        · simp [hi, hj]
        · have hj0 : j = 0 := by_contra fun h' => hj (hb.1 h')
          simp [hi, ha.2.1 (by omega)]
      · have hi0 : i = 0 := by_contra fun h' => hi (ha.1 h')
        simp [ha.2.1 (by omega), hb.2.1 (by omega)]
    · funext x
      by_cases hi : a.idem = 0
      · by_cases hj : b.idem = 0
        · by_cases hai : a.arrow = 0
          · simp [hi, hj, harrow a hai]
          · simp [hi, hj, harrow b (hb.2.1 fun hj1 => hai (ha.2.1 (by omega)))]
        · have hj0 : j = 0 := by_contra fun h' => hj (hb.1 h')
          simp [hi, ha.2.2 (by omega), harrow b (hb.2.1 (by omega))]
      · have hi0 : i = 0 := by_contra fun h' => hi (ha.1 h')
        simp [ha.2.2 (by omega), hb.2.2 (by omega), harrow a (ha.2.1 (by omega))]

noncomputable instance : GradedAlgebra (grading k m) where
  toDecomposition := isInternal_grading.chooseDecomposition

end ZigzagAlgebra
