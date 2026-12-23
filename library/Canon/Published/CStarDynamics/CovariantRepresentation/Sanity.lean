import Canon.Published.CStarDynamics.CovariantRepresentation
import Canon.RepresentationTheory.ProjectiveUnitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for covariant representations of twisted C⋆-dynamical systems

* The unit of the group goes to the identity, the unitaries form a projective representation, for
  the trivial cocycle a homomorphism, and they determine the cocycle.
* A projective unitary representation acts on the algebra of all bounded operators by conjugation,
  and is a covariant representation of the system so obtained.
* The Pauli matrices are a covariant representation of a system of the Klein four-group whose
  cocycle is no coboundary, and of no system with the trivial cocycle or with the trivial action.
* The exchange of the two factors of `ℂ × ℂ` is implemented on the plane by the exchange of the
  coordinates, and by no operator of a one-dimensional space.
-/

namespace Published.CStarDynamics.CovariantRepresentationSanity

open Matrix

noncomputable section

variable {G A H : Type*} [Group G] [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : TwistedSystem G A} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
  {u : G → unitary (H →L[ℂ] H)}

/-! ### First properties -/

/-- The unit of the group goes to the identity operator. -/
theorem map_one (h : IsCovariantRepresentation S π u) : u 1 = 1 := by
  have h1 := h.mul 1 1
  rw [S.cocycle_one_left, Circle.coe_one, one_smul, mul_one] at h1
  have h2 : u 1 * u 1 = u 1 := Subtype.ext h1
  exact mul_eq_left.1 h2

/-- The unitaries form a projective unitary representation of the group. -/
theorem isProjectiveUnitary (h : IsCovariantRepresentation S π u) :
    Representation.IsProjectiveUnitary u := fun g k => ⟨S.cocycle g k, h.mul g k⟩

/-- For the trivial cocycle the unitaries form a homomorphism. -/
theorem map_mul (h : IsCovariantRepresentation S π u) (hS : ∀ g k, S.cocycle g k = 1) (g k : G) :
    u (g * k) = u g * u k :=
  Subtype.ext (by rw [Submonoid.coe_mul, h.mul, hS, Circle.coe_one, one_smul])

/-- The kernel of the representation is invariant under the action. -/
theorem map_action_eq_zero (h : IsCovariantRepresentation S π u) (g : G) {a : A} (ha : π a = 0) :
    π (S.action g a) = 0 := by
  rw [← h.implements, ha, mul_zero, zero_mul]

/-- A nonzero multiple of a unitary operator of a nonzero space determines the factor. -/
theorem eq_of_smul_eq [Nontrivial H] {c d : ℂ} (w : unitary (H →L[ℂ] H))
    (h : c • (w : H →L[ℂ] H) = d • (w : H →L[ℂ] H)) : c = d :=
  smul_left_injective ℂ (Unitary.toUnits w).ne_zero h

/-- On a nonzero space the unitaries determine the cocycle. -/
theorem cocycle_eq [Nontrivial H] {S' : TwistedSystem G A} (h : IsCovariantRepresentation S π u)
    (h' : IsCovariantRepresentation S' π u) : S.cocycle = S'.cocycle :=
  funext fun g => funext fun k =>
    Circle.ext (eq_of_smul_eq (u (g * k)) ((h.mul g k).symm.trans (h'.mul g k)))

/-- In a faithful covariant representation the unitaries determine the action. -/
theorem action_eq {S' : TwistedSystem G A} (hπ : Function.Injective π)
    (h : IsCovariantRepresentation S π u) (h' : IsCovariantRepresentation S' π u) (g : G) (a : A) :
    S.action g a = S'.action g a :=
  hπ ((h.implements g a).symm.trans (h'.implements g a))

/-! ### Systems implemented by a projective unitary representation -/

/-- The unitaries `v g` multiply up to the scalars `σ g k`, and `v 1` is the identity. -/
structure HasMultiplier (v : G → unitary (H →L[ℂ] H)) (σ : G → G → Circle) : Prop where
  map_one : v 1 = 1
  mul : ∀ g k, (v g : H →L[ℂ] H) * v k = (σ g k : ℂ) • (v (g * k) : H →L[ℂ] H)

/-- The system on the algebra of all bounded operators of a nonzero Hilbert space on which a
projective unitary representation acts by conjugation. Its cocycle is the multiplier. -/
def implemented [Nontrivial H] {v : G → unitary (H →L[ℂ] H)} {σ : G → G → Circle}
    (h : HasMultiplier v σ) : TwistedSystem G (H →L[ℂ] H) where
  action :=
    { toFun := fun g => Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (v g)
      map_one' := by rw [h.map_one, _root_.map_one]
      map_mul' := fun g k => by
        rw [← _root_.map_mul]
        ext1 x
        rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, Submonoid.coe_mul, h.mul,
          star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, RCLike.star_def,
          ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul] }
  cocycle := σ
  cocycle_mul_cocycle g k l := by
    refine Circle.ext (eq_of_smul_eq (v (g * k * l)) ?_)
    have h1 := mul_assoc (v g : H →L[ℂ] H) (v k) (v l)
    rw [h.mul, h.mul k l, smul_mul_assoc, h.mul, mul_smul_comm, h.mul, smul_smul, smul_smul,
      ← mul_assoc] at h1
    exact h1
  cocycle_one_right g := by
    refine Circle.ext (eq_of_smul_eq (v g) ?_)
    have h1 := h.mul g 1
    rw [h.map_one, OneMemClass.coe_one, mul_one, mul_one] at h1
    rw [← h1, Circle.coe_one, one_smul]
  cocycle_one_left g := by
    refine Circle.ext (eq_of_smul_eq (v g) ?_)
    have h1 := h.mul 1 g
    rw [h.map_one, OneMemClass.coe_one, one_mul, one_mul] at h1
    rw [← h1, Circle.coe_one, one_smul]

/-- A projective unitary representation is, with the identity representation of the algebra of all
bounded operators, a covariant representation of the system that it implements. -/
theorem isCovariantRepresentation_implemented [Nontrivial H] {v : G → unitary (H →L[ℂ] H)}
    {σ : G → G → Circle} (h : HasMultiplier v σ) :
    IsCovariantRepresentation (implemented h) (StarAlgHom.id ℂ (H →L[ℂ] H)) v :=
  ⟨fun _ _ => rfl, h.mul⟩

/-! ### The Pauli matrices -/

/-- The algebra of all operators of the plane `ℂ²`. -/
abbrev Op : Type := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

/-- The matrices `1`, `X`, `Z` and `XZ`, indexed by the Klein four-group of pairs of signs. -/
def pauli (g : ℤˣ × ℤˣ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if g.1 = 1 then 1 else !![0, 1; 1, 0]) * (if g.2 = 1 then 1 else !![1, 0; 0, -1])

/-- The matrices are unitary. -/
theorem pauli_mem (g : ℤˣ × ℤˣ) : pauli g ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  refine mul_mem ?_ ?_ <;> split_ifs <;>
    first
    | exact one_mem _
    | (rw [Unitary.mem_iff]; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply])

/-- The matrices as unitary operators of the plane `ℂ²`. -/
def pauliOp (g : ℤˣ × ℤˣ) : unitary Op :=
  ⟨toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauli g),
    Unitary.map_mem (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (pauli_mem g)⟩

/-- The sign `-1` that appears when a factor `Z` of the first matrix passes a factor `X` of the
second. -/
def pauliSign (g k : ℤˣ × ℤˣ) : Circle :=
  if g.2 = -1 ∧ k.1 = -1 then -1 else 1

/-- The matrices multiply up to the sign. -/
theorem pauli_mul (g k : ℤˣ × ℤˣ) :
    pauli g * pauli k = (pauliSign g k : ℂ) • pauli (g * k) := by
  obtain ⟨a, b⟩ := g
  obtain ⟨c, d⟩ := k
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
    simp [pauli, pauliSign, show (-1 : ℤˣ) ≠ 1 by decide] <;> ext i j <;> fin_cases i <;>
    fin_cases j <;> simp

/-- The operators multiply up to the sign. -/
theorem hasMultiplier_pauliOp : HasMultiplier pauliOp pauliSign where
  map_one := Subtype.ext (by simp [pauliOp, pauli])
  mul g k := by
    change toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauli g) * toEuclideanCLM (𝕜 := ℂ) (pauli k) =
      (pauliSign g k : ℂ) • toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauli (g * k))
    rw [← _root_.map_mul, pauli_mul, map_smul]

/-- The Pauli matrices are a covariant representation of the system that they implement on the
algebra of all operators of `ℂ²`. -/
theorem isCovariantRepresentation_pauliOp :
    IsCovariantRepresentation (implemented hasMultiplier_pauliOp) (StarAlgHom.id ℂ _) pauliOp :=
  isCovariantRepresentation_implemented hasMultiplier_pauliOp

/-- The cocycle of this system is no coboundary: no phases turn the Pauli matrices into a
representation of the Klein four-group. -/
theorem not_coboundary_pauliSign :
    ¬ ∃ b : ℤˣ × ℤˣ → Circle, ∀ g k, pauliSign g k = b g * b k / b (g * k) := by
  rintro ⟨b, hb⟩
  have h1 : pauliSign (-1, 1) (1, -1) = pauliSign (1, -1) (-1, 1) := by
    rw [hb, hb, mul_comm (b (1, -1)), mul_comm (1, -1)]
  have h2 : pauliSign (-1, 1) (1, -1) = 1 := if_neg (by decide)
  have h3 : pauliSign (1, -1) (-1, 1) = -1 := if_pos (by decide)
  exact Circle.neg_ne_self 1 (h3.symm.trans (h1.symm.trans h2))

/-- The Pauli matrices are not a covariant representation of any system with the trivial
cocycle. -/
theorem not_isCovariantRepresentation_of_cocycle_eq_one {S : TwistedSystem (ℤˣ × ℤˣ) A}
    {π : A →⋆ₐ[ℂ] Op} (hS : ∀ g k, S.cocycle g k = 1) :
    ¬ IsCovariantRepresentation S π pauliOp := by
  intro h
  have h1 := eq_of_smul_eq (pauliOp _)
    ((h.mul (1, -1) (-1, 1)).symm.trans (hasMultiplier_pauliOp.mul (1, -1) (-1, 1)))
  rw [hS, show pauliSign (1, -1) (-1, 1) = -1 from if_pos (by decide)] at h1
  exact Circle.neg_ne_self 1 (Circle.ext h1).symm

/-- The Pauli matrices do not implement the trivial action on the algebra of all operators of
`ℂ²`. -/
theorem not_isCovariantRepresentation_of_action_eq_one {S : TwistedSystem (ℤˣ × ℤˣ) Op}
    (hS : S.action = 1) : ¬ IsCovariantRepresentation S (StarAlgHom.id ℂ _) pauliOp := by
  intro h
  have h1 := h.implements (1, -1) (pauliOp (-1, 1))
  rw [hS, MonoidHom.one_apply, StarAlgEquiv.one_apply] at h1
  have h2 : (pauliOp (1, -1) : Op) * pauliOp (-1, 1) = pauliOp (-1, 1) * pauliOp (1, -1) := by
    have h3 := congrArg (fun x : Op => x * pauliOp (1, -1)) h1
    simpa [mul_assoc] using h3
  rw [hasMultiplier_pauliOp.mul, hasMultiplier_pauliOp.mul, mul_comm (-1, 1)] at h2
  have h4 := eq_of_smul_eq (pauliOp _) h2
  rw [show pauliSign (1, -1) (-1, 1) = -1 from if_pos (by decide),
    show pauliSign (-1, 1) (1, -1) = 1 from if_neg (by decide)] at h4
  exact Circle.neg_ne_self 1 (Circle.ext h4)

/-! ### An exchange of two points -/

/-- No covariant representation on a one-dimensional space has an action that exchanges the two
factors of `ℂ × ℂ`: the operators of such a space commute. -/
theorem not_isCovariantRepresentation_swap {S : TwistedSystem ℤˣ (ℂ × ℂ)}
    (hS : ∀ a, S.action (-1) a = a.swap) (π : ℂ × ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ))
    (u : ℤˣ → unitary (ℂ →L[ℂ] ℂ)) : ¬ IsCovariantRepresentation S π u := by
  intro h
  have hc : ∀ x y : ℂ →L[ℂ] ℂ, x * y = y * x := fun x y => by
    ext
    change x (y 1) = y (x 1)
    rw [← mul_one (y 1), ← mul_one (x 1), ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm]
  have h1 : π (1, 0) = π (0, 1) := by
    have h2 := h.implements (-1) (1, 0)
    rw [hS, hc (u (-1) : ℂ →L[ℂ] ℂ), mul_assoc, Unitary.mul_star_self_of_mem (u (-1)).2,
      mul_one] at h2
    exact h2
  have h3 : π (1, 0) * π (0, 1) = 0 := by
    rw [← _root_.map_mul, Prod.mk_mul_mk, mul_zero, zero_mul, Prod.mk_zero_zero, map_zero]
  have h4 : π (1, 0) * π (1, 0) = π (1, 0) := by
    rw [← _root_.map_mul, Prod.mk_mul_mk, mul_zero, mul_one]
  have h5 : π (1, 0) = 0 := by
    rw [← h4]
    nth_rewrite 2 [h1]
    exact h3
  have h6 : π (1, 0) + π (0, 1) = 1 := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk_one_one, _root_.map_one]
  rw [← h1, h5, add_zero] at h6
  exact zero_ne_one h6

/-- The exchange of the two factors of `ℂ × ℂ`. -/
def swapAut : (ℂ × ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

/-- The system of the group of order two that exchanges the two factors of `ℂ × ℂ`. -/
def swapSystem : TwistedSystem ℤˣ (ℂ × ℂ) where
  action :=
    { toFun := fun g => if g = 1 then 1 else swapAut
      map_one' := if_pos rfl
      map_mul' := fun g k => by
        have h : swapAut * swapAut = 1 := rfl
        rcases Int.units_eq_one_or g with rfl | rfl <;>
          rcases Int.units_eq_one_or k with rfl | rfl <;>
          simp [show (-1 : ℤˣ) ≠ 1 by decide, h] }
  cocycle _ _ := 1
  cocycle_mul_cocycle _ _ _ := rfl
  cocycle_one_right _ := rfl
  cocycle_one_left _ := rfl

/-- The pairs of numbers as diagonal operators of the plane `ℂ²`. -/
def diagonalRep : ℂ × ℂ →⋆ₐ[ℂ] Op :=
  ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) : _ ≃⋆ₐ[ℂ] _) : _ →⋆ₐ[ℂ] _).comp
    { toFun := fun a => !![a.1, 0; 0, a.2]
      map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun _ _ => by simp
      map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_add' := fun _ _ => by simp
      commutes' := fun _ => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
      map_star' := fun _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply] }

/-- The identity and the exchange of the two coordinates of the plane. -/
def exchangeOp (g : ℤˣ) : unitary Op :=
  ⟨toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (if g = 1 then 1 else !![0, 1; 1, 0]), by
    refine Unitary.map_mem (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
    split_ifs
    · exact one_mem _
    · rw [Unitary.mem_iff]
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩

/-- On the plane the exchange of the two factors of `ℂ × ℂ` is implemented by the exchange of the
two coordinates. -/
theorem isCovariantRepresentation_swap :
    IsCovariantRepresentation swapSystem diagonalRep exchangeOp where
  implements g a := by
    change toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ * toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ *
      star (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _) = toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _
    rw [← map_star, ← _root_.map_mul, ← _root_.map_mul]
    congr 1
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp [swapSystem]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [swapSystem, swapAut, show (-1 : ℤˣ) ≠ 1 by decide, Matrix.star_apply,
          Matrix.mul_apply, Fin.sum_univ_two]
  mul g k := by
    change toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ * toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ =
      ((1 : Circle) : ℂ) • toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _
    rw [← _root_.map_mul, Circle.coe_one, one_smul]
    congr 1
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or k with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [show (-1 : ℤˣ) ≠ 1 by decide]

end

end Published.CStarDynamics.CovariantRepresentationSanity
