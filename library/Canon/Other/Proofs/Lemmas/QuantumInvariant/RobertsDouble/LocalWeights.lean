import Canon.Other.Proofs.Lemmas.QuantumInvariant.TetrahedralSymmetry
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum

/-!
# The two sides of the stellar identities

Local sums of the `SO(3)` state sum over even colours: a tetrahedron with a new vertex in it, two
tetrahedra with a new vertex on their common triangle, and tetrahedra round an edge with a new
vertex on it. A tetrahedron is listed by the colours of its edges `01, 02, 12, 23, 13, 03`, and the
indicator of admissibility is carried by the reciprocal weight of a triangle.

## Main definitions

* `Canon.RobertsDouble.Colour`, `Canon.RobertsDouble.triangleInv`;
* `Canon.RobertsDouble.coneSum`, `Canon.RobertsDouble.faceSum`, `Canon.RobertsDouble.edgeSum`.
-/

namespace Canon.RobertsDouble

open Finset

/-- The even colours at level `r`. -/
abbrev Colour (r : ℕ) : Type := {i : ℕ // i ∈ (Iic (r - 2)).filter Even}

open Classical in
/-- The reciprocal trihedral coefficient, `0` off the admissible triples. -/
noncomputable def triangleInv (r : ℕ) (q : ℂˣ) (i j k : ℕ) : ℂ :=
  if IsAdmissibleTriple r i j k then (thetaCoefficient q i j k)⁻¹ else 0

variable {r : ℕ} (q : ℂˣ)

/-- The tetrahedral coefficient with the colour of each edge read from a symmetric table. -/
noncomputable def tetrahedronValue (e : Fin 4 → Fin 4 → ℕ) : ℂ :=
  tetrahedralCoefficient q (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3)

/-- The colours with the vertex `i` replaced by an apex, joined to `v` in the colour `x v`. -/
def coneTable (e : Fin 4 → Fin 4 → ℕ) (x : Fin 4 → ℕ) (i a b : Fin 4) : ℕ :=
  if a = i then x b else if b = i then x a else e a b

variable (r) in
/-- A new vertex in a tetrahedron: the sum over the colours of its four edges. -/
noncomputable def coneSum (e : Fin 4 → Fin 4 → ℕ) : ℂ :=
  ∑ x : Fin 4 → Colour r, (∏ v, colorWeight q (x v).1) *
    (∏ a, ∏ b ∈ univ.filter (a < ·), triangleInv r q (e a b) (x a).1 (x b).1) *
      ∏ i, tetrahedronValue q (coneTable e (fun v => (x v).1) i)

variable (r) in
/-- A new vertex on a triangle with edges `c` between two tetrahedra with apex colours `x`: the
sum over the colours `y` of its edges to the corners and `z` of those to the apices. -/
noncomputable def faceSum (c : Fin 3 → Fin 3 → ℕ) (x : Bool → Fin 3 → ℕ) : ℂ :=
  ∑ y : Fin 3 → Colour r, ∑ z : Bool → Colour r,
    (∏ v, colorWeight q (y v).1) * (∏ s, colorWeight q (z s).1) *
      (∏ u, ∏ v ∈ univ.filter (u < ·), triangleInv r q (c u v) (y u).1 (y v).1) *
      (∏ s, ∏ v, triangleInv r q (x s v) (y v).1 (z s).1) *
      ∏ s, ∏ u, ∏ v ∈ univ.filter (u < ·),
        tetrahedralCoefficient q (c u v) (y u).1 (y v).1 (z s).1 (x s v) (x s u)

variable (r) in
/-- Tetrahedra round an edge `ab`, the apices joined to `a` and `b` in the colours `A k`, `B k`
and to the next one in the colour `z k`: the sum over the colour of the edge. -/
noncomputable def ringSum {N : ℕ} [NeZero N] (A B z : Fin N → ℕ) : ℂ :=
  ∑ c : Colour r, colorWeight q c.1 * ∏ k, triangleInv r q c.1 (A k) (B k) *
    tetrahedralCoefficient q c.1 (A k) (B k) (z k) (B (k + 1)) (A (k + 1))

variable (r) in
/-- A new vertex on that edge: the sum over the colours `u`, `v` of the halves and `m` of the
edges to the apices. -/
noncomputable def edgeSum {N : ℕ} [NeZero N] (A B z : Fin N → ℕ) : ℂ :=
  ∑ u : Colour r, ∑ v : Colour r, ∑ m : Fin N → Colour r,
    colorWeight q u.1 * colorWeight q v.1 * (∏ k, colorWeight q (m k).1) *
      ∏ k, triangleInv r q u.1 (A k) (m k).1 * triangleInv r q v.1 (B k) (m k).1 *
        triangleInv r q (m k).1 (m (k + 1)).1 (z k) *
        tetrahedralCoefficient q u.1 (A k) (m k).1 (z k) (m (k + 1)).1 (A (k + 1)) *
        tetrahedralCoefficient q v.1 (B k) (m k).1 (z k) (m (k + 1)).1 (B (k + 1))

open Classical in
/-- The reciprocal trihedral coefficient is symmetric. -/
theorem triangleInv_perm (g : Fin 3 → ℕ) (π : Equiv.Perm (Fin 3)) :
    triangleInv r q (g (π 0)) (g (π 1)) (g (π 2)) = triangleInv r q (g 0) (g 1) (g 2) := by
  have h : IsAdmissibleTriple r (g (π 0)) (g (π 1)) (g (π 2)) ↔
      IsAdmissibleTriple r (g 0) (g 1) (g 2) := by
    have e₁ := π.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    have e₂ := π.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    have e₃ := π.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    revert e₁ e₂ e₃
    generalize π 0 = a, π 1 = b, π 2 = c
    simp only [IsAdmissibleTriple, Nat.even_iff]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> omega
  simp only [triangleInv, h, thetaCoefficient_comp_perm]

/-- The reciprocal trihedral coefficient with two colours exchanged. -/
theorem triangleInv_swap {q : ℂˣ} (i j k : ℕ) : triangleInv r q i j k = triangleInv r q j i k := by
  simpa [Equiv.swap_apply_def] using (triangleInv_perm q ![i, j, k] (Equiv.swap 0 1)).symm

/-- The reciprocal trihedral coefficient in the rotated order. -/
theorem triangleInv_rotate {q : ℂˣ} (i j k : ℕ) :
    triangleInv r q i j k = triangleInv r q j k i := by
  simpa [finRotate_apply] using (triangleInv_perm q ![i, j, k] (finRotate 3)).symm

/-- A triangle with a weight other than `0` is admissible. -/
theorem isAdmissibleTriple_of_triangleInv_ne_zero {q : ℂˣ} {i j k : ℕ}
    (h : triangleInv r q i j k ≠ 0) : IsAdmissibleTriple r i j k := by
  by_contra hn
  exact h (if_neg hn)

end Canon.RobertsDouble
