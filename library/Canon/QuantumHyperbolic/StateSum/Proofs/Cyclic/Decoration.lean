/-
Cocycles with a vector at each vertex, and the roots they give on the edges.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Basic
import Canon.Lemmas.SpineCalculus.Dilogarithm.Roots
import Canon.Lemmas.SpineCalculus.MoveVec
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Decorations of complexes of tetrahedra

A decoration of a complex of tetrahedra is a cocycle with values in `PSL(2, ℂ)` on the oriented
edges and a vector of the plane at each vertex. It gives each edge the squared determinant of the
vector at one end and the vector at the other end carried along the edge, which depends neither on
the end nor on lifts. The principal `2N`-th roots of these numbers are roots in the sense of the
cyclic state sum: the vectors of a tetrahedron, carried to one vertex, satisfy the Plücker
relation.

A lift of a decoration is a vector at each vertex, the determinants of two adjacent ones squaring
to the squared bracket of their edge.  It exists for a trivial cocycle, and gives the roots of the
tetrahedra their signs, so that the state sum is determined up to an `N`-th root of unity.

## Main definitions

* `SpineCalculus.TetComplex.Decoration`: a cocycle and vectors.
* `SpineCalculus.TetComplex.Decoration.sqBracket`, `edgeRoot`: the numbers on the edges.
* `SpineCalculus.TetComplex.Decoration.decoratedSum`: the cyclic state sum of a decoration.
* `SpineCalculus.TetComplex.Decoration.IsLift`, `liftedSum`: lifts and their cyclic state sums.

## Main results

* `SpineCalculus.TetComplex.Decoration.exists_cornerVectors`: four vectors for a tetrahedron.
* `SpineCalculus.TetComplex.Decoration.isRootSystem_edgeRoot`: the roots form a root system.
-/

noncomputable section

open QuantumHyperbolic
open scoped Classical

namespace SpineCalculus

namespace TetComplex

open Dilogarithm

variable (K : TetComplex)

/-- A cocycle with values in `PSL(2, ℂ)`, each edge read from either end, and a vector at each
vertex. -/
structure Decoration where
  /-- The value of an edge seen from an end. -/
  value : K.Edge → K.Vertex → PSL2
  /-- The two ends see inverse values. -/
  value_inv : ∀ e u v, K.ends e = s(u, v) → value e v = (value e u)⁻¹
  /-- The values multiply along the triangles. -/
  value_mul : ∀ t a b c, a ≠ b → b ≠ c → a ≠ c →
    value (K.edge t a c) (K.vertex t a) =
      value (K.edge t a b) (K.vertex t a) * value (K.edge t b c) (K.vertex t b)
  /-- The vector at a vertex. -/
  point : K.Vertex → Fin 2 → ℂ

namespace Decoration

variable {K} (D : K.Decoration)

/-- The squared bracket of an edge: the squared determinant of the vector at one end and the
vector at the other end carried along the edge. -/
def sqBracket (e : K.Edge) : ℂ :=
  det2 (D.point (K.ends e).out.1)
    (moveVec (D.value e (K.ends e).out.1) (D.point (K.ends e).out.2)) ^ 2

/-- The squared bracket read from either end. -/
theorem sqBracket_eq {e : K.Edge} {u v : K.Vertex} (h : K.ends e = s(u, v)) :
    D.sqBracket e = det2 (D.point u) (moveVec (D.value e u) (D.point v)) ^ 2 := by
  have h' : s((K.ends e).out.1, (K.ends e).out.2) = s(u, v) := (Quot.out_eq _).trans h
  unfold sqBracket
  rcases Sym2.eq_iff.1 h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, D.value_inv e u v h, sq_det2_moveVec_inv]

/-- All squared brackets are non-zero. -/
def IsFull : Prop := ∀ e, D.sqBracket e ≠ 0

/-- The vector of the corner `b` carried to the corner `a` of a tetrahedron. -/
def carriedPoint (t : K.Tet) (a b : Fin 4) : Fin 2 → ℂ :=
  if a = b then D.point (K.vertex t a)
  else moveVec (D.value (K.edge t a b) (K.vertex t a)) (D.point (K.vertex t b))

/-- The vectors carried to a corner have as squared determinants the squared brackets. -/
theorem sq_det2_carriedPoint (t : K.Tet) (a : Fin 4) {b c : Fin 4} (hbc : b ≠ c) :
    det2 (D.carriedPoint t a b) (D.carriedPoint t a c) ^ 2 = D.sqBracket (K.edge t b c) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [carriedPoint, carriedPoint, if_pos rfl, if_neg hbc, D.sqBracket_eq (K.ends_edge t a c hbc)]
  rcases eq_or_ne a c with rfl | hac
  · rw [carriedPoint, carriedPoint, if_pos rfl, if_neg hab, det2_comm, neg_sq,
      ← D.sqBracket_eq (K.ends_edge t a b hab), ← K.edge_symm t b a]
  rw [carriedPoint, carriedPoint, if_neg hab, if_neg hac, D.value_mul t a b c hab hbc hac,
    sq_det2_moveVec_mul, det2_moveVec, D.sqBracket_eq (K.ends_edge t b c hbc)]

/-- A tetrahedron has four vectors with the squared brackets as squared determinants. -/
theorem exists_cornerVectors (t : K.Tet) :
    ∃ V : Fin 4 → Fin 2 → ℂ, ∀ b c, b ≠ c → det2 (V b) (V c) ^ 2 = D.sqBracket (K.edge t b c) :=
  ⟨D.carriedPoint t 0, fun _ _ h => D.sq_det2_carriedPoint t 0 h⟩

/-- The principal `2N`-th root of the squared bracket of an edge. -/
def edgeRoot (N : ℕ) (e : K.Edge) : ℂ := D.sqBracket e ^ ((1 : ℂ) / (2 * N))

variable {D} {N : ℕ}

/-- The root is a root. -/
theorem edgeRoot_pow [NeZero N] (e : K.Edge) : D.edgeRoot N e ^ (2 * N) = D.sqBracket e := by
  rw [edgeRoot, ← Complex.cpow_nat_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_one_div_cancel (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N))),
    Complex.cpow_one]

/-- The roots of a full decoration form a root system. -/
theorem isRootSystem_edgeRoot [NeZero N] (hD : D.IsFull) :
    K.IsRootSystem N (D.edgeRoot N) := by
  have h0 : ∀ e, D.edgeRoot N e ≠ 0 := fun e h => hD e (by
    rw [← edgeRoot_pow (N := N) e, h, zero_pow (mul_ne_zero two_ne_zero (NeZero.ne N))])
  refine ⟨h0, fun t τ => ?_⟩
  obtain ⟨V, hV⟩ := D.exists_cornerVectors t
  have key : ∀ a b, a ≠ b → ∃ s : ℂ, s ^ 2 = 1 ∧
      D.edgeRoot N (K.edge t (τ a) (τ b)) ^ N = s * det2 (V (τ a)) (V (τ b)) := fun a b hab => by
    have hne := τ.injective.ne hab
    have hd : det2 (V (τ a)) (V (τ b)) ≠ 0 := fun h =>
      hD (K.edge t (τ a) (τ b)) (by rw [← hV _ _ hne, h, zero_pow two_ne_zero])
    refine ⟨D.edgeRoot N (K.edge t (τ a) (τ b)) ^ N / det2 (V (τ a)) (V (τ b)), ?_,
      (div_mul_cancel₀ _ hd).symm⟩
    rw [div_pow, ← pow_mul, mul_comm N 2, edgeRoot_pow, ← hV _ _ hne,
      div_self (pow_ne_zero _ hd)]
  obtain ⟨s₀₁, hs₀₁, e₀₁⟩ := key 0 1 (by decide)
  obtain ⟨s₂₃, hs₂₃, e₂₃⟩ := key 2 3 (by decide)
  obtain ⟨s₁₂, hs₁₂, e₁₂⟩ := key 1 2 (by decide)
  obtain ⟨s₀₃, hs₀₃, e₀₃⟩ := key 0 3 (by decide)
  obtain ⟨s₀₂, hs₀₂, e₀₂⟩ := key 0 2 (by decide)
  obtain ⟨s₁₃, hs₁₃, e₁₃⟩ := key 1 3 (by decide)
  refine ⟨s₀₁ * s₂₃ * (s₁₂ * s₀₃), -(s₀₁ * s₂₃ * (s₀₂ * s₁₃)), by
    simp only [mul_pow, hs₀₁, hs₂₃, hs₁₂, hs₀₃, one_mul], by
    simp only [neg_sq, mul_pow, hs₀₁, hs₂₃, hs₀₂, hs₁₃, one_mul], ?_⟩
  simp only [mul_pow, e₀₁, e₂₃, e₁₂, e₀₃, e₀₂, e₁₃]
  linear_combination (s₀₁ * s₂₃) * det2_plucker (V (τ 0)) (V (τ 1)) (V (τ 2)) (V (τ 3)) +
    (s₀₁ * s₂₃ * det2 (V (τ 1)) (V (τ 2)) * det2 (V (τ 0)) (V (τ 3))) *
      (s₁₂ ^ 2 * hs₀₃ + hs₁₂) -
    (s₀₁ * s₂₃ * det2 (V (τ 0)) (V (τ 2)) * det2 (V (τ 1)) (V (τ 3))) *
      (s₀₂ ^ 2 * hs₁₃ + hs₀₂)

/-- The cyclic state sum of a decoration. -/
def decoratedSum (D : K.Decoration) (N : ℕ) [NeZero N] (ℓ : K.Tet → Equiv.Perm (Fin 4))
    (c : K.Tet → Fin 4 → Fin 4 → ZMod N) : ℂ :=
  K.cyclicSum N ℓ (D.edgeRoot N) (K.tetRoots N ℓ (D.edgeRoot N)) c

/-- A lift: a vector at each vertex, the determinants along the edges squaring to the squared
brackets. -/
def IsLift (D : K.Decoration) (V : K.Vertex → Fin 2 → ℂ) : Prop :=
  ∀ t a b, a ≠ b → det2 (V (K.vertex t a)) (V (K.vertex t b)) ^ 2 = D.sqBracket (K.edge t a b)

/-- The roots of the listed tetrahedra given by vectors at the vertices, the last one positive. -/
def liftRoots (N : ℕ) (ℓ : K.Tet → Equiv.Perm (Fin 4)) (V : K.Vertex → Fin 2 → ℂ) (t : K.Tet) :
    Fin 3 → ℂ :=
  -quadRoot N fun p => V (K.vertex t (ℓ t p))

/-- The cyclic state sum of a lift. -/
def liftedSum (D : K.Decoration) (N : ℕ) [NeZero N] (ℓ : K.Tet → Equiv.Perm (Fin 4))
    (V : K.Vertex → Fin 2 → ℂ) (c : K.Tet → Fin 4 → Fin 4 → ZMod N) : ℂ :=
  K.cyclicSum N ℓ (D.edgeRoot N) (liftRoots N ℓ V) c

/-- The vectors of a lift at the ends of an edge. -/
theorem IsLift.sq_det2_ends {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V) {e : K.Edge}
    {u v : K.Vertex} (h : K.ends e = s(u, v)) : det2 (V u) (V v) ^ 2 = D.sqBracket e := by
  obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
  rw [K.ends_edge t a b hab] at h
  rw [← hV t a b hab]
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, det2_comm, neg_sq]

/-- The determinants of a lift square to the powers of the squared roots. -/
theorem IsLift.edgeRoot_sq {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V) (t : K.Tet) {a b : Fin 4}
    (hab : a ≠ b) :
    Dilogarithm.edgeRoot N (det2 (V (K.vertex t a)) (V (K.vertex t b))) ^ 2 =
      D.edgeRoot N (K.edge t a b) ^ 2 := by
  rw [Dilogarithm.edgeRoot_sq, hV t a b hab, edgeRoot]

/-- Adjacent vectors of a lift of a full decoration are independent. -/
theorem IsLift.det2_ne_zero {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V) (hD : D.IsFull)
    (t : K.Tet) {a b : Fin 4} (hab : a ≠ b) :
    det2 (V (K.vertex t a)) (V (K.vertex t b)) ≠ 0 := fun h =>
  hD (K.edge t a b) (by rw [← hV t a b hab, h, zero_pow two_ne_zero])

/-- The roots of a lifted tetrahedron of a full decoration are non-zero, their powers of sum
zero. -/
theorem IsLift.liftRoots_spec (hN : Odd N) {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V)
    (hD : D.IsFull) (ℓ : K.Tet → Equiv.Perm (Fin 4)) (t : K.Tet) :
    liftRoots N ℓ V t 0 ^ N + liftRoots N ℓ V t 1 ^ N + liftRoots N ℓ V t 2 ^ N = 0 ∧
      ∀ i, liftRoots N ℓ V t i ≠ 0 := by
  refine ⟨?_, fun i => neg_ne_zero.2 (quadRoot_ne_zero hN (fun a b hab =>
    hV.det2_ne_zero hD t ((ℓ t).injective.ne hab)) i)⟩
  simp only [liftRoots, Pi.neg_apply, hN.neg_pow]
  linear_combination -quadRoot_pow_sum hN fun p => V (K.vertex t (ℓ t p))

/-- The roots of four vectors whose brackets have roots with the squares of `a` have the squares of
the products of `a` on opposite pairs, and powers of sum zero. -/
theorem neg_quadRoot_spec (hN : Odd N) (x : Fin 4 → Fin 2 → ℂ) {a : Fin 4 → Fin 4 → ℂ}
    (h : ∀ p q, p < q → Dilogarithm.edgeRoot N (det2 (x p) (x q)) ^ 2 = a p q ^ 2) :
    (-quadRoot N x) 0 ^ N + (-quadRoot N x) 1 ^ N + (-quadRoot N x) 2 ^ N = 0 ∧
      ∀ i, (-quadRoot N x) i ^ 2 = ![a 0 1 * a 2 3, a 1 2 * a 0 3, a 0 2 * a 1 3] i ^ 2 := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [Pi.neg_apply, hN.neg_pow]
    linear_combination -quadRoot_pow_sum hN x
  · fin_cases i <;>
      simp [quadRoot, mul_pow, h 0 1 (by decide), h 2 3 (by decide), h 1 2 (by decide),
        h 0 3 (by decide), h 0 2 (by decide), h 1 3 (by decide)]

/-- The squared roots of a lifted tetrahedron are the products on opposite edges. -/
theorem IsLift.liftRoots_sq (hN : Odd N) {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V)
    (ℓ : K.Tet → Equiv.Perm (Fin 4)) (t : K.Tet) (i : Fin 3) :
    liftRoots N ℓ V t i ^ 2 =
      ![D.edgeRoot N (K.listEdge ℓ t 0 1) * D.edgeRoot N (K.listEdge ℓ t 2 3),
        D.edgeRoot N (K.listEdge ℓ t 1 2) * D.edgeRoot N (K.listEdge ℓ t 0 3),
        D.edgeRoot N (K.listEdge ℓ t 0 2) * D.edgeRoot N (K.listEdge ℓ t 1 3)] i ^ 2 :=
  (neg_quadRoot_spec hN _ (a := fun p q => D.edgeRoot N (K.listEdge ℓ t p q))
    fun _ _ hpq => hV.edgeRoot_sq (N := N) t ((ℓ t).injective.ne hpq.ne)).2 i

/-- The squared roots of a lifted tetrahedron are those of the signed roots. -/
theorem IsLift.liftRoots_sq_tetRoots (hN : Odd N) {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V)
    (ℓ : K.Tet → Equiv.Perm (Fin 4)) (t : K.Tet) (i : Fin 3) :
    liftRoots N ℓ V t i ^ 2 = K.tetRoots N ℓ (D.edgeRoot N) t i ^ 2 := by
  rw [hV.liftRoots_sq hN, tetRoots, signedTriple_sq]

/-- When every edge has one lower end in the listings, the roots of a lifted tetrahedron are made
from numbers on the edges with the squares of their roots. -/
theorem IsLift.exists_edgeNumbers (hN : Odd N) {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V)
    (hD : D.IsFull) (ℓ : K.Tet → Equiv.Perm (Fin 4))
    (hlow : ∀ t t' p q p' q', p < q → p' < q' → K.listEdge ℓ t p q = K.listEdge ℓ t' p' q' →
      K.vertex t (ℓ t p) = K.vertex t' (ℓ t' p')) :
    ∃ g : K.Edge → ℂ, (∀ e, g e ≠ 0) ∧ (∀ e, g e ^ 2 = D.edgeRoot N e ^ 2) ∧
      ∀ t, liftRoots N ℓ V t = ![-(g (K.listEdge ℓ t 0 1) * g (K.listEdge ℓ t 2 3)),
        -(g (K.listEdge ℓ t 1 2) * g (K.listEdge ℓ t 0 3)),
        g (K.listEdge ℓ t 0 2) * g (K.listEdge ℓ t 1 3)] := by
  have hex : ∀ e, ∃ x : ℂ, x ≠ 0 ∧ x ^ 2 = D.edgeRoot N e ^ 2 ∧ ∀ t p q, p < q →
      K.listEdge ℓ t p q = e →
        Dilogarithm.edgeRoot N (det2 (V (K.vertex t (ℓ t p))) (V (K.vertex t (ℓ t q)))) = x := by
    intro e
    obtain ⟨t₀, p₀, q₀, h₀, rfl⟩ : ∃ t p q, p < q ∧ K.listEdge ℓ t p q = e := by
      obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
      obtain ⟨p, rfl⟩ := (ℓ t).surjective a
      obtain ⟨q, rfl⟩ := (ℓ t).surjective b
      rcases lt_or_gt_of_ne (ne_of_apply_ne (ℓ t) hab) with h | h
      · exact ⟨t, p, q, h, rfl⟩
      · exact ⟨t, q, p, h, K.edge_symm _ _ _⟩
    refine ⟨_, edgeRoot_ne_zero hN (hV.det2_ne_zero hD t₀ ((ℓ t₀).injective.ne h₀.ne)),
      hV.edgeRoot_sq t₀ ((ℓ t₀).injective.ne h₀.ne), fun t p q h he => ?_⟩
    have hends := congrArg K.ends he
    rw [listEdge, listEdge, K.ends_edge _ _ _ ((ℓ t).injective.ne h.ne),
      K.ends_edge _ _ _ ((ℓ t₀).injective.ne h₀.ne), hlow t t₀ p q p₀ q₀ h h₀ he] at hends
    rw [hlow t t₀ p q p₀ q₀ h h₀ he, Sym2.congr_right.1 hends]
  choose g hg0 hgsq hg using hex
  refine ⟨g, hg0, hgsq, fun t => funext fun i => ?_⟩
  have h := fun p q (hpq : p < q) => hg (K.listEdge ℓ t p q) t p q hpq rfl
  fin_cases i <;>
    simp [liftRoots, quadRoot, h 0 1 (by decide), h 2 3 (by decide), h 1 2 (by decide),
      h 0 3 (by decide), h 0 2 (by decide), h 1 3 (by decide)]

end Decoration

end TetComplex

end SpineCalculus

end
