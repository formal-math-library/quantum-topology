/-
The cyclic state sum of a coherently oriented complex of tetrahedra.
-/
import Canon.RelativeModular.Spherical.StateSum.Proofs.RankedSum
import Canon.Lemmas.SpineCalculus.Dilogarithm.ChargeGauge

/-!
# The cyclic state sum of a complex of tetrahedra

The quantum hyperbolic state sum needs less than a D-triangulation: a complex of positively listed
tetrahedra (`SpineCalculus.TetComplex`), an order of the vertices of every tetrahedron that agrees
on glued sides, a non-zero number on every edge whose products on opposite edges are, up to signs,
`N`-th roots of three numbers with sum zero, and charges modulo `N`. The scalars of the charges are
collected on the edges, so that only the residues of the charges enter.  The three roots of each
tetrahedron are a separate argument: they are the products on opposite edges with any signs for
which their powers have sum zero.

## Main definitions

* `SpineCalculus.TetComplex.IsListing`: orders of the vertices agreeing on glued sides.
* `SpineCalculus.TetComplex.edgeTotal`, `IsChargeMod`: charges modulo `N`.
* `SpineCalculus.TetComplex.IsRootSystem`: roots on the edges.
* `SpineCalculus.TetComplex.tetRoots`: signed roots of the tetrahedra made from those on the edges.
* `SpineCalculus.TetComplex.cyclicContraction`, `cyclicSum`: the contraction and the normalised
  state sum.

## Main results

* `SpineCalculus.TetComplex.isListing_rankOrder`: an order of the vertices gives a listing.
-/

noncomputable section

open Finset QuantumHyperbolic
open scoped Classical

namespace SpineCalculus

namespace Dilogarithm

variable (N : ℕ)

/-- The numbers `a, ± b, ± c` with the signs for which their `N`-th powers have sum zero. -/
def signedTriple (a b c : ℂ) : Fin 3 → ℂ :=
  if a ^ N + b ^ N + c ^ N = 0 then ![a, b, c]
  else if a ^ N + b ^ N - c ^ N = 0 then ![a, b, -c]
  else if a ^ N - b ^ N + c ^ N = 0 then ![a, -b, c]
  else ![a, -b, -c]

/-- The `N`-th powers of three numbers have sum zero for some signs. -/
def HasSignedSum (a b c : ℂ) : Prop :=
  ∃ ε η : ℂ, ε ^ 2 = 1 ∧ η ^ 2 = 1 ∧ a ^ N + ε * b ^ N + η * c ^ N = 0

/-- For odd `N` the signed triple has powers of sum zero. -/
theorem sum_signedTriple (hN : Odd N) {a b c : ℂ} (h : HasSignedSum N a b c) :
    signedTriple N a b c 0 ^ N + signedTriple N a b c 1 ^ N + signedTriple N a b c 2 ^ N = 0 := by
  obtain ⟨ε, η, hε, hη, h⟩ := h
  unfold signedTriple
  split_ifs with h1 h2 h3 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hN.neg_pow]
  · exact h1
  · linear_combination h2
  · linear_combination h3
  · rcases sq_eq_one_iff.1 hε with rfl | rfl <;> rcases sq_eq_one_iff.1 hη with rfl | rfl
    · exact absurd (by linear_combination h) h1
    · exact absurd (by linear_combination h) h2
    · exact absurd (by linear_combination h) h3
    · linear_combination h

/-- The signs of a signed triple do not change the squares. -/
theorem signedTriple_sq (N : ℕ) (a b c : ℂ) (i : Fin 3) :
    signedTriple N a b c i ^ 2 = ![a, b, c] i ^ 2 := by
  unfold signedTriple
  split_ifs <;> fin_cases i <;> simp

/-- The entry of a charged tetrahedron with the scalar of its charges moved to the edges:
`q 2 ^ p` times the kernel, which sees the charges modulo `N`. -/
def reducedEntry [NeZero N] (pos : Prop) [Decidable pos] (q : Fin 3 → ℂ) (c₀ c₁ : ZMod N)
    (α β γ δ : ZMod N) : ℂ :=
  q 2 ^ (N / 2) * chargeKernel N pos q c₀ c₁ α β γ δ

end Dilogarithm

namespace TetComplex

open Dilogarithm

variable (K : TetComplex)

/-- A listing of the vertices of every tetrahedron by places `0, 1, 2, 3` such that glued sides
list their vertices alike. -/
def IsListing (ℓ : K.Tet → Equiv.Perm (Fin 4)) : Prop :=
  ∀ (f : K.Face) (b c : Fin 4), b ≠ (K.side (f, false)).2 → c ≠ (K.side (f, false)).2 →
    ((ℓ (K.side (f, true)).1).symm (K.perm f b) < (ℓ (K.side (f, true)).1).symm (K.perm f c) ↔
      (ℓ (K.side (f, false)).1).symm b < (ℓ (K.side (f, false)).1).symm c)

/-- An order of the vertices gives a listing. -/
theorem isListing_rankOrder (rk : K.Vertex ↪ ℕ) : K.IsListing (K.rankOrder rk) := by
  intro f b c hb hc
  have key : ∀ t a a', (K.rankOrder rk t).symm a < (K.rankOrder rk t).symm a' ↔
      rk (K.vertex t a) < rk (K.vertex t a') := fun t a a' => by
    rw [← (K.strictMono_rankOrder rk t).lt_iff_lt]
    simp
  rw [key, key, K.vertex_perm f b hb, K.vertex_perm f c hc]

variable (N : ℕ)

/-- The total at an edge of values on the edges of the tetrahedra. -/
def edgeTotal {A : Type*} [AddCommMonoid A] (c : K.Tet → Fin 4 → Fin 4 → A) (e : K.Edge) : A :=
  ∑ x ∈ univ.filter (fun x : K.Tet × Fin 4 × Fin 4 =>
    x.2.1 < x.2.2 ∧ K.edge x.1 x.2.1 x.2.2 = e), c x.1 x.2.1 x.2.2

/-- Charges modulo `N`: alike in both directions of an edge and on opposite edges, of sum `1` at
the vertices of each tetrahedron, and of total `0` on the link and `2` off it. -/
def IsChargeMod (c : K.Tet → Fin 4 → Fin 4 → ZMod N) : Prop :=
  (∀ t a b, a ≠ b → c t b a = c t a b) ∧
    (∀ (t : K.Tet) (τ : Equiv.Perm (Fin 4)), c t (τ 0) (τ 1) = c t (τ 2) (τ 3) ∧
      c t (τ 0) (τ 1) + c t (τ 0) (τ 2) + c t (τ 0) (τ 3) = 1) ∧
    ∀ e, K.edgeTotal c e = if e ∈ K.link then 0 else 2

/-- The edge between two places of a listing. -/
def listEdge (ℓ : K.Tet → Equiv.Perm (Fin 4)) (t : K.Tet) (p q : Fin 4) : K.Edge :=
  K.edge t (ℓ t p) (ℓ t q)

/-- The face opposite to a place of a listing. -/
def listFace (ℓ : K.Tet → Equiv.Perm (Fin 4)) (t : K.Tet) (p : Fin 4) : K.Face :=
  K.faceOf t (ℓ t p)

/-- Roots on the edges: none is zero, and in each tetrahedron the products on opposite edges have
`N`-th powers with signed sum zero. -/
def IsRootSystem (r : K.Edge → ℂ) : Prop :=
  (∀ e, r e ≠ 0) ∧ ∀ (t : K.Tet) (τ : Equiv.Perm (Fin 4)),
    HasSignedSum N (r (K.edge t (τ 0) (τ 1)) * r (K.edge t (τ 2) (τ 3)))
      (r (K.edge t (τ 1) (τ 2)) * r (K.edge t (τ 0) (τ 3)))
      (r (K.edge t (τ 0) (τ 2)) * r (K.edge t (τ 1) (τ 3)))

/-- The signed roots of the numerators of a listed tetrahedron. -/
def tetRoots (ℓ : K.Tet → Equiv.Perm (Fin 4)) (r : K.Edge → ℂ) (t : K.Tet) : Fin 3 → ℂ :=
  signedTriple N (r (K.listEdge ℓ t 0 1) * r (K.listEdge ℓ t 2 3))
    (r (K.listEdge ℓ t 1 2) * r (K.listEdge ℓ t 0 3))
    (r (K.listEdge ℓ t 0 2) * r (K.listEdge ℓ t 1 3))

variable {K N} in
/-- For odd `N` the signed roots of a root system have powers of sum zero, and none is zero. -/
theorem IsRootSystem.tetRoots_spec (hN : Odd N) {r : K.Edge → ℂ} (hr : K.IsRootSystem N r)
    (ℓ : K.Tet → Equiv.Perm (Fin 4)) (t : K.Tet) :
    K.tetRoots N ℓ r t 0 ^ N + K.tetRoots N ℓ r t 1 ^ N + K.tetRoots N ℓ r t 2 ^ N = 0 ∧
      ∀ i, K.tetRoots N ℓ r t i ≠ 0 := by
  refine ⟨sum_signedTriple N hN (hr.2 t (ℓ t)), fun i h => ?_⟩
  have hs := signedTriple_sq N (r (K.listEdge ℓ t 0 1) * r (K.listEdge ℓ t 2 3))
    (r (K.listEdge ℓ t 1 2) * r (K.listEdge ℓ t 0 3))
    (r (K.listEdge ℓ t 0 2) * r (K.listEdge ℓ t 1 3)) i
  rw [show signedTriple N _ _ _ i = K.tetRoots N ℓ r t i from rfl, h] at hs
  fin_cases i <;> simp [eq_comm (a := (0 : ℂ)), hr.1] at hs

variable [NeZero N]

/-- The weight of a tetrahedron with roots `q t` at a state of the faces. -/
def cyclicWeight (ℓ : K.Tet → Equiv.Perm (Fin 4)) (q : K.Tet → Fin 3 → ℂ)
    (c : K.Tet → Fin 4 → Fin 4 → ZMod N) (σ : K.Face → ZMod N) (t : K.Tet) : ℂ :=
  reducedEntry N (Equiv.Perm.sign (ℓ t) = 1) (q t)
    (c t (ℓ t 0) (ℓ t 1)) (c t (ℓ t 1) (ℓ t 2))
    (σ (K.listFace ℓ t 3)) (σ (K.listFace ℓ t 1)) (σ (K.listFace ℓ t 2)) (σ (K.listFace ℓ t 0))

/-- The contraction of the weights over the states of the faces. -/
def cyclicContraction (ℓ : K.Tet → Equiv.Perm (Fin 4)) (q : K.Tet → Fin 3 → ℂ)
    (c : K.Tet → Fin 4 → Fin 4 → ZMod N) : ℂ :=
  ∑ σ : K.Face → ZMod N, ∏ t, K.cyclicWeight N ℓ q c σ t

/-- The cyclic state sum of roots `q` of the tetrahedra, normalised by the roots `r` of the edges
off the link. -/
def cyclicSum (ℓ : K.Tet → Equiv.Perm (Fin 4)) (r : K.Edge → ℂ) (q : K.Tet → Fin 3 → ℂ)
    (c : K.Tet → Fin 4 → Fin 4 → ZMod N) : ℂ :=
  ((N : ℂ) ^ Fintype.card K.Vertex)⁻¹ *
    (∏ e ∈ univ.filter (· ∉ K.link), r e ^ (2 * (N / 2)))⁻¹ * K.cyclicContraction N ℓ q c

end TetComplex

end SpineCalculus

end
