import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.LevinWen.ZModTwo
import Canon.ToricCode
import Canon.Lemmas.ToricCode.CodeSpace

/-!
# Tests for the toric code on the `L × L` torus

The vertex and face operators are Hermitian involutions that all commute. A single `σᶻ` on an
edge anticommutes exactly with the vertex operators at the two ends of the edge, and a single
`σˣ` on an edge anticommutes exactly with the face operators of the two faces next to the edge,
which pins down the incidences of the lattice. A vector fixed by all the operators has energy
`-(J_e + J_m) L²`; for positive couplings this is the ground energy, the ground states are exactly
the vectors fixed by all the operators, and the ground space has dimension `4`. Applying a `σᶻ` on
an edge to such a vector changes the eigenvalues of the two vertex operators at the ends of the
edge to `-1` and raises the energy by `4 J_e`; a `σˣ` does the same to the two face operators next
to the edge and raises the energy by `4 J_m`. The basis state of the zero bit pattern is fixed by
the face operators only and has energy expectation `-J_m L²`. With equal couplings the
Hamiltonian is `-J (∑ A_s + ∑ B_p)`.  It is the Hamiltonian of the combinatorial map of the lattice,
whose operators run over the edges at each vertex and around each face.

The code space is spanned by the indicator vectors of the four classes of mod 2 cocycles of the
torus and has dimension `4`; for positive couplings it is the ground space of the Hamiltonian. For
`L ≥ 2` it contains neither the basis state of the zero bit pattern, which only the face operators
fix, nor the sum of all the basis states, which only the vertex operators fix, and a `σᶻ` on an
edge takes its non-zero vectors out of it. On the `1 × 1` torus it is the whole space.
-/

namespace ToricCode

open Quantum

variable (L : ℕ) [NeZero L]

/-- The vertex operator flips the bits of the edges in the star of the vertex. -/
theorem vertexOp_eq_pauliXString_starVec (s : ZMod L × ZMod L) :
    vertexOp L s = pauliXString (starVec L s) := by
  simp only [vertexOp, pauliX_eq_pauliXString, pauliXString_mul, starVec]

/-- The face operator multiplies a basis state by the parity of its bits on the edges around the
face. -/
theorem plaquetteOp_eq_pauliZString_faceVec (p : ZMod L × ZMod L) :
    plaquetteOp L p = pauliZString (faceVec L p) := by
  simp only [plaquetteOp, pauliZ_eq_pauliZString, pauliZString_mul, faceVec]

/-- A vertex operator squares to the identity. -/
theorem vertexOp_mul_self (s : ZMod L × ZMod L) : vertexOp L s * vertexOp L s = 1 := by
  rw [vertexOp_eq_pauliXString_starVec, pauliXString_mul_self]

/-- A face operator squares to the identity. -/
theorem plaquetteOp_mul_self (p : ZMod L × ZMod L) : plaquetteOp L p * plaquetteOp L p = 1 := by
  rw [plaquetteOp_eq_pauliZString_faceVec, pauliZString_mul_self]

/-- A vertex operator is Hermitian. -/
theorem isSelfAdjoint_vertexOp (s : ZMod L × ZMod L) : IsSelfAdjoint (vertexOp L s) := by
  rw [vertexOp_eq_pauliXString_starVec]
  exact star_pauliXString _

/-- A face operator is Hermitian. -/
theorem isSelfAdjoint_plaquetteOp (p : ZMod L × ZMod L) : IsSelfAdjoint (plaquetteOp L p) := by
  rw [plaquetteOp_eq_pauliZString_faceVec]
  exact star_pauliZString _

/-- Two vertex operators commute. -/
theorem commute_vertexOp (s t : ZMod L × ZMod L) : Commute (vertexOp L s) (vertexOp L t) := by
  rw [vertexOp_eq_pauliXString_starVec, vertexOp_eq_pauliXString_starVec]
  exact commute_pauliXString _ _

/-- Two face operators commute. -/
theorem commute_plaquetteOp (p q : ZMod L × ZMod L) :
    Commute (plaquetteOp L p) (plaquetteOp L q) := by
  rw [plaquetteOp_eq_pauliZString_faceVec, plaquetteOp_eq_pauliZString_faceVec]
  exact commute_pauliZString _ _

/-- Every vertex operator commutes with every face operator: a star and the boundary of a face
share an even number of edges. -/
theorem commute_vertexOp_plaquetteOp (s p : ZMod L × ZMod L) :
    Commute (vertexOp L s) (plaquetteOp L p) := by
  rw [vertexOp_eq_pauliXString_starVec, plaquetteOp_eq_pauliZString_faceVec]
  exact commute_pauliXString_starVec_pauliZString_faceVec L s p

/-- For `L ≥ 2`, a `σᶻ` on the horizontal edge from `(x, y)` to `(x + 1, y)` anticommutes with the
vertex operators at the two ends of the edge and commutes with all the others. -/
theorem vertexOp_mul_pauliZ_horizontal (hL : 2 ≤ L) (s : ZMod L × ZMod L) (x y : ZMod L) :
    vertexOp L s * pauliZ (x, y, 0) =
      (if s = (x, y) ∨ s = (x + 1, y) then -1 else 1 : ℂ) •
        (pauliZ (x, y, 0) * vertexOp L s) := by
  rw [vertexOp_eq_pauliXString_starVec, pauliZ_eq_pauliZString,
    pauliXString_starVec_mul_pauliZString_single,
    if_congr (starVec_apply_zero_eq_zero_iff L hL s x y) rfl rfl, ite_not]

/-- For `L ≥ 2`, a `σᶻ` on the vertical edge from `(x, y)` to `(x, y + 1)` anticommutes with the
vertex operators at the two ends of the edge and commutes with all the others. -/
theorem vertexOp_mul_pauliZ_vertical (hL : 2 ≤ L) (s : ZMod L × ZMod L) (x y : ZMod L) :
    vertexOp L s * pauliZ (x, y, 1) =
      (if s = (x, y) ∨ s = (x, y + 1) then -1 else 1 : ℂ) •
        (pauliZ (x, y, 1) * vertexOp L s) := by
  rw [vertexOp_eq_pauliXString_starVec, pauliZ_eq_pauliZString,
    pauliXString_starVec_mul_pauliZString_single,
    if_congr (starVec_apply_one_eq_zero_iff L hL s x y) rfl rfl, ite_not]

/-- For `L ≥ 2`, a `σˣ` on the horizontal edge from `(x, y)` to `(x + 1, y)` anticommutes with the
face operators of the faces `(x, y)` above the edge and `(x, y - 1)` below it and commutes with
all the others. -/
theorem plaquetteOp_mul_pauliX_horizontal (hL : 2 ≤ L) (p : ZMod L × ZMod L) (x y : ZMod L) :
    plaquetteOp L p * pauliX (x, y, 0) =
      (if p = (x, y) ∨ p = (x, y - 1) then -1 else 1 : ℂ) •
        (pauliX (x, y, 0) * plaquetteOp L p) := by
  rw [plaquetteOp_eq_pauliZString_faceVec, pauliX_eq_pauliXString,
    pauliZString_faceVec_mul_pauliXString_single,
    if_congr (faceVec_apply_zero_eq_zero_iff L hL p x y) rfl rfl, ite_not]

/-- For `L ≥ 2`, a `σˣ` on the vertical edge from `(x, y)` to `(x, y + 1)` anticommutes with the
face operators of the faces `(x, y)` to the right of the edge and `(x - 1, y)` to its left and
commutes with all the others. -/
theorem plaquetteOp_mul_pauliX_vertical (hL : 2 ≤ L) (p : ZMod L × ZMod L) (x y : ZMod L) :
    plaquetteOp L p * pauliX (x, y, 1) =
      (if p = (x, y) ∨ p = (x - 1, y) then -1 else 1 : ℂ) •
        (pauliX (x, y, 1) * plaquetteOp L p) := by
  rw [plaquetteOp_eq_pauliZString_faceVec, pauliX_eq_pauliXString,
    pauliZString_faceVec_mul_pauliXString_single,
    if_congr (faceVec_apply_one_eq_zero_iff L hL p x y) rfl rfl, ite_not]

/-- For `L ≥ 2`, on the image under a `σᶻ` on the horizontal edge from `(x, y)` to `(x + 1, y)`
of a vector fixed by the vertex operators, the vertex operators at the two ends of the edge have
eigenvalue `-1` and all the others have eigenvalue `1`. -/
theorem vertexOp_apply_pauliZ_of_fixed (hL : 2 ≤ L)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) (hA : ∀ s, vertexOp L s ψ = ψ)
    (s : ZMod L × ZMod L) (x y : ZMod L) :
    vertexOp L s (pauliZ (x, y, 0) ψ) =
      (if s = (x, y) ∨ s = (x + 1, y) then -1 else 1 : ℂ) • pauliZ (x, y, 0) ψ := by
  have h := congrArg (fun O : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) => O ψ)
    (vertexOp_mul_pauliZ_horizontal L hL s x y)
  simpa only [mul_apply_eq_comp, smul_apply, hA] using h

/-- On the image under a `σᶻ` on an edge of a vector fixed by the face operators, every face
operator still has eigenvalue `1`. -/
theorem plaquetteOp_apply_pauliZ_of_fixed
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) (hB : ∀ p, plaquetteOp L p ψ = ψ)
    (p : ZMod L × ZMod L) (e : ZMod L × ZMod L × Fin 2) :
    plaquetteOp L p (pauliZ e ψ) = pauliZ e ψ := by
  have hc : Commute (plaquetteOp L p) (pauliZ e) := by
    rw [plaquetteOp_eq_pauliZString_faceVec, pauliZ_eq_pauliZString]
    exact commute_pauliZString _ _
  have h := congrArg (fun O : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) => O ψ) hc.eq
  simpa only [mul_apply_eq_comp, hB] using h

/-- For `L ≥ 2`, on the image under a `σˣ` on the horizontal edge from `(x, y)` to `(x + 1, y)`
of a vector fixed by the face operators, the face operators of the faces `(x, y)` and `(x, y - 1)`
next to the edge have eigenvalue `-1` and all the others have eigenvalue `1`. -/
theorem plaquetteOp_apply_pauliX_of_fixed (hL : 2 ≤ L)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) (hB : ∀ p, plaquetteOp L p ψ = ψ)
    (p : ZMod L × ZMod L) (x y : ZMod L) :
    plaquetteOp L p (pauliX (x, y, 0) ψ) =
      (if p = (x, y) ∨ p = (x, y - 1) then -1 else 1 : ℂ) • pauliX (x, y, 0) ψ := by
  have h := congrArg (fun O : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) => O ψ)
    (plaquetteOp_mul_pauliX_horizontal L hL p x y)
  simpa only [mul_apply_eq_comp, smul_apply, hB] using h

/-- On the image under a `σˣ` on an edge of a vector fixed by the vertex operators, every vertex
operator still has eigenvalue `1`. -/
theorem vertexOp_apply_pauliX_of_fixed
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) (hA : ∀ s, vertexOp L s ψ = ψ)
    (s : ZMod L × ZMod L) (e : ZMod L × ZMod L × Fin 2) :
    vertexOp L s (pauliX e ψ) = pauliX e ψ := by
  have hc : Commute (vertexOp L s) (pauliX e) := by
    rw [vertexOp_eq_pauliXString_starVec, pauliX_eq_pauliXString]
    exact commute_pauliXString _ _
  have h := congrArg (fun O : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) => O ψ) hc.eq
  simpa only [mul_apply_eq_comp, hA] using h

/-- On the torus the vertices with eigenvalue `-1`, the electric charges, come in pairs: the
product of the eigenvalues of all the vertex operators on a common eigenvector is `1`. -/
theorem prod_eigenvalues_vertexOp
    {ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)} (hψ : ψ ≠ 0)
    {a : ZMod L × ZMod L → ℂ} (ha : ∀ s, vertexOp L s ψ = a s • ψ) : ∏ s, a s = 1 := by
  have key : ∀ S : Finset (ZMod L × ZMod L),
      pauliXString (∑ s ∈ S, starVec L s) ψ = (∏ s ∈ S, a s) • ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [pauliXString_zero]
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, Finset.prod_insert hs, ← pauliXString_mul,
        ← vertexOp_eq_pauliXString_starVec, mul_apply_eq_comp, ih, map_smul, ha,
        smul_smul, mul_comm]
  have h0 : ∑ s, starVec L s = 0 := by
    funext e
    obtain ⟨x, y, d⟩ := e
    revert d
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [Finset.sum_apply, starVec_apply_zero, starVec_apply_one, Finset.sum_add_distrib,
        CharTwo.add_self_eq_zero]
  have h := key Finset.univ
  rw [h0, pauliXString_zero, one_apply_eq_self] at h
  exact smul_left_injective ℂ hψ (h.symm.trans (one_smul ℂ ψ).symm)

/-- On the torus the faces with eigenvalue `-1`, the vortices, come in pairs: the product of the
eigenvalues of all the face operators on a common eigenvector is `1`. -/
theorem prod_eigenvalues_plaquetteOp
    {ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)} (hψ : ψ ≠ 0)
    {b : ZMod L × ZMod L → ℂ} (hb : ∀ p, plaquetteOp L p ψ = b p • ψ) : ∏ p, b p = 1 := by
  have key : ∀ S : Finset (ZMod L × ZMod L),
      pauliZString (∑ p ∈ S, faceVec L p) ψ = (∏ p ∈ S, b p) • ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [pauliZString_zero]
    | insert p S hp ih =>
      rw [Finset.sum_insert hp, Finset.prod_insert hp, ← pauliZString_mul,
        ← plaquetteOp_eq_pauliZString_faceVec, mul_apply_eq_comp, ih, map_smul, hb,
        smul_smul, mul_comm]
  have h0 : ∑ p, faceVec L p = 0 := by
    funext e
    obtain ⟨x, y, d⟩ := e
    revert d
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [Finset.sum_apply, faceVec_apply_zero, faceVec_apply_one, Finset.sum_add_distrib,
        CharTwo.add_self_eq_zero]
  have h := key Finset.univ
  rw [h0, pauliZString_zero, one_apply_eq_self] at h
  exact smul_left_injective ℂ hψ (h.symm.trans (one_smul ℂ ψ).symm)

/-- For `L = 1` the vertex operator is the identity. -/
theorem vertexOp_one (s : ZMod 1 × ZMod 1) : vertexOp 1 s = 1 := by
  rw [vertexOp_eq_pauliXString_starVec, starVec_one, pauliXString_zero]

/-- For `L = 1` the face operator is the identity. -/
theorem plaquetteOp_one (p : ZMod 1 × ZMod 1) : plaquetteOp 1 p = 1 := by
  rw [plaquetteOp_eq_pauliZString_faceVec, faceVec_one, pauliZString_zero]

/-- Every face operator fixes the basis state of the zero bit pattern. -/
theorem plaquetteOp_apply_single_zero (p : ZMod L × ZMod L) :
    plaquetteOp L p (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  rw [plaquetteOp_eq_pauliZString_faceVec, pauliZString_apply_single, dotProduct_zero, if_pos rfl,
    one_smul]

/-- For `L ≥ 2`, no vertex operator fixes the basis state of the zero bit pattern: it sends it to
the basis state of the star of the vertex. -/
theorem vertexOp_apply_single_zero_ne (hL : 2 ≤ L) (s : ZMod L × ZMod L) :
    vertexOp L s (EuclideanSpace.single 0 1) ≠ EuclideanSpace.single 0 1 := by
  rw [vertexOp_eq_pauliXString_starVec, pauliXString_apply_single, zero_add]
  intro h
  have h1 := congrArg (fun ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) => ψ.ofLp 0) h
  simp [(starVec_ne_zero L hL s).symm] at h1

/-- Some non-zero vector is fixed by all vertex and face operators. -/
theorem exists_ne_zero_vertexOp_plaquetteOp_fixed :
    ∃ ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2), ψ ≠ 0 ∧
      (∀ s, vertexOp L s ψ = ψ) ∧ ∀ p, plaquetteOp L p ψ = ψ := by
  simp only [vertexOp_eq_pauliXString_starVec, plaquetteOp_eq_pauliZString_faceVec]
  exact exists_ne_zero_fixed L

/-- The toric code Hamiltonian in terms of the strings of the stars and of the boundaries. -/
theorem hamiltonian_eq_strings (Je Jm : ℝ) :
    hamiltonian L Je Jm = -(Je • ∑ s : ZMod L × ZMod L, pauliXString (starVec L s)) -
      Jm • ∑ p : ZMod L × ZMod L, pauliZString (faceVec L p) := by
  simp only [hamiltonian, vertexOp_eq_pauliXString_starVec, plaquetteOp_eq_pauliZString_faceVec]

/-- The toric code Hamiltonian is Hermitian. -/
theorem isSelfAdjoint_hamiltonian (Je Jm : ℝ) : IsSelfAdjoint (hamiltonian L Je Jm) :=
  isSelfAdjoint_neg_smul_sum_sub_smul_sum Je Jm _ _ (isSelfAdjoint_vertexOp L)
    (isSelfAdjoint_plaquetteOp L)

/-- A vector fixed by all vertex and face operators is an eigenvector of the Hamiltonian with
eigenvalue `-(J_e + J_m) L²`. -/
theorem hamiltonian_apply_of_fixed (Je Jm : ℝ)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) (hA : ∀ s, vertexOp L s ψ = ψ)
    (hB : ∀ p, plaquetteOp L p ψ = ψ) :
    hamiltonian L Je Jm ψ = ((-((Je + Jm) * (L : ℝ) ^ 2) : ℝ) : ℂ) • ψ := by
  rw [hamiltonian, neg_smul_sum_sub_smul_sum_apply_of_fixed Je Jm _ _ ψ hA hB]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  congr 2
  ring

/-- With equal couplings `J` the toric code Hamiltonian is `-J (∑ A_s + ∑ B_p)`. -/
theorem hamiltonian_self (J : ℝ) :
    hamiltonian L J J =
      -(J • (∑ s : ZMod L × ZMod L, vertexOp L s + ∑ p : ZMod L × ZMod L, plaquetteOp L p)) := by
  rw [hamiltonian, smul_add, neg_add, sub_eq_add_neg]

/-- For `L ≥ 2`, a `σᶻ` on the horizontal edge from `(x, y)` to `(x + 1, y)`, applied to a vector
fixed by all vertex and face operators, gives an eigenvector of the Hamiltonian whose energy is
higher by `4 J_e`: the two vertex operators at the ends of the edge have changed sign. -/
theorem hamiltonian_apply_pauliZ_of_fixed (hL : 2 ≤ L) (Je Jm : ℝ)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) (hA : ∀ s, vertexOp L s ψ = ψ)
    (hB : ∀ p, plaquetteOp L p ψ = ψ) (x y : ZMod L) :
    hamiltonian L Je Jm (pauliZ (x, y, 0) ψ) =
      ((-((Je + Jm) * (L : ℝ) ^ 2) + 4 * Je : ℝ) : ℂ) • pauliZ (x, y, 0) ψ := by
  rw [hamiltonian, neg_smul_sum_sub_smul_sum_apply_of_sign Je Jm _ _ _ {(x, y), (x + 1, y)} ∅
    (fun s => by
      rw [vertexOp_apply_pauliZ_of_fixed L hL ψ hA s x y]
      simp only [Finset.mem_insert, Finset.mem_singleton])
    (fun p => by
      rw [plaquetteOp_apply_pauliZ_of_fixed L ψ hB p, if_neg (Finset.notMem_empty p), one_smul]),
    Finset.card_pair fun h => add_one_ne_self L hL x (Prod.ext_iff.mp h).1.symm]
  simp only [Fintype.card_prod, ZMod.card, Finset.card_empty, Nat.cast_mul, Nat.cast_zero,
    Nat.cast_ofNat]
  congr 2
  ring

/-- For `L ≥ 2`, a `σˣ` on the horizontal edge from `(x, y)` to `(x + 1, y)`, applied to a vector
fixed by all vertex and face operators, gives an eigenvector of the Hamiltonian whose energy is
higher by `4 J_m`: the two face operators next to the edge have changed sign. -/
theorem hamiltonian_apply_pauliX_of_fixed (hL : 2 ≤ L) (Je Jm : ℝ)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) (hA : ∀ s, vertexOp L s ψ = ψ)
    (hB : ∀ p, plaquetteOp L p ψ = ψ) (x y : ZMod L) :
    hamiltonian L Je Jm (pauliX (x, y, 0) ψ) =
      ((-((Je + Jm) * (L : ℝ) ^ 2) + 4 * Jm : ℝ) : ℂ) • pauliX (x, y, 0) ψ := by
  rw [hamiltonian, neg_smul_sum_sub_smul_sum_apply_of_sign Je Jm _ _ _ ∅ {(x, y), (x, y - 1)}
    (fun s => by
      rw [vertexOp_apply_pauliX_of_fixed L ψ hA s, if_neg (Finset.notMem_empty s), one_smul])
    (fun p => by
      rw [plaquetteOp_apply_pauliX_of_fixed L hL ψ hB p x y]
      simp only [Finset.mem_insert, Finset.mem_singleton]),
    Finset.card_pair fun h => sub_one_ne_self L hL y (Prod.ext_iff.mp h).2.symm]
  simp only [Fintype.card_prod, ZMod.card, Finset.card_empty, Nat.cast_mul, Nat.cast_zero,
    Nat.cast_ofNat]
  congr 2
  ring

/-- For positive couplings the ground energy of the toric code Hamiltonian is
`-(J_e + J_m) L²`. -/
theorem groundEnergy_hamiltonian (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundEnergy (hamiltonian L Je Jm) = -((Je + Jm) * (L : ℝ) ^ 2) := by
  rw [hamiltonian_eq_strings]
  exact groundEnergy_neg_smul_sum_strings L Je Jm hJe hJm

/-- For positive couplings a vector is a ground state of the toric code Hamiltonian if and only
if it is fixed by every vertex operator and every face operator. -/
theorem mem_groundSpace_hamiltonian_iff (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) :
    ψ ∈ groundSpace (hamiltonian L Je Jm) ↔
      (∀ s, vertexOp L s ψ = ψ) ∧ ∀ p, plaquetteOp L p ψ = ψ := by
  simp only [hamiltonian_eq_strings, vertexOp_eq_pauliXString_starVec,
    plaquetteOp_eq_pauliZString_faceVec]
  exact Set.ext_iff.mp (coe_groundSpace_neg_smul_sum_strings L Je Jm hJe hJm) ψ

/-- For positive couplings the ground space of the toric code Hamiltonian has dimension `4`. -/
theorem finrank_groundSpace_hamiltonian (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    Module.finrank ℂ (groundSpace (hamiltonian L Je Jm)) = 4 := by
  rw [hamiltonian_eq_strings]
  exact finrank_groundSpace_neg_smul_sum_strings L Je Jm hJe hJm

/-- For `L ≥ 2`, the energy expectation of the basis state of the zero bit pattern is `-J_m L²`:
only the face operators contribute. -/
theorem inner_single_zero_hamiltonian (hL : 2 ≤ L) (Je Jm : ℝ) :
    inner ℂ (EuclideanSpace.single (0 : ZMod L × ZMod L × Fin 2 → ZMod 2) (1 : ℂ))
      (hamiltonian L Je Jm (EuclideanSpace.single 0 1)) = ((-(Jm * (L : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [hamiltonian_eq_strings]
  exact inner_single_zero_neg_smul_sum_strings L hL Je Jm

/-! ### The code space -/

/-- A vector lies in the code space if and only if every vertex operator and every face operator
fixes it. -/
theorem mem_codeSpace_iff (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) :
    ψ ∈ codeSpace L ↔ (∀ s, vertexOp L s ψ = ψ) ∧ ∀ p, plaquetteOp L p ψ = ψ :=
  Iff.rfl

/-- The code space is spanned by the indicator vectors of the four classes of mod 2 cocycles of
the torus. -/
theorem codeSpace_eq_span_classVec :
    codeSpace L = Submodule.span ℂ (Set.range (classVec L)) := by
  ext ψ
  rw [mem_codeSpace_iff]
  simp only [vertexOp_eq_pauliXString_starVec, plaquetteOp_eq_pauliZString_faceVec]
  exact fixed_iff_mem_span L ψ

/-- The code space has dimension `4`: it stores two qubits. -/
theorem finrank_codeSpace : Module.finrank ℂ (codeSpace L) = 4 := by
  rw [codeSpace_eq_span_classVec]
  exact finrank_span_classVec L

/-- For positive couplings the ground space of the toric code Hamiltonian is the code space. -/
theorem groundSpace_hamiltonian_eq_codeSpace (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundSpace (hamiltonian L Je Jm) = codeSpace L :=
  SetLike.ext fun ψ => (mem_groundSpace_hamiltonian_iff L Je Jm hJe hJm ψ).trans
    (mem_codeSpace_iff L ψ).symm

/-- For `L ≥ 2` the basis state of the zero bit pattern, which every face operator fixes, is not
in the code space: no vertex operator fixes it. -/
theorem single_zero_notMem_codeSpace (hL : 2 ≤ L) :
    EuclideanSpace.single (0 : ZMod L × ZMod L × Fin 2 → ZMod 2) (1 : ℂ) ∉ codeSpace L :=
  fun h => vertexOp_apply_single_zero_ne L hL (0, 0) (((mem_codeSpace_iff L _).mp h).1 (0, 0))

/-- For `L ≥ 2` the sum of all the basis states, which every vertex operator fixes, is not in
the code space: a face operator changes the sign of its coefficient at the basis state of an edge
of the face. -/
theorem sum_single_notMem_codeSpace (hL : 2 ≤ L) :
    (WithLp.toLp 2 fun _ : ZMod L × ZMod L × Fin 2 → ZMod 2 => (1 : ℂ)) ∉ codeSpace L := by
  intro h
  have h1 := ((mem_codeSpace_iff L _).mp h).2 (0, 0)
  rw [plaquetteOp_eq_pauliZString_faceVec, pauliZString_apply_eq_self_iff] at h1
  obtain ⟨e, he⟩ := Function.ne_iff.mp (faceVec_ne_zero L hL (0, 0))
  exact one_ne_zero (h1 (Pi.single e 1) (by rwa [dotProduct_single_one]))

/-- For `L ≥ 2`, a `σᶻ` on a horizontal edge takes every non-zero vector of the code space out
of the code space: the vertex operator at an end of the edge changes its sign. -/
theorem pauliZ_apply_notMem_codeSpace (hL : 2 ≤ L)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) (hψ : ψ ∈ codeSpace L)
    (h0 : ψ ≠ 0) (x y : ZMod L) : pauliZ (x, y, 0) ψ ∉ codeSpace L := by
  intro h
  have h1 := ((mem_codeSpace_iff L _).mp h).1 (x, y)
  rw [vertexOp_apply_pauliZ_of_fixed L hL ψ ((mem_codeSpace_iff L ψ).mp hψ).1, if_pos (Or.inl rfl),
    neg_one_smul] at h1
  have h2 : pauliZ (x, y, 0) ψ = 0 := by
    have h3 : (2 : ℂ) • pauliZ (x, y, 0) ψ = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  have h4 := congrArg (pauliZ (x, y, 0)) h2
  rw [map_zero, ← mul_apply_eq_comp, pauliZ_eq_pauliZString, pauliZString_mul_self,
    one_apply_eq_self] at h4
  exact h0 h4

/-- On the `1 × 1` torus all the vertex and face operators are the identity, and the code space
is the whole space. -/
theorem codeSpace_one : codeSpace 1 = ⊤ := by
  ext ψ
  simp [mem_codeSpace_iff, vertexOp_one, plaquetteOp_one]

/-- The Hamiltonian is the toric code Hamiltonian of the combinatorial map of the lattice. -/
theorem hamiltonian_eq_toricHamiltonian (Je Jm : ℝ) :
    hamiltonian L Je Jm = (CombinatorialMapB.squareTorus L).toricHamiltonian Je Jm := by
  have h1 : ∀ p, (CombinatorialMapB.squareTorus L).dual.star p = faceVec L p :=
    CombinatorialMapB.squareTorus_dual_star L
  have h2 : ∀ v, (CombinatorialMapB.squareTorus L).star v = starVec L v :=
    CombinatorialMapB.squareTorus_star L
  simp only [hamiltonian, vertexOp_eq_pauliXString_starVec, plaquetteOp_eq_pauliZString_faceVec,
    CombinatorialMapB.toricHamiltonian, h1, h2]

end ToricCode
