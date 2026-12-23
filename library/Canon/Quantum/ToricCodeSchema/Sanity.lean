import Canon.Quantum.ToricCodeSchema
import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.Quantum.PauliStringProd
import Canon.Lemmas.Quantum.QuantumDoubleZ2
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.StringHamiltonian
import Canon.Lemmas.Quantum.SurfaceComplex
import Canon.Lemmas.Triangulation.SimplexBoundary
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Triangulation.Basic

/-!
# Tests for the toric code schema

The star and plaquette operators are computed on basis vectors and written as products of
single-qubit Pauli operators; they are Hermitian involutions that commute with each other. The
Hamiltonian of the toric code is Hermitian, its ground energy and its ground states are found
for all positive couplings, and a Pauli operator on one edge raises the energy of a ground state
by the cost of a pair of excitations. The quantum-double Hamiltonian is a sum of commuting
projectors with the same ground states.

The schema gives these Hamiltonians on every triangulation of a closed surface, its
relations to the quantum-double schema are read off with explicit constants, and its terms are
computed. On the complex of `n` points with no edge both Hamiltonians are multiples of the
identity. On the boundary of the tetrahedron, which triangulates the sphere, there are six
qubits, the ground energy is `-4 (Je + Jm)`, the basis vector of the zero bit string is not a
ground state, and the ground state is unique up to scalars; it is unique on every complex in
which each edge that misses a fixed vertex spans a triangle with it.

On a triangulation the quantum-double schema gives Kitaev's quantum double model of the group
with two elements, after the generator of the group is read as the bit `1`, and the ground
states of the toric code are the ground states of Kitaev's model.
-/

namespace Quantum

namespace ToricCodeSchemaTest

open HamiltonianSchema.toricCode

section Algebra

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- A star operator squares to the identity. -/
theorem starOp_mul_self (v : Fin n) : starOp K v * starOp K v = 1 :=
  pauliXString_mul_self _

/-- A plaquette operator squares to the identity. -/
theorem plaquetteOp_mul_self (f : sites {3} K) : plaquetteOp K f * plaquetteOp K f = 1 :=
  pauliZString_mul_self _

/-- A star operator is Hermitian. -/
theorem isSelfAdjoint_starOp (v : Fin n) : IsSelfAdjoint (starOp K v) :=
  star_pauliXString _

/-- A plaquette operator is Hermitian. -/
theorem isSelfAdjoint_plaquetteOp (f : sites {3} K) : IsSelfAdjoint (plaquetteOp K f) :=
  star_pauliZString _

/-- Every star operator commutes with every plaquette operator: a triangle has two edges at
each of its vertices and none at the other vertices. -/
theorem commute_starOp_plaquetteOp (v : Fin n) (f : sites {3} K) :
    Commute (starOp K v) (plaquetteOp K f) :=
  commute_pauliXString_pauliZString
    ((dotProduct_comm _ _).trans (boundary_dotProduct_star K f v))

/-- Star operators commute with each other. -/
theorem commute_starOp (v w : Fin n) : Commute (starOp K v) (starOp K w) :=
  commute_pauliXString _ _

/-- Plaquette operators commute with each other. -/
theorem commute_plaquetteOp (f g : sites {3} K) : Commute (plaquetteOp K f) (plaquetteOp K g) :=
  commute_pauliZString _ _

/-- The star operators and the plaquette operators have a common non-zero fixed vector. -/
theorem exists_ne_zero_fixed :
    ∃ ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2), ψ ≠ 0 ∧ (∀ v, starOp K v ψ = ψ) ∧
      ∀ f, plaquetteOp K f ψ = ψ :=
  exists_ne_zero_fixed_strings _ _ fun v f => boundary_dotProduct_star K f v

end Algebra

section Operators

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- A star operator flips the bits of the edges at its vertex: the coefficient of `A_v ψ` at a
bit string `x` is the coefficient of `ψ` at `x` with the bit of every edge at `v` flipped. -/
theorem starOp_apply (v : Fin n) (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2))
    (x : sites {2} K → ZMod 2) :
    (starOp K v ψ).ofLp x =
      ψ.ofLp fun e : sites {2} K => if v ∈ (e : Finset (Fin n)) then x e + 1 else x e := by
  have h : (x + fun e : sites {2} K => if v ∈ (e : Finset (Fin n)) then (1 : ZMod 2) else 0) =
      fun e : sites {2} K => if v ∈ (e : Finset (Fin n)) then x e + 1 else x e := by
    funext e
    rw [Pi.add_apply]
    split_ifs
    · rfl
    · exact add_zero _
  rw [starOp, pauliXString_apply, h]

/-- A plaquette operator is diagonal: it multiplies the coefficient at a bit string `x` by `-1`
to the number of the edges of the triangle whose bit is `1`. -/
theorem plaquetteOp_apply (f : sites {3} K) (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2))
    (x : sites {2} K → ZMod 2) :
    (plaquetteOp K f ψ).ofLp x =
      (-1) ^ (Finset.univ.filter fun e : sites {2} K =>
        (e : Finset (Fin n)) ⊆ f ∧ x e = 1).card * ψ.ofLp x := by
  rw [plaquetteOp, pauliZString_apply]
  congr 1
  have h1 : (fun e : sites {2} K => if (e : Finset (Fin n)) ⊆ f then (1 : ZMod 2) else 0) ⬝ᵥ x =
      ((Finset.univ.filter fun e : sites {2} K =>
        (e : Finset (Fin n)) ⊆ f ∧ x e = 1).card : ZMod 2) := by
    rw [dotProduct, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h | h <;>
      by_cases hef : (e : Finset (Fin n)) ⊆ f <;> simp [h, hef]
  rw [h1]
  rcases Nat.even_or_odd (Finset.univ.filter fun e : sites {2} K =>
      (e : Finset (Fin n)) ⊆ f ∧ x e = 1).card with h | h
  · rw [if_pos ((ZMod.natCast_eq_zero_iff_even).mpr h), h.neg_one_pow]
  · rw [if_neg (by rw [ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]; exact h),
      h.neg_one_pow]

/-- A star operator is the product of the Pauli operators `σˣ` over the edges at its vertex. -/
theorem starOp_eq_prod (v : Fin n) :
    starOp K v =
      ((Finset.univ.filter fun e : sites {2} K => v ∈ (e : Finset (Fin n))).toList.map
        pauliX).prod := by
  rw [← pauliXString_indicator_eq_prod, starOp]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A plaquette operator is the product of the Pauli operators `σᶻ` over the edges of its
triangle. -/
theorem plaquetteOp_eq_prod (f : sites {3} K) :
    plaquetteOp K f =
      ((Finset.univ.filter fun e : sites {2} K => (e : Finset (Fin n)) ⊆ f).toList.map
        pauliZ).prod := by
  rw [← pauliZString_indicator_eq_prod, plaquetteOp]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A triangle has three edges. -/
theorem card_filter_subset (f : sites {3} K) :
    (Finset.univ.filter fun e : sites {2} K => (e : Finset (Fin n)) ⊆ f).card = 3 := by
  classical
  have hf := mem_sites.mp f.2
  have hf3 : (f : Finset (Fin n)).card = 3 := hf.2
  have h : (Finset.univ.filter fun e : sites {2} K => (e : Finset (Fin n)) ⊆ f).map
      (Function.Embedding.subtype _) = (f : Finset (Fin n)).powersetCard 2 := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hef, he⟩
      exact ⟨hef, (mem_sites.mp he).2⟩
    · rintro ⟨hef, he⟩
      exact ⟨hef, mem_sites.mpr ⟨subset_mem_faces hf.1 hef
        (Finset.card_pos.mp (by rw [he]; norm_num)), he⟩⟩
  rw [← Finset.card_map, h, Finset.card_powersetCard, hf3]
  rfl

/-- An edge has two endpoints. -/
theorem card_filter_mem (e : sites {2} K) :
    (Finset.univ.filter fun v : Fin n => v ∈ (e : Finset (Fin n))).card = 2 := by
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact (mem_sites.mp e.2).2

end Operators

section Hamiltonian

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The Hamiltonian `H` is Hermitian, for all real couplings. -/
theorem isSelfAdjoint_hamiltonian (Je Jm : ℝ) : IsSelfAdjoint (hamiltonian K Je Jm) :=
  isSelfAdjoint_neg_smul_sum_sub_smul_sum Je Jm _ _ (isSelfAdjoint_starOp K)
    (isSelfAdjoint_plaquetteOp K)

/-- A vector fixed by all the star and plaquette operators is an eigenvector of `H` with the
energy `-(Je |V| + Jm |F|)`. -/
theorem hamiltonian_apply_of_fixed (Je Jm : ℝ) (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2))
    (hA : ∀ v, starOp K v ψ = ψ) (hB : ∀ f, plaquetteOp K f ψ = ψ) :
    hamiltonian K Je Jm ψ = ((-(Je * n + Jm * (sites {3} K).card) : ℝ) : ℂ) • ψ := by
  have h := neg_smul_sum_sub_smul_sum_apply_of_fixed Je Jm (starOp K) (plaquetteOp K) ψ hA hB
  rwa [Fintype.card_fin, Fintype.card_coe] at h

/-- For positive couplings the ground energy of `H` is `-(Je |V| + Jm |F|)`. -/
theorem groundEnergy_hamiltonian (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundEnergy (hamiltonian K Je Jm) = -(Je * n + Jm * (sites {3} K).card) := by
  have h := groundEnergy_neg_smul_sum_sub_smul_sum Je Jm hJe hJm (starOp K) (plaquetteOp K)
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (exists_ne_zero_fixed K)
  rwa [Fintype.card_fin, Fintype.card_coe] at h

/-- For positive couplings the ground states of `H` are the vectors fixed by all the star
operators and all the plaquette operators. -/
theorem coe_groundSpace_hamiltonian (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    (groundSpace (hamiltonian K Je Jm) : Set (EuclideanSpace ℂ (sites {2} K → ZMod 2))) =
      {ψ | (∀ v, starOp K v ψ = ψ) ∧ ∀ f, plaquetteOp K f ψ = ψ} :=
  coe_groundSpace_stringHamiltonian Je Jm hJe hJm _ _ fun v f => boundary_dotProduct_star K f v

/-- The operators `(1 + A_v) / 2` are projectors. -/
theorem isIdempotentElem_starProjector (v : Fin n) :
    IsIdempotentElem ((1 / 2 : ℝ) • (1 + starOp K v)) := by
  have h : ∀ ψ, starOp K v (starOp K v ψ) = ψ := fun ψ =>
    congrArg (fun T => T ψ) (starOp_mul_self K v)
  ext1 ψ
  simp only [mul_apply_eq_comp, smul_apply, add_apply, one_apply_eq_self, map_add, h,
    ContinuousLinearMap.map_smul_of_tower]
  module

/-- The operators `(1 + B_f) / 2` are projectors. -/
theorem isIdempotentElem_plaquetteProjector (f : sites {3} K) :
    IsIdempotentElem ((1 / 2 : ℝ) • (1 + plaquetteOp K f)) := by
  have h : ∀ ψ, plaquetteOp K f (plaquetteOp K f ψ) = ψ := fun ψ =>
    congrArg (fun T => T ψ) (plaquetteOp_mul_self K f)
  ext1 ψ
  simp only [mul_apply_eq_comp, smul_apply, add_apply, one_apply_eq_self, map_add, h,
    ContinuousLinearMap.map_smul_of_tower]
  module

/-- The projectors `(1 + A_v) / 2` and `(1 + B_f) / 2` commute. -/
theorem commute_starProjector_plaquetteProjector (v : Fin n) (f : sites {3} K) :
    Commute ((1 / 2 : ℝ) • (1 + starOp K v)) ((1 / 2 : ℝ) • (1 + plaquetteOp K f)) := by
  have h : ∀ ψ, starOp K v (plaquetteOp K f ψ) = plaquetteOp K f (starOp K v ψ) := fun ψ =>
    congrArg (fun T => T ψ) (commute_starOp_plaquetteOp K v f).eq
  ext1 ψ
  simp only [mul_apply_eq_comp, smul_apply, add_apply, one_apply_eq_self, map_add, h,
    ContinuousLinearMap.map_smul_of_tower]
  module

/-- The quantum-double Hamiltonian `H'` is Hermitian. -/
theorem isSelfAdjoint_doubleHamiltonian : IsSelfAdjoint (doubleHamiltonian K) := by
  rw [doubleHamiltonian, projectorHamiltonian_eq_smul_add_smul_one, add_comm]
  exact SiteString.isSelfAdjoint_smul_one_add_smul _ _ (isSelfAdjoint_hamiltonian K 1 1)

/-- A vector fixed by all the star and plaquette operators has the energy `-(|V| + |F|)` for the
quantum-double Hamiltonian: each of the projectors `(1 + A_v) / 2` and `(1 + B_f) / 2` fixes
it. -/
theorem doubleHamiltonian_apply_of_fixed (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2))
    (hA : ∀ v, starOp K v ψ = ψ) (hB : ∀ f, plaquetteOp K f ψ = ψ) :
    doubleHamiltonian K ψ = (-((n : ℝ) + (sites {3} K).card)) • ψ := by
  simp only [doubleHamiltonian, sub_apply, neg_apply, sum_apply, smul_apply, add_apply,
    one_apply_eq_self, hA, hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- The ground energy of the quantum-double Hamiltonian is `-(|V| + |F|)`. -/
theorem groundEnergy_doubleHamiltonian :
    groundEnergy (doubleHamiltonian K) = -((n : ℝ) + (sites {3} K).card) := by
  have h := isLeast_eigenvalue_smul_add_smul_one _ (by norm_num : (0 : ℝ) < 1 / 2)
    (-((Fintype.card (Fin n) + Fintype.card (sites {3} K) : ℝ) / 2)) _
    (isLeast_eigenvalue_neg_smul_sum_sub_smul_sum 1 1 one_pos one_pos (starOp K)
      (plaquetteOp K) (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
      (exists_ne_zero_fixed K))
  rw [← projectorHamiltonian_eq_smul_add_smul_one] at h
  rw [doubleHamiltonian, groundEnergy_eq_of_isLeast _ _ h, Fintype.card_fin, Fintype.card_coe]
  ring

/-- The ground states of the quantum-double Hamiltonian `H'` are the vectors fixed by all the
star operators and all the plaquette operators. -/
theorem coe_groundSpace_doubleHamiltonian :
    (groundSpace (doubleHamiltonian K) : Set (EuclideanSpace ℂ (sites {2} K → ZMod 2))) =
      {ψ | (∀ v, starOp K v ψ = ψ) ∧ ∀ f, plaquetteOp K f ψ = ψ} := by
  rw [← groundSpace_hamiltonian K 1 1 one_pos one_pos]
  exact coe_groundSpace_hamiltonian K 1 1 one_pos one_pos

end Hamiltonian

section Excitations

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- A star operator and the Pauli operator `σᶻ` of an edge anticommute when the edge is at the
vertex, and commute otherwise. -/
theorem starOp_mul_pauliZ (v : Fin n) (e : sites {2} K) :
    starOp K v * pauliZ e =
      (if v ∈ (e : Finset (Fin n)) then -1 else 1 : ℂ) • (pauliZ e * starOp K v) := by
  rw [starOp, pauliZ_eq_pauliZString, pauliXString_mul_pauliZString, dotProduct_single, mul_one]
  by_cases hv : v ∈ (e : Finset (Fin n))
  · rw [if_pos hv, if_pos hv, if_neg one_ne_zero]
  · rw [if_neg hv, if_neg hv, if_pos rfl]

/-- A plaquette operator and the Pauli operator `σˣ` of an edge anticommute when the edge is an
edge of the triangle, and commute otherwise. -/
theorem plaquetteOp_mul_pauliX (f : sites {3} K) (e : sites {2} K) :
    plaquetteOp K f * pauliX e =
      (if (e : Finset (Fin n)) ⊆ f then -1 else 1 : ℂ) • (pauliX e * plaquetteOp K f) := by
  rw [plaquetteOp, pauliX_eq_pauliXString, pauliZString_mul_pauliXString, dotProduct_single,
    mul_one]
  by_cases he : (e : Finset (Fin n)) ⊆ f
  · rw [if_pos he, if_pos he, if_neg one_ne_zero]
  · rw [if_neg he, if_neg he, if_pos rfl]

/-- A pair of electric excitations: `σᶻ` on an edge, applied to a vector fixed by all the star
and plaquette operators, gives an eigenvector of `H` whose energy is higher by `4 Je`. The star
operators of the two endpoints of the edge have changed sign. -/
theorem hamiltonian_apply_pauliZ_of_fixed (Je Jm : ℝ)
    (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2)) (hA : ∀ v, starOp K v ψ = ψ)
    (hB : ∀ f, plaquetteOp K f ψ = ψ) (e : sites {2} K) :
    hamiltonian K Je Jm (pauliZ e ψ) =
      ((-(Je * n + Jm * (sites {3} K).card) + 4 * Je : ℝ) : ℂ) • pauliZ e ψ := by
  classical
  rw [hamiltonian, neg_smul_sum_sub_smul_sum_apply_of_sign Je Jm _ _ _
    (Finset.univ.filter fun v : Fin n => v ∈ (e : Finset (Fin n))) ∅
    (fun v => by
      rw [← mul_apply_eq_comp, starOp_mul_pauliZ, smul_apply, mul_apply_eq_comp, hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun f => by
      rw [if_neg (Finset.notMem_empty f), one_smul, plaquetteOp, pauliZ_eq_pauliZString,
        ← mul_apply_eq_comp, (commute_pauliZString _ _).eq, mul_apply_eq_comp]
      exact congrArg _ (hB f)),
    Finset.filter_mem_eq_inter, Finset.univ_inter, (mem_sites.mp e.2).2, Fintype.card_fin,
    Fintype.card_coe, Finset.card_empty]
  congr 2
  push_cast
  ring

/-- A pair of magnetic excitations: `σˣ` on an edge, applied to a vector fixed by all the star
and plaquette operators, gives an eigenvector of `H` whose energy is higher by `2 Jm` for each
triangle at the edge. The plaquette operators of these triangles have changed sign. -/
theorem hamiltonian_apply_pauliX_of_fixed (Je Jm : ℝ)
    (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2)) (hA : ∀ v, starOp K v ψ = ψ)
    (hB : ∀ f, plaquetteOp K f ψ = ψ) (e : sites {2} K) :
    hamiltonian K Je Jm (pauliX e ψ) =
      ((-(Je * n + Jm * (sites {3} K).card) + 2 * Jm *
        (Finset.univ.filter fun f : sites {3} K => (e : Finset (Fin n)) ⊆ f).card : ℝ) : ℂ) •
        pauliX e ψ := by
  classical
  rw [hamiltonian, neg_smul_sum_sub_smul_sum_apply_of_sign Je Jm _ _ _ ∅
    (Finset.univ.filter fun f : sites {3} K => (e : Finset (Fin n)) ⊆ f)
    (fun v => by
      rw [if_neg (Finset.notMem_empty v), one_smul, starOp, pauliX_eq_pauliXString,
        ← mul_apply_eq_comp, (commute_pauliXString _ _).eq, mul_apply_eq_comp]
      exact congrArg _ (hA v))
    (fun f => by
      rw [← mul_apply_eq_comp, plaquetteOp_mul_pauliX, smul_apply, mul_apply_eq_comp, hB]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]),
    Fintype.card_fin, Fintype.card_coe, Finset.card_empty]
  congr 2
  push_cast
  ring

end Excitations

section Unique

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- A vector fixed by the star operators has the same coefficient at a bit string `y` and at `y`
with the bits flipped along any sum of stars. -/
theorem ofLp_add_sum_star (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2))
    (hA : ∀ v, starOp K v ψ = ψ) (c : Fin n → ZMod 2) (y : sites {2} K → ZMod 2) :
    ψ.ofLp (y + ∑ v, c v • fun e : sites {2} K =>
      if v ∈ (e : Finset (Fin n)) then (1 : ZMod 2) else 0) = ψ.ofLp y := by
  classical
  suffices h : ∀ s : Finset (Fin n), ψ.ofLp (y + ∑ v ∈ s, c v • fun e : sites {2} K =>
      if v ∈ (e : Finset (Fin n)) then (1 : ZMod 2) else 0) = ψ.ofLp y from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, add_zero]
  | insert v s hv ih =>
    rw [Finset.sum_insert hv, add_comm (c v • _), ← add_assoc]
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (c v) with h0 | h1
    · rw [h0, zero_smul, add_zero]
      exact ih
    · rw [h1, one_smul, (pauliXString_apply_eq_self_iff _ ψ).mp (hA v)]
      exact ih

/-- When every edge that misses a vertex `v₀` spans a triangle with `v₀`, a bit string that has
an even number of bits `1` around every triangle is a sum of stars: a vector fixed by the star
operators has the same coefficient there as at the zero bit string. -/
theorem ofLp_eq_ofLp_zero (v₀ : Fin n)
    (h : ∀ e ∈ sites {2} K, v₀ ∉ e → insert v₀ e ∈ K.faces)
    (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2)) (hA : ∀ v, starOp K v ψ = ψ)
    (x : sites {2} K → ZMod 2)
    (hx : ∀ f : sites {3} K,
      (fun e : sites {2} K => if (e : Finset (Fin n)) ⊆ f then (1 : ZMod 2) else 0) ⬝ᵥ x = 0) :
    ψ.ofLp x = ψ.ofLp 0 := by
  classical
  -- the bit of the edge from `v₀` to `v`
  set c : Fin n → ZMod 2 := fun v =>
    if hv : ({v₀, v} : Finset (Fin n)) ∈ sites {2} K then x ⟨_, hv⟩ else 0 with hc
  set s : sites {2} K → ZMod 2 := ∑ v, c v • fun e : sites {2} K =>
    if v ∈ (e : Finset (Fin n)) then (1 : ZMod 2) else 0 with hs
  have hs_apply : ∀ e : sites {2} K, s e = ∑ v ∈ (e : Finset (Fin n)), c v := by
    intro e
    rw [hs, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hc0 : c v₀ = 0 := by
    rw [hc]
    refine dif_neg fun hv => ?_
    have h2 := (mem_sites.mp hv).2
    rw [Finset.pair_eq_singleton, Finset.card_singleton] at h2
    exact absurd h2 (by norm_num)
  -- `x + s` vanishes on the edges at `v₀`
  have hy0 : ∀ e : sites {2} K, v₀ ∈ (e : Finset (Fin n)) → x e + s e = 0 := by
    intro e he
    obtain ⟨i, j, hij, hij'⟩ := Finset.card_eq_two.mp (mem_sites.mp e.2).2
    obtain ⟨w, hw, hew⟩ : ∃ w, v₀ ≠ w ∧ (e : Finset (Fin n)) = {v₀, w} := by
      rw [hij', Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨j, hij, hij'⟩
      · exact ⟨i, hij.symm, hij'.trans (Finset.pair_comm _ _)⟩
    have hcw : c w = x e := by
      have hmem : ({v₀, w} : Finset (Fin n)) ∈ sites {2} K := hew ▸ e.2
      rw [hc]
      simp only
      rw [dif_pos hmem]
      exact congrArg x (Subtype.ext hew.symm)
    rw [hs_apply, hew, Finset.sum_pair hw, hc0, zero_add, hcw]
    exact CharTwo.add_self_eq_zero _
  -- `x + s` has an even number of bits `1` around every triangle
  have hyf : ∀ f : sites {3} K,
      (fun e : sites {2} K => if (e : Finset (Fin n)) ⊆ f then (1 : ZMod 2) else 0) ⬝ᵥ
        (x + s) = 0 := by
    intro f
    rw [dotProduct_add, hx f, zero_add, hs, dotProduct_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [dotProduct_smul, boundary_dotProduct_star K f v, smul_zero]
  have hy : x + s = 0 := by
    funext e
    by_cases he : v₀ ∈ (e : Finset (Fin n))
    · exact hy0 e he
    · have he2 := (mem_sites.mp e.2).2
      have hf : insert v₀ (e : Finset (Fin n)) ∈ sites {3} K :=
        mem_sites.mpr ⟨h e e.2 he, by rw [Finset.card_insert_of_notMem he, he2]; rfl⟩
      have h1 := hyf ⟨_, hf⟩
      rw [dotProduct, Finset.sum_eq_single e] at h1
      · rwa [if_pos (Finset.subset_insert _ _), one_mul] at h1
      · intro e' _ hne
        by_cases hsub : (e' : Finset (Fin n)) ⊆ insert v₀ (e : Finset (Fin n))
        · by_cases he' : v₀ ∈ (e' : Finset (Fin n))
          · rw [Pi.add_apply, hy0 e' he', mul_zero]
          · refine absurd (Subtype.ext (Finset.eq_of_subset_of_card_le
              ((Finset.subset_insert_iff_of_notMem he').mp hsub) ?_)) hne
            rw [he2, (mem_sites.mp e'.2).2]
        · rw [if_neg hsub, zero_mul]
      · exact fun he' => absurd (Finset.mem_univ e) he'
  have hxs : x = 0 + s := by
    rw [zero_add]
    funext e
    have h1 := congrFun hy e
    rw [Pi.add_apply, Pi.zero_apply] at h1
    exact (CharTwo.add_eq_zero.mp h1)
  rw [hxs, hs, ofLp_add_sum_star K ψ hA c 0]

/-- When every edge that misses a vertex `v₀` spans a triangle with `v₀`, the toric code has a
unique ground state up to scalars. -/
theorem finrank_groundSpace_hamiltonian (v₀ : Fin n)
    (h : ∀ e ∈ sites {2} K, v₀ ∉ e → insert v₀ e ∈ K.faces) (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    Module.finrank ℂ (groundSpace (hamiltonian K Je Jm)) = 1 := by
  classical
  obtain ⟨φ, hφ0, hφA, hφB⟩ := exists_ne_zero_fixed K
  have hmem : ∀ ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2),
      ψ ∈ groundSpace (hamiltonian K Je Jm) ↔
        (∀ v, starOp K v ψ = ψ) ∧ ∀ f, plaquetteOp K f ψ = ψ :=
    fun ψ => Set.ext_iff.mp (coe_groundSpace_hamiltonian K Je Jm hJe hJm) ψ
  have key : ∀ ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2), (∀ v, starOp K v ψ = ψ) →
      (∀ f, plaquetteOp K f ψ = ψ) → ∀ x : sites {2} K → ZMod 2,
      ψ.ofLp x = if ∀ f : sites {3} K,
        (fun e : sites {2} K => if (e : Finset (Fin n)) ⊆ f then (1 : ZMod 2) else 0) ⬝ᵥ x = 0
        then ψ.ofLp 0 else 0 := by
    intro ψ hA hB x
    split_ifs with hx
    · exact ofLp_eq_ofLp_zero K v₀ h ψ hA x hx
    · obtain ⟨f, hf⟩ := not_forall.mp hx
      exact (pauliZString_apply_eq_self_iff _ ψ).mp (hB f) x hf
  have hφ00 : φ.ofLp 0 ≠ 0 := by
    intro h0
    apply hφ0
    ext x
    rw [key φ hφA hφB x, h0, ite_self]
    rfl
  rw [finrank_eq_one_iff']
  refine ⟨⟨φ, (hmem φ).mpr ⟨hφA, hφB⟩⟩, fun h0 => hφ0 (congrArg Subtype.val h0), ?_⟩
  rintro ⟨ψ, hψ⟩
  obtain ⟨hψA, hψB⟩ := (hmem ψ).mp hψ
  refine ⟨ψ.ofLp 0 / φ.ofLp 0, Subtype.ext ?_⟩
  ext x
  simp only [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
  rw [key ψ hψA hψB x, key φ hφA hφB x]
  split_ifs
  · field_simp
  · rw [mul_zero]

end Unique

section Points

variable (n : ℕ)

/-- The complex of `n` points has no edge. -/
theorem sites_two_bot : sites {2} (⊥ : AbstractSimplicialComplex (Fin n)) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
  obtain ⟨⟨v, rfl⟩, h2⟩ := mem_sites.mp ht
  simp at h2

/-- The complex of `n` points has no triangle. -/
theorem sites_three_bot : sites {3} (⊥ : AbstractSimplicialComplex (Fin n)) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
  obtain ⟨⟨v, rfl⟩, h2⟩ := mem_sites.mp ht
  simp at h2

/-- On the complex of `n` points the star operators are the identity: no edge is flipped. -/
theorem starOp_bot (v : Fin n) : starOp (⊥ : AbstractSimplicialComplex (Fin n)) v = 1 := by
  have h0 : (fun e : sites {2} (⊥ : AbstractSimplicialComplex (Fin n)) =>
      if v ∈ (e : Finset (Fin n)) then (1 : ZMod 2) else 0) = 0 :=
    funext fun e => (Finset.eq_empty_iff_forall_notMem.mp (sites_two_bot n) _ e.2).elim
  rw [starOp, h0, pauliXString_zero]

/-- On the complex of `n` points the Hamiltonian of the toric code is `-Je n`: each point
contributes `-Je`, and there is no triangle. -/
theorem hamiltonian_bot (Je Jm : ℝ) :
    hamiltonian (⊥ : AbstractSimplicialComplex (Fin n)) Je Jm = (-(Je * n)) • 1 := by
  have : IsEmpty (sites {3} (⊥ : AbstractSimplicialComplex (Fin n))) :=
    ⟨fun f => Finset.eq_empty_iff_forall_notMem.mp (sites_three_bot n) _ f.2⟩
  simp only [hamiltonian, starOp_bot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.univ_eq_empty, Finset.sum_empty, smul_zero, sub_zero, ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- On the complex of `n` points the quantum-double Hamiltonian is `-n`: each point contributes
the projector `(1 + 1) / 2 = 1`. -/
theorem doubleHamiltonian_bot :
    doubleHamiltonian (⊥ : AbstractSimplicialComplex (Fin n)) = (-(n : ℝ)) • 1 := by
  have : IsEmpty (sites {3} (⊥ : AbstractSimplicialComplex (Fin n))) :=
    ⟨fun f => Finset.eq_empty_iff_forall_notMem.mp (sites_three_bot n) _ f.2⟩
  simp only [doubleHamiltonian, starOp_bot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero, ← Nat.cast_smul_eq_nsmul ℝ]
  module

end Points

section Schema

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The Hamiltonian that the toric code schema gives a triangulation of a closed surface is
`-Je ∑ A_v - Jm ∑ B_f`. -/
theorem toricCode_hamiltonian (hK : IsSurfaceComplex K) (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    (HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian K =
      -(Je • ∑ v, starOp K v) - Jm • ∑ f, plaquetteOp K f :=
  (HamiltonianSchema.toricCode Je Jm hJe hJm).2.1 K hK

/-- The Hamiltonian that the quantum-double schema gives a triangulation of a closed surface
is
`-∑ (1 + A_v) / 2 - ∑ (1 + B_f) / 2`. -/
theorem double_hamiltonian (hK : IsSurfaceComplex K) :
    double.1.hamiltonian K =
      -(∑ v, (1 / 2 : ℝ) • (1 + starOp K v)) - ∑ f, (1 / 2 : ℝ) • (1 + plaquetteOp K f) :=
  double.2 K hK

/-- The Hamiltonians of the toric code schema are Hermitian. -/
theorem isSelfAdjoint_toricCode_hamiltonian (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    IsSelfAdjoint ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian K) :=
  (HamiltonianSchema.toricCode Je Jm hJe hJm).1.isSelfAdjoint_hamiltonian K

/-- The Hamiltonians of the toric code schema are `1`-local: each term acts on the edges in the
closed star of a vertex or of a triangle. -/
theorem isSiteLocal_toricCode_hamiltonian (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    IsSiteLocal 2 {2} K 1 ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian K) :=
  (HamiltonianSchema.toricCode Je Jm hJe hJm).1.isSiteLocal_hamiltonian K

/-- The first relation with its constants: for equal couplings `J` the Hamiltonian of the toric
code schema is `2 J` times that of the quantum-double schema plus `J (|V| + |F|)`. -/
theorem toricCode_hamiltonian_eq_smul_double (hK : IsSurfaceComplex K) (J : ℝ) (hJ : 0 < J) :
    (HamiltonianSchema.toricCode J J hJ hJ).1.hamiltonian K =
      (2 * J) • double.1.hamiltonian K + (J * (n + (sites {3} K).card)) • 1 := by
  rw [(HamiltonianSchema.toricCode J J hJ hJ).2.1 K hK, double.2 K hK]
  exact hamiltonian_eq_smul_doubleHamiltonian K J

/-- The second relation: the Hamiltonians of the toric code schema and of the quantum-double
schema have the same ground space, for all positive couplings. -/
theorem groundSpace_toricCode_hamiltonian (hK : IsSurfaceComplex K) (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    groundSpace ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian K) =
      groundSpace (double.1.hamiltonian K) :=
  (HamiltonianSchema.toricCode Je Jm hJe hJm).2.2.2 K hK

/-- The ground space of the toric code does not depend on the positive couplings. -/
theorem groundSpace_toricCode_hamiltonian_eq (hK : IsSurfaceComplex K) (Je Jm Je' Jm' : ℝ)
    (hJe : 0 < Je) (hJm : 0 < Jm)
    (hJe' : 0 < Je') (hJm' : 0 < Jm') :
    groundSpace ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian K) =
      groundSpace ((HamiltonianSchema.toricCode Je' Jm' hJe' hJm').1.hamiltonian K) :=
  ((HamiltonianSchema.toricCode Je Jm hJe hJm).2.2.2 K hK).trans
    ((HamiltonianSchema.toricCode Je' Jm' hJe' hJm').2.2.2 K hK).symm

/-- The ground states of the Hamiltonian of the toric code schema are the vectors fixed by all
the star operators and all the plaquette operators. -/
theorem coe_groundSpace_toricCode_hamiltonian (hK : IsSurfaceComplex K) (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    (groundSpace ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian K) :
        Set (EuclideanSpace ℂ (sites {2} K → Fin 2))) =
      {ψ | (∀ v, starOp K v ψ = ψ) ∧ ∀ f, plaquetteOp K f ψ = ψ} := by
  rw [(HamiltonianSchema.toricCode Je Jm hJe hJm).2.1 K hK]
  exact coe_groundSpace_hamiltonian K Je Jm hJe hJm

/-- The toric code schemas of different couplings `Je` are different: on the boundary of the
tetrahedron the term of the vertex `0` flips the edges at `0` with the coefficient `-Je`. -/
theorem toricCode_ne (Je Je' Jm Jm' : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) (hJe' : 0 < Je')
    (hJm' : 0 < Jm') (h : Je ≠ Je') :
    (HamiltonianSchema.toricCode Je Jm hJe hJm).1 ≠
      (HamiltonianSchema.toricCode Je' Jm' hJe' hJm').1 := by
  intro hS
  let K := AbstractSimplicialComplex.simplexBoundaryB 2
  let p : starSites {2} K {(0 : Fin 4)} → ZMod 2 := fun e =>
    if {(0 : Fin 4)} ⊆ ((e : sites {2} K) : Finset (Fin 4)) then 1 else 0
  have he : ({0, 1} : Finset (Fin 4)) ∈ sites {2} K := mem_sites.2
    ⟨AbstractSimplicialComplex.mem_faces_simplexBoundary.2
      ⟨Finset.insert_nonempty _ _, by decide⟩, by decide⟩
  have hes : (⟨_, he⟩ : sites {2} K) ∈ starSites {2} K {0} := mem_starSites.2
    (AbstractSimplicialComplex.mem_faces_simplexBoundary.2
      ⟨⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩,
        show ({0, 1} : Finset (Fin 4)) ∪ {0} ≠ Finset.univ by decide⟩)
  have hp : p ≠ 0 := fun hp0 => by
    have := congrFun hp0 ⟨⟨_, he⟩, hes⟩
    simp [p] at this
  have key : ∀ a b : ℝ, (schema 0 a 0 b).localTerm K {0} p 0 = (a : ℂ) := fun a b => by
    rw [show (schema 0 a 0 b).localTerm K {0} = localTerm K 0 a 0 b {0} from
      HamiltonianSchema.ofRule_localTerm isSurfaceComplex_simplexBoundary {0}]
    rw [localTerm, if_pos (K.singleton_mem 0), if_pos (Finset.card_singleton _)]
    refine (SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliXString_apply 0 a
      (fun e : starSites {2} K {(0 : Fin 4)} =>
        if {(0 : Fin 4)} ⊆ ((e : sites {2} K) : Finset (Fin 4)) then (1 : ZMod 2) else 0)
      p 0).trans ?_
    rw [if_neg hp, if_pos (zero_add _).symm, zero_add]
  have h1 : (schema 0 (-Je) 0 (-Jm)).localTerm K {0} p 0 =
      (schema 0 (-Je') 0 (-Jm')).localTerm K {0} p 0 :=
    congrArg (fun S : HamiltonianSchema 2 {2} => S.localTerm K {0} p 0) hS
  rw [key, key, Complex.ofReal_inj, neg_inj] at h1
  exact h h1

/-- The term of an edge, and of every set of two vertices, is zero. -/
theorem localTerm_of_card_two (a₀ a₁ b₀ b₁ : ℝ) {s : Finset (Fin n)} (hs : s.card = 2) :
    localTerm K a₀ a₁ b₀ b₁ s = 0 :=
  localTerm_of_card K a₀ a₁ b₀ b₁ (by rintro ⟨-, h | h⟩ <;> omega)

/-- The entries of the term of a vertex `v`: `a₀` on the diagonal, and `a₁` between two
configurations of the edges of the closed star that differ exactly at the edges at `v`. -/
theorem localTerm_singleton_apply (a₀ a₁ b₀ b₁ : ℝ) (v : Fin n)
    (x y : starSites {2} K {v} → ZMod 2) :
    localTerm K a₀ a₁ b₀ b₁ {v} x y =
      (if x = y then (a₀ : ℂ) else 0) +
        if (∀ e, x e = if v ∈ ((e : sites {2} K) : Finset (Fin n)) then y e + 1 else y e) then
          (a₁ : ℂ) else 0 := by
  have h : x = y + (fun e : starSites {2} K {v} =>
      if {v} ⊆ ((e : sites {2} K) : Finset (Fin n)) then (1 : ZMod 2) else 0) ↔
      ∀ e, x e = if v ∈ ((e : sites {2} K) : Finset (Fin n)) then y e + 1 else y e := by
    rw [funext_iff]
    refine forall_congr' fun e => ?_
    rw [Pi.add_apply]
    simp only [Finset.singleton_subset_iff]
    split_ifs
    · rfl
    · rw [add_zero]
  rw [localTerm, if_pos (K.singleton_mem v), if_pos (Finset.card_singleton v),
    SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliXString_apply]
  simp only [h]

/-- The term of a triangle is diagonal in the configurations of the edges of its closed
star. -/
theorem localTerm_triangle_apply_of_ne (a₀ a₁ b₀ b₁ : ℝ) (f : sites {3} K)
    {x y : starSites {2} K f → ZMod 2} (hxy : x ≠ y) : localTerm K a₀ a₁ b₀ b₁ f x y = 0 := by
  have hf := mem_sites.mp f.2
  have hf3 : (f : Finset (Fin n)).card = 3 := hf.2
  rw [localTerm, if_pos hf.1, if_neg (by rw [hf3]; decide), if_pos hf3,
    SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliZString_apply, if_neg hxy]

/-- The entry of the term of a triangle at the configuration with all edges in the state `0`
is `b₀ + b₁`. -/
theorem localTerm_triangle_apply_zero (a₀ a₁ b₀ b₁ : ℝ) (f : sites {3} K) :
    localTerm K a₀ a₁ b₀ b₁ f 0 0 = (b₀ : ℂ) + b₁ := by
  have hf := mem_sites.mp f.2
  have hf3 : (f : Finset (Fin n)).card = 3 := hf.2
  rw [localTerm, if_pos hf.1, if_neg (by rw [hf3]; decide), if_pos hf3,
    SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliZString_apply, if_pos rfl,
    dotProduct_zero, if_pos rfl]

/-- On a triangulation `T` of a closed surface, the qubits of the toric
code schema sit on the simplices of `T` with two vertices, its plaquette operators belong to
the simplices with three vertices, its Hamiltonian is `-Je ∑ A_v - Jm ∑ B_f` and has the ground
space of the quantum-double Hamiltonian. -/
theorem toricCode_triangulation {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (T : TriangulationB Y)
    (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    (∀ t : Finset (Fin T.numVertices), t ∈ sites {2} T.complex ↔ t ∈ T.faces ∧ t.card = 2) ∧
      (∀ t : Finset (Fin T.numVertices), t ∈ sites {3} T.complex ↔ t ∈ T.faces ∧ t.card = 3) ∧
      (HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian T.complex =
        -(Je • ∑ v, starOp T.complex v) - Jm • ∑ f, plaquetteOp T.complex f ∧
      groundSpace ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian T.complex) =
        groundSpace (double.1.hamiltonian T.complex) :=
  ⟨fun _ => mem_sites, fun _ => mem_sites,
    (HamiltonianSchema.toricCode Je Jm hJe hJm).2.1 _ (isSurfaceComplex_complex T),
    (HamiltonianSchema.toricCode Je Jm hJe hJm).2.2.2 _ (isSurfaceComplex_complex T)⟩

end Schema

section Tetrahedron

/-- The edges of the boundary of the tetrahedron are the sets of two of its four vertices. -/
theorem mem_sites_two_tetrahedron (t : Finset (Fin 4)) :
    t ∈ sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2) ↔ t.card = 2 := by
  rw [mem_sites, AbstractSimplicialComplex.mem_faces_simplexBoundary]
  refine ⟨fun h => h.2, fun h => ⟨⟨Finset.card_pos.mp (by rw [h]; norm_num), ?_⟩, h⟩⟩
  rintro rfl
  simp at h

/-- The triangles of the boundary of the tetrahedron are the sets of three of its four
vertices. -/
theorem mem_sites_three_tetrahedron (t : Finset (Fin 4)) :
    t ∈ sites {3} (AbstractSimplicialComplex.simplexBoundaryB 2) ↔ t.card = 3 := by
  rw [mem_sites, AbstractSimplicialComplex.mem_faces_simplexBoundary]
  refine ⟨fun h => h.2, fun h => ⟨⟨Finset.card_pos.mp (by rw [h]; norm_num), ?_⟩, h⟩⟩
  rintro rfl
  simp at h

/-- The boundary of the tetrahedron has six edges. -/
theorem card_sites_two_tetrahedron :
    (sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2)).card = 6 := by
  have h : sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2) =
      (Finset.univ : Finset (Fin 4)).powersetCard 2 := by
    ext t
    rw [mem_sites_two_tetrahedron, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨Finset.subset_univ t, h⟩, fun h => h.2⟩
  rw [h, Finset.card_powersetCard]
  rfl

/-- The boundary of the tetrahedron has four triangles. -/
theorem card_sites_three_tetrahedron :
    (sites {3} (AbstractSimplicialComplex.simplexBoundaryB 2)).card = 4 := by
  have h : sites {3} (AbstractSimplicialComplex.simplexBoundaryB 2) =
      (Finset.univ : Finset (Fin 4)).powersetCard 3 := by
    ext t
    rw [mem_sites_three_tetrahedron, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨Finset.subset_univ t, h⟩, fun h => h.2⟩
  rw [h, Finset.card_powersetCard]
  rfl

/-- On the boundary of the tetrahedron the ground energy of the toric code is `-4 (Je + Jm)`:
there are four vertices and four triangles. -/
theorem groundEnergy_hamiltonian_tetrahedron (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundEnergy (hamiltonian (AbstractSimplicialComplex.simplexBoundaryB 2) Je Jm) =
      -(4 * (Je + Jm)) := by
  rw [groundEnergy_hamiltonian _ Je Jm hJe hJm, card_sites_three_tetrahedron]
  push_cast
  ring

/-- On the boundary of the tetrahedron the basis vector of the zero bit string is not a ground
state of the toric code: the star operator of the vertex `0` flips the three edges at `0`. -/
theorem single_zero_notMem_groundSpace_tetrahedron (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    EuclideanSpace.single (0 : sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2) → ZMod 2)
        (1 : ℂ) ∉
      groundSpace (hamiltonian (AbstractSimplicialComplex.simplexBoundaryB 2) Je Jm) := by
  intro h
  have h1 := ((Set.ext_iff.mp (coe_groundSpace_hamiltonian _ Je Jm hJe hJm) _).mp h).1 0
  have h2 := congrArg (fun ψ : EuclideanSpace ℂ
    (sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2) → ZMod 2) => ψ.ofLp 0) h1
  have he : ({0, 1} : Finset (Fin 4)) ∈ sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2) :=
    (mem_sites_two_tetrahedron _).mpr (by decide)
  simp only [starOp_apply, PiLp.single_apply, if_true] at h2
  rw [if_neg, eq_comm] at h2
  · exact one_ne_zero h2
  · intro h0
    have h3 := congrFun h0 ⟨_, he⟩
    simp at h3

/-- The complex of the triangulation of the sphere `S²` by the boundary of the tetrahedron. -/
theorem complex_sphereTriangulation :
    (Manifold.sphereTriangulation 2).complex = AbstractSimplicialComplex.simplexBoundaryB 2 :=
  rfl

/-- On the sphere `S²` triangulated by the boundary of the tetrahedron, the ground energy of the
Hamiltonian of the toric code schema is `-4 (Je + Jm)`. -/
theorem groundEnergy_toricCode_sphere (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundEnergy ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian
      (Manifold.sphereTriangulation 2).complex) = -(4 * (Je + Jm)) := by
  rw [(HamiltonianSchema.toricCode Je Jm hJe hJm).2.1 (Manifold.sphereTriangulation 2).complex
    isSurfaceComplex_simplexBoundary]
  exact groundEnergy_hamiltonian_tetrahedron Je Jm hJe hJm

/-- On the boundary of the tetrahedron the toric code has a unique ground state up to scalars:
the surface is a sphere. -/
theorem finrank_groundSpace_hamiltonian_tetrahedron (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    Module.finrank ℂ
      (groundSpace (hamiltonian (AbstractSimplicialComplex.simplexBoundaryB 2) Je Jm)) = 1 := by
  refine finrank_groundSpace_hamiltonian _ 0 (fun e he h0 => ?_) Je Jm hJe hJm
  rw [AbstractSimplicialComplex.mem_faces_simplexBoundary]
  refine ⟨Finset.insert_nonempty _ _, fun hu => ?_⟩
  have h1 := congrArg Finset.card hu
  rw [Finset.card_insert_of_notMem h0, (mem_sites_two_tetrahedron e).mp he] at h1
  simp at h1

/-- On the sphere `S²` triangulated by the boundary of the tetrahedron, the Hamiltonian of the
toric code schema has a unique ground state up to scalars. -/
theorem finrank_groundSpace_toricCode_sphere (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    Module.finrank ℂ (groundSpace ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian
      (Manifold.sphereTriangulation 2).complex)) = 1 := by
  rw [(HamiltonianSchema.toricCode Je Jm hJe hJm).2.1 (Manifold.sphereTriangulation 2).complex
    isSurfaceComplex_simplexBoundary]
  exact finrank_groundSpace_hamiltonian_tetrahedron Je Jm hJe hJm

end Tetrahedron

section QuantumDouble

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  (T : TriangulationB Y) (o : T.Orientation 2)
  (rev : T.Simplex 1 → Bool)

/-- The quantum-double schema in Pauli form gives Kitaev's quantum double model of the group with
two elements: on a triangulation, whatever the orientations of its edges and triangles, reading
the generator of the group as the bit `1` carries the Hamiltonian of Kitaev's model to the
Hamiltonian of the schema. -/
theorem double_hamiltonian_quantumDouble
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2))) :
    QuantumDouble.bitsIsometry T (quantumDoubleHamiltonian T o rev (Multiplicative (ZMod 2)) ψ) =
      double.1.hamiltonian T.complex (QuantumDouble.bitsIsometry T ψ) :=
  (QuantumDouble.bitsIsometry_quantumDoubleHamiltonian T o rev ψ).trans
    (congrArg (fun H : EuclideanSpace ℂ (sites {2} T.complex → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (sites {2} T.complex → ZMod 2) => H (QuantumDouble.bitsIsometry T ψ))
      (double.2 T.complex (isSurfaceComplex_complex T)).symm)

/-- The ground states of the toric code on a triangulation are the ground states of Kitaev's
quantum double model of the group with two elements, for all positive couplings. -/
theorem bitsIsometry_mem_groundSpace_toricCode (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2))) :
    QuantumDouble.bitsIsometry T ψ ∈
        groundSpace ((HamiltonianSchema.toricCode Je Jm hJe hJm).1.hamiltonian T.complex) ↔
      ψ ∈ groundSpace (quantumDoubleHamiltonian T o rev (Multiplicative (ZMod 2))) := by
  rw [(HamiltonianSchema.toricCode Je Jm hJe hJm).2.2.2 _ (isSurfaceComplex_complex T),
    double.2 _ (isSurfaceComplex_complex T)]
  exact QuantumDouble.bitsIsometry_mem_groundSpace_iff T o rev ψ

end QuantumDouble

end ToricCodeSchemaTest

end Quantum
