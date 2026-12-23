import Canon.Quantum.HamiltonianSchema
import Canon.Quantum.PauliString
import Canon.Quantum.GroundSpace
import Canon.Lemmas.Quantum.StringHamiltonian
import Canon.Lemmas.Quantum.EdgeParity
import Canon.Lemmas.Quantum.SiteString
import Canon.Lemmas.Quantum.StarIsoSum

/-!
# The toric code as a Hamiltonian schema

The toric code puts one qubit on each edge of a triangulated closed surface. A vertex `v` has
the star operator `A_v`, the product of the Pauli operators `σˣ` over the edges at `v`, and a
triangle `f` has the plaquette operator `B_f`, the product of the Pauli operators `σᶻ` over the
three edges of `f`. For couplings `Je, Jm > 0` the Hamiltonian is `H = -Je ∑ A_v - Jm ∑ B_f`.
On the same qubits the quantum double of the group `ℤ/2` has the Hamiltonian
`H' = -∑ (1 + A_v) / 2 - ∑ (1 + B_f) / 2`, built from commuting projectors.

Both rules are Hamiltonian schemas (`Quantum.HamiltonianSchema`) of local dimension `2` with the
qubits on the edges, so they give a system to every triangulation of a closed surface, with
complex `K` on the vertices `0, …, n - 1` (`Quantum.IsSurfaceComplex`); the operators make
sense on every complex: the edges of `K` are `Quantum.sites {2} K` and its triangles are
`Quantum.sites {3} K`. The term of a vertex or of a triangle acts on the edges of its closed
star. The bit strings on the edges are written with values in `ZMod 2`, which is `Fin 2`.

## Main definitions

* `Quantum.HamiltonianSchema.toricCode.starOp`, `Quantum.HamiltonianSchema.toricCode.plaquetteOp`:
  the operators `A_v` and `B_f`.
* `Quantum.HamiltonianSchema.toricCode.hamiltonian`,
  `Quantum.HamiltonianSchema.toricCode.doubleHamiltonian`: the Hamiltonians `H` and `H'`.
* `Quantum.HamiltonianSchema.toricCode.schema`: the schema with the term `a₀ + a₁ A_v` at each
  vertex and `b₀ + b₁ B_f` at each triangle.
* `Quantum.HamiltonianSchema.toricCode.double`: the quantum-double schema of `ℤ/2`.
* `Quantum.HamiltonianSchema.toricCode`: the toric code schema, with its two relations to the
  quantum-double schema.

## Main results

* `Quantum.HamiltonianSchema.toricCode.schema_hamiltonian`: the Hamiltonian of `schema`.
* `Quantum.HamiltonianSchema.toricCode.hamiltonian_eq_smul_doubleHamiltonian`: for equal
  couplings `J`, `H = 2 J H' + J (|V| + |F|)`.
* `Quantum.HamiltonianSchema.toricCode.groundSpace_hamiltonian`: `H` and `H'` have the same
  ground space.
-/

namespace Quantum

namespace HamiltonianSchema

namespace toricCode

section Operators

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The star operator `A_v` of the vertex `v` of the complex `K`, on the register with one qubit
on each edge of `K`: the product of the Pauli operators `σˣ` over the edges that contain `v`. -/
noncomputable def starOp (v : Fin n) :
    EuclideanSpace ℂ (sites {2} K → ZMod 2) →L[ℂ] EuclideanSpace ℂ (sites {2} K → ZMod 2) :=
  pauliXString fun e => if v ∈ (e : Finset (Fin n)) then 1 else 0

/-- The plaquette operator `B_f` of the triangle `f` of the complex `K`, on the register with one
qubit on each edge of `K`: the product of the Pauli operators `σᶻ` over the three edges of
`f`. -/
noncomputable def plaquetteOp (f : sites {3} K) :
    EuclideanSpace ℂ (sites {2} K → ZMod 2) →L[ℂ] EuclideanSpace ℂ (sites {2} K → ZMod 2) :=
  pauliZString fun e => if (e : Finset (Fin n)) ⊆ f then 1 else 0

/-- The Hamiltonian `H = -Je ∑ A_v - Jm ∑ B_f` of the toric code on the complex `K`: the sums run
over the vertices `v` and the triangles `f` of `K`. -/
noncomputable def hamiltonian (Je Jm : ℝ) :
    EuclideanSpace ℂ (sites {2} K → ZMod 2) →L[ℂ] EuclideanSpace ℂ (sites {2} K → ZMod 2) :=
  -(Je • ∑ v, starOp K v) - Jm • ∑ f, plaquetteOp K f

/-- The quantum-double Hamiltonian `H' = -∑ (1 + A_v) / 2 - ∑ (1 + B_f) / 2` of the group `ℤ/2`
on the complex `K`, built from the projectors `(1 + A_v) / 2` and `(1 + B_f) / 2`. -/
noncomputable def doubleHamiltonian :
    EuclideanSpace ℂ (sites {2} K → ZMod 2) →L[ℂ] EuclideanSpace ℂ (sites {2} K → ZMod 2) :=
  -(∑ v, (1 / 2 : ℝ) • (1 + starOp K v)) - ∑ f, (1 / 2 : ℝ) • (1 + plaquetteOp K f)

open Classical in
/-- The term of the set `s` of vertices of `K` in the rule with the coefficients `a₀`, `a₁`,
`b₀`, `b₁`, a matrix on the qubits of the edges in the closed star of `s`: for a vertex it is
`a₀ + a₁ A`, with the product `A` of the `σˣ` over the edges that contain the vertex; for a
triangle it is `b₀ + b₁ B`, with the product `B` of the `σᶻ` over the edges of the triangle;
every other set has the term `0`. -/
noncomputable def localTerm (a₀ a₁ b₀ b₁ : ℝ) (s : Finset (Fin n)) :
    Matrix (starSites {2} K s → ZMod 2) (starSites {2} K s → ZMod 2) ℂ :=
  if s ∈ K.faces then
    if s.card = 1 then
      (Matrix.toEuclideanCLM (n := starSites {2} K s → ZMod 2) (𝕜 := ℂ)).symm
        (a₀ • 1 + a₁ • pauliXString fun e : starSites {2} K s =>
          if s ⊆ ((e : sites {2} K) : Finset (Fin n)) then 1 else 0)
    else if s.card = 3 then
      (Matrix.toEuclideanCLM (n := starSites {2} K s → ZMod 2) (𝕜 := ℂ)).symm
        (b₀ • 1 + b₁ • pauliZString fun e : starSites {2} K s =>
          if ((e : sites {2} K) : Finset (Fin n)) ⊆ s then 1 else 0)
    else 0
  else 0

end Operators

section Laws

variable {n m : ℕ} (K : AbstractSimplicialComplex (Fin n)) (a₀ a₁ b₀ b₁ : ℝ)

/-- The terms are Hermitian. -/
theorem isHermitian_localTerm (s : Finset (Fin n)) : (localTerm K a₀ a₁ b₀ b₁ s).IsHermitian := by
  unfold localTerm
  split_ifs
  · exact SiteString.isHermitian_toEuclideanCLM_symm
      (SiteString.isSelfAdjoint_smul_one_add_smul a₀ a₁ (star_pauliXString _))
  · exact SiteString.isHermitian_toEuclideanCLM_symm
      (SiteString.isSelfAdjoint_smul_one_add_smul b₀ b₁ (star_pauliZString _))
  · exact Matrix.isHermitian_zero
  · exact Matrix.isHermitian_zero

/-- A set of vertices that is not a simplex has the term `0`. -/
theorem localTerm_of_notMem {s : Finset (Fin n)} (hs : s ∉ K.faces) :
    localTerm K a₀ a₁ b₀ b₁ s = 0 :=
  if_neg hs

/-- A set of vertices that is neither a vertex nor a triangle has the term `0`. -/
theorem localTerm_of_card {s : Finset (Fin n)}
    (hs : ¬(s ∈ K.faces ∧ (s.card = 1 ∨ s.card = 3))) : localTerm K a₀ a₁ b₀ b₁ s = 0 := by
  unfold localTerm
  split_ifs with h1 h2 h3
  · exact absurd ⟨h1, Or.inl h2⟩ hs
  · exact absurd ⟨h1, Or.inr h3⟩ hs
  · rfl
  · rfl

variable {K} in
/-- The terms of the rule are carried to each other by the isomorphisms of closed stars. -/
theorem localTerm_apply_eq_of_isStarIso {K' : AbstractSimplicialComplex (Fin m)}
    {s : Finset (Fin n)} {f : Fin n → Fin m} (hf : IsStarIso K K' s f)
    (x y : starSites {2} K s → ZMod 2) (x' y' : starSites {2} K' (s.image f) → ZMod 2)
    (h : ∀ (t : starSites {2} K s) (t' : starSites {2} K' (s.image f)),
      ((t' : sites {2} K') : Finset (Fin m)) = ((t : sites {2} K) : Finset (Fin n)).image f →
        x' t' = x t ∧ y' t' = y t) :
    localTerm K' a₀ a₁ b₀ b₁ (s.image f) x' y' = localTerm K a₀ a₁ b₀ b₁ s x y := by
  classical
  by_cases hs : s ∈ K.faces
  · have hs' : s.image f ∈ K'.faces := hf.image_mem_faces_iff.mpr hs
    have hss : s ∪ s ∈ K.faces := by rwa [Finset.union_self]
    have hcard : (s.image f).card = s.card :=
      Finset.card_image_of_injOn (hf.injOn_of_union_mem hss)
    have hxy : x' = y' ↔ x = y := hf.config_eq_iff (d := 2) h
    unfold localTerm
    rw [if_pos hs, if_pos hs', hcard]
    split_ifs with h1 h3
    · rw [SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliXString_apply,
        SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliXString_apply]
      have hp : ∀ (t : starSites {2} K s) (t' : starSites {2} K' (s.image f)),
          ((t' : sites {2} K') : Finset (Fin m)) = ((t : sites {2} K) : Finset (Fin n)).image f →
          (if s.image f ⊆ ((t' : sites {2} K') : Finset (Fin m)) then (1 : ZMod 2) else 0) =
            if s ⊆ ((t : sites {2} K) : Finset (Fin n)) then 1 else 0 := by
        intro t t' htt'
        simp only [htt', hf.image_subset_image_iff (mem_starSites.mp t.2)
          Finset.subset_union_right Finset.subset_union_left]
      have hxyp : x' = y' + (fun e : starSites {2} K' (s.image f) =>
          if s.image f ⊆ ((e : sites {2} K') : Finset (Fin m)) then (1 : ZMod 2) else 0) ↔
          x = y + fun e : starSites {2} K s =>
            if s ⊆ ((e : sites {2} K) : Finset (Fin n)) then (1 : ZMod 2) else 0 :=
        hf.config_eq_iff (d := 2) fun t t' htt' => ⟨(h t t' htt').1, by
          rw [Pi.add_apply, Pi.add_apply, (h t t' htt').2, hp t t' htt']⟩
      simp only [hxy, hxyp]
    · rw [SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliZString_apply,
        SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliZString_apply]
      have hdot : (fun e : starSites {2} K' (s.image f) =>
          if ((e : sites {2} K') : Finset (Fin m)) ⊆ s.image f then (1 : ZMod 2) else 0) ⬝ᵥ x' =
          (fun e : starSites {2} K s =>
            if ((e : sites {2} K) : Finset (Fin n)) ⊆ s then (1 : ZMod 2) else 0) ⬝ᵥ x := by
        refine hf.sum_starSites _ _ fun t t' htt' => ?_
        simp only [(h t t' htt').1, htt', hf.image_subset_image_iff (mem_starSites.mp t.2)
          Finset.subset_union_left Finset.subset_union_right]
      simp only [hxy, hdot]
    · rfl
  · have hs' : s.image f ∉ K'.faces := fun h' => hs (hf.image_mem_faces_iff.mp h')
    rw [localTerm_of_notMem K' a₀ a₁ b₀ b₁ hs', localTerm_of_notMem K a₀ a₁ b₀ b₁ hs]
    rfl

end Laws

/-- The rule with the term `a₀ + a₁ A_v` at each vertex `v` and the term `b₀ + b₁ B_f` at each
triangle `f`, for real coefficients: a Hamiltonian schema with one qubit on each edge. -/
noncomputable def schema (a₀ a₁ b₀ b₁ : ℝ) : HamiltonianSchema 2 {2} :=
  HamiltonianSchema.ofRule (fun K s => localTerm K a₀ a₁ b₀ b₁ s)
    (fun K s => isHermitian_localTerm K a₀ a₁ b₀ b₁ s)
    (fun K _ hs => localTerm_of_notMem K a₀ a₁ b₀ b₁ hs)
    fun _ _ _ _ _ _ hf x y x' y' h =>
      localTerm_apply_eq_of_isStarIso a₀ a₁ b₀ b₁ hf x y x' y' h

section Hamiltonian

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The Hamiltonian of the rule with the coefficients `a₀`, `a₁`, `b₀`, `b₁` on a triangulation
`K` of a closed surface: the sum of `a₀ + a₁ A_v` over the vertices and of `b₀ + b₁ B_f` over
the triangles. -/
theorem schema_hamiltonian (hK : IsSurfaceComplex K) (a₀ a₁ b₀ b₁ : ℝ) :
    (schema a₀ a₁ b₀ b₁).hamiltonian K =
      ∑ v, (a₀ • 1 + a₁ • starOp K v) + ∑ f, (b₀ • 1 + b₁ • plaquetteOp K f) := by
  classical
  have hv : ∀ v : Fin n, localOpOn (L := fun _ : sites {2} K => ZMod 2) (starSites {2} K {v})
      (localTerm K a₀ a₁ b₀ b₁ {v}) = a₀ • 1 + a₁ • starOp K v := by
    intro v
    rw [localTerm, if_pos (K.singleton_mem v), if_pos (Finset.card_singleton v),
      SiteString.localOpOn_symm_smul_one_add_smul,
      SiteString.localOpOn_symm_pauliXString (starSites {2} K {v})
        (fun e => if {v} ⊆ (e : Finset (Fin n)) then 1 else 0)]
    · simp only [starOp, Finset.singleton_subset_iff]
    · intro e he
      refine if_neg fun hve => he (mem_starSites.mpr ?_)
      rw [Finset.union_eq_left.mpr hve]
      exact (mem_sites.mp e.2).1
  have hf : ∀ f : sites {3} K, localOpOn (L := fun _ : sites {2} K => ZMod 2)
      (starSites {2} K f) (localTerm K a₀ a₁ b₀ b₁ f) = b₀ • 1 + b₁ • plaquetteOp K f := by
    intro f
    have hf := mem_sites.mp f.2
    have hf3 : (f : Finset (Fin n)).card = 3 := hf.2
    rw [localTerm, if_pos hf.1, if_neg (by rw [hf3]; decide), if_pos hf3,
      SiteString.localOpOn_symm_smul_one_add_smul,
      SiteString.localOpOn_symm_pauliZString (starSites {2} K f)
        (fun e => if (e : Finset (Fin n)) ⊆ f then 1 else 0)]
    · rfl
    · intro e he
      refine if_neg fun hef => he (mem_starSites.mpr ?_)
      rw [Finset.union_eq_right.mpr hef]
      exact hf.1
  refine (HamiltonianSchema.ofRule_hamiltonian hK).trans ?_
  change ∑ s : Finset (Fin n), localOpOn (L := fun _ : sites {2} K => ZMod 2)
    (starSites {2} K s) (localTerm K a₀ a₁ b₀ b₁ s) = _
  rw [sum_eq_sum_singleton_add_sum_sites_three K _ fun s hs => by
    rw [localTerm_of_card K a₀ a₁ b₀ b₁ hs, localOpOn_zero]]
  simp only [hv, hf]

/-- The rule with the terms `-Je A_v` and `-Jm B_f` gives the Hamiltonian of the toric code. -/
theorem schema_hamiltonian_eq_hamiltonian (hK : IsSurfaceComplex K) (Je Jm : ℝ) :
    (schema 0 (-Je) 0 (-Jm)).hamiltonian K = hamiltonian K Je Jm :=
  (schema_hamiltonian K hK 0 (-Je) 0 (-Jm)).trans
    (sum_smul_one_add_smul_eq_stringHamiltonian Je Jm _ _)

/-- The rule with the terms `-(1 + A_v) / 2` and `-(1 + B_f) / 2` gives the quantum-double
Hamiltonian. -/
theorem schema_hamiltonian_eq_doubleHamiltonian (hK : IsSurfaceComplex K) :
    (schema (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2))).hamiltonian K = doubleHamiltonian K :=
  (schema_hamiltonian K hK (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2))).trans
    (sum_smul_one_add_smul_eq_projectorHamiltonian (1 / 2) _ _)

/-- The edges of a triangle and the edges at a vertex have an even number of edges in common:
two when the vertex is a vertex of the triangle, none otherwise. -/
theorem boundary_dotProduct_star (f : sites {3} K) (v : Fin n) :
    (fun e : sites {2} K => if (e : Finset (Fin n)) ⊆ f then (1 : ZMod 2) else 0) ⬝ᵥ
      (fun e : sites {2} K => if v ∈ (e : Finset (Fin n)) then (1 : ZMod 2) else 0) = 0 := by
  have hf := mem_sites.mp f.2
  exact sum_ite_subset_mul_ite_mem (sites {2} K) (fun e he => (mem_sites.mp he).2) f.1 hf.2
    (fun e hef he => mem_sites.mpr
      ⟨(K.isRelLowerSet_faces hf.1).2 hef (Finset.card_pos.mp (by rw [he]; norm_num)), he⟩) v

/-- Relation (i): with equal couplings `J`, the Hamiltonian of the toric code is the
quantum-double Hamiltonian scaled by `2 J` and shifted by `J (|V| + |F|)`. -/
theorem hamiltonian_eq_smul_doubleHamiltonian (J : ℝ) :
    hamiltonian K J J =
      (2 * J) • doubleHamiltonian K + (J * (n + (sites {3} K).card)) • 1 := by
  have h := neg_smul_sum_sub_smul_sum_eq_smul_projectorHamiltonian J (starOp K) (plaquetteOp K)
  rwa [Fintype.card_fin, Fintype.card_coe] at h

/-- Relation (ii): for positive couplings, the Hamiltonian of the toric code and the
quantum-double Hamiltonian have the same ground space. -/
theorem groundSpace_hamiltonian (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundSpace (hamiltonian K Je Jm) = groundSpace (doubleHamiltonian K) :=
  groundSpace_stringHamiltonian_eq_projector Je Jm hJe hJm _ _
    fun v f => boundary_dotProduct_star K f v

end Hamiltonian

/-- The quantum-double schema of the group `ℤ/2` in Pauli form: the Hamiltonian schema with one
qubit on each edge whose Hamiltonian on a triangulation `K` of a closed surface is the
quantum-double Hamiltonian `-∑ (1 + A_v) / 2 - ∑ (1 + B_f) / 2`. -/
noncomputable def double :
    {S : HamiltonianSchema 2 {2} // ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)),
      IsSurfaceComplex K → S.hamiltonian K = doubleHamiltonian K} :=
  ⟨schema (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2)),
    fun K hK => schema_hamiltonian_eq_doubleHamiltonian K hK⟩

section Relations

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- Relation (i) for the schemas: with equal couplings, the Hamiltonian of the rule with the
terms `-Je A_v` and `-Jm B_f` is a positive multiple of the Hamiltonian of the quantum-double
schema plus a multiple of the identity. -/
theorem exists_schema_hamiltonian_eq_smul_double (hK : IsSurfaceComplex K) (Je Jm : ℝ)
    (hJe : 0 < Je) (hJ : Je = Jm) :
    ∃ c d : ℝ, 0 < c ∧
      (schema 0 (-Je) 0 (-Jm)).hamiltonian K = c • double.1.hamiltonian K + d • 1 := by
  refine ⟨2 * Je, Je * (n + (sites {3} K).card), mul_pos two_pos hJe, ?_⟩
  rw [schema_hamiltonian_eq_hamiltonian K hK, double.2 K hK, ← hJ]
  exact hamiltonian_eq_smul_doubleHamiltonian K Je

/-- Relation (ii) for the schemas: for positive couplings, the Hamiltonian of the rule with the
terms `-Je A_v` and `-Jm B_f` and the Hamiltonian of the quantum-double schema have the same
ground space. -/
theorem groundSpace_schema_hamiltonian (hK : IsSurfaceComplex K) (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    groundSpace ((schema 0 (-Je) 0 (-Jm)).hamiltonian K) =
      groundSpace (double.1.hamiltonian K) := by
  rw [schema_hamiltonian_eq_hamiltonian K hK, double.2 K hK]
  exact groundSpace_hamiltonian K Je Jm hJe hJm

end Relations

end toricCode

/-- The toric code schema in Pauli form, for couplings `Je > 0` and `Jm > 0`: the Hamiltonian
schema of local dimension `2`, with one qubit on each edge, that gives every triangulation of a
closed surface, with complex `K`, the
Hamiltonian `H = -Je ∑ A_v - Jm ∑ B_f`. The sums run over the vertices `v` and the triangles `f`
of `K`; `A_v` is the product of the Pauli operators `σˣ` over the edges at `v`, and `B_f` is the
product of the Pauli operators `σᶻ` over the three edges of `f`.

It is the Pauli form of the quantum-double schema of `ℤ/2`, `toricCode.double`, whose
Hamiltonian `H' = -∑ (1 + A_v) / 2 - ∑ (1 + B_f) / 2` is built from commuting projectors. The
value is the schema together with the proofs of its two relations to that schema: when
`Je = Jm`, each `H` is `c H' + d` for real numbers `c > 0` and `d` that depend on `K` and on
the coupling, and for all `Je, Jm > 0` the Hamiltonians `H` and `H'` have the same ground
space.

See more: standard textbooks
See more: rowell-wang-math-tqc p.29
Convention: a triangulation of a closed surface enters through its complex K on the vertices 0, …, n - 1, a complex with Quantum.IsSurfaceComplex K, as Quantum.HamiltonianSchema asks; both relations are proved for every such complex; the surface need not be connected. -/
noncomputable def toricCode (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    {S : HamiltonianSchema 2 {2} //
      (∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)), IsSurfaceComplex K →
        S.hamiltonian K = toricCode.hamiltonian K Je Jm) ∧
      (Je = Jm → ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)), IsSurfaceComplex K →
        ∃ c d : ℝ, 0 < c ∧
          S.hamiltonian K = c • toricCode.double.1.hamiltonian K + d • 1) ∧
      ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)), IsSurfaceComplex K →
        groundSpace (S.hamiltonian K) = groundSpace (toricCode.double.1.hamiltonian K)} :=
  ⟨toricCode.schema 0 (-Je) 0 (-Jm),
    fun K hK => toricCode.schema_hamiltonian_eq_hamiltonian K hK Je Jm,
    fun hJ _ K hK => toricCode.exists_schema_hamiltonian_eq_smul_double K hK Je Jm hJe hJ,
    fun K hK => toricCode.groundSpace_schema_hamiltonian K hK Je Jm hJe hJm⟩

end HamiltonianSchema

end Quantum
