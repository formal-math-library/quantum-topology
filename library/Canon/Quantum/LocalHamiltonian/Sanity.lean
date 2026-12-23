import Canon.Quantum.LocalHamiltonian
import Canon.Quantum.GraphLocal.Sanity

/-!
# Tests for local Hamiltonians on a graph

* `isLocalHamiltonian_of_isGraphLocal`, `isLocalHamiltonian_zero`, `isLocalHamiltonian_add`,
  `isLocalHamiltonian_sum`, `isLocalHamiltonian_smul`, `isLocalHamiltonian_star`,
  `isLocalHamiltonian_mono`: a `k`-local operator is a `k`-local Hamiltonian; the `k`-local
  Hamiltonians contain `0` and are closed under sums, multiples and adjoints; a `k`-local
  Hamiltonian is `k'`-local for `k ≤ k'`.
* `isLocalHamiltonian_iff_mem_span`: the `k`-local Hamiltonians are the linear span of the
  `k`-local operators.
* `exists_isSelfAdjoint_summands`: a Hermitian `k`-local Hamiltonian is a sum of Hermitian
  `k`-local operators.
* `diag_alternating_eq_zero`: a necessary condition on the diagonal matrix entries, at two sites
  that no disk of radius `k` contains together.
* `isLocalHamiltonian_zz_iff`: the product `σᶻ_x σᶻ_y` is a `k`-local Hamiltonian exactly when
  one disk of radius `k` contains both qubits.
* `isLocalHamiltonian_one_heisenberg`: the Heisenberg Hamiltonian of a graph is `1`-local.
* `isLocalHamiltonian_zero_add_bot`, `not_isLocalHamiltonian_zz_bot`,
  `isLocalHamiltonian_one_zz_top`, `not_isLocalHamiltonian_zero_zz_top`,
  `not_isLocalHamiltonian_one_zz_chain`, `isLocalHamiltonian_two_zz_chain`: examples with two
  qubits and on the chain of four vertices.
* `exists_isLocal_summands`: the summands of a `k`-local Hamiltonian of qubits at the vertices
  act on the qubits of a disk.
-/

namespace Quantum

namespace LocalHamiltonianTest

open SiteOperatorTest GraphLocalTest

section General

variable {V : Type*} {Γ : SimpleGraph V} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : ι → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- A `k`-local operator is a `k`-local Hamiltonian: a sum with one summand. -/
theorem isLocalHamiltonian_of_isGraphLocal {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ}
    {O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (hO : IsGraphLocal Γ pos k O) : IsLocalHamiltonian Γ pos k O :=
  ⟨1, fun _ => O, fun _ => hO, by simp⟩

/-- The zero operator is a `k`-local Hamiltonian: the empty sum. -/
theorem isLocalHamiltonian_zero (pos : ι → V ⊕ Γ.edgeSet) (k : ℕ) :
    IsLocalHamiltonian Γ pos k
      (0 : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) :=
  ⟨0, fun j => j.elim0, fun j => j.elim0, by simp⟩

/-- The sum of two `k`-local Hamiltonians is a `k`-local Hamiltonian. -/
theorem isLocalHamiltonian_add {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ}
    {H H' : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (h : IsLocalHamiltonian Γ pos k H) (h' : IsLocalHamiltonian Γ pos k H') :
    IsLocalHamiltonian Γ pos k (H + H') := by
  obtain ⟨n, f, hf, rfl⟩ := h
  obtain ⟨m, g, hg, rfl⟩ := h'
  refine ⟨n + m, Fin.append f g, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact hf i
    · rw [Fin.append_right]
      exact hg i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- A sum of `k`-local Hamiltonians over a finite set of indices of any kind is a `k`-local
Hamiltonian. -/
theorem isLocalHamiltonian_sum {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ} {J : Type*} (s : Finset J)
    (f : J → EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i))
    (hf : ∀ j ∈ s, IsLocalHamiltonian Γ pos k (f j)) :
    IsLocalHamiltonian Γ pos k (∑ j ∈ s, f j) :=
  Finset.sum_induction f (IsLocalHamiltonian Γ pos k) (fun _ _ => isLocalHamiltonian_add)
    (isLocalHamiltonian_zero pos k) hf

/-- The multiples of a `k`-local Hamiltonian are `k`-local Hamiltonians. -/
theorem isLocalHamiltonian_smul {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ}
    {H : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (h : IsLocalHamiltonian Γ pos k H) (c : ℂ) : IsLocalHamiltonian Γ pos k (c • H) := by
  obtain ⟨n, f, hf, rfl⟩ := h
  exact ⟨n, fun j => c • f j, fun j => isGraphLocal_smul (hf j) c, Finset.smul_sum⟩

/-- The adjoint of a `k`-local Hamiltonian is a `k`-local Hamiltonian. -/
theorem isLocalHamiltonian_star {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ}
    {H : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (h : IsLocalHamiltonian Γ pos k H) : IsLocalHamiltonian Γ pos k (star H) := by
  obtain ⟨n, f, hf, rfl⟩ := h
  exact ⟨n, fun j => star (f j), fun j => isGraphLocal_star (hf j), star_sum Finset.univ f⟩

/-- A `k`-local Hamiltonian is `k'`-local for every `k' ≥ k`. -/
theorem isLocalHamiltonian_mono {pos : ι → V ⊕ Γ.edgeSet} {k k' : ℕ} (hk : k ≤ k')
    {H : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (h : IsLocalHamiltonian Γ pos k H) : IsLocalHamiltonian Γ pos k' H := by
  obtain ⟨n, f, hf, rfl⟩ := h
  exact ⟨n, f, fun j => isGraphLocal_mono hk (hf j), rfl⟩

/-- The `k`-local Hamiltonians are the linear combinations of `k`-local operators. -/
theorem isLocalHamiltonian_iff_mem_span (pos : ι → V ⊕ Γ.edgeSet) (k : ℕ)
    (H : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) :
    IsLocalHamiltonian Γ pos k H ↔ H ∈ Submodule.span ℂ {O | IsGraphLocal Γ pos k O} := by
  constructor
  · rintro ⟨n, f, hf, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span (hf j)
  · intro h
    induction h using Submodule.span_induction with
    | mem O hO => exact isLocalHamiltonian_of_isGraphLocal hO
    | zero => exact isLocalHamiltonian_zero pos k
    | add O O' _ _ h h' => exact isLocalHamiltonian_add h h'
    | smul c O _ h => exact isLocalHamiltonian_smul h c

/-- A Hermitian `k`-local Hamiltonian is a sum of Hermitian `k`-local operators: requiring the
summands to be Hermitian does not change the notion. -/
theorem exists_isSelfAdjoint_summands {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ}
    {H : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (h : IsLocalHamiltonian Γ pos k H) (hH : IsSelfAdjoint H) :
    ∃ (n : ℕ) (f : Fin n → EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)),
      (∀ j, IsGraphLocal Γ pos k (f j) ∧ IsSelfAdjoint (f j)) ∧ H = ∑ j, f j := by
  obtain ⟨n, f, hf, rfl⟩ := h
  refine ⟨n, fun j => (2⁻¹ : ℂ) • (f j + star (f j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨v, A, hA⟩ := hf j
    exact ⟨v, (2⁻¹ : ℂ) • (A + star A), by
      rw [localOpOn_smul, localOpOn_add, ← star_localOpOn, ← hA]⟩
  · have h1 : star ((2⁻¹ : ℂ) • (f j + star (f j))) = star (2⁻¹ : ℂ) • star (f j + star (f j)) :=
      star_smul (2⁻¹ : ℂ) (f j + star (f j))
    have h2 : star (f j + star (f j)) = star (f j) + star (star (f j)) :=
      star_add (f j) (star (f j))
    have h3 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [IsSelfAdjoint, h1, h2, star_star (f j), h3, add_comm]
  · have h1 : ∑ j, star (f j) = ∑ j, f j := (star_sum Finset.univ f).symm.trans hH.star_eq
    rw [← Finset.smul_sum, Finset.sum_add_distrib, h1, ← two_smul ℂ, smul_smul]
    norm_num

/-- A necessary condition for a `k`-local Hamiltonian. Let `a` and `b` be two sites that no disk
of radius `k` contains together. Changing the state of a configuration `c` at `a`, at `b`, or at
both gives four diagonal matrix entries of `H`, and their alternating sum vanishes. -/
theorem diag_alternating_eq_zero {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ}
    {H : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (h : IsLocalHamiltonian Γ pos k H) {a b : ι}
    (hab : ∀ v, a ∉ disk Γ pos v k ∨ b ∉ disk Γ pos v k) (c : ∀ i, L i) (u : L a) (w : L b) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm H c c
      - (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm H (Function.update c a u) (Function.update c a u)
      - (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm H (Function.update c b w) (Function.update c b w)
      + (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm H (Function.update (Function.update c a u) b w)
          (Function.update (Function.update c a u) b w) = 0 := by
  obtain ⟨n, f, hf, rfl⟩ := h
  rw [map_sum]
  simp only [Matrix.sum_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨v, hv⟩ := hf j
  obtain ⟨-, h1⟩ := (exists_eq_localOpOn_iff (disk Γ pos v k) (f j)).mp hv
  have key : ∀ x x' : ∀ i, L i, (∀ i ∈ disk Γ pos v k, x i = x' i) →
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (f j) x x =
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (f j) x' x' :=
    fun x x' hx => h1 x x x' x' hx hx (fun _ _ => rfl) (fun _ _ => rfl)
  rcases hab v with ha | hb
  · have e1 := key c (Function.update c a u) fun i hi =>
      (Function.update_of_ne (fun e : i = a => ha (e ▸ hi)) u c).symm
    have e2 := key (Function.update c b w) (Function.update (Function.update c a u) b w)
      fun i hi => by
        by_cases hib : i = b
        · subst hib
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hib, Function.update_of_ne hib,
            Function.update_of_ne (fun e : i = a => ha (e ▸ hi))]
    rw [e1, e2]
    ring
  · have e1 := key c (Function.update c b w) fun i hi =>
      (Function.update_of_ne (fun e : i = b => hb (e ▸ hi)) w c).symm
    have e2 := key (Function.update c a u) (Function.update (Function.update c a u) b w)
      fun i hi => (Function.update_of_ne (fun e : i = b => hb (e ▸ hi)) w _).symm
    rw [e1, e2]
    ring

end General

section Qubits

variable {V : Type*} {Γ : SimpleGraph V} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product `σᶻ_x σᶻ_y` at two different qubits is a `k`-local Hamiltonian exactly when one
disk of radius `k` contains both qubits, that is, exactly when it is a `k`-local operator: it
is not a sum of operators on smaller disks. -/
theorem isLocalHamiltonian_zz_iff (pos : ι → V ⊕ Γ.edgeSet) {x y : ι} (hxy : x ≠ y) (k : ℕ) :
    IsLocalHamiltonian (L := fun _ : ι => ZMod 2) Γ pos k (pauliZ x * pauliZ y) ↔
      ∃ v, x ∈ disk Γ pos v k ∧ y ∈ disk Γ pos v k := by
  refine ⟨fun h => ?_, fun h =>
    isLocalHamiltonian_of_isGraphLocal ((isGraphLocal_zz_iff pos hxy k).2 h)⟩
  by_contra hne
  have hab : ∀ v, x ∉ disk Γ pos v k ∨ y ∉ disk Γ pos v k := fun v => by
    by_contra hv
    exact hne ⟨v, by tauto⟩
  have key := diag_alternating_eq_zero (L := fun _ : ι => ZMod 2) h hab 0 (1 : ZMod 2)
    (1 : ZMod 2)
  have hd : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliZ x * pauliZ y) =
      Matrix.diagonal fun c : ι → ZMod 2 =>
        (if c x = 0 then (1 : ℂ) else -1) * (if c y = 0 then 1 else -1) := by
    rw [pauliZ, pauliZ, ← map_mul, Matrix.diagonal_mul_diagonal, StarAlgEquiv.symm_apply_apply]
  rw [hd] at key
  simp only [Matrix.diagonal_apply_eq, Function.update_self, Function.update_of_ne hxy,
    Function.update_of_ne hxy.symm, Pi.zero_apply, if_true, one_ne_zero, if_false] at key
  norm_num at key

end Qubits

section Vertices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Heisenberg Hamiltonian `J ∑ (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` of qubits at the vertices of a
graph, the sum being over a finite set of edges, is `1`-local: the term of an edge acts on the
disk of radius `1` about one of its endpoints. -/
theorem isLocalHamiltonian_one_heisenberg {Γ : SimpleGraph V} (J : ℂ) (edges : Finset (V × V))
    (h : ∀ p ∈ edges, Γ.Adj p.1 p.2) :
    IsLocalHamiltonian (L := fun _ : V => ZMod 2) Γ Sum.inl 1
      (J • ∑ p ∈ edges,
        (pauliX p.1 * pauliX p.2 + pauliY p.1 * pauliY p.2 + pauliZ p.1 * pauliZ p.2)) :=
  isLocalHamiltonian_smul (isLocalHamiltonian_sum edges _ fun p hp =>
    isLocalHamiltonian_of_isGraphLocal (isGraphLocal_one_exchange_of_adj (h p hp))) J

/-- For qubits at the vertices of a graph, a `k`-local Hamiltonian is a sum of operators each
acting on the qubits of one disk of radius `k`, in the sense of `Quantum.IsLocal`. -/
theorem exists_isLocal_summands {Γ : SimpleGraph V} {k : ℕ}
    {H : EuclideanSpace ℂ (V → ZMod 2) →L[ℂ] EuclideanSpace ℂ (V → ZMod 2)}
    (h : IsLocalHamiltonian (L := fun _ : V => ZMod 2) Γ Sum.inl k H) :
    ∃ (n : ℕ) (f : Fin n → EuclideanSpace ℂ (V → ZMod 2) →L[ℂ] EuclideanSpace ℂ (V → ZMod 2)),
      (∀ j, ∃ v, IsLocal (disk Γ (Sum.inl : V → V ⊕ Γ.edgeSet) v k).card (f j)) ∧
        H = ∑ j, f j := by
  obtain ⟨n, f, hf, rfl⟩ := h
  exact ⟨n, f, fun j => exists_isLocal_of_isGraphLocal (hf j), rfl⟩

end Vertices

section Examples

/-- Two qubits at the vertices of the graph without edges: the sum `σᶻ₀ + σᶻ₁` is a `0`-local
Hamiltonian, each summand acting on one vertex. It is a `k`-local operator for no `k`
(`GraphLocalTest.not_isGraphLocal_add_bot`). -/
theorem isLocalHamiltonian_zero_add_bot :
    IsLocalHamiltonian (L := fun _ : Fin 2 => ZMod 2) (⊥ : SimpleGraph (Fin 2)) Sum.inl 0
      (pauliZ 0 + pauliZ 1) :=
  isLocalHamiltonian_add
    (isLocalHamiltonian_of_isGraphLocal (not_isGraphLocal_add_bot 0).1)
    (isLocalHamiltonian_of_isGraphLocal (not_isGraphLocal_add_bot 0).2.1)

/-- Two qubits at the vertices of the graph without edges: the interaction `σᶻ₀ σᶻ₁` is a
`k`-local Hamiltonian for no `k`, the two vertices being at infinite distance. -/
theorem not_isLocalHamiltonian_zz_bot (k : ℕ) :
    ¬ IsLocalHamiltonian (L := fun _ : Fin 2 => ZMod 2) (⊥ : SimpleGraph (Fin 2)) Sum.inl k
      (pauliZ 0 * pauliZ 1) := fun h =>
  not_isGraphLocal_zz_bot (by decide) k
    ((isGraphLocal_zz_iff _ (by decide) k).2 ((isLocalHamiltonian_zz_iff _ (by decide) k).1 h))

/-- Two qubits at the ends of an edge: the interaction `σᶻ₀ σᶻ₁` is a `1`-local Hamiltonian. -/
theorem isLocalHamiltonian_one_zz_top :
    IsLocalHamiltonian (L := fun _ : Fin 2 => ZMod 2) (⊤ : SimpleGraph (Fin 2)) Sum.inl 1
      (pauliZ 0 * pauliZ 1) :=
  isLocalHamiltonian_of_isGraphLocal (isGraphLocal_one_top _)

/-- Two qubits at the ends of an edge: the interaction `σᶻ₀ σᶻ₁` is not a `0`-local
Hamiltonian, a disk of radius `0` being a single vertex. -/
theorem not_isLocalHamiltonian_zero_zz_top :
    ¬ IsLocalHamiltonian (L := fun _ : Fin 2 => ZMod 2) (⊤ : SimpleGraph (Fin 2)) Sum.inl 0
      (pauliZ 0 * pauliZ 1) := by
  rw [isLocalHamiltonian_zz_iff _ (by decide)]
  rintro ⟨v, h0, h1⟩
  rw [disk_inl_zero, Finset.mem_singleton] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

/-- Qubits at the vertices of the chain `0 — 1 — 2 — 3`: the product `σᶻ₀ σᶻ₃` at the two ends
is not a `1`-local Hamiltonian. -/
theorem not_isLocalHamiltonian_one_zz_chain :
    ¬ IsLocalHamiltonian (L := fun _ : Fin 4 => ZMod 2) chain Sum.inl 1
      (pauliZ 0 * pauliZ 3) := fun h =>
  not_isGraphLocal_one_zz_chain
    ((isGraphLocal_zz_iff _ (by decide) 1).2 ((isLocalHamiltonian_zz_iff _ (by decide) 1).1 h))

/-- Qubits at the vertices of the chain `0 — 1 — 2 — 3`: the product `σᶻ₀ σᶻ₃` at the two ends
is a `2`-local Hamiltonian. -/
theorem isLocalHamiltonian_two_zz_chain :
    IsLocalHamiltonian (L := fun _ : Fin 4 => ZMod 2) chain Sum.inl 2 (pauliZ 0 * pauliZ 3) :=
  isLocalHamiltonian_of_isGraphLocal isGraphLocal_two_zz_chain

end Examples

end LocalHamiltonianTest

end Quantum
