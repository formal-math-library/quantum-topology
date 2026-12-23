import Canon.Quantum.GraphLocal
import Canon.Quantum.SiteOperator.Sanity

/-!
# Tests for local operators on a graph

* `mem_disk_of_inl`, `mem_disk_of_inr`, `disk_mono`, `disk_inl_zero`: a vertex is in the disk of
  radius `k` about `v` when it is at distance at most `k` from `v`, an edge when both of its
  endpoints are; the disks grow with the radius, and the disk of radius `0` holds the vertex `v`
  alone.
* `isGraphLocal_iff_support_subset`: an operator is `k`-local exactly when its support lies in
  a disk of radius `k`.
* `isGraphLocal_mono`, `isGraphLocal_one`, `isGraphLocal_smul`, `isGraphLocal_star`,
  `isGraphLocal_of_forall_mem_disk`, `isGraphLocal_zero_iff`: a `k`-local operator is
  `k'`-local for `k ≤ k'`; the identity, the multiples and the adjoint of a `k`-local operator
  are `k`-local; every operator is `k`-local when one disk of radius `k` holds all the sites;
  with the vertices as sites, the `0`-local operators are the operators on one site.
* `isGraphLocal_diagonal_site_of_inl`, `isGraphLocal_diagonal_site_of_inr_iff`: the projector
  onto a basis state of a vertex is `k`-local for all `k`, the one of an edge exactly for
  `k ≥ 1`, whatever the dimensions of the local spaces.
* `isGraphLocal_zz_iff`, `isGraphLocal_zz_vertices_iff`, `isGraphLocal_one_exchange_of_adj`:
  the product of the Pauli operators `σᶻ` at two qubits is `k`-local exactly when one disk of
  radius `k` holds both; the terms of the Heisenberg Hamiltonian at the edges are `1`-local.
* `not_isGraphLocal_zz_bot`, `not_isGraphLocal_add_bot`, `isGraphLocal_one_top`: without edges
  such a product is never local, nor is the sum of the two `0`-local operators `σᶻ`; on a
  complete graph every operator is `1`-local.
* `isGraphLocal_one_zz_chain`, `not_isGraphLocal_one_zz_chain`, `isGraphLocal_two_zz_chain`:
  on the chain of four vertices, the product at the middle edge is `1`-local, and the product
  at the two ends is `2`-local and not `1`-local.
* `not_isGraphLocal_one_zz_chainEdge`, `isGraphLocal_two_zz_chainEdge`: qubits on the edges of
  the chain; the product at the outer edges is `2`-local and not `1`-local.
* `mem_disk_triangleEdge`, `isGraphLocal_one_triangleEdge`: an edge with both endpoints at
  distance exactly `k` is in the disk; a qutrit on an edge of the triangle.
* `exists_isLocal_of_isGraphLocal`: for qubits at the vertices, a `k`-local operator acts on
  the qubits of a disk, in the sense of `Quantum.IsLocal`.
-/

namespace Quantum

namespace GraphLocalTest

open SiteOperatorTest

section General

variable {V : Type*} {Γ : SimpleGraph V} {ι : Type*} [Fintype ι]

/-- A vertex site is in the disk of radius `k` about `v` exactly when it is at distance at most
`k` from `v`. -/
theorem mem_disk_of_inl {pos : ι → V ⊕ Γ.edgeSet} {i : ι} {x : V} (h : pos i = .inl x) (v : V)
    (k : ℕ) : i ∈ disk Γ pos v k ↔ Γ.edist v x ≤ k := by
  classical
  rw [disk, Finset.mem_filter, h]
  simp [siteVertices]

/-- An edge site is in the disk of radius `k` about `v` exactly when both of its endpoints are
at distance at most `k` from `v`; one endpoint within this distance is not enough, and both
endpoints at distance exactly `k` are. -/
theorem mem_disk_of_inr {pos : ι → V ⊕ Γ.edgeSet} {i : ι} {x y : V} (hxy : s(x, y) ∈ Γ.edgeSet)
    (h : pos i = .inr ⟨s(x, y), hxy⟩) (v : V) (k : ℕ) :
    i ∈ disk Γ pos v k ↔ Γ.edist v x ≤ k ∧ Γ.edist v y ≤ k := by
  classical
  rw [disk, Finset.mem_filter, h]
  simp [siteVertices]

/-- The disks about a vertex grow with the radius. -/
theorem disk_mono (pos : ι → V ⊕ Γ.edgeSet) (v : V) {k k' : ℕ} (h : k ≤ k') :
    disk Γ pos v k ⊆ disk Γ pos v k' := by
  classical
  intro i hi
  simp only [disk, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun x hx => (hi x hx).trans (by exact_mod_cast h)

variable [DecidableEq ι] {L : ι → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- An operator is `k`-local exactly when its support, the smallest set of sites on whose
tensor factors it acts, lies in the disk of radius `k` about some vertex. -/
theorem isGraphLocal_iff_support_subset (pos : ι → V ⊕ Γ.edgeSet) (k : ℕ)
    (O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) :
    IsGraphLocal Γ pos k O ↔ ∃ v, support O ⊆ disk Γ pos v k :=
  exists_congr fun v => (support_subset_iff O (disk Γ pos v k)).symm

/-- A `k`-local operator is `k'`-local for every `k' ≥ k`. -/
theorem isGraphLocal_mono {pos : ι → V ⊕ Γ.edgeSet} {k k' : ℕ} (h : k ≤ k')
    {O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (hO : IsGraphLocal Γ pos k O) : IsGraphLocal Γ pos k' O := by
  rw [isGraphLocal_iff_support_subset] at hO ⊢
  obtain ⟨v, hv⟩ := hO
  exact ⟨v, hv.trans (Finset.coe_subset.2 (disk_mono pos v h))⟩

/-- The identity is `k`-local, on a graph that has a vertex. -/
theorem isGraphLocal_one [Nonempty V] (pos : ι → V ⊕ Γ.edgeSet) (k : ℕ) :
    IsGraphLocal Γ pos k
      (1 : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) := by
  rw [isGraphLocal_iff_support_subset, support_one]
  exact ⟨Classical.arbitrary V, Set.empty_subset _⟩

/-- The multiples of a `k`-local operator are `k`-local. -/
theorem isGraphLocal_smul {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ}
    {O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (hO : IsGraphLocal Γ pos k O) (c : ℂ) : IsGraphLocal Γ pos k (c • O) := by
  rw [isGraphLocal_iff_support_subset] at hO ⊢
  obtain ⟨v, hv⟩ := hO
  exact ⟨v, (support_smul_subset c O).trans hv⟩

/-- The adjoint of a `k`-local operator is `k`-local. -/
theorem isGraphLocal_star {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ}
    {O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)}
    (hO : IsGraphLocal Γ pos k O) : IsGraphLocal Γ pos k (star O) := by
  rw [isGraphLocal_iff_support_subset] at hO ⊢
  rwa [support_star]

/-- When all the sites are in the disk of radius `k` about one vertex, every operator is
`k`-local. -/
theorem isGraphLocal_of_forall_mem_disk {pos : ι → V ⊕ Γ.edgeSet} {k : ℕ} {v : V}
    (h : ∀ i, i ∈ disk Γ pos v k)
    (O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) :
    IsGraphLocal Γ pos k O :=
  (isGraphLocal_iff_support_subset pos k O).2 ⟨v, fun i _ => h i⟩

/-- The projector onto the configurations with the basis state `a` at a vertex site `s` is
`k`-local for every `k`, whatever the local spaces. -/
theorem isGraphLocal_diagonal_site_of_inl {pos : ι → V ⊕ Γ.edgeSet} {s : ι} {x : V}
    (h : pos s = .inl x) (k : ℕ) (a : L s) :
    IsGraphLocal Γ pos k (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun c : ∀ i, L i => if c s = a then (1 : ℂ) else 0)) := by
  obtain ⟨A, hA⟩ := exists_diagonal_site_eq_localOpOn s a
  obtain ⟨B, hB⟩ := exists_localOpOn_eq_of_subset (T := disk Γ pos x k)
    (Finset.singleton_subset_iff.2 ((mem_disk_of_inl h x k).2 (by simp))) A
  exact ⟨x, B, hA.trans hB⟩

/-- The projector onto the configurations with the basis state `a` at an edge site `s` is
`k`-local exactly when `k ≥ 1`, as soon as the site has a second state and the other sites have
at least one: the edge is in the disk of radius `1` about each of its endpoints, and in no disk
of radius `0`. -/
theorem isGraphLocal_diagonal_site_of_inr_iff {pos : ι → V ⊕ Γ.edgeSet} {s : ι} {x y : V}
    (hxy : s(x, y) ∈ Γ.edgeSet) (h : pos s = .inr ⟨s(x, y), hxy⟩) (k : ℕ) (a b : L s)
    (hab : a ≠ b) (z : ∀ i, L i) :
    IsGraphLocal Γ pos k (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun c : ∀ i, L i => if c s = a then (1 : ℂ) else 0)) ↔ 1 ≤ k := by
  rw [isGraphLocal_iff_support_subset, support_diagonal_site s a b hab z]
  simp only [Set.singleton_subset_iff, Finset.mem_coe, mem_disk_of_inr hxy h]
  constructor
  · rintro ⟨v, hx, hy⟩
    by_contra hk
    obtain rfl : k = 0 := by omega
    simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hx hy
    exact (Γ.ne_of_adj hxy) (hx.symm.trans hy)
  · intro hk
    refine ⟨x, by simp, ?_⟩
    exact (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl hxy)).trans (by exact_mod_cast hk)

/-- A diagonal operator whose entries at two configurations that differ only at the site `i`
are different has the site `i` in its support. -/
theorem mem_support_diagonal (f : (∀ i, L i) → ℂ) (i : ι) (c c' : ∀ i, L i)
    (h : ∀ j, j ≠ i → c j = c' j) (hne : f c ≠ f c') :
    i ∈ support (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal f)) := by
  intro S hS
  by_contra hi
  obtain ⟨-, h1⟩ := (exists_eq_localOpOn_iff S _).mp hS
  simp only [StarAlgEquiv.symm_apply_apply] at h1
  have hc : ∀ j ∈ S, c j = c' j := fun j hj => h j fun hji => hi (hji ▸ hj)
  have h2 := h1 c c c' c' hc hc (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h2
  exact hne h2

end General

section Qubits

variable {V : Type*} {Γ : SimpleGraph V} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The support of the Pauli operator `σᶻ` on the qubit `e` lies in `{e}`. -/
theorem support_pauliZ_subset (e : ι) : support (L := fun _ : ι => ZMod 2) (pauliZ e) ⊆ {e} := by
  rw [← Finset.coe_singleton]
  exact (support_subset_iff _ {e}).mpr ⟨_, pauliZ_eq_localOpOn e⟩

/-- The support of the product `σᶻ_x σᶻ_y` of the Pauli operators `σᶻ` at two different qubits
is `{x, y}`. -/
theorem support_pauliZ_mul_pauliZ {x y : ι} (hxy : x ≠ y) :
    support (L := fun _ : ι => ZMod 2) (pauliZ x * pauliZ y) = {x, y} := by
  refine Set.Subset.antisymm ((support_mul_subset _ _).trans ?_) ?_
  · exact Set.union_subset ((support_pauliZ_subset x).trans (by simp))
      ((support_pauliZ_subset y).trans (by simp))
  · have hd : pauliZ x * pauliZ y = Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun c : ι → ZMod 2 =>
          (if c x = 0 then (1 : ℂ) else -1) * (if c y = 0 then 1 else -1)) := by
      rw [pauliZ, pauliZ, ← map_mul, Matrix.diagonal_mul_diagonal]
    rw [hd]
    rintro z (rfl | rfl)
    · refine mem_support_diagonal (L := fun _ : ι => ZMod 2) _ z 0 (Pi.single z 1)
        (fun j hj => by simp [Pi.single_eq_of_ne hj]) ?_
      simp [Pi.single_eq_of_ne hxy.symm]
      norm_num
    · refine mem_support_diagonal (L := fun _ : ι => ZMod 2) _ z 0 (Pi.single z 1)
        (fun j hj => by simp [Pi.single_eq_of_ne hj]) ?_
      simp [Pi.single_eq_of_ne hxy]
      norm_num

/-- The product `σᶻ_x σᶻ_y` at two different qubits is `k`-local exactly when one disk of radius
`k` contains both qubits. -/
theorem isGraphLocal_zz_iff (pos : ι → V ⊕ Γ.edgeSet) {x y : ι} (hxy : x ≠ y) (k : ℕ) :
    IsGraphLocal (L := fun _ : ι => ZMod 2) Γ pos k (pauliZ x * pauliZ y) ↔
      ∃ v, x ∈ disk Γ pos v k ∧ y ∈ disk Γ pos v k := by
  rw [isGraphLocal_iff_support_subset, support_pauliZ_mul_pauliZ hxy]
  simp [Set.insert_subset_iff]

end Qubits

section Vertices

variable {V : Type*} [Fintype V]

/-- With the vertices as sites, the disk of radius `0` about `v` is `{v}`. -/
theorem disk_inl_zero (Γ : SimpleGraph V) (v : V) :
    disk Γ (Sum.inl : V → V ⊕ Γ.edgeSet) v 0 = {v} := by
  ext x
  rw [mem_disk_of_inl rfl]
  simp [eq_comm (a := v)]

variable [DecidableEq V]

/-- With the vertices as sites, the `0`-local operators are the operators that act on the
local space of one vertex. -/
theorem isGraphLocal_zero_iff (Γ : SimpleGraph V) {L : V → Type*} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)]
    (O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) :
    IsGraphLocal Γ Sum.inl 0 O ↔ ∃ v : V, ∃ A, O = localOpOn {v} A := by
  simp only [isGraphLocal_iff_support_subset, disk_inl_zero, ← support_subset_iff]

/-- For qubits at the vertices of a graph, the product `σᶻ_x σᶻ_y` at two different vertices is
`k`-local exactly when some vertex is at distance at most `k` from both. -/
theorem isGraphLocal_zz_vertices_iff (Γ : SimpleGraph V) {x y : V} (hxy : x ≠ y) (k : ℕ) :
    IsGraphLocal (L := fun _ : V => ZMod 2) Γ Sum.inl k (pauliZ x * pauliZ y) ↔
      ∃ v, Γ.edist v x ≤ k ∧ Γ.edist v y ≤ k := by
  rw [isGraphLocal_zz_iff _ hxy]
  exact exists_congr fun v => and_congr (mem_disk_of_inl rfl v k) (mem_disk_of_inl rfl v k)

/-- For qubits at the vertices of a graph, the term `σˣ σˣ + σʸ σʸ + σᶻ σᶻ` of the Heisenberg
Hamiltonian at an edge `{x, y}` is `1`-local. -/
theorem isGraphLocal_one_exchange_of_adj {Γ : SimpleGraph V} {x y : V} (h : Γ.Adj x y) :
    IsGraphLocal (L := fun _ : V => ZMod 2) Γ Sum.inl 1
      (pauliX x * pauliX y + pauliY x * pauliY y + pauliZ x * pauliZ y) := by
  refine (isGraphLocal_iff_support_subset _ _ _).2 ⟨x, (support_exchange_subset x y).trans ?_⟩
  rintro z (rfl | rfl)
  · exact Finset.mem_coe.2 ((mem_disk_of_inl rfl _ 1).2 (by simp))
  · exact Finset.mem_coe.2 ((mem_disk_of_inl rfl _ 1).2
      (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl h)))

/-- For qubits at the vertices of a graph without edges, the product `σᶻ_x σᶻ_y` at two
different vertices is `k`-local for no `k`: different vertices are at infinite distance. -/
theorem not_isGraphLocal_zz_bot {x y : V} (hxy : x ≠ y) (k : ℕ) :
    ¬ IsGraphLocal (L := fun _ : V => ZMod 2) (⊥ : SimpleGraph V) Sum.inl k
      (pauliZ x * pauliZ y) := by
  rw [isGraphLocal_zz_vertices_iff _ hxy]
  rintro ⟨v, hx, hy⟩
  have h1 : v = x := by
    by_contra hne
    simp [SimpleGraph.edist_bot_of_ne hne] at hx
  have h2 : v = y := by
    by_contra hne
    simp [SimpleGraph.edist_bot_of_ne hne] at hy
  exact hxy (h1.symm.trans h2)

/-- A sum of `k`-local operators need not be `k`-local: for two qubits at the vertices of the
graph without edges, the Pauli operators `σᶻ` at the two qubits are `0`-local, and their sum is
`k`-local for no `k`. -/
theorem not_isGraphLocal_add_bot (k : ℕ) :
    IsGraphLocal (L := fun _ : Fin 2 => ZMod 2) (⊥ : SimpleGraph (Fin 2)) Sum.inl 0 (pauliZ 0) ∧
      IsGraphLocal (L := fun _ : Fin 2 => ZMod 2) (⊥ : SimpleGraph (Fin 2)) Sum.inl 0
        (pauliZ 1) ∧
      ¬ IsGraphLocal (L := fun _ : Fin 2 => ZMod 2) (⊥ : SimpleGraph (Fin 2)) Sum.inl k
        (pauliZ 0 + pauliZ 1) := by
  refine ⟨(isGraphLocal_zero_iff _ _).2 ⟨0, _, pauliZ_eq_localOpOn 0⟩,
    (isGraphLocal_zero_iff _ _).2 ⟨1, _, pauliZ_eq_localOpOn 1⟩, ?_⟩
  have hd : pauliZ (0 : Fin 2) + pauliZ 1 = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun c : Fin 2 → ZMod 2 =>
        (if c 0 = 0 then (1 : ℂ) else -1) + (if c 1 = 0 then 1 else -1)) := by
    rw [pauliZ, pauliZ, ← map_add, Matrix.diagonal_add]
  have h0 : (0 : Fin 2) ∈ support (L := fun _ : Fin 2 => ZMod 2) (pauliZ 0 + pauliZ 1) := by
    rw [hd]
    refine mem_support_diagonal (L := fun _ : Fin 2 => ZMod 2) _ 0 0 (Pi.single 0 1)
      (fun j hj => by simp [Pi.single_eq_of_ne hj]) ?_
    simp
  have h1 : (1 : Fin 2) ∈ support (L := fun _ : Fin 2 => ZMod 2) (pauliZ 0 + pauliZ 1) := by
    rw [hd]
    refine mem_support_diagonal (L := fun _ : Fin 2 => ZMod 2) _ 1 0 (Pi.single 1 1)
      (fun j hj => by simp [Pi.single_eq_of_ne hj]) ?_
    simp
  rw [isGraphLocal_iff_support_subset]
  rintro ⟨v, hv⟩
  have hv0 := (mem_disk_of_inl rfl v k).1 (Finset.mem_coe.1 (hv h0))
  have hv1 := (mem_disk_of_inl rfl v k).1 (Finset.mem_coe.1 (hv h1))
  have e0 : v = 0 := by
    by_contra hne
    simp [SimpleGraph.edist_bot_of_ne hne] at hv0
  have e1 : v = 1 := by
    by_contra hne
    simp [SimpleGraph.edist_bot_of_ne hne] at hv1
  exact absurd (e0.symm.trans e1) (by decide)

/-- For local spaces of any dimensions at the vertices of a complete graph, every operator is
`1`-local. -/
theorem isGraphLocal_one_top [Nonempty V] {L : V → Type*} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)]
    (O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) :
    IsGraphLocal (⊤ : SimpleGraph V) Sum.inl 1 O := by
  refine isGraphLocal_of_forall_mem_disk (v := Classical.arbitrary V) (fun i => ?_) O
  rw [mem_disk_of_inl rfl]
  by_cases h : Classical.arbitrary V = i
  · simp [h]
  · simp [SimpleGraph.edist_top_of_ne h]

/-- For qubits at the vertices of a finite graph, a `k`-local operator is `m`-local as an
operator on a register of qubits, in the sense of `Quantum.IsLocal`, for the number `m` of
vertices of some disk of radius `k`. -/
theorem exists_isLocal_of_isGraphLocal {Γ : SimpleGraph V} {k : ℕ}
    {O : EuclideanSpace ℂ (V → ZMod 2) →L[ℂ] EuclideanSpace ℂ (V → ZMod 2)}
    (h : IsGraphLocal (L := fun _ : V => ZMod 2) Γ Sum.inl k O) :
    ∃ v, IsLocal (disk Γ (Sum.inl : V → V ⊕ Γ.edgeSet) v k).card O :=
  let ⟨v, A, hA⟩ := h
  ⟨v, _, rfl, A, hA⟩

end Vertices

section Chain

/-- The chain with the vertices `0, 1, 2, 3` and the edges `{0, 1}`, `{1, 2}`, `{2, 3}`. -/
def chain : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b => (a : ℕ) + 1 = b

instance : DecidableRel chain.Adj := fun a b =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ a b).symm

/-- Qubits at the vertices of the chain: the term `σᶻ₁ σᶻ₂` at the middle edge is `1`-local. -/
theorem isGraphLocal_one_zz_chain :
    IsGraphLocal (L := fun _ : Fin 4 => ZMod 2) chain Sum.inl 1 (pauliZ 1 * pauliZ 2) := by
  rw [isGraphLocal_zz_vertices_iff _ (by decide)]
  exact ⟨1, by simp, SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl (by decide))⟩

/-- Qubits at the vertices of the chain: the product `σᶻ₀ σᶻ₃` at the two ends is not
`1`-local, no vertex being within distance `1` of both ends. -/
theorem not_isGraphLocal_one_zz_chain :
    ¬ IsGraphLocal (L := fun _ : Fin 4 => ZMod 2) chain Sum.inl 1 (pauliZ 0 * pauliZ 3) := by
  rw [isGraphLocal_zz_vertices_iff _ (by decide)]
  simp only [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  decide

/-- Qubits at the vertices of the chain: the product `σᶻ₀ σᶻ₃` at the two ends is `2`-local,
both ends being within distance `2` of the vertex `1`. -/
theorem isGraphLocal_two_zz_chain :
    IsGraphLocal (L := fun _ : Fin 4 => ZMod 2) chain Sum.inl 2 (pauliZ 0 * pauliZ 3) := by
  rw [isGraphLocal_zz_vertices_iff _ (by decide)]
  refine ⟨1, ?_, ?_⟩
  · exact (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl (by decide))).trans (by norm_num)
  · have h12 : chain.Adj 1 2 := by decide
    have h23 : chain.Adj 2 3 := by decide
    exact SimpleGraph.edist_le (h12.toWalk.append h23.toWalk)

/-- The vertices `j` and `j + 1` of the chain are joined by an edge. -/
theorem chain_adj (j : Fin 3) : chain.Adj j.castSucc j.succ := by
  revert j
  decide

/-- The three edges of the chain as sites: the edge `j` joins the vertices `j` and `j + 1`. -/
def chainEdge (j : Fin 3) : Fin 4 ⊕ chain.edgeSet :=
  .inr ⟨s(j.castSucc, j.succ), chain_adj j⟩

/-- An edge of the chain is in the disk of radius `k` about a vertex exactly when its two
endpoints are at distance at most `k` from the vertex. -/
theorem mem_disk_chainEdge (j : Fin 3) (v : Fin 4) (k : ℕ) :
    j ∈ disk chain chainEdge v k ↔
      chain.edist v j.castSucc ≤ k ∧ chain.edist v j.succ ≤ k :=
  mem_disk_of_inr (pos := chainEdge) (i := j) (x := j.castSucc) (y := j.succ) _ rfl v k

/-- Qubits on the edges of the chain: the product `σᶻ σᶻ` at the two outer edges is not
`1`-local. The vertex `1` is within distance `1` of an endpoint of each of them, but the edge
`{2, 3}` has the endpoint `3` at distance `2` and is not in the disk of radius `1` about `1`. -/
theorem not_isGraphLocal_one_zz_chainEdge :
    ¬ IsGraphLocal (L := fun _ : Fin 3 => ZMod 2) chain chainEdge 1 (pauliZ 0 * pauliZ 2) := by
  rw [isGraphLocal_zz_iff _ (by decide)]
  simp only [mem_disk_chainEdge, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  decide

/-- Qubits on the edges of the chain: the product `σᶻ σᶻ` at the two outer edges is `2`-local:
the four endpoints are within distance `2` of the vertex `1`. -/
theorem isGraphLocal_two_zz_chainEdge :
    IsGraphLocal (L := fun _ : Fin 3 => ZMod 2) chain chainEdge 2 (pauliZ 0 * pauliZ 2) := by
  rw [isGraphLocal_zz_iff _ (by decide)]
  have h10 : chain.Adj 1 0 := by decide
  have h12 : chain.Adj 1 2 := by decide
  have h23 : chain.Adj 2 3 := by decide
  have h1 : ∀ {x : Fin 4}, chain.Adj 1 x → chain.edist 1 x ≤ (2 : ℕ) := fun h =>
    (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl h)).trans (by norm_num)
  refine ⟨1, (mem_disk_chainEdge 0 1 2).2 ⟨h1 h10, ?_⟩, (mem_disk_chainEdge 2 1 2).2 ⟨h1 h12, ?_⟩⟩
  · exact (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inr rfl)).trans (by norm_num)
  · exact SimpleGraph.edist_le (h12.toWalk.append h23.toWalk)

/-- The edge `{1, 2}` of the triangle as a site. -/
def triangleEdge : Fin 3 ⊕ (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  .inr ⟨s(1, 2), by simp⟩

/-- In the triangle, the edge `{1, 2}` is in the disk of radius `1` about the vertex `0`: both
of its endpoints are at distance exactly `1` from `0`. -/
theorem mem_disk_triangleEdge :
    () ∈ disk (⊤ : SimpleGraph (Fin 3)) (fun _ : Unit => triangleEdge) 0 1 := by
  refine (mem_disk_of_inr (Γ := ⊤) (pos := fun _ : Unit => triangleEdge) (i := ()) (x := 1)
    (y := 2) (by simp) rfl 0 1).2 ⟨?_, ?_⟩ <;> simp [SimpleGraph.edist_top_of_ne]

/-- A qutrit on the edge `{1, 2}` of the triangle: every operator on it is `1`-local. -/
theorem isGraphLocal_one_triangleEdge
    (O : EuclideanSpace ℂ (Unit → Fin 3) →L[ℂ] EuclideanSpace ℂ (Unit → Fin 3)) :
    IsGraphLocal (L := fun _ : Unit => Fin 3) (⊤ : SimpleGraph (Fin 3))
      (fun _ : Unit => triangleEdge) 1 O :=
  isGraphLocal_of_forall_mem_disk (v := 0) (fun _ => mem_disk_triangleEdge) O

end Chain

end GraphLocalTest

end Quantum
