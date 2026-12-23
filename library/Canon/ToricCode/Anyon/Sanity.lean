import Canon.ToricCode.Anyon
import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.LevinWen.GroundSpace
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.ToricCode.Operators

/-!
# Tests for the anyons of the toric code

On every combinatorial map: the states without anyons are the ground states of the Hamiltonian
`-J (∑ A_s + ∑ B_p)` with `J > 0`, and they exist; the positions of the anyons are determined by
the state; a string of `σᶻ` along an edge path changes the e-particles at the two ends of the
path and nothing else, a string of `σˣ` along a path of faces changes the m-particles on its two
end faces and nothing else, so that a single `σᶻ` or `σˣ` on a ground state creates a pair; the
number of e-particles and the number of m-particles of a state are even; a state with anyons is
an eigenvector of the Hamiltonian, each anyon costing the energy `2 J`; a basis state is not an
eigenvector as soon as some vertex has a non-zero star.

On small maps: the two eigenstates on the segment on the sphere, the m-particles of a basis
state on the loop on the sphere, a pair of each kind on the tetrahedron. On the `L × L` square
lattice on the torus the notion is the one read off the operators `ToricCode.vertexOp` and
`ToricCode.plaquetteOp` of Kitaev's lattice; there the states without anyons are the non-zero
vectors of the code space, the `3 × 3` torus has a state with two separated e-particles and two
m-particles, and on the `1 × 1` torus no state has anyons.
-/

namespace ToricCode.AnyonSanity

open Quantum CombinatorialMapB

open scoped symmDiff

/-- A non-zero vector of a complex vector space is not its own negative. -/
theorem neg_ne_self {H : Type*} [AddCommGroup H] [Module ℂ H] {ψ : H} (h : ψ ≠ 0) : -ψ ≠ ψ := by
  intro h'
  have h2 : (2 : ℂ) • ψ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h']
    exact neg_add_cancel ψ
  exact h ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Two sets that give a non-zero vector the same signs have the same members. -/
theorem mem_iff_of_ite_eq {H : Type*} [AddCommGroup H] [Module ℂ H] {ψ : H} (h : ψ ≠ 0)
    {α : Type*} [DecidableEq α] {a b : Finset α} (s : α)
    (hs : (if s ∈ a then -ψ else ψ) = (if s ∈ b then -ψ else ψ)) : s ∈ a ↔ s ∈ b := by
  by_cases ha : s ∈ a <;> by_cases hb : s ∈ b <;> simp only [ha, hb, if_true, if_false] at hs ⊢
  · exact absurd hs (neg_ne_self h)
  · exact absurd hs.symm (neg_ne_self h)

/-- The sign attached to a point by the two ends of a path: `-1` exactly when the point is one,
and only one, of the two ends. -/
theorem ite_ends_eq {α : Type*} [DecidableEq α] (s u w : α) :
    (if ((if s = u then 1 else 0) + (if s = w then 1 else 0) : ZMod 2) = 0 then (1 : ℂ)
      else -1) = if s ∈ ({u} : Finset α) ∆ {w} then -1 else 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_or_ne s u with rfl | h1 <;> rcases eq_or_ne s w with rfl | h2 <;>
    simp [Finset.mem_symmDiff, *]

/-- Two different points, added to the empty set one after the other, make a pair. -/
theorem empty_symmDiff_pair {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    (∅ : Finset α) ∆ ({a} ∆ {b}) = {a, b} := by
  ext s
  rcases eq_or_ne s a with rfl | h1 <;> rcases eq_or_ne s b with rfl | h2 <;>
    simp_all [Finset.mem_symmDiff]

/-- Strings of a family of bit patterns applied to a common eigenvector of the strings of its
members: the sign is the parity of the number of members with eigenvalue `-1`. -/
theorem string_sum_apply {E κ : Type*} [DecidableEq κ]
    (O : (E → ZMod 2) → EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2))
    (hmul : ∀ a b, O a * O b = O (a + b)) (h0 : O 0 = 1) (v : κ → E → ZMod 2)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (e : Finset κ)
    (hψ : ∀ s, O (v s) ψ = if s ∈ e then -ψ else ψ) (S : Finset κ) :
    O (∑ s ∈ S, v s) ψ = (-1 : ℂ) ^ (S ∩ e).card • ψ := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ← hmul]
    change O (v a) (O (∑ s ∈ S, v s) ψ) = _
    rw [ih, map_smul, hψ a]
    by_cases hae : a ∈ e
    · rw [if_pos hae, Finset.insert_inter_of_mem hae,
        Finset.card_insert_of_notMem fun h => ha (Finset.mem_of_mem_inter_left h), pow_succ,
        mul_smul, neg_one_smul]
    · rw [if_neg hae, Finset.insert_inter_of_notMem hae]

/-! ### On every combinatorial map -/

section General

variable {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableEq F]

/-- The vertex and face operators of the toric code on a combinatorial map have a common
non-zero fixed vector. -/
theorem exists_ne_zero_fixed [Fintype V] [Fintype F] (M : CombinatorialMapB D V E F) :
    ∃ ψ : EuclideanSpace ℂ (E → ZMod 2), ψ ≠ 0 ∧
      (∀ s, pauliXString (M.star s) ψ = ψ) ∧ ∀ p, pauliZString (M.dual.star p) ψ = ψ := by
  obtain ⟨ψ, h0, hZ, hX⟩ := LevinWen.exists_ne_zero_fixed M.dual
  exact ⟨ψ, h0, fun s => by rw [← M.dual_dual_star s]; exact hX s, hZ⟩

/-- The states without anyons are the ground states: for `J > 0`, a state has no anyons exactly
when it is a non-zero vector of the ground space of the Hamiltonian `-J (∑ A_s + ∑ B_p)`. -/
theorem hasAnyons_empty_iff_mem_groundSpace [Fintype V] [Fintype F]
    (M : CombinatorialMapB D V E F) (J : ℝ) (hJ : 0 < J) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    HasAnyons M ψ ∅ ∅ ↔ ψ ≠ 0 ∧ ψ ∈ groundSpace
      (-(J • ∑ s, pauliXString (M.star s)) - J • ∑ p, pauliZString (M.dual.star p)) := by
  have hG := coe_groundSpace_neg_smul_sum_sub_smul_sum J J hJ hJ
    (fun s => pauliXString (M.star s)) (fun p => pauliZString (M.dual.star p))
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (fun _ => star_pauliXString _) (fun _ => star_pauliZString _) (exists_ne_zero_fixed M)
  rw [← SetLike.mem_coe, hG]
  simp [HasAnyons]

/-- On every combinatorial map there is a state without anyons. -/
theorem exists_hasAnyons_empty [Fintype V] [Fintype F] (M : CombinatorialMapB D V E F) :
    ∃ ψ : EuclideanSpace ℂ (E → ZMod 2), HasAnyons M ψ ∅ ∅ := by
  obtain ⟨ψ, h0, hA, hB⟩ := exists_ne_zero_fixed M
  exact ⟨ψ, h0, fun s => by simpa using hA s, fun p => by simpa using hB p⟩

/-- The positions of the e-particles and of the m-particles are determined by the state. -/
theorem hasAnyons_unique {M : CombinatorialMapB D V E F} {ψ : EuclideanSpace ℂ (E → ZMod 2)}
    {e e' : Finset V} {m m' : Finset F} (h : HasAnyons M ψ e m) (h' : HasAnyons M ψ e' m') :
    e = e' ∧ m = m' := by
  exact ⟨Finset.ext fun s => mem_iff_of_ite_eq h.1 s ((h.2.1 s).symm.trans (h'.2.1 s)),
    Finset.ext fun p => mem_iff_of_ite_eq h.1 p ((h.2.2 p).symm.trans (h'.2.2 p))⟩

/-- Transport of anyons by an operator `Z` of square one that commutes or anticommutes with each
vertex operator and each face operator (helper for the tests below). -/
theorem hasAnyons_of_sign {M : CombinatorialMapB D V E F} {ψ : EuclideanSpace ℂ (E → ZMod 2)}
    {e : Finset V} {m : Finset F} (h : HasAnyons M ψ e m)
    (Z : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2)) (hZ : Z * Z = 1)
    (a : Finset V) (b : Finset F)
    (hA : ∀ s, pauliXString (M.star s) * Z =
      (if s ∈ a then -1 else 1 : ℂ) • (Z * pauliXString (M.star s)))
    (hB : ∀ p, pauliZString (M.dual.star p) * Z =
      (if p ∈ b then -1 else 1 : ℂ) • (Z * pauliZString (M.dual.star p))) :
    HasAnyons M (Z ψ) (e ∆ a) (m ∆ b) := by
  have app : ∀ (O : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2)) (c : ℂ),
      O * Z = c • (Z * O) → O (Z ψ) = c • Z (O ψ) := fun O c hO => by
    have := congrArg
      (fun T : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) => T ψ) hO
    simpa using this
  refine ⟨fun h0 => h.1 ?_, fun s => ?_, fun p => ?_⟩
  · have := congrArg
      (fun T : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) => T ψ) hZ
    simpa [h0] using this.symm
  · rw [app _ _ (hA s), h.2.1 s]
    by_cases h1 : s ∈ e <;> by_cases h2 : s ∈ a <;> simp [Finset.mem_symmDiff, h1, h2]
  · rw [app _ _ (hB p), h.2.2 p]
    by_cases h1 : p ∈ m <;> by_cases h2 : p ∈ b <;> simp [Finset.mem_symmDiff, h1, h2]

/-- A string of `σᶻ` along an edge path from the vertex `u` to the vertex `w` changes the
e-particles at the two ends of the path, creating or removing one at each, and changes nothing
else; along a closed path it changes nothing. -/
theorem hasAnyons_pauliZString_pathChain {M : CombinatorialMapB D V E F}
    {ψ : EuclideanSpace ℂ (E → ZMod 2)} {e : Finset V} {m : Finset F} (h : HasAnyons M ψ e m)
    (γ : List D) (u w : V) (hγ : M.IsPath γ u w) :
    HasAnyons M (pauliZString (M.pathChain γ) ψ) (e ∆ ({u} ∆ {w})) m := by
  have := hasAnyons_of_sign h (pauliZString (M.pathChain γ)) (pauliZString_mul_self _)
    ({u} ∆ {w}) ∅
    (fun s => by
      rw [pauliXString_mul_pauliZString, M.star_dotProduct_pathChain s γ u w hγ, ite_ends_eq])
    (fun p => by
      rw [if_neg (Finset.notMem_empty p), one_smul]
      exact (commute_pauliZString _ _).eq)
  rwa [show m ∆ (∅ : Finset F) = m from symmDiff_bot m] at this

/-- A string of `σˣ` along a path in the dual map, from the face `p` to the face `q` across
edges, changes the m-particles on the two end faces, creating or removing one on each, and
changes nothing else. -/
theorem hasAnyons_pauliXString_dual_pathChain {M : CombinatorialMapB D V E F}
    {ψ : EuclideanSpace ℂ (E → ZMod 2)} {e : Finset V} {m : Finset F} (h : HasAnyons M ψ e m)
    (γ : List D) (p q : F) (hγ : M.dual.IsPath γ p q) :
    HasAnyons M (pauliXString (M.dual.pathChain γ) ψ) e (m ∆ ({p} ∆ {q})) := by
  have := hasAnyons_of_sign h (pauliXString (M.dual.pathChain γ)) (pauliXString_mul_self _)
    ∅ ({p} ∆ {q})
    (fun s => by
      rw [if_neg (Finset.notMem_empty s), one_smul]
      exact (commute_pauliXString _ _).eq)
    (fun r => by
      rw [pauliZString_mul_pauliXString, M.dual.star_dotProduct_pathChain r γ p q hγ,
        ite_ends_eq])
  rwa [show e ∆ (∅ : Finset V) = e from symmDiff_bot e] at this

/-- A `σᶻ` on the edge of a dart `d` changes the e-particles at the two ends of the edge and
nothing else; on a loop it changes nothing. -/
theorem hasAnyons_pauliZ_edge {M : CombinatorialMapB D V E F}
    {ψ : EuclideanSpace ℂ (E → ZMod 2)} {e : Finset V} {m : Finset F} (h : HasAnyons M ψ e m)
    (d : D) :
    HasAnyons M (pauliZ (M.edge d) ψ) (e ∆ ({M.vert d} ∆ {M.vert (M.flip d)})) m := by
  have := hasAnyons_pauliZString_pathChain h [d] (M.vert d) (M.vert (M.flip d)) ⟨rfl, rfl⟩
  rwa [M.pathChain_cons, M.pathChain_nil, add_zero, ← pauliZ_eq_pauliZString] at this

/-- A `σˣ` on the edge of a dart `d` changes the m-particles on the two faces next to the edge
and nothing else; on an edge with the same face on both sides it changes nothing. -/
theorem hasAnyons_pauliX_edge {M : CombinatorialMapB D V E F}
    {ψ : EuclideanSpace ℂ (E → ZMod 2)} {e : Finset V} {m : Finset F} (h : HasAnyons M ψ e m)
    (d : D) :
    HasAnyons M (pauliX (M.edge d) ψ) e (m ∆ ({M.face d} ∆ {M.face (M.flip d)})) := by
  have := hasAnyons_pauliXString_dual_pathChain h [d] (M.face d) (M.face (M.flip d)) ⟨rfl, rfl⟩
  rwa [M.dual.pathChain_cons, M.dual.pathChain_nil, add_zero, ← pauliX_eq_pauliXString] at this

/-- A `σᶻ` on an edge that is not a loop, applied to a ground state, creates a pair of
e-particles, at the two ends of the edge, and no m-particle. -/
theorem hasAnyons_pauliZ_of_empty {M : CombinatorialMapB D V E F}
    {ψ : EuclideanSpace ℂ (E → ZMod 2)} (h : HasAnyons M ψ ∅ ∅) (d : D)
    (hd : M.vert d ≠ M.vert (M.flip d)) :
    HasAnyons M (pauliZ (M.edge d) ψ) {M.vert d, M.vert (M.flip d)} ∅ := by
  have := hasAnyons_pauliZ_edge h d
  rwa [empty_symmDiff_pair hd] at this

/-- A `σˣ` on an edge with two different faces next to it, applied to a ground state, creates a
pair of m-particles, on these two faces, and no e-particle. -/
theorem hasAnyons_pauliX_of_empty {M : CombinatorialMapB D V E F}
    {ψ : EuclideanSpace ℂ (E → ZMod 2)} (h : HasAnyons M ψ ∅ ∅) (d : D)
    (hd : M.face d ≠ M.face (M.flip d)) :
    HasAnyons M (pauliX (M.edge d) ψ) ∅ {M.face d, M.face (M.flip d)} := by
  have := hasAnyons_pauliX_edge h d
  rwa [empty_symmDiff_pair hd] at this

omit [Fintype E] [DecidableEq F] in
/-- The stars of all the vertices add up to zero modulo 2: every edge has two ends. -/
theorem sum_star [Fintype V] (M : CombinatorialMapB D V E F) : ∑ v, M.star v = 0 := by
  funext j
  obtain ⟨d, rfl⟩ := M.edge_surjective j
  rw [Finset.sum_apply]
  simp only [M.star_edge, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact CharTwo.add_self_eq_zero _

/-- The anyons of each kind come in pairs: the number of e-particles of a state is even, and so
is the number of its m-particles. Every edge has two ends and two sides, so the product of all
vertex operators, and of all face operators, is the identity. -/
theorem hasAnyons_even_card [Fintype V] [Fintype F] {M : CombinatorialMapB D V E F}
    {ψ : EuclideanSpace ℂ (E → ZMod 2)} {e : Finset V} {m : Finset F} (h : HasAnyons M ψ e m) :
    Even e.card ∧ Even m.card := by
  have key : ∀ n : ℕ, ψ = (-1 : ℂ) ^ n • ψ → Even n := fun n hn => by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow, neg_one_smul] at hn
    exact neg_ne_self h.1 hn.symm
  constructor
  · have := string_sum_apply pauliXString pauliXString_mul pauliXString_zero M.star ψ e h.2.1
      Finset.univ
    rw [sum_star, pauliXString_zero, Finset.univ_inter] at this
    exact key _ this
  · have := string_sum_apply pauliZString pauliZString_mul pauliZString_zero M.dual.star ψ m h.2.2
      Finset.univ
    rw [sum_star, pauliZString_zero, Finset.univ_inter] at this
    exact key _ this

/-- No state has exactly one e-particle, whatever its m-particles are. -/
theorem not_hasAnyons_singleton [Fintype V] [Fintype F] (M : CombinatorialMapB D V E F)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (s : V) (m : Finset F) : ¬ HasAnyons M ψ {s} m :=
  fun h => by
    have := (hasAnyons_even_card h).1
    rw [Finset.card_singleton] at this
    exact absurd this (by decide)

/-- A state with anyons is an eigenvector of the Hamiltonian `-J (∑ A_s + ∑ B_p)`; over the
ground energy `-J (|V| + |F|)` each e-particle and each m-particle costs the energy `2 J`. -/
theorem hasAnyons_hamiltonian_apply [Fintype V] [Fintype F] {M : CombinatorialMapB D V E F}
    {ψ : EuclideanSpace ℂ (E → ZMod 2)} {e : Finset V} {m : Finset F} (h : HasAnyons M ψ e m)
    (J : ℝ) :
    (-(J • ∑ s, pauliXString (M.star s)) - J • ∑ p, pauliZString (M.dual.star p)) ψ =
      ((-(J * (Fintype.card V + Fintype.card F)) + 2 * J * (e.card + m.card) : ℝ) : ℂ) • ψ := by
  rw [neg_smul_sum_sub_smul_sum_apply_of_sign J J _ _ ψ e m
    (fun s => by rw [h.2.1 s]; split_ifs <;> simp)
    (fun p => by rw [h.2.2 p]; split_ifs <;> simp)]
  congr 2
  ring

/-- The basis state of a bit string has no set of anyons as soon as some vertex has a non-zero
star: it is not an eigenvector of the vertex operator there. -/
theorem not_hasAnyons_single (M : CombinatorialMapB D V E F) (x : E → ZMod 2) (s : V)
    (hs : M.star s ≠ 0) (e : Finset V) (m : Finset F) :
    ¬ HasAnyons M (EuclideanSpace.single x 1) e m := fun h => by
  have h1 := h.2.1 s
  rw [pauliXString_apply_single] at h1
  have h2 := congrArg (fun ψ : EuclideanSpace ℂ (E → ZMod 2) => ψ.ofLp x) h1
  have hx : x ≠ x + M.star s := fun hx => hs (by simpa using hx)
  split_ifs at h2 <;> simp [hx] at h2

end General

/-! ### Small maps on the sphere -/

/-- On the segment on the sphere, with two vertices, one edge and one face, the difference of
the two basis states has an e-particle at each of the two vertices and no m-particle, and these
are its only sets of positions. -/
theorem hasAnyons_segment_sub (e : Finset (Fin 2)) (m : Finset (Fin 1)) :
    HasAnyons segmentSphere (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1) e m ↔
      e = Finset.univ ∧ m = ∅ := by
  have h1 : (1 : Fin 1 → ZMod 2) + 1 = 0 := by decide
  have hs : ∀ v, segmentSphere.star v = 1 := by decide
  have hd : ∀ p, segmentSphere.dual.star p = 0 := by decide
  have h : HasAnyons segmentSphere
      (EuclideanSpace.single (0 : Fin 1 → ZMod 2) 1 - EuclideanSpace.single 1 1) Finset.univ ∅ := by
    refine ⟨fun h => ?_, fun s => ?_, fun p => ?_⟩
    · have h2 := congrArg (fun ψ : EuclideanSpace ℂ (Fin 1 → ZMod 2) => ψ.ofLp 0) h
      simp at h2
    · rw [if_pos (Finset.mem_univ s), hs, map_sub, pauliXString_apply_single,
        pauliXString_apply_single, zero_add, h1, neg_sub]
    · rw [if_neg (Finset.notMem_empty p), hd, pauliZString_zero]
      rfl
  constructor
  · intro h'
    exact hasAnyons_unique h' h
  · rintro ⟨rfl, rfl⟩
    exact h

/-- On the segment on the sphere the sum of the two basis states has no anyons, whatever sets of
positions are proposed: it is a ground state. -/
theorem hasAnyons_segment_add (e : Finset (Fin 2)) (m : Finset (Fin 1)) :
    HasAnyons segmentSphere (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) e m ↔
      e = ∅ ∧ m = ∅ := by
  have h1 : (1 : Fin 1 → ZMod 2) + 1 = 0 := by decide
  have hs : ∀ v, segmentSphere.star v = 1 := by decide
  have hd : ∀ p, segmentSphere.dual.star p = 0 := by decide
  have h : HasAnyons segmentSphere
      (EuclideanSpace.single (0 : Fin 1 → ZMod 2) 1 + EuclideanSpace.single 1 1) ∅ ∅ := by
    refine ⟨fun h => ?_, fun s => ?_, fun p => ?_⟩
    · have h2 := congrArg (fun ψ : EuclideanSpace ℂ (Fin 1 → ZMod 2) => ψ.ofLp 0) h
      simp at h2
    · rw [if_neg (Finset.notMem_empty s), hs, map_add, pauliXString_apply_single,
        pauliXString_apply_single, zero_add, h1, add_comm]
    · rw [if_neg (Finset.notMem_empty p), hd, pauliZString_zero]
      rfl
  constructor
  · intro h'
    exact hasAnyons_unique h' h
  · rintro ⟨rfl, rfl⟩
    exact h

/-- On the loop on the sphere, with one vertex, one edge and two faces, the basis state of the
bit `1` has an m-particle on each of the two faces and no e-particle, and these are its only
sets of positions. -/
theorem hasAnyons_loop_single_one (e : Finset (Fin 1)) (m : Finset (Fin 2)) :
    HasAnyons loopSphere (EuclideanSpace.single 1 1) e m ↔ e = ∅ ∧ m = Finset.univ := by
  have hs : ∀ v, loopSphere.star v = 0 := by decide
  have hd : ∀ p, loopSphere.dual.star p = 1 := by decide
  have hdot : (1 : Fin 1 → ZMod 2) ⬝ᵥ 1 ≠ 0 := by decide
  have h : HasAnyons loopSphere (EuclideanSpace.single (1 : Fin 1 → ZMod 2) 1) ∅ Finset.univ := by
    refine ⟨fun h => ?_, fun s => ?_, fun p => ?_⟩
    · have h2 := congrArg (fun ψ : EuclideanSpace ℂ (Fin 1 → ZMod 2) => ψ.ofLp 1) h
      simp at h2
    · rw [if_neg (Finset.notMem_empty s), hs, pauliXString_zero]
      rfl
    · rw [if_pos (Finset.mem_univ p), hd, pauliZString_apply_single, if_neg hdot, neg_one_smul]
  constructor
  · intro h'
    exact hasAnyons_unique h' h
  · rintro ⟨rfl, rfl⟩
    exact h

/-- On the tetrahedron there is a state with a pair of e-particles at the vertices `0` and `1`,
the two ends of an edge, and no m-particle; and a state with a pair of m-particles on the faces
`0` and `2`, the two faces next to that edge, and no e-particle. -/
theorem exists_hasAnyons_tetrahedron :
    (∃ ψ, HasAnyons tetrahedron ψ {0, 1} ∅) ∧ ∃ ψ, HasAnyons tetrahedron ψ ∅ {0, 2} := by
  obtain ⟨ψ, h⟩ := exists_hasAnyons_empty tetrahedron
  exact ⟨⟨_, hasAnyons_pauliZ_of_empty h 0 (by decide)⟩,
    ⟨_, hasAnyons_pauliX_of_empty h 0 (by decide)⟩⟩

/-! ### The square lattice on the torus -/

section SquareTorus

variable (L : ℕ) [NeZero L]

/-- On the `L × L` square lattice on the torus the anyons are read off the vertex operators
`ToricCode.vertexOp` and the face operators `ToricCode.plaquetteOp` of Kitaev's lattice. -/
theorem hasAnyons_squareTorus_iff (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2))
    (e m : Finset (ZMod L × ZMod L)) :
    HasAnyons (squareTorus L) ψ e m ↔
      ψ ≠ 0 ∧ (∀ s, vertexOp L s ψ = if s ∈ e then -ψ else ψ) ∧
        ∀ p, plaquetteOp L p ψ = if p ∈ m then -ψ else ψ := by
  simp only [HasAnyons, squareTorus_star, squareTorus_dual_star, vertexOp_eq_pauliXString,
    plaquetteOp_eq_pauliZString]

/-- On the square lattice on the torus a state has no anyons exactly when it is a non-zero vector
of the code space of the toric code. -/
theorem hasAnyons_squareTorus_empty_iff
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) :
    HasAnyons (squareTorus L) ψ ∅ ∅ ↔ ψ ≠ 0 ∧ ψ ∈ codeSpace L := by
  rw [hasAnyons_squareTorus_iff]
  exact ⟨fun h => ⟨h.1, fun s => by simpa using h.2.1 s, fun p => by simpa using h.2.2 p⟩,
    fun h => ⟨h.1, fun s => by simpa using h.2.1 s, fun p => by simpa using h.2.2 p⟩⟩

/-- On the `3 × 3` torus there is an excited state with two e-particles that are not at the
ends of one edge, at `(0, 0)` and `(2, 0)`, and two m-particles, on the faces `(0, 0)` and
`(0, 2)`: a string of `σᶻ` along the path of the two edges from `(0, 0)` to `(1, 0)` and from
`(1, 0)` to `(2, 0)`, and a `σˣ` on the first of them, applied to a ground state. -/
theorem exists_hasAnyons_squareTorus_three :
    ∃ ψ, HasAnyons (squareTorus 3) ψ {(0, 0), (2, 0)} {(0, 0), (0, 2)} := by
  obtain ⟨ψ, h⟩ := exists_hasAnyons_empty (squareTorus 3)
  have h1 := hasAnyons_pauliZString_pathChain h [(0, 0, 0), (1, 0, 0)] (0, 0) (2, 0)
    (by decide)
  have h2 := hasAnyons_pauliX_edge h1 (0, 0, 0)
  have e1 : (∅ : Finset (ZMod 3 × ZMod 3)) ∆ ({(0, 0)} ∆ {(2, 0)}) = {(0, 0), (2, 0)} := by
    decide
  have e2 : (∅ : Finset (ZMod 3 × ZMod 3)) ∆
      ({(squareTorus 3).face (0, 0, 0)} ∆ {(squareTorus 3).face ((squareTorus 3).flip (0, 0, 0))})
      = {(0, 0), (0, 2)} := by decide
  rw [e1, e2] at h2
  exact ⟨_, h2⟩

/-- On the `1 × 1` torus all vertex and face operators are the identity: every non-zero state is
a ground state, and no state has anyons. -/
theorem hasAnyons_squareTorus_one_iff (ψ : EuclideanSpace ℂ (ZMod 1 × ZMod 1 × Fin 2 → ZMod 2))
    (e m : Finset (ZMod 1 × ZMod 1)) :
    HasAnyons (squareTorus 1) ψ e m ↔ ψ ≠ 0 ∧ e = ∅ ∧ m = ∅ := by
  have h0 : ψ ≠ 0 → HasAnyons (squareTorus 1) ψ ∅ ∅ := fun h =>
    ⟨h, fun s => by
      rw [squareTorus_star, starVec_one, pauliXString_zero, if_neg (Finset.notMem_empty s)]
      rfl, fun p => by
      rw [squareTorus_dual_star, faceVec_one, pauliZString_zero, if_neg (Finset.notMem_empty p)]
      rfl⟩
  constructor
  · intro h
    exact ⟨h.1, hasAnyons_unique h (h0 h.1)⟩
  · rintro ⟨h, rfl, rfl⟩
    exact h0 h

end SquareTorus

end ToricCode.AnyonSanity
