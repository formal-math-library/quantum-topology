import Canon.Quantum.TopologicalPhase
import Canon.Quantum.GroundSpace.Sanity
import Canon.Lemmas.Quantum.DiagonalLevels
import Canon.Lemmas.Bordism.ColouringPositive
import Canon.Bordism.TQFT.Sanity
import Mathlib.Tactic

/-!
# Tests for topological phases of matter

The example is the chain of qubits of every length whose energy is the number of excited sites:
its ground states are the multiples of one product state on every chain, as many as the trivial
theory has states on every manifold. So its class under equality of ground-state degeneracies is
a phase that realizes the trivial theory, and so is the class of its ground states. The chains of
double energy lie in the same class, so a part of it is no phase; the class does not realize the
theory with two states on the point, which the one free qubit realizes instead. The empty set and
a class that realizes nothing are not phases.
-/

namespace Quantum

namespace IsTopologicalPhase.Test

open BordismB BordismB.TQFT BordismB.ClosedOrientedManifold

variable {Λ : Type} {X : Λ → Type} [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
  {L : ∀ l, X l → Type} [∀ l x, Fintype (L l x)] {m : ℕ}

/-- The number of ground states of the Hamiltonian on a lattice. -/
noncomputable def degeneracy (H : LatticeMember L false) (l : Λ) : ℕ :=
  Module.finrank ℂ (groundSpace (H.1 l))

/-- Two lattice Hamiltonians are related when they have as many ground states on every
lattice. -/
def sameDegeneracy (L : ∀ l, X l → Type) [∀ l x, Fintype (L l x)] :
    Setoid (LatticeMember L false) where
  r H H' := ∀ l, degeneracy H l = degeneracy H' l
  iseqv := ⟨fun _ _ => rfl, fun h l => (h l).symm, fun h h' l => (h l).trans (h' l)⟩

/-- Every member of the class has, on every lattice, as many ground states as the theory has
states on every manifold. -/
def MatchesDegeneracy (P : Set (LatticeMember L false)) (Z : TQFT m (ModuleCat.{0} ℂ)) : Prop :=
  ∀ H ∈ P, ∀ l, ∀ S : ClosedOrientedManifold m, degeneracy H l = Module.finrank ℂ (Z.obj S)

/-- The trivial theory gives every manifold one state. -/
theorem finrank_trivialTheory (S : ClosedOrientedManifold m) :
    Module.finrank ℂ ((colouringTQFT ℂ Unit m).obj S) = 1 := by
  classical
  have : Unique (LocallyConstant S.carrier Unit) :=
    { default := LocallyConstant.const _ ()
      uniq := fun f => LocallyConstant.ext fun _ => rfl }
  change Module.finrank ℂ (LocallyConstant S.carrier Unit → ℂ) = 1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unique]

/-- The sets of basis states of the chains of qubits: two at each of the `n` sites. -/
abbrev Qubits : ∀ n : ℕ, Fin n → Type := fun _ _ => Fin 2

/-- The number of excited sites of a configuration of a chain, times `a`. -/
noncomputable def excitations (a : ℝ) (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  a * ∑ i, (σ i : ℝ)

/-- The chains of qubits whose energy is `a` times the number of excited sites. -/
noncomputable def chain (a : ℝ) : LatticeMember Qubits false :=
  ⟨fun n => diagonalHamiltonian (excitations a n),
    fun _ => isSelfAdjoint_diagonalHamiltonian _⟩

/-- For positive `a` only the configuration with no excited site has energy zero. -/
theorem excitations_eq_zero_iff {a : ℝ} (ha : 0 < a) (n : ℕ) (σ : Fin n → Fin 2) :
    excitations a n σ = 0 ↔ σ = 0 := by
  rw [excitations, mul_eq_zero, or_iff_right ha.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => Nat.cast_nonneg _]
  simp only [Finset.mem_univ, forall_const, Nat.cast_eq_zero, funext_iff, Pi.zero_apply]
  exact forall_congr' fun i => Fin.val_eq_zero_iff

/-- A chain has one ground state, the product state with no excited site. -/
theorem degeneracy_chain {a : ℝ} (ha : 0 < a) (n : ℕ) : degeneracy (chain a) n = 1 := by
  classical
  have hm : IsLeast (Set.range (excitations a n)) 0 :=
    ⟨⟨0, (excitations_eq_zero_iff ha n 0).2 rfl⟩, by
      rintro _ ⟨σ, rfl⟩
      exact mul_nonneg ha.le (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)⟩
  have h : groundSpace ((chain a).1 n) =
      Submodule.span ℂ {EuclideanSpace.single (0 : Fin n → Fin 2) (1 : ℂ)} := by
    ext ψ
    rw [Submodule.mem_span_singleton]
    change ψ ∈ groundSpace (diagonalHamiltonian (excitations a n)) ↔ _
    rw [mem_groundSpace_diagonalHamiltonian_iff _ 0 hm]
    constructor
    · intro hψ
      refine ⟨ψ.ofLp 0, ?_⟩
      ext σ
      by_cases hσ : σ = 0
      · subst hσ; simp
      · simp [hσ, hψ σ fun h => hσ ((excitations_eq_zero_iff ha n σ).1 h)]
    · rintro ⟨c, rfl⟩ σ hσ
      have : σ ≠ 0 := fun h => hσ ((excitations_eq_zero_iff ha n σ).2 h)
      simp [this]
  rw [degeneracy, h]
  exact finrank_span_singleton (by simp)

/-- The lattice Hamiltonians on chains with one ground state form a phase that realizes the
trivial theory. -/
theorem isTopologicalPhase_chain (m : ℕ) :
    IsTopologicalPhase false (sameDegeneracy Qubits) (MatchesDegeneracy (m := m))
      {H | (sameDegeneracy Qubits) H (chain 1)} :=
  ⟨Setoid.mem_classes _ _, colouringTQFT ℂ Unit m, Colouring.form ℂ Unit m,
    Colouring.isUnitary_form Unit, Colouring.form_re_pos Unit, fun H hH n S => by
      rw [hH n, degeneracy_chain one_pos, finrank_trivialTheory]⟩

/-- The class of the chains does not realize the theory with two states on the point. -/
theorem not_matchesDegeneracy_qubit :
    ¬ MatchesDegeneracy {H | (sameDegeneracy Qubits) H (chain 1)}
      (colouringTQFT ℂ (Fin 2) 0) := fun h => by
  have h2 := h (chain 1) ((sameDegeneracy Qubits).refl _) 1 point
  rw [degeneracy_chain one_pos, TQFTSanity.finrank_colouringTQFT_obj_point, Nat.card_fin] at h2
  exact absurd h2 (by norm_num)

/-- One qubit without energy has two ground states. -/
theorem degeneracy_zero :
    degeneracy (L := fun (_ : Unit) (_ : Unit) => Fin 2)
      ⟨fun _ => diagonalHamiltonian fun _ => 0, fun _ => isSelfAdjoint_diagonalHamiltonian _⟩
      () = 2 := by
  classical
  have h : groundSpace (diagonalHamiltonian fun _ : Unit → Fin 2 => (0 : ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro ψ _
    rw [mem_groundSpace_diagonalHamiltonian_iff _ 0 ⟨⟨0, rfl⟩, by rintro _ ⟨σ, rfl⟩; exact le_rfl⟩]
    exact fun σ hσ => absurd rfl hσ
  rw [degeneracy, h, finrank_top, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_unit, pow_one]

/-- The ground states of the chains, alone in their class under equality, form a phase that
realizes the trivial theory. -/
theorem isTopologicalPhase_groundStates (m : ℕ) :
    IsTopologicalPhase true (⊥ : Setoid (LatticeMember Qubits true))
      (fun P (Z : TQFT m (ModuleCat.{0} ℂ)) => ∀ G ∈ P, ∀ n, ∀ S : ClosedOrientedManifold m,
        Module.finrank ℂ (G.1 n) = Module.finrank ℂ (Z.obj S))
      {⟨fun n => groundSpace ((chain 1).1 n), (chain 1).1, (chain 1).2, fun _ => rfl⟩} := by
  refine ⟨⟨⟨_, (chain 1).1, (chain 1).2, fun _ => rfl⟩, rfl⟩, colouringTQFT ℂ Unit m,
    Colouring.form ℂ Unit m, Colouring.isUnitary_form Unit, Colouring.form_re_pos Unit,
    fun G hG n S => ?_⟩
  rw [Set.mem_singleton_iff.1 hG]
  exact (degeneracy_chain one_pos n).trans (finrank_trivialTheory S).symm

/-- Ground states are never absent: a member of ground states is nonzero on every lattice with a
configuration. -/
theorem groundState_ne_bot (G : LatticeMember L true) (l : Λ) [Nonempty (∀ x, L l x)] :
    G.1 l ≠ ⊥ := by
  obtain ⟨H, hH, hG⟩ := G.2
  rw [hG l]
  exact GroundSpaceTest.groundSpace_ne_bot _ (hH l)

/-- A phase is not empty. -/
theorem not_isTopologicalPhase_empty (r : Setoid (LatticeMember L false))
    (R : Set (LatticeMember L false) → TQFT m (ModuleCat.{0} ℂ) → Prop) :
    ¬ IsTopologicalPhase false r R ∅ := fun h => Setoid.empty_notMem_classes h.1

/-- If every class realizes every theory, every class is a phase. -/
theorem isTopologicalPhase_of_realizes_all {b : Bool} (r : Setoid (LatticeMember L b))
    {P : Set (LatticeMember L b)} (hP : P ∈ r.classes) :
    IsTopologicalPhase b r (fun _ (_ : TQFT m (ModuleCat.{0} ℂ)) => True) P :=
  ⟨hP, colouringTQFT ℂ Unit m, Colouring.form ℂ Unit m, Colouring.isUnitary_form Unit,
    Colouring.form_re_pos Unit, trivial⟩

/-- A class that realizes no theory is not a phase. -/
theorem not_isTopologicalPhase_of_realizes_none (r : Setoid (LatticeMember L false))
    (P : Set (LatticeMember L false)) :
    ¬ IsTopologicalPhase false r (fun _ (_ : TQFT m (ModuleCat.{0} ℂ)) => False) P := by
  rintro ⟨-, _, _, -, -, h⟩
  exact h

/-- Two phases with a common member are equal. -/
theorem eq_of_mem_of_mem {b : Bool} {r : Setoid (LatticeMember L b)}
    {R : Set (LatticeMember L b) → TQFT m (ModuleCat.{0} ℂ) → Prop}
    {P Q : Set (LatticeMember L b)} (hP : IsTopologicalPhase b r R P)
    (hQ : IsTopologicalPhase b r R Q) {H : LatticeMember L b} (hHP : H ∈ P) (hHQ : H ∈ Q) :
    P = Q := by
  obtain ⟨Q₀, -, hu⟩ := Setoid.classes_eqv_classes (r := r) H
  exact (hu P ⟨hP.1, hHP⟩).trans (hu Q ⟨hQ.1, hHQ⟩).symm

/-- The chains of double energy are other lattice Hamiltonians. -/
theorem chain_two_ne : chain 2 ≠ chain 1 := fun h => by
  have h1 := congrArg (fun H : LatticeMember Qubits false =>
    (H.1 1 (EuclideanSpace.single (1 : Fin 1 → Fin 2) (1 : ℂ))).ofLp 1) h
  simp [chain, diagonalHamiltonian_apply, excitations] at h1

/-- The chains alone, a proper part of their class, are no phase, whatever they realize. -/
theorem not_isTopologicalPhase_singleton
    (R : Set (LatticeMember Qubits false) → TQFT m (ModuleCat.{0} ℂ) → Prop) :
    ¬ IsTopologicalPhase false (sameDegeneracy Qubits) R {chain 1} := by
  rintro ⟨⟨H, hH⟩, -⟩
  have h1 : (sameDegeneracy Qubits) (chain 1) H := (Set.ext_iff.1 hH _).1 rfl
  have h2 : chain 2 ∈ ({chain 1} : Set (LatticeMember Qubits false)) :=
    (Set.ext_iff.1 hH _).2 ((sameDegeneracy Qubits).trans
      (fun n => (degeneracy_chain two_pos n).trans (degeneracy_chain one_pos n).symm) h1)
  exact chain_two_ne (Set.mem_singleton_iff.1 h2)

end IsTopologicalPhase.Test

end Quantum
