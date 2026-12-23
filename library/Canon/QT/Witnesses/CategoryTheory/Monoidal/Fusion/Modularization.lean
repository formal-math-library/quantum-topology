import Canon.Algebra.Vertex.EdgeCharacter
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finset.Finsupp
import Mathlib.LinearAlgebra.Finsupp.Supported

open scoped Classical

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Modularization

/-- The diagonal operator `x ↦ (b ↦ w b * x b)` on `B →₀ ℂ`. -/
def diagonal {B : Type} (w : B → ℂ) : Module.End ℂ (B →₀ ℂ) where
  toFun x := w • x
  map_add' x y := by ext b; simp [Finsupp.coe_pointwise_smul, mul_add]
  map_smul' c x := by ext b; simp [Finsupp.coe_pointwise_smul, mul_left_comm]

theorem diagonal_apply {B : Type} (w : B → ℂ) (x : B →₀ ℂ) (b : B) :
    diagonal w x b = w b * x b := by
  simp [diagonal, Finsupp.coe_pointwise_smul]

theorem diagonal_commute {B : Type} (w v : B → ℂ) : Commute (diagonal w) (diagonal v) := by
  refine LinearMap.ext fun x => Finsupp.ext fun b => ?_
  simp only [Module.End.mul_apply, diagonal_apply]
  ring

theorem pow_sub_diagonal_apply {B : Type} (w : B → ℂ) (h : ℂ) (k : ℕ) (x : B →₀ ℂ) (b : B) :
    ((diagonal w - h • 1) ^ k) x b = (w b - h) ^ k * x b := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [diagonal_apply, pow_succ, sub_mul, mul_assoc]

/-- A vector in a generalized eigenspace of a diagonal operator is supported on the basis vectors
of that eigenvalue. -/
theorem support_subset_of_mem_maxGenEigenspace {B : Type} (w : B → ℂ) (h : ℂ) (x : B →₀ ℂ)
    (hx : x ∈ (diagonal w).maxGenEigenspace h) : ↑x.support ⊆ {b | w b = h} := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  intro b hb
  have h0 := congrArg (· b) hk
  simp only [pow_sub_diagonal_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact sub_eq_zero.mp (pow_eq_zero_iff'.mp h0).1
  · exact absurd h0 (Finsupp.mem_support_iff.mp hb)

/-- The basis vector `b` is an eigenvector of `diagonal w` of eigenvalue `w b`. -/
theorem single_mem_maxGenEigenspace {B : Type} (w : B → ℂ) (b : B) (c : ℂ) :
    Finsupp.single b c ∈ (diagonal w).maxGenEigenspace (w b) := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, Finsupp.ext fun b' => ?_⟩
  rw [pow_sub_diagonal_apply, Finsupp.coe_zero, Pi.zero_apply, pow_one]
  by_cases hb : b' = b
  · rw [hb, sub_self, zero_mul]
  · rw [Finsupp.single_eq_of_ne hb, mul_zero]

/-- The edge theory on the free `ℂ`-spaces with bases `B a`, on which `L₀`, `L̄₀` are
diagonal with eigenvalues `wt a b`, `wtBar a b`, each joint eigenvalue having finitely many basis
vectors. -/
def diagonalEdge {L : Type} (B : L → Type) (vac : L) (wt wtBar : ∀ a, B a → ℂ)
    (hfin : ∀ a h hbar, {b | wt a b = h ∧ wtBar a b = hbar}.Finite) (c cbar : ℝ) :
    CFT.EdgeTheory.{0, 0} L where
  vacuum := vac
  space a := ModuleCat.of ℂ (B a →₀ ℂ)
  weight a := diagonal (wt a)
  weightBar a := diagonal (wtBar a)
  commute_weight a := diagonal_commute _ _
  finiteDimensional_weightSpace a h hbar := by
    have : FiniteDimensional ℂ
        (Finsupp.supported ℂ ℂ {b | wt a b = h ∧ wtBar a b = hbar}) := by
      have := (hfin a h hbar).to_subtype
      exact LinearEquiv.finiteDimensional
        (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) _).symm
    refine Submodule.finiteDimensional_of_le
      (S₂ := Finsupp.supported ℂ ℂ {b | wt a b = h ∧ wtBar a b = hbar}) fun x hx => ?_
    intro b hb
    exact ⟨support_subset_of_mem_maxGenEigenspace (wt a) h x hx.1 hb,
      support_subset_of_mem_maxGenEigenspace (wtBar a) hbar x hx.2 hb⟩
  iSup_weightSpace_eq_top a := by
    refine eq_top_iff.mpr fun x hx => ?_
    clear hx
    induction x using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single b c =>
      exact Submodule.mem_iSup_of_mem (wt a b) (Submodule.mem_iSup_of_mem (wtBar a b)
        ⟨single_mem_maxGenEigenspace (wt a) b c, single_mem_maxGenEigenspace (wtBar a) b c⟩)
  centralCharge := c
  centralChargeBar := cbar

/-- The level `∑ (i + 1) dᵢ` of the Fock state `α_{-1}^{d₀} α_{-2}^{d₁} ⋯ |0⟩`. -/
def level (d : ℕ →₀ ℕ) : ℕ := Finsupp.weight (fun i : ℕ => i + 1) d

theorem le_level (d : ℕ →₀ ℕ) (i : ℕ) : d i ≤ level d :=
  Finsupp.le_weight _ (Nat.succ_ne_zero i) d

theorem succ_le_level {d : ℕ →₀ ℕ} {i : ℕ} (hi : d i ≠ 0) : i + 1 ≤ level d :=
  Finsupp.le_weight_of_ne_zero' (w := fun i : ℕ => i + 1) hi

/-- Each level of the Fock space has finitely many monomial states. -/
theorem finite_level_eq (n : ℕ) : {d : ℕ →₀ ℕ | level d = n}.Finite := by
  refine (Finset.finite_toSet
    ((Finset.range n).finsupp fun _ => Finset.range (n + 1))).subset fun d hd => ?_
  replace hd : level d = n := hd
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  refine ⟨fun i hi => ?_, fun i _ => ?_⟩
  · have := succ_le_level (Finsupp.mem_support_iff.mp hi)
    rw [Finset.mem_range]
    omega
  · have := le_level d i
    rw [Finset.mem_range]
    omega

/-- The chiral free boson, the edge theory of central charge `c = 1`: one (vacuum) sector whose
fields are the Heisenberg Fock space `ℂ[α_{-1}, α_{-2}, …]|0⟩`, `L₀` the level, `L̄₀ = 0`,
`c̄ = 0`; its vacuum character is `η(τ)⁻¹`.
Catalogue: qt-def-vacuum-character-and-sector-character-of-edge-excitations. -/
def freeBoson : CFT.EdgeTheory.{0, 0} Unit :=
  diagonalEdge (fun _ => ℕ →₀ ℕ) () (fun _ d => (level d : ℂ)) (fun _ _ => 0)
    (fun _ h hbar => by
      by_cases hh : ∃ n : ℕ, (n : ℂ) = h
      · obtain ⟨n, rfl⟩ := hh
        exact (finite_level_eq n).subset fun d hd => by
          exact_mod_cast hd.1
      · exact Set.finite_empty.subset fun d hd => hh ⟨_, hd.1⟩)
    1 0

/-- The free boson is not degenerate: its vacuum sector, the Fock space, is infinite-dimensional. -/
theorem not_finiteDimensional_freeBoson_space : ¬ FiniteDimensional ℂ (freeBoson.space ()) := by
  intro h
  have : Module.Finite ℂ ((ℕ →₀ ℕ) →₀ ℂ) := h
  have : Finite (ℕ →₀ ℕ) := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ))
  exact not_finite (ℕ →₀ ℕ)

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Modularization
