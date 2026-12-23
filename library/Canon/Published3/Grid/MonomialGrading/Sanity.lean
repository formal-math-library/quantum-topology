/-
Tests for the gradings of the monomials of a grid complex and the total Alexander filtration.
-/
import Canon.Published3.Grid.MonomialGrading
import Canon.Grid.Complex
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.LegacyComplex
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Published.Grid.StateSum

/-!
# Tests for the total Alexander filtration of a grid complex

Values on a diagram of the trefoil and on one of the Hopf link; the effect of a variable; the
Maslov pieces of the grid complex; the total Alexander grading is an integer and half the
difference of two Maslov gradings, up to a constant.  The levels of the total filtration are made
of the levels of the Alexander multi-filtration, and for a knot they are those of its Alexander
filtration; the differential respects them, a variable lowers them by one, and they exhaust the
complex.
-/

namespace Published3

namespace Grid

namespace MonomialGradingSanity

open Equiv MvPolynomial

variable {n : ℕ} (G : Grid.Diagram n) (x : Grid.State n) (m : Fin n → ℕ)

/-! ### The two gradings -/

/-- The Maslov grading of a monomial for the description of grid diagrams in
`Canon.Topology.Knot.Grid`. -/
theorem monomialMaslov_toDiagram (G : GridDiagram n) (m : Fin n →₀ ℕ) :
    monomialMaslov (Grid.Legacy.toDiagram G) x m = _root_.Grid.monomialMaslov G m x :=
  (Grid.Legacy.monomialMaslov_eq G m x).symm

/-- The trefoil diagram with the `O`s on the diagonal and the `X`s two rows higher. -/
def trefoil : Grid.Diagram 5 := ⟨1, finRotate 5 ^ 2, by decide⟩

/-- The Hopf link diagram with the `O`s on the diagonal and the `X`s two rows higher. -/
def hopf : Grid.Diagram 4 := ⟨1, finRotate 4 ^ 2, by decide⟩

/-- On the trefoil diagram the state at the lower left corners of the `O`-squares has the Maslov
grading `-4` and the total Alexander grading `-5`. -/
theorem trefoil_one :
    monomialMaslov trefoil 1 0 = -4 ∧ monomialAlexander trefoil 1 0 = -5 := by decide +kernel

/-- The monomial `U₀ U₁³ · x` for the state `x` at the lower left corners of the `X`-squares of the
trefoil diagram: the gradings are `2 - 2 · 4` and `1 - 4`. -/
theorem trefoil_monomial : monomialMaslov trefoil (finRotate 5 ^ 2) ![1, 3, 0, 0, 0] = -6 ∧
    monomialAlexander trefoil (finRotate 5 ^ 2) ![1, 3, 0, 0, 0] = -3 := by decide +kernel

/-- On the diagram of the Hopf link the two components add up: variables of both lower the total
Alexander grading. -/
theorem hopf_monomial : monomialAlexander hopf (finRotate 4 ^ 2) 0 = 1 ∧
    monomialAlexander hopf (finRotate 4 ^ 2) ![1, 3, 0, 0] = -3 := by decide +kernel

/-- The Maslov grading of a grid state is the value of the Maslov function. -/
theorem monomialMaslov_zero : monomialMaslov G x 0 = G.maslov x := by
  simp [monomialMaslov, Grid.Diagram.generatorDegree]

/-- A variable lowers the Maslov grading by two. -/
theorem monomialMaslov_add_single (i : Fin n) :
    monomialMaslov G x (m + Pi.single i 1) = monomialMaslov G x m - 2 := by
  have h : ∑ j, ((Pi.single i 1 : Fin n → ℕ) j : ℤ) = 1 := by
    rw [← Nat.cast_sum, Finset.sum_pi_single' i 1 Finset.univ, if_pos (Finset.mem_univ i),
      Nat.cast_one]
  simp only [monomialMaslov, Grid.Diagram.generatorDegree, Pi.add_apply, Nat.cast_add,
    Finset.sum_add_distrib, h]
  ring

/-- The monomials of Maslov grading `d` are those of the summand `C⁻_d(G)` of the grid complex. -/
theorem single_mem_maslovPiece_iff (k : Type*) [CommRing k] [Nontrivial k] (m : Fin n →₀ ℕ)
    (d : ℤ) : Finsupp.single x (monomial m (1 : k)) ∈ G.maslovPiece k d ↔
      monomialMaslov G x m = d := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨x, m, h, rfl⟩⟩
  by_contra hd
  have h0 := (((G.maslovPiece_isInternal k).addSubgroup_iSupIndep.pairwiseDisjoint hd).le_bot
    ⟨Submodule.subset_span ⟨x, m, rfl, rfl⟩, h⟩ : Finsupp.single x (monomial m (1 : k)) ∈ _)
  rw [AddSubgroup.mem_bot, Finsupp.single_eq_zero, monomial_eq_zero] at h0
  exact one_ne_zero h0

/-- The total Alexander grading is the sum of the Alexander functions minus the total exponent. -/
theorem monomialAlexander_eq :
    monomialAlexander G x m = Published.Grid.totalAlexander G x - ∑ i, (m i : ℚ) := by
  unfold monomialAlexander Grid.Diagram.generatorDegree
  rw [Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_fiberwise Finset.univ G.comp fun i => (m i : ℚ)

/-- A variable lowers the total Alexander grading by one, whatever its component. -/
theorem monomialAlexander_add_single (i : Fin n) :
    monomialAlexander G x (m + Pi.single i 1) = monomialAlexander G x m - 1 := by
  have h : ∑ j, ((Pi.single i 1 : Fin n → ℕ) j : ℚ) = 1 := by
    rw [← Nat.cast_sum, Finset.sum_pi_single' i 1 Finset.univ, if_pos (Finset.mem_univ i),
      Nat.cast_one]
  simp only [monomialAlexander_eq, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, h]
  ring

/-- The total Alexander grading is an integer, also for a link, where the Alexander functions of
the components may take half-integral values. -/
theorem exists_int : ∃ z : ℤ, monomialAlexander G x m = z :=
  ⟨G.totalAlexander x - ∑ i, (m i : ℤ), by
    rw [monomialAlexander_eq, Published.Grid.totalAlexander, ← G.totalAlexander_cast]
    push_cast
    rfl⟩

/-- On the Hopf link diagram the Alexander functions of a state take the value `1 / 2`. -/
theorem alexander_hopf (c : hopf.Component) : hopf.alexander (finRotate 4 ^ 2) c = 1 / 2 := by
  revert c
  decide +kernel

/-! ### The filtration -/

variable (k : Type*) [CommRing k] (s : ℤ)

/-- The level `s` of the total filtration is made of the levels `t` of the Alexander
multi-filtration with `∑ t_c ≤ s`. -/
theorem totalAlexanderFiltration_eq_iSup : totalAlexanderFiltration G k s =
    ⨆ t : {t : G.Component → ℚ // ∑ c, t c ≤ s}, G.alexanderFiltration k t.1 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, m, hm, rfl⟩
    exact Submodule.mem_iSup_of_mem ⟨_, hm⟩ (Submodule.subset_span ⟨x, m, fun c => le_rfl, rfl⟩)
  · refine iSup_le fun t => Submodule.span_mono ?_
    rintro _ ⟨x, m, hm, rfl⟩
    exact ⟨x, m, (Finset.sum_le_sum fun c _ => hm c).trans t.2, rfl⟩

/-- For a knot the total filtration is the Alexander filtration. -/
theorem totalAlexanderFiltration_knot [Unique G.Component] :
    totalAlexanderFiltration G k s = G.alexanderFiltration k fun _ => (s : ℚ) := by
  rw [totalAlexanderFiltration_eq_iSup]
  refine le_antisymm (iSup_le fun t => G.alexanderFiltration_mono k fun c => ?_)
    (le_iSup_of_le ⟨fun _ => (s : ℚ), by simp⟩ le_rfl)
  have h := t.2
  rwa [Fintype.sum_unique, Subsingleton.elim default c] at h

/-- The differential respects the total filtration. -/
theorem differential_mem (S : Grid.EmptyRectB n → ℤˣ) {v : Grid.State n →₀ MvPolynomial (Fin n) k}
    (hv : v ∈ totalAlexanderFiltration G k s) :
    G.gridDifferential k S v ∈ totalAlexanderFiltration G k s := by
  rw [totalAlexanderFiltration_eq_iSup] at hv ⊢
  induction hv using Submodule.iSup_induction' with
  | mem t v hv =>
    refine Submodule.mem_iSup_of_mem t ?_
    unfold Grid.Diagram.gridDifferential
    split_ifs
    exacts [G.differential_mem_alexanderFiltration k S hv, zero_mem _]
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw

/-- A variable carries the level `s` into the level `s - 1`. -/
theorem X_smul_mem (i : Fin n) {v : Grid.State n →₀ MvPolynomial (Fin n) k}
    (hv : v ∈ totalAlexanderFiltration G k s) :
    (X i : MvPolynomial (Fin n) k) • v ∈ totalAlexanderFiltration G k (s - 1) := by
  rw [totalAlexanderFiltration_eq_iSup] at hv ⊢
  induction hv using Submodule.iSup_induction' with
  | mem t v hv =>
    refine Submodule.mem_iSup_of_mem ⟨t.1 - Pi.single (G.comp i) 1, ?_⟩
      (G.X_smul_mem_alexanderFiltration k i hv)
    have h := t.2
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
      Finset.mem_univ, if_true]
    push_cast
    linarith
  | zero => rw [smul_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [smul_add]; exact add_mem hv hw

/-- The levels exhaust the grid complex. -/
theorem exists_eq_top : ∃ s, totalAlexanderFiltration G k s = ⊤ := by
  obtain ⟨t, ht⟩ := G.exists_alexanderFiltration_eq_top k
  refine ⟨⌈∑ c, t c⌉, top_le_iff.1 ?_⟩
  rw [totalAlexanderFiltration_eq_iSup, ← ht t le_rfl]
  exact le_iSup_of_le ⟨t, Int.le_ceil _⟩ le_rfl

/-- A monomial lies in the level `s` exactly when its total Alexander grading is at most `s`. -/
theorem single_mem_iff [Nontrivial k] (m : Fin n →₀ ℕ) :
    Finsupp.single x (monomial m (1 : k)) ∈ totalAlexanderFiltration G k s ↔
      monomialAlexander G x m ≤ s := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨x, m, h, rfl⟩⟩
  suffices H : ∀ v ∈ totalAlexanderFiltration G k s, ∀ y, ∀ a ∈ (v y).support,
      monomialAlexander G y a ≤ s by
    refine H _ h x m ?_
    rw [Finsupp.single_eq_same, mem_support_iff, coeff_monomial, if_pos rfl]
    exact one_ne_zero
  intro v hv
  rw [totalAlexanderFiltration_eq_iSup] at hv
  classical
  induction hv using Submodule.iSup_induction' with
  | mem t v hv =>
    intro y a ha
    exact (Finset.sum_le_sum fun c _ => (G.mem_alexanderFiltration_iff k).1 hv y a ha c).trans t.2
  | zero => simp
  | add v w _ _ hv hw =>
    intro y a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    exacts [hv y a h, hw y a h]

/-- On the trefoil diagram the state at the lower left corners of the `O`-squares enters the
filtration at the level `-5`. -/
theorem trefoil_single_one_mem_iff :
    Finsupp.single (1 : Grid.State 5) (1 : MvPolynomial (Fin 5) (ZMod 2)) ∈
      totalAlexanderFiltration trefoil (ZMod 2) s ↔ -5 ≤ s := by
  have h := single_mem_iff trefoil 1 (ZMod 2) s 0
  rw [Finsupp.coe_zero, trefoil_one.2, monomial_zero', C_1] at h
  exact h.trans (by norm_cast)

end MonomialGradingSanity

end Grid

end Published3
