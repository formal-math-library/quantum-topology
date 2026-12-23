/-
Tests for the summands of the Lee complex by the quantum grading modulo four.
-/
import Canon.Khovanov.BigradedCohomology.Sanity
import Canon.Khovanov.LeePhi.Sanity
import Canon.Khovanov.QuantumFiltration.Sanity
import Canon.Khovanov.QuantumGrading.Sanity
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Lee.ThinDiagonals
import Canon.Published3.Khovanov.LeeSummand

/-!
# Tests for the summands of the Lee complex

* A chain lies in a summand, or in a step of its filtration, when the gradings of all its generators
  are as prescribed; the step is the part of the quantum filtration in the summand and in one
  homological degree.
* Lee's differential maps every summand to itself and raises the homological degree of a step.
* For a link with `n` components the Lee complex is the direct sum of the summands of `n` and `n +
  2`.
* Value: for the round circle these are the lines of `v₊` and of `v₋`.
-/

namespace Published3.Khovanov.LeeSummandSanity

open Diagram Diagram.Example KhovanovB

variable (R : Type) [CommRing R] (D : PD) (o : D.Orientation)

/-- A span of chains that contains the multiples of certain generators, and only combinations of
them. -/
theorem mem_span_iff (S : EnhancedState D → Prop) (V : Set (EnhancedState D → R))
    (h1 : ∀ v ∈ V, ∀ x, v x ≠ 0 → S x) (h2 : ∀ x, S x → ∀ c, Pi.single x c ∈ V)
    (f : EnhancedState D → R) : f ∈ Submodule.span R V ↔ ∀ x, f x ≠ 0 → S x := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem v hv => exact h1 v hv
    | zero => exact fun x hx => absurd rfl hx
    | add f g _ _ hf hg =>
      intro x hx
      by_cases h : f x = 0
      · exact hg x fun hg0 => hx (by rw [Pi.add_apply, h, hg0, add_zero])
      · exact hf x h
    | smul c f _ hf => exact fun x hx => hf x fun h => hx (by rw [Pi.smul_apply, h, smul_zero])
  · intro h
    rw [← Finset.univ_sum_single f]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : f x = 0
    · rw [hx, Pi.single_zero]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (h2 x (h x hx) _)

/-- The chains of a summand: all generators have quantum grading congruent to `r`. -/
theorem mem_leeSummand (r : ℤ) (f : EnhancedState D → R) :
    f ∈ leeSummand R D o r ↔ ∀ x, f x ≠ 0 → x.quantumDegree o ≡ r [ZMOD 4] := by
  refine mem_span_iff R D (fun x => x.quantumDegree o ≡ r [ZMOD 4]) _ ?_ (fun x hx c => ?_) f
  · rintro v ⟨j, hj, hv⟩ x hx
    rwa [(QuantumGradingSanity.mem_quantumGrading_iff R D o j v).1 hv x hx]
  · refine ⟨_, hx, (QuantumGradingSanity.mem_quantumGrading_iff R D o _ _).2 fun y hy => ?_⟩
    by_contra hxy
    exact hy (Pi.single_eq_of_ne (fun h => hxy (by rw [h])) _)

/-- The chains of a step: all generators have homological degree `i` and a quantum grading that is
at least `q` and congruent to `q`. -/
theorem mem_leeSummandStep (i q : ℤ) (f : EnhancedState D → R) :
    f ∈ leeSummandStep R D o i q ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧
      q ≤ x.quantumDegree o ∧ x.quantumDegree o ≡ q [ZMOD 4] := by
  refine mem_span_iff R D (fun x => x.homologicalDegree o = i ∧ q ≤ x.quantumDegree o ∧
    x.quantumDegree o ≡ q [ZMOD 4]) _ ?_ (fun x hx c => ?_) f
  · rintro v ⟨j, hj, hq, hv⟩ x hx
    obtain ⟨h1, h2⟩ := (BigradedCohomologySanity.mem_bigradedCochains_iff R D o i j v).1 hv x hx
    exact ⟨h1, h2 ▸ hq, h2 ▸ hj⟩
  · refine ⟨_, hx.2.2, hx.2.1,
      (BigradedCohomologySanity.mem_bigradedCochains_iff R D o i _ _).2 fun y hy => ?_⟩
    have hxy : y = x := by
      by_contra hxy
      exact hy (Pi.single_eq_of_ne hxy _)
    rw [hxy]
    exact ⟨hx.1, rfl⟩

/-- The step is the part of the quantum filtration that lies in the summand and in one homological
degree. -/
theorem leeSummandStep_eq (i q : ℤ) : leeSummandStep ℚ D o i q =
    homologicalGrading ℚ D o i ⊓ quantumFiltration D o q ⊓ leeSummand ℚ D o q := by
  ext f
  rw [mem_leeSummandStep, Submodule.mem_inf, Submodule.mem_inf, mem_leeSummand,
    QuantumFiltrationSanity.mem_quantumFiltration_iff,
    BigradedCohomologySanity.mem_homologicalGrading_iff]
  exact ⟨fun h => ⟨⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2.1⟩, fun x hx => (h x hx).2.2⟩,
    fun h x hx => ⟨h.1.1 x hx, h.1.2 x hx, h.2 x hx⟩⟩

/-- A generator in Lee's differential of a chain comes from a generator of the chain, and its
quantum grading is the same or higher by four. -/
theorem exists_of_leeDifferential_ne_zero (f : EnhancedState D → ℚ) (y : EnhancedState D)
    (hy : leeDifferential D f y ≠ 0) : ∃ x, f x ≠ 0 ∧
      y.homologicalDegree o = x.homologicalDegree o + 1 ∧
      (y.quantumDegree o = x.quantumDegree o ∨ y.quantumDegree o = x.quantumDegree o + 4) := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hne : leeIncidence D x y ≠ 0 := fun h => hx (by
    show f x * (leeIncidence D x y : ℚ) = 0
    rw [h, Int.cast_zero, mul_zero])
  obtain ⟨h1, h2⟩ := degree_of_leeIncidence_ne_zero D.isPlanar hne
  refine ⟨x, fun h => hx (by rw [h, zero_mul]), ?_, ?_⟩
  · unfold EnhancedState.homologicalDegree
    unfold EnhancedState.height at h1
    omega
  · rw [QuantumGradingSanity.quantumDegree_eq_qDegree,
      QuantumGradingSanity.quantumDegree_eq_qDegree]
    omega

/-- Lee's differential maps every summand to itself. -/
theorem leeDifferential_mem_leeSummand (r : ℤ) (f : EnhancedState D → ℚ)
    (hf : f ∈ leeSummand ℚ D o r) : leeDifferential D f ∈ leeSummand ℚ D o r := by
  rw [mem_leeSummand] at hf ⊢
  intro y hy
  obtain ⟨x, hx, -, h | h⟩ := exists_of_leeDifferential_ne_zero D o f y hy
  · exact h ▸ hf x hx
  · rw [h]
    exact (Int.add_modEq_right ..).trans (hf x hx)

/-- Lee's differential maps every step to the same step in the next homological degree. -/
theorem leeDifferential_mem_leeSummandStep (i q : ℤ) (f : EnhancedState D → ℚ)
    (hf : f ∈ leeSummandStep ℚ D o i q) :
    leeDifferential D f ∈ leeSummandStep ℚ D o (i + 1) q := by
  rw [mem_leeSummandStep] at hf ⊢
  intro y hy
  obtain ⟨x, hx, hi, h⟩ := exists_of_leeDifferential_ne_zero D o f y hy
  obtain ⟨h1, h2, h3⟩ := hf x hx
  refine ⟨by rw [hi, h1], by omega, ?_⟩
  rcases h with h | h
  · exact h ▸ h3
  · rw [h]
    exact (Int.add_modEq_right ..).trans h3

/-- The quantum gradings of a link with `n` components have the parity of `n`. -/
theorem quantumDegree_modEq (x : EnhancedState D) :
    x.quantumDegree o ≡ D.numComponentsB [ZMOD 4] ∨
      x.quantumDegree o ≡ D.numComponentsB + 2 [ZMOD 4] := by
  have h := D.isPlanar.numCircles_parity o x.state
  have hc : D.numCircles x.state = (Finset.univ.filter fun C => x.label C = false).card +
      (Finset.univ.filter fun C => x.label C = true).card := by
    rw [← D.card_circle, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not fun C => x.label C = false]
    simp only [Bool.not_eq_false]
  unfold EnhancedState.quantumDegree EnhancedState.pDegree EnhancedState.homologicalDegree
    Int.ModEq
  omega

/-- For a link with `n` components the Lee complex is the direct sum of the summands of `n` and of
`n + 2`. -/
theorem isCompl_leeSummand : IsCompl (leeSummand ℚ D o D.numComponentsB)
    (leeSummand ℚ D o (D.numComponentsB + 2)) := by
  classical
  constructor
  · rw [Submodule.disjoint_def]
    intro f hf hf'
    rw [mem_leeSummand] at hf hf'
    funext x
    by_contra hx
    have h1 := (hf x hx).symm.trans (hf' x hx)
    unfold Int.ModEq at h1
    omega
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    refine Submodule.mem_sup.2
      ⟨fun x => if x.quantumDegree o ≡ D.numComponentsB [ZMOD 4] then f x else 0, ?_,
        fun x => if x.quantumDegree o ≡ D.numComponentsB [ZMOD 4] then 0 else f x, ?_, ?_⟩
    · rw [mem_leeSummand]
      intro x hx
      by_contra h
      exact hx (if_neg h)
    · rw [mem_leeSummand]
      intro x hx
      refine (quantumDegree_modEq D o x).resolve_left fun h => hx (if_pos h)
    · funext x
      rw [Pi.add_apply]
      split_ifs <;> simp

/-- For the round circle the summands are the lines of `v₊`, of quantum grading `1`, and of `v₋`, of
quantum grading `-1`, and the filtration of the first one ends after its step `1`. -/
theorem leeSummand_unknot (o : unknot.Orientation) (f : EnhancedState unknot → ℚ) :
    (f ∈ leeSummand ℚ unknot o 1 ↔ f ⟨fun _ => false, fun _ => true⟩ = 0) ∧
      (f ∈ leeSummand ℚ unknot o 3 ↔ f ⟨fun _ => false, fun _ => false⟩ = 0) ∧
      leeSummandStep ℚ unknot o 0 1 = leeSummand ℚ unknot o 1 ∧
      leeSummandStep ℚ unknot o 0 5 = ⊥ := by
  have hp : (Finset.univ.filter fun c : unknot.Crossing => unknot.sign o c = 1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c => c.elim0
  have hn : (Finset.univ.filter fun c : unknot.Crossing => unknot.sign o c = -1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c => c.elim0
  have hh (x : EnhancedState unknot) : x.homologicalDegree o = 0 := by
    have hs : (Finset.univ.filter fun c : unknot.Crossing => x.state c = true) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun c => c.elim0
    unfold EnhancedState.homologicalDegree
    rw [hn, hs]
    rfl
  have key (x : EnhancedState unknot) : x.quantumDegree o = x.pDegree := by
    unfold EnhancedState.quantumDegree
    rw [hh, hp, hn]
    simp
  have hall : ∀ y : EnhancedState unknot, y = ⟨fun _ => false, fun _ => false⟩ ∧ y.pDegree = 1 ∨
      y = ⟨fun _ => false, fun _ => true⟩ ∧ y.pDegree = -1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_leeSummand]
    refine ⟨fun h => ?_, fun h x hx => ?_⟩
    · by_contra h0
      exact absurd (key _ ▸ h _ h0) (by decide)
    · rcases hall x with ⟨-, h1⟩ | ⟨rfl, -⟩
      · rw [key, h1]
      · exact absurd h hx
  · rw [mem_leeSummand]
    refine ⟨fun h => ?_, fun h x hx => ?_⟩
    · by_contra h0
      exact absurd (key _ ▸ h _ h0) (by decide)
    · rcases hall x with ⟨rfl, -⟩ | ⟨-, h1⟩
      · exact absurd h hx
      · rw [key, h1]
        decide
  · ext g
    rw [mem_leeSummandStep, mem_leeSummand]
    refine ⟨fun h x hx => (h x hx).2.2, fun h x hx => ⟨hh x, ?_, h x hx⟩⟩
    have h1 := h x hx
    rw [key] at h1 ⊢
    rcases hall x with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] at h1 ⊢
    exact absurd h1 (by decide)
  · refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
    rw [mem_leeSummandStep] at hg
    funext x
    by_contra hx
    have h1 := (hg x hx).2.1
    rw [key] at h1
    rcases hall x with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega

end Published3.Khovanov.LeeSummandSanity
