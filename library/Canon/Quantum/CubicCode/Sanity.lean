import Canon.Quantum.CubicCode
import Canon.Lemmas.CubicCode.Commute
import Canon.Lemmas.CubicCode.CurveQuotient
import Canon.Lemmas.CubicCode.Torus
import Canon.Lemmas.Quantum.CSSCodeDimension
import Canon.Lemmas.Quantum.PauliString
import Canon.Quantum.Stabilizer
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Tests for Haah's cubic code on a torus

The tests write the two terms as products of eight one-qubit Pauli operators, evaluate their
patterns, check the translation and inversion symmetries and the behaviour on the tori of side
`1`, `2` and `3`, show that the terms are unitary members of the stabilizer group, that on
every torus the terms commute and generate a stabilizer group with a non-zero code space, and
that on the torus of side `2` the code space is a proper subspace.
-/

namespace Quantum

namespace CubicCode

namespace CubicCodeTest

variable {R : Type*} [Ring R]

/-- The bit of a qubit in the pattern of `A_v` counts the coincidences with its eight qubits. -/
theorem xPattern_eq_sum (v : Fin 3 → R) :
    xPattern v =
      Finsupp.single (v, 0) 1 + Finsupp.single (v + (Pi.single 0 1 + Pi.single 1 1), 0) 1 +
        Finsupp.single (v + (Pi.single 1 1 + Pi.single 2 1), 0) 1 +
        Finsupp.single (v + (Pi.single 2 1 + Pi.single 0 1), 0) 1 +
      (Finsupp.single (v, 1) 1 + Finsupp.single (v + Pi.single 0 1, 1) 1 +
        Finsupp.single (v + Pi.single 1 1, 1) 1 + Finsupp.single (v + Pi.single 2 1, 1) 1) := by
  simp [xPattern, xOffsets, Fin.sum_univ_two, add_assoc]

/-- The bit of a qubit in the pattern of `B_v` counts the coincidences with its eight qubits. -/
theorem zPattern_eq_sum (v : Fin 3 → R) :
    zPattern v =
      Finsupp.single (v, 0) 1 + Finsupp.single (v - Pi.single 0 1, 0) 1 +
        Finsupp.single (v - Pi.single 1 1, 0) 1 + Finsupp.single (v - Pi.single 2 1, 0) 1 +
      (Finsupp.single (v, 1) 1 + Finsupp.single (v - (Pi.single 0 1 + Pi.single 1 1), 1) 1 +
        Finsupp.single (v - (Pi.single 1 1 + Pi.single 2 1), 1) 1 +
        Finsupp.single (v - (Pi.single 2 1 + Pi.single 0 1), 1) 1) := by
  simp [zPattern, zOffsets, Fin.sum_univ_two, sub_eq_add_neg, neg_add, add_assoc, -neg_add_rev]

/-- The bit of a qubit in a sum of single qubits of one label counts the coincidences. -/
theorem sum_single_apply [DecidableEq R] (l : List (Fin 3 → R)) (v p : Fin 3 → R) (i j : Fin 2) :
    (l.map fun o => Finsupp.single ((v + o, i) : Qubit R) (1 : ZMod 2)).sum (p, j) =
      if i = j then (l.count (p - v) : ZMod 2) else 0 := by
  induction l with
  | nil => simp
  | cons o l ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons,
      Finsupp.single_apply]
    by_cases hi : i = j
    · subst hi
      by_cases ho : o = p - v
      · subst ho
        simp [add_comm]
      · have ho' : v + o ≠ p := fun h => ho (eq_sub_iff_add_eq'.2 h)
        simp [ho, ho']
    · simp [hi]

/-- The bit of a qubit in the pattern of `A_v`, as a number of coincidences modulo 2. -/
theorem xPattern_apply [DecidableEq R] (v p : Fin 3 → R) (j : Fin 2) :
    xPattern v (p, j) =
      ((![[0, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 1 + Pi.single 2 1,
            Pi.single 2 1 + Pi.single 0 1],
          [0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]] j : List (Fin 3 → R)).count (p - v) :
        ZMod 2) := by
  rw [xPattern, Finsupp.finsetSum_apply]
  simp only [sum_single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- The bit of a qubit in the pattern of `B_v`, as a number of coincidences modulo 2. -/
theorem zPattern_apply [DecidableEq R] (v p : Fin 3 → R) (j : Fin 2) :
    zPattern v (p, j) =
      ((![[0, -Pi.single 0 1, -Pi.single 1 1, -Pi.single 2 1],
          [0, -Pi.single 0 1 - Pi.single 1 1, -Pi.single 1 1 - Pi.single 2 1,
            -Pi.single 2 1 - Pi.single 0 1]] j : List (Fin 3 → R)).count (p - v) : ZMod 2) := by
  rw [zPattern, Finsupp.finsetSum_apply]
  simp only [sum_single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- The pattern of `B_v` is that of `A_v` inverted about `v` with the two qubits of a site
exchanged. -/
theorem zPattern_eq_inversion [DecidableEq R] (v d : Fin 3 → R) (j : Fin 2) :
    zPattern v (v + d, j) = xPattern v (v - d, 1 - j) := by
  have hinj : Function.Injective (Neg.neg : (Fin 3 → R) → Fin 3 → R) := neg_injective
  rw [xPattern_apply, zPattern_apply, add_sub_cancel_left, sub_sub_cancel_left]
  fin_cases j
  · rw [← List.count_map_of_injective _ Neg.neg hinj (-d)]
    simp
  · rw [← List.count_map_of_injective _ Neg.neg hinj (-d)]
    simp [sub_eq_add_neg, add_comm]

/-- Translating the base site translates the two patterns. -/
theorem pattern_translate [DecidableEq R] (v w p : Fin 3 → R) (j : Fin 2) :
    xPattern (v + w) (p + w, j) = xPattern v (p, j) ∧
      zPattern (v + w) (p + w, j) = zPattern v (p, j) := by
  simp [xPattern_apply, zPattern_apply]

/-- On `ℤ³` the pattern of `A_0` has the qubit `1` of `0`, `e₁ + e₂`, not that of `e₁`, nor
that of `e₁ + e₂ + e₃`, and the qubit `2` of `e₃`, not that of `e₁ + e₂`. -/
theorem xPattern_int_values :
    xPattern (R := ℤ) 0 (0, 0) = 1 ∧ xPattern (R := ℤ) 0 (![1, 1, 0], 0) = 1 ∧
      xPattern (R := ℤ) 0 (![1, 0, 0], 0) = 0 ∧ xPattern (R := ℤ) 0 (![1, 1, 1], 0) = 0 ∧
      xPattern (R := ℤ) 0 (![0, 0, 1], 1) = 1 ∧ xPattern (R := ℤ) 0 (![1, 1, 0], 1) = 0 := by
  simp only [xPattern_apply]
  decide +kernel

/-- On `ℤ³` the pattern of `B_0` has the qubit `1` of `-e₁`, not that of `e₁`, and the qubit `2`
of `-e₁ - e₃`, not that of `e₁ + e₃`. -/
theorem zPattern_int_values :
    zPattern (R := ℤ) 0 (![-1, 0, 0], 0) = 1 ∧ zPattern (R := ℤ) 0 (![1, 0, 0], 0) = 0 ∧
      zPattern (R := ℤ) 0 (![-1, 0, -1], 1) = 1 ∧ zPattern (R := ℤ) 0 (![1, 0, 1], 1) = 0 := by
  simp only [zPattern_apply]
  decide +kernel

/-- On the torus of side `2` the eight qubits of a generator are distinct. -/
theorem pattern_weight_two :
    (Finset.univ.filter fun q : Qubit (ZMod 2) => xPattern (0 : Fin 3 → ZMod 2) q = 1).card = 8 ∧
      (Finset.univ.filter fun q : Qubit (ZMod 2) =>
        zPattern (0 : Fin 3 → ZMod 2) q = 1).card = 8 := by
  have hx : ∀ q : Qubit (ZMod 2), xPattern (0 : Fin 3 → ZMod 2) q = _ :=
    fun q => xPattern_apply 0 q.1 q.2
  have hz : ∀ q : Qubit (ZMod 2), zPattern (0 : Fin 3 → ZMod 2) q = _ :=
    fun q => zPattern_apply 0 q.1 q.2
  simp only [hx, hz]
  decide +kernel

/-- `A_v` is the product of the eight operators `σˣ` of its qubits, on every torus. -/
theorem xTerm_eq_prod (L : ℕ) [NeZero L] (v : Fin 3 → ZMod L) :
    xTerm L v =
      pauliX ((v, 0) : Qubit (ZMod L)) *
        pauliX (v + (Pi.single 0 1 + Pi.single 1 1), (0 : Fin 2)) *
        pauliX (v + (Pi.single 1 1 + Pi.single 2 1), (0 : Fin 2)) *
        pauliX (v + (Pi.single 2 1 + Pi.single 0 1), (0 : Fin 2)) *
      (pauliX (v, (1 : Fin 2)) * pauliX (v + Pi.single 0 1, (1 : Fin 2)) *
        pauliX (v + Pi.single 1 1, (1 : Fin 2)) * pauliX (v + Pi.single 2 1, (1 : Fin 2))) := by
  simp only [pauliX_eq_pauliXString, pauliXString_mul, xTerm, xPattern_eq_sum, Finsupp.coe_add,
    Finsupp.single_eq_pi_single]

/-- `B_v` is the product of the eight operators `σᶻ` of its qubits, on every torus. -/
theorem zTerm_eq_prod (L : ℕ) [NeZero L] (v : Fin 3 → ZMod L) :
    zTerm L v =
      pauliZ ((v, 0) : Qubit (ZMod L)) * pauliZ (v - Pi.single 0 1, (0 : Fin 2)) *
        pauliZ (v - Pi.single 1 1, (0 : Fin 2)) * pauliZ (v - Pi.single 2 1, (0 : Fin 2)) *
      (pauliZ (v, (1 : Fin 2)) * pauliZ (v - (Pi.single 0 1 + Pi.single 1 1), (1 : Fin 2)) *
        pauliZ (v - (Pi.single 1 1 + Pi.single 2 1), (1 : Fin 2)) *
        pauliZ (v - (Pi.single 2 1 + Pi.single 0 1), (1 : Fin 2))) := by
  simp only [pauliZ_eq_pauliZString, pauliZString_mul, zTerm, zPattern_eq_sum, Finsupp.coe_add,
    Finsupp.single_eq_pi_single]

/-- On the torus of side `1` every qubit occurs four times, and both terms are the identity. -/
theorem term_one (v : Fin 3 → ZMod 1) : xTerm 1 v = 1 ∧ zTerm 1 v = 1 := by
  have hx : ⇑(xPattern v) = 0 := funext fun q => by
    rw [show q = (v, q.2) from Prod.ext (Subsingleton.elim _ _) rfl, xPattern_apply]
    generalize q.2 = j
    clear q
    revert v j
    decide +kernel
  have hz : ⇑(zPattern v) = 0 := funext fun q => by
    rw [show q = (v, q.2) from Prod.ext (Subsingleton.elim _ _) rfl, zPattern_apply]
    generalize q.2 = j
    clear q hx
    revert v j
    decide +kernel
  rw [xTerm, zTerm, hx, hz, pauliXString_zero, pauliZString_zero]
  exact ⟨rfl, rfl⟩

/-- On the torus of side `2` neither term is the identity. -/
theorem term_two_ne_one : xTerm 2 0 ≠ 1 ∧ zTerm 2 0 ≠ 1 := by
  constructor
  · intro h
    rw [xTerm, ← pauliXString_zero] at h
    have h1 : xPattern (0 : Fin 3 → ZMod 2) ((0, 0) : Qubit (ZMod 2)) = 0 :=
      congrFun (pauliXString_injective h) _
    rw [xPattern_apply] at h1
    revert h1
    decide +kernel
  · intro h
    have h1 : zPattern (0 : Fin 3 → ZMod 2) ((0, 0) : Qubit (ZMod 2)) ≠ 0 := by
      rw [zPattern_apply]
      decide +kernel
    have h2 := pauliZString_apply_single (⇑(zPattern (0 : Fin 3 → ZMod 2)))
      (Pi.single ((0, 0) : Qubit (ZMod 2)) 1) 1
    rw [← zTerm, h, dotProduct_single, mul_one, if_neg h1] at h2
    have h3 := congrArg (fun φ : EuclideanSpace ℂ (Qubit (ZMod 2) → ZMod 2) =>
      φ.ofLp (Pi.single ((0, 0) : Qubit (ZMod 2)) 1)) h2
    norm_num at h3

variable (L : ℕ) [NeZero L]

/-- The `X`-type term is a unitary operator. -/
theorem xTerm_mem_unitary (v : Fin 3 → ZMod L) : xTerm L v ∈ unitary _ := by
  constructor <;> rw [xTerm, star_pauliXString, pauliXString_mul_self]

/-- The `Z`-type term is a unitary operator. -/
theorem zTerm_mem_unitary (v : Fin 3 → ZMod L) : zTerm L v ∈ unitary _ := by
  constructor <;> rw [zTerm, star_pauliZString, pauliZString_mul_self]

/-- Every term is a member of the stabilizer group, and so is a product of two of them. -/
theorem mem_stabilizerGroup (u v : Fin 3 → ZMod L) :
    (∃ s ∈ stabilizerGroup L,
      (s : EuclideanSpace ℂ (Qubit (ZMod L) → ZMod 2) →L[ℂ] _) = xTerm L u) ∧
    (∃ s ∈ stabilizerGroup L,
      (s : EuclideanSpace ℂ (Qubit (ZMod L) → ZMod 2) →L[ℂ] _) = zTerm L v) ∧
    ∃ s ∈ stabilizerGroup L,
      (s : EuclideanSpace ℂ (Qubit (ZMod L) → ZMod 2) →L[ℂ] _) = xTerm L u * zTerm L v := by
  have hx : ⟨xTerm L u, xTerm_mem_unitary L u⟩ ∈ stabilizerGroup L :=
    Subgroup.subset_closure (Or.inl ⟨u, rfl⟩)
  have hz : ⟨zTerm L v, zTerm_mem_unitary L v⟩ ∈ stabilizerGroup L :=
    Subgroup.subset_closure (Or.inr ⟨v, rfl⟩)
  exact ⟨⟨_, hx, rfl⟩, ⟨_, hz, rfl⟩, ⟨_, Subgroup.mul_mem _ hx hz, rfl⟩⟩

/-- An operator in the stabilizer group fixes every code vector. -/
theorem stabilizerGroup_fixes {s} (hs : s ∈ stabilizerGroup L)
    (ψ : EuclideanSpace ℂ (Qubit (ZMod L) → ZMod 2)) (hψ : ψ ∈ codeSpace L) :
    (s : EuclideanSpace ℂ (Qubit (ZMod L) → ZMod 2) →L[ℂ] _) ψ = ψ := by
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨v, h⟩ | ⟨v, h⟩
    · rw [h]
      exact hψ.1 v
    · rw [h]
      exact hψ.2 v
  | one => rfl
  | mul x y _ _ hx hy =>
    rw [Submonoid.coe_mul, mul_apply_eq_comp, hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    rw [← mul_apply_eq_comp, ← Submonoid.coe_mul, inv_mul_cancel]
    rfl

/-- The code space is that of the stabilizer group, and the group consists of Pauli operators. -/
theorem codeSpace_eq_stabilizerCodeSpace :
    codeSpace L = stabilizerCodeSpace (stabilizerGroup L) ∧
      stabilizerGroup L ≤ pauliGroup (Qubit (ZMod L)) := by
  refine ⟨?_, ?_⟩
  · ext ψ
    simp only [stabilizerCodeSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, one_smul]
    refine ⟨fun hψ s hs => stabilizerGroup_fixes L hs ψ hψ, fun h => ⟨fun v => ?_, fun v => ?_⟩⟩
    · exact h ⟨xTerm L v, xTerm_mem_unitary L v⟩ (Subgroup.subset_closure (Or.inl ⟨v, rfl⟩))
    · exact h ⟨zTerm L v, zTerm_mem_unitary L v⟩ (Subgroup.subset_closure (Or.inr ⟨v, rfl⟩))
  · rw [stabilizerGroup, Subgroup.closure_le]
    rintro u (⟨v, h⟩ | ⟨v, h⟩)
    · exact ⟨0, ⇑(xPattern v), 0, by rw [h, xTerm, pauliZString_zero, pow_zero, mul_one, one_smul]⟩
    · exact ⟨0, 0, ⇑(zPattern v), by rw [h, zTerm, pauliXString_zero, pow_zero, one_mul, one_smul]⟩

/-- On every torus each qubit lies in four terms of each type, so the product of all terms of
either type is the identity. -/
theorem prod_all_terms (L : ℕ) [NeZero L] :
    pauliXString (∑ v, ⇑(xPattern (R := ZMod L) v)) = 1 ∧
      pauliZString (∑ v, ⇑(zPattern (R := ZMod L) v)) = 1 := by
  have h4 : ∀ (l : List (Fin 3 → ZMod L)) (w : Fin 3 → ZMod L),
      ∑ v, (l.count (w - v) : ZMod 2) = (l.length : ZMod 2) := fun l w => by
    induction l with
    | nil => simp
    | cons o l ih =>
      have ho : ∀ v, o = w - v ↔ w - o = v := fun v => by rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add', eq_comm]
      simp [List.count_cons, Finset.sum_add_distrib, ih, beq_iff_eq, ho]
  have hx : ∑ v, ⇑(xPattern (R := ZMod L) v) = 0 := funext fun ⟨w, j⟩ => by
    rw [Finset.sum_apply]
    simp only [xPattern_apply, h4]
    fin_cases j <;> exact (by decide : (4 : ZMod 2) = 0)
  have hz : ∑ v, ⇑(zPattern (R := ZMod L) v) = 0 := funext fun ⟨w, j⟩ => by
    rw [Finset.sum_apply]
    simp only [zPattern_apply, h4]
    fin_cases j <;> exact (by decide : (4 : ZMod 2) = 0)
  rw [hx, hz]
  exact ⟨pauliXString_zero, pauliZString_zero⟩

/-- On the torus of side `1` the stabilizer group is trivial and the code space is everything. -/
theorem code_one : stabilizerGroup 1 = ⊥ ∧ codeSpace 1 = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff, stabilizerGroup, Subgroup.closure_le]
    rintro u (⟨v, h⟩ | ⟨v, h⟩)
    · exact Subtype.ext (h.trans (term_one v).1)
    · exact Subtype.ext (h.trans (term_one v).2)
  · refine Submodule.eq_top_iff'.2 fun ψ => ⟨fun v => ?_, fun v => ?_⟩
    · rw [(term_one v).1]; rfl
    · rw [(term_one v).2]; rfl

/-- On the torus of side `2` the code space is neither zero nor everything: the indicator
function of the bit strings with even parity on every `Z`-pattern is a code vector, and the basis
vector of the zero string is not. -/
theorem codeSpace_two : codeSpace 2 ≠ ⊥ ∧ codeSpace 2 ≠ ⊤ := by
  have horth : ∀ u v : Fin 3 → ZMod 2, ⇑(zPattern v) ⬝ᵥ ⇑(xPattern u) = 0 := by
    simp only [dotProduct, Fintype.sum_prod_type, xPattern_apply, zPattern_apply]
    decide +kernel
  constructor
  · let ψ : EuclideanSpace ℂ (Qubit (ZMod 2) → ZMod 2) :=
      WithLp.toLp 2 fun x => if ∀ v, ⇑(zPattern v) ⬝ᵥ x = 0 then 1 else 0
    refine (Submodule.ne_bot_iff _).2 ⟨ψ, ⟨fun u => ?_, fun v => ?_⟩, fun h => ?_⟩
    · ext x
      rw [xTerm, pauliXString_apply]
      simp only [ψ, dotProduct_add, horth, add_zero]
    · ext x
      rw [zTerm, pauliZString_apply]
      simp only [ψ]
      by_cases h : ∀ v, ⇑(zPattern v) ⬝ᵥ x = 0
      · simp [h]
      · simp [h]
    · have h0 := congrArg (fun φ : EuclideanSpace ℂ (Qubit (ZMod 2) → ZMod 2) => φ.ofLp 0) h
      simp [ψ] at h0
  · intro h
    have h1 : EuclideanSpace.single (0 : Qubit (ZMod 2) → ZMod 2) (1 : ℂ) ∈ codeSpace 2 :=
      h ▸ Submodule.mem_top
    have h2 := congrArg (fun φ : EuclideanSpace ℂ (Qubit (ZMod 2) → ZMod 2) => φ.ofLp 0)
      (h1.1 0)
    simp only [xTerm, pauliXString_apply, PiLp.single_apply, zero_add, if_true] at h2
    rw [if_neg] at h2
    · exact zero_ne_one h2
    · intro h3
      have h4 : xPattern (0 : Fin 3 → ZMod 2) ((0, 0) : Qubit (ZMod 2)) = 0 := congrFun h3 _
      rw [xPattern_apply] at h4
      revert h4
      decide +kernel

/-- Every pattern of `X`-type meets every pattern of `Z`-type in an even number of qubits. -/
theorem pattern_overlap_even (L : ℕ) [NeZero L] (u v : Fin 3 → ZMod L) :
    (⇑(xPattern u) : Qubit (ZMod L) → ZMod 2) ⬝ᵥ ⇑(zPattern v) = 0 := by
  have h := _root_.CubicCode.sum_single_dotProduct_offsets_eq_zero
    ([0, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 1 + Pi.single 2 1,
      Pi.single 2 1 + Pi.single 0 1] : List (Fin 3 → ZMod L))
    [0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] v u
  simpa [xPattern, zPattern, xOffsets, zOffsets, Fin.sum_univ_two, Finsupp.single_eq_pi_single,
    sub_eq_add_neg, neg_add, add_assoc, -neg_add_rev] using h

/-- On every torus all terms commute, the group that they generate is a stabilizer group and the
code space is not zero. -/
theorem stabilizer_properties (L : ℕ) [NeZero L] :
    (∀ u v : Fin 3 → ZMod L, Commute (xTerm L u) (zTerm L v)) ∧
      IsStabilizerGroup (stabilizerGroup L) ∧ codeSpace L ≠ ⊥ := by
  have hxz : ∀ u v : Fin 3 → ZMod L, Commute (xTerm L u) (zTerm L v) := fun u v =>
    commute_pauliXString_pauliZString (pattern_overlap_even L u v)
  obtain ⟨ψ, hψ, hx, hz⟩ := exists_ne_zero_forall_string_eq_self
    (fun v : Fin 3 → ZMod L => ⇑(xPattern v)) (fun v => ⇑(zPattern v)) (pattern_overlap_even L)
  refine ⟨hxz, ⟨(codeSpace_eq_stabilizerCodeSpace L).2, fun s hs t ht => ?_, ?_⟩,
    (Submodule.ne_bot_iff _).2 ⟨ψ, ⟨hx, hz⟩, hψ⟩⟩
  · refine _root_.CubicCode.commute_of_mem_closure ?_ hs ht
    rintro a (⟨u, ha⟩ | ⟨u, ha⟩) b (⟨v, hb⟩ | ⟨v, hb⟩) <;>
      refine Subtype.ext ?_ <;> simp only [Submonoid.coe_mul] <;> rw [ha, hb]
    · exact commute_pauliXString _ _
    · exact hxz u v
    · exact (hxz v u).symm
    · exact commute_pauliZString _ _
  · refine _root_.CubicCode.neg_one_notMem_closure_of_fixed hψ ?_
    rintro a (⟨v, ha⟩ | ⟨v, ha⟩) <;> rw [ha]
    exacts [hx v, hz v]

/-- On the torus of side `2` the code encodes six qubits: the code space has dimension `2 ^ 6`. -/
theorem finrank_codeSpace_two : Module.finrank ℂ (codeSpace 2) = 2 ^ 6 := by
  rw [finrank_eq_two_pow_of_mem_iff_forall_string_eq_self _ _ (pattern_overlap_even 2)
    (codeSpace 2) fun _ => Iff.rfl]
  have hx := _root_.CubicCode.finrank_span_xOffsets_add 2
    (fun v => ⇑(xPattern (R := ZMod 2) v)) fun v w j => by
      rw [xPattern_apply]
      revert v w j
      decide +kernel
  have hz := _root_.CubicCode.finrank_span_zOffsets_add 2
    (fun v => ⇑(zPattern (R := ZMod 2) v)) fun v w j => by
      rw [zPattern_apply]
      revert v w j
      decide +kernel
  have hq := _root_.CubicCode.finrank_quotient_powerTwo 1
  rw [_root_.CubicCode.periodIdeal, pow_one] at hq
  rw [hq] at hx hz
  rw [show Fintype.card (Qubit (ZMod 2)) = 16 by simp]
  have key : ∀ {a b : ℕ}, a + (2 * 2 - 1) = 2 ^ 3 → b + (2 * 2 - 1) = 2 ^ 3 → 16 - a - b = 6 := by
    omega
  exact congrArg (2 ^ ·) (key hx hz)

end CubicCodeTest

end CubicCode

end Quantum
