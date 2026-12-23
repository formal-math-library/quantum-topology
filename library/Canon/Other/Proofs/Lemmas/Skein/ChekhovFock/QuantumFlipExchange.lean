import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.InnerFlip
import Canon.Other.Proofs.Lemmas.QuantumGroup.XMutation
import Canon.Other.Proofs.Skein.ChekhovFock.QuantumFlip

/-!
# The quantum flip and the diagonal exchange rule

The case formulas of a diagonal exchange and the clauses of a quantum flip describe the same
map.
-/

namespace Canon.TriangleGluing

open BasedQuantumTorus

variable {E E' F F' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] [Fintype F]
variable {R : Type*} [CommRing R] [IsDomain R]

section Factor

variable {D : Type*} [DivisionRing D] [Algebra R D] (κ : Rˣ) (x : D)

omit [IsDomain R] in
/-- An edge with adjacency number zero is left alone. -/
theorem quantumFlipFactor_zero : quantumFlipFactor κ 0 x = 1 := by
  simp [quantumFlipFactor, xMutationProd]

omit [IsDomain R] in
/-- The factor for the adjacency number one. -/
theorem quantumFlipFactor_one : quantumFlipFactor κ 1 x = 1 + (κ : R) • x := by
  simp [quantumFlipFactor, xMutationProd, List.range_succ]

omit [IsDomain R] in
/-- The factor for the adjacency number two. -/
theorem quantumFlipFactor_two :
    quantumFlipFactor κ 2 x = (1 + (κ : R) • x) * (1 + (κ : R) ^ 3 • x) := by
  simp [quantumFlipFactor, xMutationProd, List.range_succ]

omit [IsDomain R] in
/-- The factor for the adjacency number minus one. -/
theorem quantumFlipFactor_neg_one :
    quantumFlipFactor κ (-1) x = (1 + (κ : R) • x⁻¹)⁻¹ := by
  simp [quantumFlipFactor, xMutationProd, List.range_succ]

omit [IsDomain R] in
/-- The factor for the adjacency number minus two, in the order of the case formulas. -/
theorem quantumFlipFactor_neg_two : quantumFlipFactor κ (-2) x =
    (1 + (κ : R) • x⁻¹)⁻¹ * (1 + (κ : R) ^ 3 • x⁻¹)⁻¹ := by
  have hc : Commute (1 + (κ : R) • x⁻¹) (1 + (κ : R) ^ 3 • x⁻¹) :=
    ((Commute.one_right _).add_right
      (((Commute.one_left _).add_left ((Commute.refl x⁻¹).smul_left _)).smul_right _))
  rw [← mul_inv_rev, ← hc.eq]
  simp [quantumFlipFactor, xMutationProd, List.range_succ]

end Factor

variable {G : TriangleGluing E F} {G' : TriangleGluing E' F'} {q : Rˣ} {e : E' ≃ E} {i : E}
  {Φ : FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency}

omit [Fintype E] in
/-- The adjacency numbers of a square with the exchanged edge. -/
theorem skewAdjacency_col_of_square {j k l m : E} (hsq : G.IsSquare i j k l m) (h : E) :
    G.skewAdjacency h i = (if j = h then 1 else 0) - (if k = h then 1 else 0) +
      (if l = h then 1 else 0) - (if m = h then 1 else 0) := by
  have := skewAdjacency_row_of_square hsq h
  simp only [skewAdjacency, Matrix.of_apply] at this ⊢
  linarith

omit [Fintype E] [DecidableEq E] [Fintype F] in
/-- In a square whose adjacent sides differ no side is folded. -/
theorem not_isFoldedSide
    (hadj : ∀ j k l m, G.IsSquare i j k l m → j ≠ k ∧ k ≠ l ∧ l ≠ m ∧ m ≠ j) (h : E) :
    ¬ G.IsFoldedSide i h := by
  rintro ⟨k, l, hs | hs⟩
  · exact (hadj _ _ _ _ hs).1 rfl
  · exact (hadj _ _ _ _ hs).2.2.2 rfl

omit [Fintype E] [DecidableEq E] [Fintype F] in
/-- The first side of a square is not folded if its two neighbours are other edges. -/
theorem not_isFoldedSide_left {j k l m : E} (hsq : G.IsSquare i j k l m) (hjk : j ≠ k)
    (hjm : j ≠ m) : ¬ G.IsFoldedSide i j := by
  rintro ⟨k', l', hs | hs⟩ <;>
    rcases isSquare_unique hsq hs with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> grind

omit [Fintype E] [DecidableEq E] [Fintype F] in
/-- The second side of a square is not folded if its two neighbours are other edges. -/
theorem not_isFoldedSide_right {j k l m : E} (hsq : G.IsSquare i j k l m) (hjk : j ≠ k)
    (hkl : k ≠ l) : ¬ G.IsFoldedSide i k := by
  rintro ⟨k', l', hs | hs⟩ <;>
    rcases isSquare_unique hsq hs with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> grind

omit [Fintype E] in
/-- The adjacency number of a first side that is not folded. -/
theorem skewAdjacency_left {j k l m : E} (hsq : G.IsSquare i j k l m) (hjk : j ≠ k)
    (hjm : j ≠ m) : G.skewAdjacency j i = if j = l then 2 else 1 := by
  rw [skewAdjacency_col_of_square hsq]; grind

omit [Fintype E] in
/-- The adjacency number of a second side that is not folded. -/
theorem skewAdjacency_right {j k l m : E} (hsq : G.IsSquare i j k l m) (hjk : j ≠ k)
    (hkl : k ≠ l) : G.skewAdjacency k i = if k = m then -2 else -1 := by
  rw [skewAdjacency_col_of_square hsq]; grind

/-- The case formulas give the quantum flip formula. -/
theorem IsDiagonalExchangeMap.isQuantumFlipMap (hΦ : IsDiagonalExchangeMap G G' q e i Φ) :
    IsQuantumFlipMap G G' q e i Φ := by
  obtain ⟨j, k, l, m, T₁, T₂, -, hne, h₁, h₂, -⟩ := id hΦ.1
  have hsq : G.IsSquare i j k l m := ⟨T₁, T₂, hne, h₁, h₂⟩
  refine ⟨hΦ.1, (hΦ.2 j k l m hsq).1, ?_, ?_⟩
  · rintro h ⟨a, b, hs | hs⟩
    · obtain ⟨-, -, -, -, c₃, -, c₅, -, -, -⟩ := hΦ.2 h h a b hs
      by_cases hab : a = b
      · exact (c₅ rfl hab).1
      · exact (c₃ rfl hab).1
    · obtain ⟨-, -, -, -, -, -, -, -, c₃', c₅'⟩ := hΦ.2 h a b h hs
      by_cases hab : a = b
      · exact (c₅' rfl hab).1
      · exact (c₃' rfl hab).1
  let P : E → Prop := fun h => ¬ G.IsFoldedSide i h → Φ (G'.fractionGen q (e.symm h)) =
    quantumFlipFactor q (G.skewAdjacency h i) (G.fractionGen q i) * G.fractionGen q h
  have side : ∀ j k l m, G.IsSquare i j k l m → P j ∧ P k := by
    intro j k l m hsq
    obtain ⟨-, -, c₁, c₂, c₃, c₄, -, c₂', c₃', -⟩ := hΦ.2 j k l m hsq
    obtain ⟨-, -, -, -, d₃, -, -, -, d₃', -⟩ := hΦ.2 l m j k hsq.rotate
    constructor <;> intro hnf
    · have hjk : j ≠ k := fun a => hnf ⟨l, m, .inl (a ▸ hsq)⟩
      have hjm : j ≠ m := fun a => hnf ⟨k, l, .inr (a ▸ hsq)⟩
      rw [skewAdjacency_left hsq hjk hjm]
      by_cases hjl : j = l
      · rw [if_pos hjl, quantumFlipFactor_two]
        by_cases hkm : k = m
        exacts [(c₄ hjl hkm).1, (c₂ hjl hkm).1]
      rw [if_neg hjl, quantumFlipFactor_one]
      by_cases hkm : k = m
      · exact (c₂' hkm hjl).1
      by_cases hkl : k = l
      · exact (d₃' hkl.symm hjm.symm).2.2
      by_cases hlm : l = m
      exacts [(d₃ hlm hjk).2.1, (c₁ hjk hjl hjm hkl hkm hlm).1]
    · have hjk : j ≠ k := fun a => by subst a; exact hnf ⟨l, m, .inl hsq⟩
      have hkl : k ≠ l := fun a => by subst a; exact hnf ⟨m, j, .inr hsq.rotate⟩
      rw [skewAdjacency_right hsq hjk hkl]
      by_cases hkm : k = m
      · rw [if_pos hkm, quantumFlipFactor_neg_two]
        by_cases hjl : j = l
        exacts [(c₄ hjl hkm).2, (c₂' hkm hjl).2.2]
      rw [if_neg hkm, quantumFlipFactor_neg_one]
      by_cases hjl : j = l
      · exact (c₂ hjl hkm).2.1
      by_cases hjm : j = m
      · exact (c₃' hjm hkl).2.1
      by_cases hlm : l = m
      exacts [(d₃ hlm hjk).2.2, (c₁ hjk hjl hjm hkl hkm hlm).2.1]
  intro h hi hnf
  by_cases hs : h = j ∨ h = k ∨ h = l ∨ h = m
  · rcases hs with rfl | rfl | rfl | rfl
    exacts [(side _ _ _ _ hsq).1 hnf, (side _ _ _ _ hsq).2 hnf,
      (side _ _ _ _ hsq.rotate).1 hnf, (side _ _ _ _ hsq.rotate).2 hnf]
  simp only [not_or] at hs
  obtain ⟨a, b, c, d⟩ := hs
  simpa [skewAdjacency_col_of_square hsq, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d,
    quantumFlipFactor_zero] using (hΦ.2 j k l m hsq).2.1 h hi a b c d

/-- The quantum flip formula gives the case formulas. -/
theorem IsQuantumFlipMap.isDiagonalExchangeMap (hΦ : IsQuantumFlipMap G G' q e i Φ) :
    IsDiagonalExchangeMap G G' q e i Φ := by
  refine ⟨hΦ.isFlip, fun j k l m hsq => ?_⟩
  obtain ⟨hj, hk, hl, hm⟩ := side_ne_of_square hsq
  obtain ⟨t₁, t₂, t₃, t₄⟩ := not_three_sides_of_square hsq
  have hr := hsq.rotate
  have L := fun (a : j ≠ k) (b : j ≠ m) => skewAdjacency_left hsq a b ▸
    hΦ.map_of_ne j hj (not_isFoldedSide_left hsq a b)
  have K := fun (a : j ≠ k) (b : k ≠ l) => skewAdjacency_right hsq a b ▸
    hΦ.map_of_ne k hk (not_isFoldedSide_right hsq a b)
  have L' := fun (a : l ≠ m) (b : l ≠ k) => skewAdjacency_left hr a b ▸
    hΦ.map_of_ne l hl (not_isFoldedSide_left hr a b)
  have K' := fun (a : l ≠ m) (b : m ≠ j) => skewAdjacency_right hr a b ▸
    hΦ.map_of_ne m hm (not_isFoldedSide_right hr a b)
  have F := hΦ.map_folded
  refine ⟨hΦ.map_diagonal, fun h h₀ a b c d => ?_, fun n₁ n₂ n₃ n₄ n₅ n₆ => ?_, fun e₁ n₁ => ?_,
    fun e₁ n₁ => ?_, fun e₁ e₂ => ?_, fun e₁ e₂ => ?_, fun e₁ n₁ => ?_, fun e₁ n₁ => ?_,
    fun e₁ e₂ => ?_⟩
  · have hnf : ¬ G.IsFoldedSide i h := by
      rintro ⟨x, y, hs | hs⟩ <;>
        rcases isSquare_unique hsq hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> contradiction
    simp [hΦ.map_of_ne h h₀ hnf, skewAdjacency_col_of_square hsq, Ne.symm a, Ne.symm b,
      Ne.symm c, Ne.symm d, quantumFlipFactor_zero]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [n₂, quantumFlipFactor_one] using L n₁ n₃
    · simpa [n₅, quantumFlipFactor_neg_one] using K n₁ n₄
    · simpa [n₂.symm, quantumFlipFactor_one] using L' n₆ n₄.symm
    · simpa [n₅.symm, quantumFlipFactor_neg_one] using K' n₆ n₃.symm
  · subst e₁
    have a : j ≠ k := fun h => t₁ ⟨h, rfl⟩
    have b : j ≠ m := fun h => t₃ ⟨rfl, h⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [quantumFlipFactor_two] using L a b
    · simpa [n₁, quantumFlipFactor_neg_one] using K a a.symm
    · simpa [Ne.symm n₁, quantumFlipFactor_neg_one] using K' b b.symm
  · subst e₁
    have a : l ≠ j := fun h => t₁ ⟨rfl, h.symm⟩
    have b : m ≠ j := fun h => t₂ ⟨rfl, h.symm⟩
    refine ⟨F j ⟨l, m, .inl hsq⟩, ?_, ?_⟩
    · simpa [a, quantumFlipFactor_one] using L' n₁ a
    · simpa [b, quantumFlipFactor_neg_one] using K' n₁ b
  · subst e₁ e₂
    have a : j ≠ k := fun h => t₁ ⟨h, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [quantumFlipFactor_two] using L a a
    · simpa [quantumFlipFactor_neg_two] using K a a.symm
  · subst e₁ e₂
    exact ⟨F j ⟨l, l, .inl hsq⟩, F l ⟨j, j, .inl hr⟩⟩
  · subst e₁
    have a : j ≠ k := fun h => t₂ ⟨h, h⟩
    have b : k ≠ l := fun h => t₄ ⟨h, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [n₁, quantumFlipFactor_one] using L a a
    · simpa [Ne.symm n₁, quantumFlipFactor_one] using L' b.symm b.symm
    · simpa [quantumFlipFactor_neg_two] using K a b
  · subst e₁
    have a : j ≠ k := fun h => t₂ ⟨h, rfl⟩
    have b : l ≠ j := fun h => t₃ ⟨h.symm, rfl⟩
    refine ⟨F j ⟨k, l, .inr hsq⟩, ?_, ?_⟩
    · simpa [a.symm, quantumFlipFactor_neg_one] using K a n₁
    · simpa [b, quantumFlipFactor_one] using L' b (Ne.symm n₁)
  · subst e₁ e₂
    exact ⟨F j ⟨k, k, .inr hsq⟩, F k ⟨j, j, .inr hr⟩⟩

end Canon.TriangleGluing
