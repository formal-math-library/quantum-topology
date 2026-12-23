import Canon.Skein.Pants.Triangular

noncomputable section

namespace IsTriangularSymm

open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- `n` is triangular iff at every bounding triple `(i, j, k)` the sum `nᵢ + nⱼ + nₖ` is even and
each of `nᵢ, nⱼ, nₖ` is at most the sum of the other two: the parity clause and the three
triangle inequalities of the symmetric form.
Catalogue: qt-def-triangular-index-set-ind-and-triangular-subspace-b. -/
theorem isTriangular_iff_symm {B : Finset F} (P : ParametrizedPantsDecomposition 𝓝 F B)
    (n : Fin (P.d + P.s) → ℕ) :
    P.IsTriangular n ↔ ∀ i j k, P.BoundShrunkenPants i j k →
      Even (n i + n j + n k) ∧ n i ≤ n j + n k ∧ n j ≤ n i + n k ∧ n k ≤ n i + n j := by
  have perm : ∀ (τ : Equiv.Perm (Fin 3)) {a b c : Fin (P.d + P.s)},
      P.BoundShrunkenPants a b c →
        P.BoundShrunkenPants (![a, b, c] (τ 0)) (![a, b, c] (τ 1)) (![a, b, c] (τ 2)) := by
    rintro τ a b c ⟨p, σ, hσ⟩
    refine ⟨p, σ * τ, funext fun m ↦ ?_⟩
    have e : ∀ m, ![a, b, c] m = (P.leg p (σ m)).1 := fun m ↦ congrFun hσ m
    fin_cases m <;> simp [← e]
  refine ⟨fun H i j k hb ↦ ?_, fun H i j k hb ↦ ⟨(H i j k hb).1, (H i j k hb).2.1⟩⟩
  have hjik : P.BoundShrunkenPants j i k := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using perm (Equiv.swap 0 1) hb
  have hikj : P.BoundShrunkenPants i k j := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using perm (Equiv.swap 1 2) hb
  have hkij : P.BoundShrunkenPants k i j := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using perm (Equiv.swap 0 1) hikj
  exact ⟨(H i j k hb).1, (H i j k hb).2, (H j i k hjik).2, (H k i j hkij).2⟩

end IsTriangularSymm
