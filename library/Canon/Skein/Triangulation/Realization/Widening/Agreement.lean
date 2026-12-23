import Canon.Skein.Triangulation.Realization

namespace CombinatorialTriangulation

/-- On a face `T` whose sides are `a, a, b` in any position (`b` at side `i`, `a` at the two
others), the condition that `admissibleColorings` puts on `T` (even sum of the three side colors
and the three triangle inequalities) holds iff `f(b)` is even and `f(b) ≤ 2 f(a)`. This is the
printed clause for a folded triangle, whose two sides are both the edge `a`
(frohman-kb-structure, §2, p. 5).
No `a ≠ b` is assumed: with `a = b` both sides say that `f(a)` is even. -/
theorem admissibleColorings_face_folded_iff (Δ : CombinatorialTriangulation) (f : Δ.Edge → ℕ)
    (T : Δ.Face) (a b : Δ.Edge) (i : Fin 3) (hb : Δ.side T i = b) (ha₁ : Δ.side T (i + 1) = a)
    (ha₂ : Δ.side T (i + 2) = a) :
    (Even (f (Δ.side T 0) + f (Δ.side T 1) + f (Δ.side T 2)) ∧
      ∀ j : Fin 3, f (Δ.side T j) ≤ f (Δ.side T (j + 1)) + f (Δ.side T (j + 2))) ↔
      Even (f b) ∧ f b ≤ 2 * f a := by
  have key : (∀ j : Fin 3, f (Δ.side T j) ≤ f (Δ.side T (j + 1)) + f (Δ.side T (j + 2))) ↔
      f (Δ.side T 0) ≤ f (Δ.side T 1) + f (Δ.side T 2) ∧
        f (Δ.side T 1) ≤ f (Δ.side T 2) + f (Δ.side T 0) ∧
        f (Δ.side T 2) ≤ f (Δ.side T 0) + f (Δ.side T 1) :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j => by fin_cases j; exacts [h0, h1, h2]⟩
  rw [key]
  simp only [Nat.even_iff]
  fin_cases i
  · change Δ.side T 0 = b at hb
    change Δ.side T 1 = a at ha₁
    change Δ.side T 2 = a at ha₂
    rw [hb, ha₁, ha₂]
    omega
  · change Δ.side T 1 = b at hb
    change Δ.side T 2 = a at ha₁
    change Δ.side T 0 = a at ha₂
    rw [hb, ha₁, ha₂]
    omega
  · change Δ.side T 2 = b at hb
    change Δ.side T 0 = a at ha₁
    change Δ.side T 1 = a at ha₂
    rw [hb, ha₁, ha₂]
    omega

/-- `admissibleColorings` is the printed definition of an admissible coloring
(frohman-kb-structure, §2, p. 5), both directions: (i) if the distinct edges `a, b, c` are the three sides
of a face, `f(a) + f(b) + f(c)` is even and `f(a), f(b), f(c)` satisfy all
triangle inequalities (the conclusion is symmetric, so the sides are taken in their numbering);
(ii) when `a, b` are the edges of a folded face, `a` the image of two sides, `f(b)` is even and
`f(b) ≤ 2 f(a)`. A face carrying one edge three times does not occur (`card_side`). -/
theorem mem_admissibleColorings_iff_printed (Δ : CombinatorialTriangulation)
    (f : Δ.Edge → ℕ) :
    f ∈ Δ.admissibleColorings ↔
      (∀ T a b c, a ≠ b → a ≠ c → b ≠ c →
        Δ.side T 0 = a → Δ.side T 1 = b → Δ.side T 2 = c →
          Even (f a + f b + f c) ∧ f a ≤ f b + f c ∧ f b ≤ f a + f c ∧ f c ≤ f a + f b) ∧
      (∀ T a b, a ≠ b → ∀ i : Fin 3,
        Δ.side T i = b → Δ.side T (i + 1) = a → Δ.side T (i + 2) = a →
          Even (f b) ∧ f b ≤ 2 * f a) := by
  constructor
  · intro h
    refine ⟨fun T a b c _ _ _ h0 h1 h2 => ?_, fun T a b _ i hb ha₁ ha₂ => ?_⟩
    · obtain ⟨he, hi⟩ := h T
      subst h0 h1 h2
      have h1' : f (Δ.side T 1) ≤ f (Δ.side T 2) + f (Δ.side T 0) := hi 1
      have h2' : f (Δ.side T 2) ≤ f (Δ.side T 0) + f (Δ.side T 1) := hi 2
      exact ⟨he, hi 0, by omega, by omega⟩
    · exact (admissibleColorings_face_folded_iff Δ f T a b i hb ha₁ ha₂).1 (h T)
  · rintro ⟨h₁, h₂⟩ T
    by_cases h01 : Δ.side T 0 = Δ.side T 1 <;> by_cases h12 : Δ.side T 1 = Δ.side T 2 <;>
      by_cases h02 : Δ.side T 0 = Δ.side T 2
    · exfalso
      have hmem : ∀ j : Fin 3, Δ.side T j = Δ.side T 0 := fun j => by
        fin_cases j
        exacts [rfl, h01.symm, h02.symm]
      let g : Fin 3 → {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side T 0} :=
        fun j => ⟨(T, j), hmem j⟩
      have hg : Function.Injective g := fun j k hjk =>
        congrArg (fun p : {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side T 0} => p.1.2) hjk
      have h3 := Nat.card_le_card_of_injective g hg
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
      have hc := Δ.card_side (Δ.side T 0)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      omega
    · exact absurd (h01.trans h12) h02
    · exact absurd (h01.symm.trans h02) h12
    · exact (admissibleColorings_face_folded_iff Δ f T (Δ.side T 0) (Δ.side T 2) 2 rfl rfl
        h01.symm).2 (h₂ T _ _ h02 2 rfl rfl h01.symm)
    · exact absurd (h02.trans h12.symm) h01
    · exact (admissibleColorings_face_folded_iff Δ f T (Δ.side T 1) (Δ.side T 0) 0 rfl rfl
        h12.symm).2 (h₂ T _ _ (fun h => h01 h.symm) 0 rfl rfl h12.symm)
    · exact (admissibleColorings_face_folded_iff Δ f T (Δ.side T 0) (Δ.side T 1) 1 rfl h02.symm
        rfl).2 (h₂ T _ _ h01 1 rfl h02.symm rfl)
    · obtain ⟨he, hab, hba, hca⟩ := h₁ T _ _ _ h01 h02 h12 rfl rfl rfl
      refine ⟨he, fun j => ?_⟩
      fin_cases j
      · exact hab
      · change f (Δ.side T 1) ≤ f (Δ.side T 2) + f (Δ.side T 0)
        omega
      · change f (Δ.side T 2) ≤ f (Δ.side T 0) + f (Δ.side T 1)
        omega

end CombinatorialTriangulation
