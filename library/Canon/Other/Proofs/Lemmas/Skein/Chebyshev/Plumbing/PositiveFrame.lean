import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.PositiveNormal

/-!
# Positive frames of a three-dimensional space

Positivity of a frame is the sign of an alternating form, so it survives positive rescaling of
the vectors and convex combinations in one place, and a swap of two vectors is undone by a sign.
A linear map that carries one positive frame to a positive frame preserves the orientations.
-/

noncomputable section

open Module Function

namespace Canon.Skein.Plumbing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {hE : finrank ℝ E = 3} {o : Orientation ℝ E (Fin (finrank ℝ E))} {a b c c' : E}

/-- Positivity of a frame is the sign of an alternating form in three vectors. -/
lemma exists_frame_form (hE : finrank ℝ E = 3) (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ g : E [⋀^Fin 3]→ₗ[ℝ] ℝ, ∀ v : Fin 3 → E,
      IsPositiveFrame o (fun i => v (Fin.cast hE i)) ↔ 0 < g v := by
  induction o using Module.Ray.ind with | h f hf =>
  exact ⟨f.domDomCongr (finCongr hE), fun v => isPositiveFrame_rayOfNeZero hf⟩

/-- Positive factors keep a frame positive. -/
lemma isPositiveFrame_triple_smul {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (h : IsPositiveFrame o (triple hE a b c)) :
    IsPositiveFrame o (triple hE (r • a) (s • b) (t • c)) := by
  obtain ⟨g, hg⟩ := exists_frame_form hE o
  refine (hg _).2 ?_
  rw [show (![r • a, s • b, t • c] : Fin 3 → E) = fun i => ![r, s, t] i • ![a, b, c] i by
    funext i; fin_cases i <;> simp, g.map_smul_univ, smul_eq_mul]
  exact mul_pos (Finset.prod_pos fun i _ => by fin_cases i <;> simpa) ((hg _).1 h)

/-- A positive frame stays positive when the last two vectors are exchanged and one is negated. -/
lemma isPositiveFrame_triple_swap_last (h : IsPositiveFrame o (triple hE a b c)) :
    IsPositiveFrame o (triple hE a (-c) b) := by
  obtain ⟨g, hg⟩ := exists_frame_form hE o
  refine (hg _).2 ?_
  have hu : (![a, -c, b] : Fin 3 → E) = update ![a, c, b] 1 ((-1 : ℝ) • c) := by
    funext i; fin_cases i <;> simp
  have hs : (![a, c, b] : Fin 3 → E) = ![a, b, c] ∘ Equiv.swap 1 2 := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hu, g.map_update_smul, show update ![a, c, b] 1 c = ![a, c, b] by
    funext i; fin_cases i <;> simp, hs, g.map_swap _ (by decide), smul_eq_mul]
  linarith [(hg _).1 h]

/-- A positive frame stays positive when the first two vectors are exchanged and one is
negated. -/
lemma isPositiveFrame_triple_swap_first (h : IsPositiveFrame o (triple hE a b c)) :
    IsPositiveFrame o (triple hE (-b) a c) := by
  obtain ⟨g, hg⟩ := exists_frame_form hE o
  refine (hg _).2 ?_
  have hu : (![-b, a, c] : Fin 3 → E) = update ![b, a, c] 0 ((-1 : ℝ) • b) := by
    funext i; fin_cases i <;> simp
  have hs : (![b, a, c] : Fin 3 → E) = ![a, b, c] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hu, g.map_update_smul, show update ![b, a, c] 0 b = ![b, a, c] by
    funext i; fin_cases i <;> simp, hs, g.map_swap _ (by decide), smul_eq_mul]
  linarith [(hg _).1 h]

/-- The vectors of a positive frame are independent. -/
lemma linearIndependent_of_isPositiveFrame_triple [FiniteDimensional ℝ E]
    (h : IsPositiveFrame o (triple hE a b c)) : LinearIndependent ℝ ![a, b, c] := by
  obtain ⟨g, hg⟩ := exists_frame_form hE o
  by_contra hd
  exact ((hg _).1 h).ne' (g.map_linearDependent _ hd)

/-- Adding a multiple of the middle vector to the first keeps a frame positive. -/
lemma isPositiveFrame_triple_add_first (r : ℝ) (h : IsPositiveFrame o (triple hE a b c)) :
    IsPositiveFrame o (triple hE (a + r • b) b c) := by
  obtain ⟨g, hg⟩ := exists_frame_form hE o
  refine (hg _).2 ?_
  have hu : ∀ d : E, (![d, b, c] : Fin 3 → E) = update ![a, b, c] 0 d := fun d => by
    funext i; fin_cases i <;> simp
  have h0 : g ![b, b, c] = 0 := g.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  rw [hu (a + r • b), g.map_update_add, g.map_update_smul, ← hu, ← hu, h0, smul_eq_mul, mul_zero,
    add_zero]
  exact (hg _).1 h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {hV : finrank ℝ V = 3}
  {o₀ : Orientation ℝ V (Fin (finrank ℝ V))}

/-- A linear map that carries a positive frame to a positive frame preserves the orientations. -/
lemma preservesOrientation_of_triple (A : V →ₗ[ℝ] E) {u v w : V}
    (h₀ : IsPositiveFrame o₀ (triple hV u v w))
    (h : IsPositiveFrame o (triple hE (A u) (A v) (A w))) : PreservesOrientation A o₀ o := by
  have hc : finrank ℝ E = finrank ℝ V := hE.trans hV.symm
  induction o₀ using Module.Ray.ind with | h f hf =>
  induction o using Module.Ray.ind with | h g hg =>
  rw [isPositiveFrame_rayOfNeZero] at h₀ h
  have : Nonempty (Fin (finrank ℝ V)) := ⟨Fin.cast hV.symm 0⟩
  have hli : LinearIndependent ℝ (triple hV u v w) := by
    by_contra hd
    exact h₀.ne' (f.map_linearDependent _ hd)
  let B := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
  rw [preservesOrientation_rayOfNeZero_iff hf hg hc B,
    show (⇑B : Fin (finrank ℝ V) → V) = triple hV u v w from
      coe_basisOfLinearIndependentOfCardEqFinrank hli _,
    show frameMap A hc (triple hV u v w) = triple hE (A u) (A v) (A w) from funext fun i => by
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = i := ⟨Fin.cast hE i, by simp⟩
      fin_cases j <;> simp [frameMap, triple]]
  exact mul_pos h₀ h

end Canon.Skein.Plumbing

end
