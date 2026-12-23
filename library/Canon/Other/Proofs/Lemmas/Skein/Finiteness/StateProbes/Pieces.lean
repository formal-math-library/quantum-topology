import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StatePieces

/-!
# The meridians as pieces

Each meridian of a band is one piece that continues itself; families of pieces that do not meet
make up one family.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

/-- Two families of pieces that never meet form one family. -/
theorem IsPieceFamily.sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {ι ι' : Type*} {succ : Equiv.Perm ι}
    {succ' : Equiv.Perm ι'} {P : ι → ℝ × ℝ → TangentBundle I M}
    {P' : ι' → ℝ × ℝ → TangentBundle I M} (h : IsPieceFamily succ P) (h' : IsPieceFamily succ' P')
    (hd : ∀ s p q, ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
      (P p (s, σ)).proj ≠ (P' q (s, τ)).proj) :
    IsPieceFamily (succ.sumCongr succ') (Sum.elim P P') := by
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun s p q σ hσ τ hτ e => ?_⟩
  · cases p
    exacts [h.smooth _, h'.smooth _]
  · cases p
    exacts [h.next _, h'.next _]
  · cases p
    exacts [h.independent _, h'.independent _]
  · rcases p with p | p <;> rcases q with q | q
    · obtain ⟨rfl, rfl⟩ := h.injective s p q σ hσ τ hτ e
      exact ⟨rfl, rfl⟩
    · exact absurd e (hd s p q σ hσ τ hτ)
    · exact absurd e.symm (hd s q p τ hτ σ hσ)
    · obtain ⟨rfl, rfl⟩ := h'.injective s p q σ hσ τ hτ e
      exact ⟨rfl, rfl⟩

namespace Skein.GraphModel

open LineKink (Space framed contMDiff_framed linearIndependent_framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) {c : ℝ}

/-- A meridian in the coordinates of its slab. -/
def meridianPoint (c : ℝ) (m : Γ.Edge → ℕ) (x : Σ e, Fin (m e)) (t : ℝ) : Space :=
  !₂[meridianLevel x.2, -(3 / 4 * (8 * c / Γ.width) * Real.sin (2 * π * t)),
    c / (2 * Γ.width) + 3 / 4 * (8 * c / Γ.width) * Real.cos (2 * π * t)]

/-- A meridian stays in its open slab. -/
theorem meridianPoint_mem_openSlab (hc : 0 < c) (hcw : 32 * c ≤ Γ.width) (m : Γ.Edge → ℕ)
    (x : Σ e, Fin (m e)) (t : ℝ) : Γ.meridianPoint c m x t ∈ openSlab := by
  have hw := Γ.width_pos
  have h1 : ((x.2 : ℝ) + 1) / ((m x.1 : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (x.2 : ℝ) + 1 ≤ m x.1 := by exact_mod_cast x.2.isLt
    linarith
  have h2 : (0 : ℝ) < ((x.2 : ℝ) + 1) / ((m x.1 : ℝ) + 1) := by positivity
  have h0 : 0 ≤ 8 * c / Γ.width := by positivity
  have h8 : 8 * c / Γ.width ≤ 1 / 4 := by rw [div_le_iff₀ hw]; linarith
  have hh : c / (2 * Γ.width) ≤ 1 / 4 ∧ 0 ≤ c / (2 * Γ.width) :=
    ⟨by rw [div_le_iff₀ (by positivity)]; linarith, by positivity⟩
  have hsin := abs_le.1 (abs_sin_le_one (2 * π * t))
  have hcos := abs_le.1 (abs_cos_le_one (2 * π * t))
  refine ⟨?_, ?_, ?_⟩ <;> simp only [meridianPoint, meridianLevel] <;> rw [abs_lt] <;>
    simp <;> constructor <;> nlinarith

/-- The meridians are pieces, each its own successor, whatever the parameter. -/
theorem isPieceFamily_meridian (hc : 0 < c) (hcw : 32 * c ≤ Γ.width) (m : Γ.Edge → ℕ) :
    IsPieceFamily (1 : Equiv.Perm (Σ e, Fin (m e)))
      fun x (z : ℝ × ℝ) => Γ.meridianPiece c m x z.2 := by
  have hw := Γ.width_pos
  have hS : 0 < 8 * c / Γ.width := by positivity
  have hsin : ∀ t : ℝ, Real.sin (2 * π * (1 + t)) = Real.sin (2 * π * t) := fun t => by
    rw [show 2 * π * (1 + t) = 2 * π * t + 2 * π by ring, Real.sin_add_two_pi]
  have hcos : ∀ t : ℝ, Real.cos (2 * π * (1 + t)) = Real.cos (2 * π * t) := fun t => by
    rw [show 2 * π * (1 + t) = 2 * π * t + 2 * π by ring, Real.cos_add_two_pi]
  refine ⟨fun x => ?_, fun x s τ _ => ?_, fun x s τ _ => ?_, fun s x y σ hσ τ hτ h => ?_⟩
  · have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => (Γ.meridianPoint c m x z.2,
        (!₂[0, -(8 * c / Γ.width * Real.sin (2 * π * z.2)),
          8 * c / Γ.width * Real.cos (2 * π * z.2)] : Space)) := by
      refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_)
        (contDiff_euclidean.2 fun i => ?_) <;> fin_cases i <;> simp [meridianPoint] <;> fun_prop
    exact ((contMDiff_framed (Γ.isPositiveEmbedding_tube x.1).2.1).comp h.contMDiff).contMDiffOn
  · simp only [meridianPiece, Equiv.Perm.coe_one, id]
    rw [hsin τ, hcos τ]
  · have hd : HasDerivAt (Γ.meridianPoint c m x) (deriv (Γ.meridianPoint c m x) τ) τ := by
      refine DifferentiableAt.hasDerivAt (differentiableAt_euclidean.2 fun i => ?_)
      fin_cases i <;> simp [meridianPoint] <;> fun_prop
    refine linearIndependent_framed (Γ.isPositiveEmbedding_tube x.1).2.1
      (fun p => ((Γ.isPositiveEmbedding_tube x.1).bijective_mfderiv p).1) hd ?_
    have e : deriv (Γ.meridianPoint c m x) τ =
        !₂[0, -(3 / 4 * (8 * c / Γ.width) * (Real.cos (2 * π * τ) * (2 * π))),
          3 / 4 * (8 * c / Γ.width) * (-Real.sin (2 * π * τ) * (2 * π))] := by
      ext i
      have hi : HasDerivAt (fun u => Γ.meridianPoint c m x u i)
          (deriv (Γ.meridianPoint c m x) τ i) τ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ hd
      have hθ : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * π)
      fin_cases i
      · exact hi.unique (by simpa [meridianPoint] using hasDerivAt_const τ (meridianLevel x.2))
      · refine hi.unique ?_
        simpa [meridianPoint] using ((hθ.sin).const_mul (3 / 4 * (8 * c / Γ.width))).fun_neg
      · refine hi.unique ?_
        simpa [meridianPoint] using
          ((hθ.cos).const_mul (3 / 4 * (8 * c / Γ.width))).const_add (c / (2 * Γ.width))
    rw [e, LinearIndependent.pair_iff]
    intro α β h
    have h1 := congrArg (fun p : Space => p 1) h
    have h2 := congrArg (fun p : Space => p 2) h
    simp at h1 h2
    have hsc := Real.sin_sq_add_cos_sq (2 * π * τ)
    set S := 8 * c / Γ.width
    set k := α * (3 / 4) * (2 * π)
    have e1 : k * Real.cos (2 * π * τ) + β * Real.sin (2 * π * τ) = 0 :=
      (mul_eq_zero.1 (show S * (k * Real.cos (2 * π * τ) + β * Real.sin (2 * π * τ)) = 0 by
        linear_combination (-1 : ℝ) * h1)).resolve_left hS.ne'
    have e2 : -k * Real.sin (2 * π * τ) + β * Real.cos (2 * π * τ) = 0 :=
      (mul_eq_zero.1 (show S * (-k * Real.sin (2 * π * τ) + β * Real.cos (2 * π * τ)) = 0 by
        linear_combination h2)).resolve_left hS.ne'
    have hk : k = 0 := by
      linear_combination Real.cos (2 * π * τ) * e1 - Real.sin (2 * π * τ) * e2 - k * hsc
    have hβ : β = 0 := by
      linear_combination Real.sin (2 * π * τ) * e1 + Real.cos (2 * π * τ) * e2 - β * hsc
    exact ⟨by simpa [k, Real.pi_ne_zero] using hk, hβ⟩
  · have hp : ∀ (x : Σ e, Fin (m e)) t, Γ.meridianPoint c m x t ∈ closedSlab := fun x t =>
      have h := Γ.meridianPoint_mem_openSlab hc hcw m x t
      ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    have h' : Γ.tube x.1 (Γ.meridianPoint c m x σ) = Γ.tube y.1 (Γ.meridianPoint c m y τ) := h
    obtain ⟨e, j⟩ := x
    obtain ⟨e', k⟩ := y
    obtain rfl : e = e' := by
      by_contra hne
      exact (Γ.disjoint_tube e e' hne).le_bot ⟨⟨_, hp ⟨e, j⟩ σ, rfl⟩, _, hp ⟨e', k⟩ τ, h'.symm⟩
    have hq := (Γ.isPositiveEmbedding_tube e).1.injective h'
    have h0 := congrArg (fun p : Space => p 0) hq
    have h1 := congrArg (fun p : Space => p 1) hq
    have h2 := congrArg (fun p : Space => p 2) hq
    simp [meridianPoint, meridianLevel, hS.ne', Fin.val_inj, Nat.cast_add_one_ne_zero] at h0 h1 h2
    refine ⟨by rw [h0], ?_⟩
    have hc1 : Real.cos (2 * π * σ - 2 * π * τ) = 1 := by
      rw [Real.cos_sub]
      linear_combination Real.cos (2 * π * τ) * h2 + Real.sin (2 * π * τ) * h1 +
        Real.sin_sq_add_cos_sq (2 * π * τ)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc1
    have hn' : (n : ℝ) = σ - τ :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linear_combination hn)
    have : n = 0 := by
      have h3 : |(n : ℝ)| < 1 := by
        rw [hn', abs_lt]
        constructor <;> linarith [hσ.1, hσ.2, hτ.1, hτ.2]
      rw [← Int.cast_abs] at h3
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [this, Int.cast_zero] at hn'
    linarith

end Skein.GraphModel

end Canon

end
