import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WalledIn

/-!
# The folds of a straight move between walls

Let the members of a straight move be between walls, with the conditions on their profiles, at all
times, with intervals on both sides in each direction.  Then the inner ends of the intervals of the
axis are first times for the profiles at both ends and the inner ends of those of the last time
bound one gap of their critical values, so both are straight folds between the same first times.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_isStraightFold_of_walled`: **both folds.**
-/

open Matrix Set HigherBord
open Canon.Bordism (IsSmoothAlongFibres)
open CobordismLow.Sites (IsStraightFold)
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

variable {k n i l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)

/-- **Both profiles are straight folds** between the same first times, with critical values in one
gap of the intervals of the last time, where the members at all times are between walls with
intervals on both sides. -/
theorem exists_isStraightFold_of_walled {K : Fin (k + (n + 1)) → ℕ} {J : ∀ a, IntSimplex (K a) l}
    {side : ∀ a, Fin (K a + 1) → Bool}
    (hends : ∀ a, side a 0 = false ∧ side a (Fin.last _) = true)
    (hfold : ∀ (s : ExtSimplex l) (τ : I), IsWalledFold side
      ((h.saddlePath hax hn hR hRc).member (s, τ) (fun a b ↦ (J a).a b s)
        fun a b ↦ (J a).b b s)) :
    let D := lastTwoIntervals J
    ∃ (t t' : C(ExtSimplex l, ℝ)) (g₁ g₂ : ExtSimplex l → ℝ),
      IsStraightFold D (fun q ↦ F.profile (q.1, q.2.1)) t t' ∧
      IsStraightFold D (fun q ↦ F.model (q.1, q.2.1)) t t' ∧
      (∀ s j, D.hi 1 j s ≤ g₁ s ∨ g₂ s ≤ D.lo 1 j s) ∧
      (∀ s, D.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ D.hi 1 (Fin.last _) s) ∧
      (∀ s : ExtSimplex l, ∀ Y, deriv (fun x ↦ F.profile (x, s.1)) Y = 0 →
        F.profile (Y, s.1) ∈ Ioo (g₁ s) (g₂ s)) ∧
      ∀ s : ExtSimplex l, ∀ Y, deriv (fun x ↦ F.model (x, s.1)) Y = 0 →
        F.model (Y, s.1) ∈ Ioo (g₁ s) (g₂ s) := by
  intro D
  have e : axisDir k n = ax.castSucc := Fin.ext (by simp [axisDir]; omega)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_split (hends (axisDir k n)).1 (hends (axisDir k n)).2
  obtain ⟨c, c', hc, hc', hcc⟩ :=
    exists_split (hends (Fin.last (k + n))).1 (hends (Fin.last (k + n))).2
  set A := J (axisDir k n) with hA
  set T := J (Fin.last (k + n)) with hT
  have hends₀ : ∀ (f : ℝ × (Fin (l + 1) → ℝ) → ℝ) (τ : I),
      (∀ X s, F.profileAt τ X s = f (X, s)) → ∀ s : ExtSimplex l,
      (f (A.b a s, s.1) ≤ T.a 0 s ∧ T.b (Fin.last _) s ≤ f (A.a b s, s.1)) ∧
        ∀ Y, deriv (fun x ↦ f (x, s.1)) Y = 0 → f (Y, s.1) ∈ Ioo (T.b c s) (T.a c' s) :=
    fun f τ hf s ↦ by
    have hfun : (fun X ↦ F.profileAt τ X s.1) = fun X ↦ f (X, s.1) := funext fun X ↦ hf X s.1
    obtain ⟨hfirst, hlast⟩ := hfold s τ
    have key : ∀ i, i = ax.castSucc → ∀ (j : Fin (K i + 1)) X,
        (side i j = true → (J i).a j s ≤ X → T.b (Fin.last _) s ≤ F.profileAt τ X s.1) ∧
          (side i j = false → X ≤ (J i).b j s → F.profileAt τ X s.1 ≤ T.a 0 s) := by
      rintro i rfl j X
      exact hfirst ax hax j X
    simp only [SaddlePath.member, saddlePath, ContinuousMap.coe_mk] at hlast
    refine ⟨⟨?_, ?_⟩, fun Y hY ↦ ?_⟩
    · rw [← hf]
      exact (key _ e a _).2 ha le_rfl
    · rw [← hf]
      exact (key _ e b _).1 hb le_rfl
    · rw [← hf]
      rw [← hfun] at hY
      exact ⟨(hlast Y hY c).2 hc, (hlast Y hY c').1 hc'⟩
  have h₀ := hends₀ F.profile 0 fun X s ↦ by simp [StraightFrame.profileAt, pieceClock_zero]
  have h₁ := hends₀ F.model 1 fun X s ↦ by
    simp [StraightFrame.profileAt, pieceClock_one le_rfl]
  have hwin : ∀ s, T.a 0 s ≤ T.b c s ∧ T.a c' s ≤ T.b (Fin.last _) s := fun s ↦
    ⟨(T.a_mono 0 c (Fin.zero_le c) s).trans (T.lt c s).le,
      (T.lt c' s).le.trans (T.b_mono c' _ (Fin.le_last c') s)⟩
  have hgap : ∀ s j, T.b j s ≤ T.b c s ∨ T.a c' s ≤ T.a j s := fun s j ↦ by
    cases hj : side (Fin.last (k + n)) j
    · exact Or.inl (T.b_mono j c ((hcc j).1 hj) s)
    · exact Or.inr (T.a_mono c' j ((hcc j).2 hj) s)
  have hfirst : ∀ s j, A.b j s ≤ A.b a s ∨ A.a b s ≤ A.a j s := fun s j ↦ by
    cases hj : side (axisDir k n) j
    · exact Or.inl (A.b_mono j a ((hab j).1 hj) s)
    · exact Or.inr (A.a_mono b j ((hab j).2 hj) s)
  choose x₀ hx₀ using h.inflected
  have hin : ∀ s, A.a 0 s < A.b a s ∧ A.b a s < A.a b s ∧ A.a b s < A.b (Fin.last _) s := by
    refine fun s ↦ ⟨(A.a_mono 0 a (Fin.zero_le a) s).trans_lt (A.lt a s), ?_,
      (A.lt b s).trans_le (A.b_mono b _ (Fin.le_last b) s)⟩
    by_contra hle
    obtain ⟨⟨l₁, l₂⟩, hv⟩ := h₀ s
    have := ((hx₀ s.1).1.beyond (p := A.b a s) (q := A.a b s) (X := A.a b s) fun Y hY ↦
      Ioo_subset_Ioo (hwin s).1 (hwin s).2 (hv Y hY)).1 l₁ (le_of_not_gt hle)
    linarith [(T.lt 0 s).trans_le (T.b_mono 0 (Fin.last _) (Fin.zero_le _) s)]
  exact ⟨⟨_, A.continuous_b a⟩, ⟨_, A.continuous_a b⟩, fun s ↦ T.b c s, fun s ↦ T.a c' s,
    isStraightFold_of_inflected
      (IsSmoothAlongFibres.of_contDiff_param h.contDiff_profile continuous_subtype_val univ)
      (fun s ↦ ⟨_, (hx₀ s.1).1⟩) hin hfirst (fun s ↦ (h₀ s).1.1) (fun s ↦ (h₀ s).1.2) hgap hwin
      fun s ↦ (h₀ s).2,
    isStraightFold_of_inflected
      (IsSmoothAlongFibres.of_contDiff_param h.contDiff_model continuous_subtype_val univ)
      (fun s ↦ ⟨_, (hx₀ s.1).2.1⟩) hin hfirst (fun s ↦ (h₁ s).1.1) (fun s ↦ (h₁ s).1.2) hgap hwin
      fun s ↦ (h₁ s).2,
    hgap, hwin, fun s ↦ (h₀ s).2, fun s ↦ (h₁ s).2⟩

end TangleGeneral.Higher.IsStraightFrame

end
