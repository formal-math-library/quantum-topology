import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsIn
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightKeep

/-!
# Straight folds while the walls move in

While the intervals move in, their ends are between those of both ends of the move.  So an
inflected profile which at both ends has left the windows at two first times, with the intervals on
given sides of these and of a gap of critical values, is a straight fold on the whole way, and the
axis which is in both boxes stays in the moving one.

## Main results

* `TangleGeneral.Higher.isStraightFold_of_inflected`: **an inflected profile as a straight fold.**
* `TangleGeneral.Higher.exists_isStraightFold_inIntervals`: **on the way in.**
* `TangleGeneral.Higher.IsStraightFrame.axisPoint_mem_inIntervals`: **the axis in the box.**
-/

open Set Function HigherBord Canon.Bordism Matrix
open CobordismLow (MovingGrid)
open CobordismLow.Sites (IsStraightFold spanFold)
open TangleGeneral.Generation (vertexRamp contDiff_vertexRamp)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **An inflected profile is a straight fold** between two first times at which it has left the
window, when its critical values are in a gap of the intervals of the last time. -/
theorem isStraightFold_of_inflected {P : Type} [TopologicalSpace P] {K : Fin 2 → ℕ}
    {D : MovingGrid P K} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} {g₁ g₂ : P → ℝ}
    (hs : IsSmoothAlongFibres μ univ)
    (hi : ∀ s, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, s)) x₀)
    (hin : ∀ s, D.lo 0 0 s < p s ∧ p s < q s ∧ q s < D.hi 0 (Fin.last _) s)
    (hfirst : ∀ s j, D.hi 0 j s ≤ p s ∨ q s ≤ D.lo 0 j s)
    (hp : ∀ s, μ (p s, s) ≤ D.lo 1 0 s) (hq : ∀ s, D.hi 1 (Fin.last _) s ≤ μ (q s, s))
    (hgap : ∀ s j, D.hi 1 j s ≤ g₁ s ∨ g₂ s ≤ D.lo 1 j s)
    (hwin : ∀ s, D.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ D.hi 1 (Fin.last _) s)
    (hv : ∀ s X, deriv (fun x ↦ μ (x, s)) X = 0 → μ (X, s) ∈ Ioo (g₁ s) (g₂ s)) :
    IsStraightFold D μ p q := by
  choose x₀ hx₀ using hi
  have hv' : ∀ s Y, deriv (fun x ↦ μ (x, s)) Y = 0 →
      μ (Y, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) := fun s Y hY ↦
    Ioo_subset_Ioo (hwin s).1 (hwin s).2 (hv s Y hY)
  refine ⟨hs, fun s X ↦ (hx₀ s).third X, hin, hfirst,
    fun s X _ hX ↦ ⟨((hx₀ s).beyond (hv' s) (p := p s) (q := q s)).1 (hp s) hX,
      ((hx₀ s).rising_beyond (hv' s)).1 (hp s) hX⟩,
    fun s X hX _ ↦ ⟨((hx₀ s).beyond (hv' s) (p := p s) (q := q s)).2 (hq s) hX,
      ((hx₀ s).rising_beyond (hv' s)).2 (hq s) hX⟩, fun s X _ j hj ↦ ?_,
    fun s X _ hX ↦ hv' s X hX⟩
  by_contra hle
  obtain ⟨h₁, h₂⟩ := (hx₀ s).mem_of_deriv_nonpos (hv s) (not_lt.1 hle)
  obtain ⟨hj₁, hj₂⟩ := hj
  rcases hgap s j with e | e <;> linarith

variable {k n l : ℕ} {p : Fin (n + 1)} {kk : Fin (k + (n + 1)) → ℕ}
  {J₀ J₁ : ∀ i, IntSimplex (kk i) l} {w : Fin (l + 1) → ℝ}

/-- **The ends on the way in** are combinations of those at both ends. -/
theorem inIntervals_apply (i : Fin (k + (n + 1))) (s : ExtSimplex l) : ∃ θ ∈ Icc (0 : ℝ) 1,
    ∀ j, (inIntervals p J₀ J₁ w i).a j s = (1 - θ) * (J₀ i).a j s + θ * (J₁ i).a j s ∧
      (inIntervals p J₀ J₁ w i).b j s = (1 - θ) * (J₀ i).b j s + θ * (J₁ i).b j s :=
  ⟨_, inTime_mem p i _, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- **The times on the way in**: the other directions move only once the last times have
arrived. -/
theorem inTime_eq_zero_or_last (p : Fin (n + 1)) {i : Fin (k + (n + 1))}
    (hi : i ≠ Fin.last (k + n)) (τ : ℝ) :
    inTime k n p i τ = 0 ∨ inTime k n p (Fin.last (k + n)) τ = 1 := by
  rcases le_total (2 * τ) 1 with h | h
  · refine Or.inl ?_
    have e : halfClock 1 τ = 0 :=
      Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)
    have hpiece : outPiece k n p i ≤ 2 := by
      simp only [outPiece]
      split_ifs <;> omega
    simp [inTime, hi, e, pieceClock_one hpiece]
  · exact Or.inr (by simp [inTime, halfClock, Real.smoothTransition.one_of_one_le, h])

/-- **The profile stays a straight fold on the way in**, when at both ends the intervals are on
given sides of two first times at which it has left the window and of a gap of its critical values,
those at the start beyond both windows. -/
theorem exists_isStraightFold_inIntervals {μ : ℝ × ExtSimplex l → ℝ}
    {u₀ v₀ u₁ v₁ : C(ExtSimplex l, ℝ)}
    {g₁ g₂ : ExtSimplex l → ℝ} {sideA : Fin (kk (axisDir k n) + 1) → Bool}
    {sideT : Fin (kk (Fin.last (k + n)) + 1) → Bool}
    (hn : 0 < n) (hs : IsSmoothAlongFibres μ univ)
    (hi : ∀ s, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, s)) x₀)
    (huv : ∀ s, u₀ s < v₀ s ∧ u₁ s < v₁ s)
    (hspan : ∀ s, ((J₀ (axisDir k n)).a 0 s < u₀ s ∧ v₀ s < (J₀ (axisDir k n)).b (Fin.last _) s) ∧
      ((J₁ (axisDir k n)).a 0 s < u₁ s ∧ v₁ s < (J₁ (axisDir k n)).b (Fin.last _) s))
    (hfirst : ∀ s j,
      (sideA j = true → v₀ s ≤ (J₀ (axisDir k n)).a j s ∧ v₁ s ≤ (J₁ (axisDir k n)).a j s) ∧
        (sideA j = false → (J₀ (axisDir k n)).b j s ≤ u₀ s ∧ (J₁ (axisDir k n)).b j s ≤ u₁ s))
    (hbeyond₀ : ∀ J ∈ ({J₀, J₁} : Set _), ∀ s, μ (u₀ s, s) ≤ (J (Fin.last (k + n))).a 0 s ∧
      (J (Fin.last (k + n))).b (Fin.last _) s ≤ μ (v₀ s, s))
    (hbeyond₁ : ∀ s, μ (u₁ s, s) ≤ (J₁ (Fin.last (k + n))).a 0 s ∧
      (J₁ (Fin.last (k + n))).b (Fin.last _) s ≤ μ (v₁ s, s))
    (hgap : ∀ J ∈ ({J₀, J₁} : Set _), ∀ s j,
      (sideT j = true → g₂ s ≤ (J (Fin.last (k + n))).a j s) ∧
        (sideT j = false → (J (Fin.last (k + n))).b j s ≤ g₁ s))
    (hwin : ∀ J ∈ ({J₀, J₁} : Set _), ∀ s, (J (Fin.last (k + n))).a 0 s ≤ g₁ s ∧
      g₂ s ≤ (J (Fin.last (k + n))).b (Fin.last _) s)
    (hv : ∀ s X, deriv (fun x ↦ μ (x, s)) X = 0 → μ (X, s) ∈ Ioo (g₁ s) (g₂ s)) :
    ∃ t₁ t₂ : C(ExtSimplex l, ℝ),
      IsStraightFold (lastTwoIntervals (inIntervals p J₀ J₁ w)) μ t₁ t₂ := by
  have h₀ : J₀ ∈ ({J₀, J₁} : Set _) := mem_insert _ _
  have h₁ : J₁ ∈ ({J₀, J₁} : Set _) := mem_insert_of_mem _ rfl
  have comb : ∀ {S : Set ℝ} {a b θ : ℝ}, θ ∈ Icc (0 : ℝ) 1 → Convex ℝ S → a ∈ S → b ∈ S →
      (1 - θ) * a + θ * b ∈ S := fun hθ hS ha hb ↦
    hS ha hb (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 _)
  -- the time of the axis
  have hax : axisDir k n ≠ Fin.last (k + n) := fun e ↦ by
    have := congrArg Fin.val e
    simp [axisDir] at this
    omega
  let θ : C(ExtSimplex l, ℝ) :=
    ⟨fun s ↦ inTime k n p (axisDir k n) (vertexRamp w s.1),
      (contDiff_inTime p _).continuous.comp
        ((contDiff_vertexRamp w).continuous.comp continuous_subtype_val)⟩
  have hθ : ∀ s, θ s ∈ Icc (0 : ℝ) 1 := fun s ↦ inTime_mem p _ _
  choose x₀ hx₀ using hi
  refine ⟨(1 - θ) * u₀ + θ * u₁, (1 - θ) * v₀ + θ * v₁, isStraightFold_of_inflected hs
    (fun s ↦ ⟨x₀ s, hx₀ s⟩) (g₁ := g₁) (g₂ := g₂) (fun s ↦ ?_) (fun s j ↦ ?_) (fun s ↦ ?_)
    (fun s ↦ ?_) (fun s j ↦ ?_) (fun s ↦ ?_) hv⟩
  · obtain ⟨⟨a₀, b₀⟩, a₁, b₁⟩ := hspan s
    obtain ⟨huv₀, huv₁⟩ := huv s
    show (1 - θ s) * _ + θ s * _ < (1 - θ s) * u₀ s + θ s * u₁ s ∧
      (1 - θ s) * u₀ s + θ s * u₁ s < (1 - θ s) * v₀ s + θ s * v₁ s ∧
        (1 - θ s) * v₀ s + θ s * v₁ s < (1 - θ s) * _ + θ s * _
    rcases (hθ s).1.eq_or_lt with e | e
    · simp only [← e, sub_zero, one_mul, zero_mul, add_zero]
      exact ⟨a₀, huv₀, b₀⟩
    · have e' : 0 ≤ 1 - θ s := sub_nonneg.2 (hθ s).2
      refine ⟨?_, ?_, ?_⟩ <;>
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt (by assumption)) e')
          (mul_lt_mul_of_pos_left (by assumption) e)
  · show (1 - θ s) * _ + θ s * _ ≤ (1 - θ s) * u₀ s + θ s * u₁ s ∨
      (1 - θ s) * v₀ s + θ s * v₁ s ≤ (1 - θ s) * _ + θ s * _
    have e : 0 ≤ 1 - θ s := sub_nonneg.2 (hθ s).2
    cases hj : sideA j
    · exact Or.inl (add_le_add (mul_le_mul_of_nonneg_left ((hfirst s j).2 hj).1 e)
        (mul_le_mul_of_nonneg_left ((hfirst s j).2 hj).2 (hθ s).1))
    · exact Or.inr (add_le_add (mul_le_mul_of_nonneg_left ((hfirst s j).1 hj).1 e)
        (mul_le_mul_of_nonneg_left ((hfirst s j).1 hj).2 (hθ s).1))
  all_goals
    set τ := inTime k n p (Fin.last (k + n)) (vertexRamp w s.1) with hτdef
    have hτ : τ ∈ Icc (0 : ℝ) 1 := inTime_mem p _ _
  · show μ ((1 - θ s) * u₀ s + θ s * u₁ s, s) ≤ (1 - τ) * _ + τ * _
    rcases inTime_eq_zero_or_last (i := axisDir k n) p hax (vertexRamp w s.1) with e | e
    · rw [show θ s = 0 from e]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact comb hτ (convex_Ici _) (mem_Ici.2 (hbeyond₀ J₀ h₀ s).1)
        (mem_Ici.2 (hbeyond₀ J₁ h₁ s).1)
    · rw [show τ = 1 from e, sub_self, zero_mul, one_mul, zero_add]
      have hb := fun (q : ℝ) ↦ ((hx₀ s).beyond (p := q) (q := q)
        (X := (1 - θ s) * u₀ s + θ s * u₁ s) fun Y hY ↦
          Ioo_subset_Ioo (hwin J₁ h₁ s).1 (hwin J₁ h₁ s).2 (hv s Y hY)).1
      rcases le_total (u₀ s) (u₁ s) with e' | e'
      · exact hb _ (hbeyond₁ s).1 (comb (hθ s) (convex_Iic _) (mem_Iic.2 e') (mem_Iic.2 le_rfl))
      · exact hb _ (hbeyond₀ J₁ h₁ s).1
          (comb (hθ s) (convex_Iic _) (mem_Iic.2 le_rfl) (mem_Iic.2 e'))
  · show (1 - τ) * _ + τ * _ ≤ μ ((1 - θ s) * v₀ s + θ s * v₁ s, s)
    rcases inTime_eq_zero_or_last (i := axisDir k n) p hax (vertexRamp w s.1) with e | e
    · rw [show θ s = 0 from e]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact comb hτ (convex_Iic _) (mem_Iic.2 (hbeyond₀ J₀ h₀ s).2)
        (mem_Iic.2 (hbeyond₀ J₁ h₁ s).2)
    · rw [show τ = 1 from e, sub_self, zero_mul, one_mul, zero_add]
      have hb := fun (q : ℝ) ↦ ((hx₀ s).beyond (p := q) (q := q)
        (X := (1 - θ s) * v₀ s + θ s * v₁ s) fun Y hY ↦
          Ioo_subset_Ioo (hwin J₁ h₁ s).1 (hwin J₁ h₁ s).2 (hv s Y hY)).2
      rcases le_total (v₀ s) (v₁ s) with e' | e'
      · exact hb _ (hbeyond₀ J₁ h₁ s).2
          (comb (hθ s) (convex_Ici _) (mem_Ici.2 le_rfl) (mem_Ici.2 e'))
      · exact hb _ (hbeyond₁ s).2 (comb (hθ s) (convex_Ici _) (mem_Ici.2 e') (mem_Ici.2 le_rfl))
  · show (1 - τ) * _ + τ * _ ≤ g₁ s ∨ g₂ s ≤ (1 - τ) * _ + τ * _
    cases hj : sideT j
    · exact Or.inl (comb hτ (convex_Iic _) (mem_Iic.2 ((hgap J₀ h₀ s j).2 hj))
        (mem_Iic.2 ((hgap J₁ h₁ s j).2 hj)))
    · exact Or.inr (comb hτ (convex_Ici _) (mem_Ici.2 ((hgap J₀ h₀ s j).1 hj))
        (mem_Ici.2 ((hgap J₁ h₁ s j).1 hj)))
  · exact ⟨comb hτ (convex_Iic _) (mem_Iic.2 (hwin J₀ h₀ s).1) (mem_Iic.2 (hwin J₁ h₁ s).1),
      comb hτ (convex_Ici _) (mem_Ici.2 (hwin J₀ h₀ s).2) (mem_Ici.2 (hwin J₁ h₁ s).2)⟩

/-- **The axis stays in the box**: a point of it over the moving span of the last two directions,
when the axis is within the other spans at the start and, over the window of the end, within those
at the end. -/
theorem IsStraightFrame.axisPoint_mem_inIntervals {i : ℕ} {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) {a₀ : ι}
    (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    {τ Y : ℝ} {s : ExtSimplex l}
    (hbase₀ : ∀ r : Fin (k + n), (r : ℕ) + 1 < k + n →
      F.axisPoint ax τ Y s.1 r.castSucc ∈
        Ioo ((J₀ r.castSucc).a 0 s) ((J₀ r.castSucc).b (Fin.last _) s))
    (hbase₁ : F.profileAt τ Y s.1 ∈
        Ioo ((J₁ (Fin.last (k + n))).a 0 s) ((J₁ (Fin.last (k + n))).b (Fin.last _) s) →
      ∀ r : Fin (k + n), (r : ℕ) + 1 < k + n → F.axisPoint ax τ Y s.1 r.castSucc ∈
        Ioo ((J₁ r.castSucc).a 0 s) ((J₁ r.castSucc).b (Fin.last _) s))
    (hY : Y ∈ spanFold (lastTwoIntervals (inIntervals p J₀ J₁ w))
      (fun z ↦ F.profileAt τ z.1 z.2.1) s) :
    (F.axisPoint ax τ Y s.1, s) ∈ boxFamily (inIntervals p J₀ J₁ w) := by
  intro a
  induction a using Fin.lastCases with
  | last =>
    have hv : F.axisPoint ax τ Y s.1 (Fin.last (k + n)) = F.profileAt τ Y s.1 := by
      simp [StraightFrame.axisPoint]
    show _ < F.axisPoint ax τ Y s.1 (Fin.last (k + n)) ∧
      F.axisPoint ax τ Y s.1 (Fin.last (k + n)) < _
    rw [hv]
    exact hY 1
  | cast r =>
    by_cases hr : (r : ℕ) + 1 = k + n
    · obtain rfl : r = ax := Fin.ext (by omega)
      have e : axisDir k n = r.castSucc := Fin.ext (by simp [axisDir]; omega)
      have h0 : (inIntervals p J₀ J₁ w (axisDir k n)).a 0 s < Y ∧
          Y < (inIntervals p J₀ J₁ w (axisDir k n)).b (Fin.last _) s := hY 0
      have hz := (h.lift_axis_pos hax hn hR τ s).ne'
      have hv : F.axisPoint r τ Y s.1 r.castSucc = Y := by
        simp [StraightFrame.axisPoint, hz]
      show _ < F.axisPoint r τ Y s.1 r.castSucc ∧ F.axisPoint r τ Y s.1 r.castSucc < _
      rw [hv, ← e]
      exact h0
    · have hr' : (r : ℕ) + 1 < k + n := by
        have : (r : ℕ) < k + n := r.isLt
        omega
      have b₀ := hbase₀ r hr'
      rcases inTime_eq_zero_or_last p (Fin.castSucc_lt_last r).ne (vertexRamp w s.1) with e | e
      · have ea : ∀ j, (inIntervals p J₀ J₁ w r.castSucc).a j s = (J₀ r.castSucc).a j s ∧
            (inIntervals p J₀ J₁ w r.castSucc).b j s = (J₀ r.castSucc).b j s := fun j ↦ by
          simp [inIntervals, blendIntervals, e]
        exact ⟨(ea 0).1.trans_lt b₀.1, b₀.2.trans_eq (ea _).2.symm⟩
      · have hlast : F.profileAt τ Y s.1 ∈
            Ioo ((J₁ (Fin.last (k + n))).a 0 s) ((J₁ (Fin.last (k + n))).b (Fin.last _) s) := by
          obtain ⟨l₁, l₂⟩ : (inIntervals p J₀ J₁ w (Fin.last (k + n))).a 0 s <
              F.profileAt τ Y s.1 ∧ F.profileAt τ Y s.1 <
              (inIntervals p J₀ J₁ w (Fin.last (k + n))).b (Fin.last _) s := hY 1
          simpa [inIntervals, blendIntervals, e] using And.intro l₁ l₂
        obtain ⟨θ, hθ, e'⟩ :=
          inIntervals_apply (p := p) (J₀ := J₀) (J₁ := J₁) (w := w) r.castSucc s
        have b₁ := hbase₁ hlast r hr'
        exact ⟨(e' 0).1.trans_lt (convex_Iio _ (mem_Iio.2 b₀.1) (mem_Iio.2 b₁.1)
            (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 _)),
          lt_of_lt_of_eq (convex_Ioi _ (mem_Ioi.2 b₀.2) (mem_Ioi.2 b₁.2)
            (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 _)) (e' _).2.symm⟩

end TangleGeneral.Higher
