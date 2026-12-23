import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.CubicFold
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomPlaced

/-!
# Straight moves over zoomed walls out

Between the walls, a straight move of descending profiles has the condition of walls at all times
when it has it at both ends and the critical values there lie in one gap of the intervals of the
last time: on the way the profiles are combinations.  So over zoomed walls out with the numbers
asked for, whose members are walled, standard cubics at both ends only need scales within the
width.

## Main definitions

* `TangleGeneral.Higher.InTargets.widen`: the same zooms and intervals with a larger width.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.isWalledFold_of_ends`: **the condition from both ends.**
* `TangleGeneral.Higher.InTargets.exists_isWalled_zoomedOut`: the members are walled.
* `TangleGeneral.Higher.InTargets.isWalledFold_zoomedOut_cubics`: **standard cubics at the ends.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open CobordismLow.Sites (pairProfile pairProfile_zero_critical)
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {ι : Type} [Fintype ι] {a₀ : ι}

/-- **The condition of walls from both ends**, for descending profiles whose critical values at
the ends are in a gap of the intervals of the last time. -/
theorem IsStraightFrame.isWalledFold_of_ends {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
    (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)
    {side : ∀ a, Fin (K a + 1) → Bool} {lo hi : ∀ a, Fin (K a + 1) → ℝ} {s : ExtSimplex l}
    (h₀ : IsWalledFold side ((h.saddlePath hax hn hR hRc).member (s, 0) lo hi))
    (h₁ : IsWalledFold side ((h.saddlePath hax hn hR hRc).member (s, 1) lo hi))
    (hdesc : ∃ Y, deriv (fun X ↦ F.profile (X, s.1)) Y < 0) {g₁ g₂ : ℝ}
    (hv : ∀ Y, deriv (fun X ↦ F.profile (X, s.1)) Y = 0 → F.profile (Y, s.1) ∈ Ioo g₁ g₂)
    (hv' : ∀ Y, deriv (fun X ↦ F.model (X, s.1)) Y = 0 → F.model (Y, s.1) ∈ Ioo g₁ g₂)
    (hgap : ∀ j, (side (Fin.last (k + n)) j = true → g₂ ≤ lo (Fin.last (k + n)) j) ∧
      (side (Fin.last (k + n)) j = false → hi (Fin.last (k + n)) j ≤ g₁))
    (τ : I) : IsWalledFold side ((h.saddlePath hax hn hR hRc).member (s, τ) lo hi) := by
  obtain ⟨x₀, hμ, hν, hsign⟩ := h.inflected s.1
  obtain ⟨Y₀, hY₀⟩ := hdesc
  have hc : deriv (fun X ↦ F.profile (X, s.1)) x₀ ≤ 0 := (hμ.deriv_le Y₀).trans hY₀.le
  set t := pieceClock 2 (τ : ℝ)
  have ht : t ∈ Icc (0 : ℝ) 1 := pieceClock_mem 2 _
  have comb : ∀ {S : Set ℝ} {a b : ℝ}, Convex ℝ S → a ∈ S → b ∈ S → (1 - t) * a + t * b ∈ S :=
    fun hS ha hb ↦ hS ha hb (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have e₀ : ∀ X, ((h.saddlePath hax hn hR hRc).member (s, 0) lo hi).profile X =
      F.profile (X, s.1) := fun X ↦ by
    simp [SaddlePath.member, IsStraightFrame.saddlePath, StraightFrame.profileAt, pieceClock_zero]
  have e₁ : ∀ X, ((h.saddlePath hax hn hR hRc).member (s, 1) lo hi).profile X =
      F.model (X, s.1) := fun X ↦ by
    simp [SaddlePath.member, IsStraightFrame.saddlePath, StraightFrame.profileAt, pieceClock_one]
  refine ⟨fun r hr j X ↦ ⟨fun hs hX ↦ ?_, fun hs hX ↦ ?_⟩, fun X hX j ↦ ?_⟩
  · have a := (h₀.first r hr j X).1 hs hX
    have b := (h₁.first r hr j X).1 hs hX
    rw [e₀] at a
    rw [e₁] at b
    exact comb (convex_Ici _) (mem_Ici.2 a) (mem_Ici.2 b)
  · have a := (h₀.first r hr j X).2 hs hX
    have b := (h₁.first r hr j X).2 hs hX
    rw [e₀] at a
    rw [e₁] at b
    exact comb (convex_Iic _) (mem_Iic.2 a) (mem_Iic.2 b)
  · have hm := hμ.blend_critical_mem hν hc (hsign.1 hc) hv hv' ht hX
    exact ⟨fun hs ↦ hm.2.trans_le ((hgap j).1 hs), fun hs ↦ ((hgap j).2 hs).trans_lt hm.1⟩

namespace InTargets

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}} {S : SimplexData X}
  (G : InTargets S d)
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R) (g : NaturalFunction X) (ax : Fin (k + n))
  {p : Fin (n + 1)} {sgn : ℝ}
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) I)
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (e : L ⟶ L') (D : S.Data L),
    Q (S.comap e D) = (Q D).comap (simplexParameter e))
  (f : NaturalFunction X) (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)
  {L : SimplexCategoryᵒᵖ} (D : S.Data L) (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ)

/-- **A larger width**, with the same zooms and intervals, so that scales of cubics are within. -/
def widen (G : InTargets S d) (e : NaturalFunction X) : InTargets S d :=
  { G with width := NaturalFunction.map₂ max continuous_max G.width e }

/-- **Over zoomed walls out the members are walled** at all times, over the window. -/
theorem exists_isWalled_zoomedOut (t : ExtSimplex L.unop.len) (τ : I) :
    ∃ B, IsWalled p (fun r ↦ sideOf (c r) (T.intervals D r)) B ((Q D).member (t, τ)
      (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
      fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t) := by
  obtain ⟨hM, hN, hM₀, hN₀⟩ := G.numbers_nonneg T g ax Q hQ hQc hQn f hn hp hax D
  obtain ⟨N₁, hfar, hb, -⟩ := G.number_spec T g ax Q hQ hQc hQn f hn hp hax D t
  obtain ⟨hW, hlo, hhi, -⟩ := G.window_holds T g ax hax D t
  have hz := zoomIntervals_eq (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
    (Fin.last (k + n))
  obtain ⟨B, hB, -, -⟩ := hfar.isWalled_zoom_outPlaces (c := c) (J := T.intervals D) hN hM hN₀ hM₀
    (G.smooth_shift D) (G.smooth_size D) (G.pos D) (hQ D) hb hW
    ⟨hlo.1.trans_eq (hz 0 t).1, (hz _ t).2.symm.trans_le hhi.1⟩ τ
  exact ⟨B, hB⟩

variable {R' : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} (h : IsStraightFrame R' F)
  (hR : ∀ (s : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R' s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  (hRc : ∀ a b, Continuous fun s : ExtSimplex L.unop.len ↦ R' s.1 a₀ a b)
  (hQD : Q D = h.saddlePath hax hn hR hRc)
include hQD

/-- **Standard cubics at both ends** have the condition at all times, when their scales are within
the width and the zoomed intervals of the last time leave a gap beyond one. -/
theorem isWalledFold_zoomedOut_cubics (t : ExtSimplex L.unop.len) {a e : ℝ} (ha : 0 < a)
    (he : 0 < e)
    (hwidth : 4 * a ≤ G.width.value (S.toSimplex D) t ∧ 4 * e ≤ G.width.value (S.toSimplex D) t)
    (hprofile : ∀ Y, F.profile (Y, t.1) = pairProfile 0 (Y / a))
    (hmodel : ∀ Y, F.model (Y, t.1) = pairProfile 0 (Y / e))
    (hg : (G.foldReach T).value (S.toSimplex D) t ≤ g.value (S.toSimplex D) t)
    (hgap : ∃ g₁ g₂ : ℝ,
      let Z := zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + n))
      (g₁ < -1 ∧ 1 < g₂) ∧ (Z.a 0 t ≤ g₁ ∧ g₂ ≤ Z.b (Fin.last _) t) ∧
        ∀ j, (sideOf (c (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = true →
            g₂ ≤ Z.a j t) ∧
          (sideOf (c (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = false →
            Z.b j t ≤ g₁))
    (τ : I) : IsWalledFold (fun r ↦ sideOf (c r) (T.intervals D r)) ((Q D).member (t, τ)
      (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
      fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t) := by
  obtain ⟨g₁, g₂, hone, hwin, hlast⟩ := hgap
  obtain ⟨x₀, hμ, hν, -⟩ := h.inflected t.1
  have e₀ : ∀ Y, (Q D).profile (Y, (t, 0)) = F.profile (Y, t.1) := fun Y ↦ by
    simp [hQD, IsStraightFrame.saddlePath, StraightFrame.profileAt, pieceClock_zero]
  have e₁ : ∀ Y, (Q D).profile (Y, (t, 1)) = F.model (Y, t.1) := fun Y ↦ by
    simp [hQD, IsStraightFrame.saddlePath, StraightFrame.profileAt, pieceClock_one]
  have h₀ := G.isWalledFold_zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c 0 ha hwidth.1
    (fun Y ↦ (e₀ Y).trans (hprofile Y)) (by simpa only [e₀] using hμ) hg hone hwin hlast
  have h₁ := G.isWalledFold_zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c 1 he hwidth.2
    (fun Y ↦ (e₁ Y).trans (hmodel Y)) (by simpa only [e₁] using hν) hg hone hwin hlast
  have hcrit : ∀ {μ : ℝ → ℝ} {r : ℝ}, 0 < r → (∀ Y, μ Y = pairProfile 0 (Y / r)) →
      ∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo g₁ g₂ := by
    intro μ r hr hμr Y hY
    rw [show μ = fun X ↦ pairProfile 0 (r⁻¹ * X) from funext fun X ↦ by
      rw [hμr, div_eq_inv_mul]] at hY ⊢
    rw [deriv_comp_mul_left, smul_eq_mul, mul_eq_zero, inv_eq_zero] at hY
    dsimp only
    rcases pairProfile_zero_critical (hY.resolve_left hr.ne') with ⟨-, e'⟩ | ⟨-, e'⟩ <;>
      rw [e'] <;> constructor <;> linarith [hone.1, hone.2]
  obtain ⟨hM, hN, hM₀, hN₀⟩ := G.numbers_nonneg T g ax Q hQ hQc hQn f hn hp hax D
  have hz := zoomIntervals_eq (K := fun r ↦ (d.unop r).len) (G.smooth_shift D) (G.smooth_size D)
    (G.pos D)
  rw [hQD] at h₀ h₁ ⊢
  refine h.isWalledFold_of_ends hax hn hR hRc h₀ h₁ ?_ (hcrit ha hprofile) (hcrit he hmodel)
    (fun j ↦ ?_) τ
  · refine ⟨0, ?_⟩
    rw [show (fun X ↦ F.profile (X, t.1)) = fun X ↦ pairProfile 0 (a⁻¹ * X) from funext fun X ↦ by
      rw [hprofile, div_eq_inv_mul], deriv_comp_mul_left, smul_eq_mul]
    refine mul_neg_of_pos_of_neg (inv_pos.2 ha) ?_
    rw [(CobordismLow.Sites.hasDerivAt_pairProfile 0 _).deriv]
    norm_num
  · have elast : ∀ {N M : ExtSimplex L.unop.len → ℝ} (hN : ExtSimplex.IsSmooth N)
        (hM : ExtSimplex.IsSmooth M) (hN₀ : ∀ s, 0 ≤ N s) (hM₀ : ∀ s, 0 ≤ M s),
        outIntervals p (outPlaces p c (T.intervals D) hN hM hN₀ hM₀) (T.intervals D) (fun _ ↦ 1)
          (Fin.last (k + n)) = T.intervals D (Fin.last (k + n)) := fun _ _ _ _ ↦ by
      simp [outIntervals]
    simp only [InTargets.zoomedOut, fun U ↦ (hz U (Fin.last (k + n)) j t).1,
      fun U ↦ (hz U (Fin.last (k + n)) j t).2, elast]
    simpa only [(hz (T.intervals D) (Fin.last (k + n)) j t).1,
      (hz (T.intervals D) (Fin.last (k + n)) j t).2] using hlast j

end InTargets

end TangleGeneral.Higher

end
