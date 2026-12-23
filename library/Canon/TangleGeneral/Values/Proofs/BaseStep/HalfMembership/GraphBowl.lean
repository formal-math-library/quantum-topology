import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.BowlMember
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.Paths

/-!
# Bowls over graphs

The graph of heights in the plane, with a large gain, is a bowl.  Over the windows of the plane in
front of standard ones it is clear where the graph is clear, as long as the spans of the second
direction do not rise high above the graph.

## Main definitions

* `TangleGeneral.Values.graphBowl`: the bowl of a graph.
* `TangleGeneral.Values.gridWindows`: the plane windows behind standard ones.

## Main results

* `TangleGeneral.Values.isClearAt_graphBowl`: clear graphs give clear bowls.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- Earlier windows selected by a face of the plane lie off the open unit interval around zero. -/
theorem selectedIntervals_off {l : ℕ} {K K' : Fin 2 → SimplexCategory}
    (D : ∀ r, IntSimplex (K r).len l) (θ : K' ⟶ K) :
    ∀ (j : ℕ) (i : Fin (j + 2)), (i : ℕ) < j → ∀ y s,
      (selectedIntervals D j θ i).b y s ≤ -1 ∨ 1 ≤ (selectedIntervals D j θ i).a y s
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | j + 1, i, h, y, s => by
    induction i using Fin.cases with
    | zero =>
      change 4 * ((_ : Fin 2) : ℕ) - 1 ≤ (-1 : ℝ) ∨ (1 : ℝ) ≤ 4 * ((_ : Fin 2) : ℕ) - 3
      have key : ∀ x : Fin 2, 4 * ((x : ℕ) : ℝ) - 1 ≤ -1 ∨ 1 ≤ 4 * ((x : ℕ) : ℝ) - 3 := fun x ↦ by
        rcases (by omega : (x : ℕ) = 0 ∨ (x : ℕ) = 1) with e | e <;> rw [e] <;> norm_num
      exact key (((planeIndex (j + 1)).map θ 0).toOrderHom y)
    | succ i => exact selectedIntervals_off D θ j i (by simpa using h) y s

/-- Grids of windows with the same values at two vertices have them in every direction. -/
theorem gridIntervals_vertex {l l' : ℕ} {K : Fin 2 → SimplexCategory}
    {D : ∀ r, IntSimplex (K r).len l} {D₀ : ∀ r, IntSimplex (K r).len l'} {v : Fin (l + 1)}
    {w : Fin (l' + 1)}
    (h : ∀ r x, (D r).a x (ExtSimplex.vertex v) = (D₀ r).a x (ExtSimplex.vertex w) ∧
      (D r).b x (ExtSimplex.vertex v) = (D₀ r).b x (ExtSimplex.vertex w)) :
    ∀ (j : ℕ) (i : Fin (j + 2)) x,
      (gridIntervals D j i).a x (ExtSimplex.vertex v) =
          (gridIntervals D₀ j i).a x (ExtSimplex.vertex w) ∧
        (gridIntervals D j i).b x (ExtSimplex.vertex v) =
          (gridIntervals D₀ j i).b x (ExtSimplex.vertex w)
  | 0, i, x => h i x
  | j + 1, i, x => by
    induction i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact gridIntervals_vertex h j i x

variable {c m l : ℕ} {K K' : Fin 2 → SimplexCategory}

/-- **The bowl of a graph**: the height less the time, with a large gain. -/
def graphBowl (F : ℝ × (Fin (l + 1) → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) : Bowl l where
  profile q := F (q.1.1, q.2) - q.1.2
  gain _ := 100000
  contDiff_profile :=
    (hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)
  contDiff_gain := contDiff_const
  gain_pos _ := by norm_num

variable {F : ℝ × (Fin (l + 1) → ℝ) → ℝ} {hF : ContDiff ℝ ∞ F}

/-- The slopes of a graph's bowl: that of the heights, and minus one. -/
theorem slope_graphBowl (p : ℝ × ℝ) (s : Fin (l + 1) → ℝ) :
    (graphBowl F hF).slope (1, 0) p s = ((graphPath F hF).velocity (p.1, s)).2 ∧
      (graphBowl F hF).slope (0, 1) p s = -1 := by
  have hd : HasFDerivAt F (fderiv ℝ F (p.1, s)) (p.1, s) :=
    (hF.differentiable (by simp) _).hasFDerivAt
  have hv : (graphPath F hF).velocity (p.1, s) = (1, fderiv ℝ F (p.1, s) (1, 0)) :=
    velocity_graphPath (HasFDerivAt.comp_hasDerivAt (l := F) (f := fun x ↦ (x, s)) p.1 hd
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ s)))
  have hp : HasFDerivAt (graphBowl F hF).profile _ (p, s) :=
    (HasFDerivAt.comp (g := F) (p, s) hd
      (f := fun q : (ℝ × ℝ) × (Fin (l + 1) → ℝ) ↦ (q.1.1, q.2))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt.prodMk
        hasFDerivAt_snd)).sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt
  rw [Bowl.slope, Bowl.slope, hp.fderiv, hv]
  constructor
  · simp
  · simp [Prod.mk_zero_zero]

/-- The plane windows behind standard ones. -/
abbrev gridWindows (c : ℕ) : (n : ℕ) → (D : ∀ r, IntSimplex (K r).len l) → CubeWindows c n K l
  | 0, D => gridIntervals D c
  | n + 1, D => gridIntervals D (c + 1 + n)

/-- The windows of a face in the two directions of the plane are those given there. -/
theorem gridWindows_face_plane (D : ∀ r, IntSimplex (K r).len l) (θ : K' ⟶ K)
    (i : Fin (c + 1 + (m + 1))) (r : Fin 2) (h : (i : ℕ) = c + m + r) :
    ((((gridWindows c m D).face θ) i).a 0 = (D r).a ((θ r).toOrderHom 0) ∧
      (((gridWindows c m D).face θ) i).b (Fin.last _) = (D r).b ((θ r).toOrderHom (Fin.last _))) ∧
      ∀ y, ∃ x, (((gridWindows c m D).face θ) i).a y = (D r).a ((θ r).toOrderHom x) ∧
        (((gridWindows c m D).face θ) i).b y = (D r).b ((θ r).toOrderHom x) := by
  cases m with
  | zero => exact selectedIntervals_plane D θ c i r (by simpa using h)
  | succ m => exact selectedIntervals_plane D θ (c + 1 + m) i r (by omega)

/-- The windows of a face before the plane lie off the open unit interval around zero. -/
theorem gridWindows_face_off (D : ∀ r, IntSimplex (K r).len l) (θ : K' ⟶ K)
    (i : Fin (c + 1 + (m + 1))) (h : (i : ℕ) < c + m) (y) (s) :
    (((gridWindows c m D).face θ) i).b y s ≤ -1 ∨ 1 ≤ (((gridWindows c m D).face θ) i).a y s := by
  cases m with
  | zero => exact selectedIntervals_off D θ c i h y s
  | succ m => exact selectedIntervals_off D θ (c + 1 + m) i (by omega) y s

/-- Grids of windows with the same values at two vertices in the plane have them everywhere. -/
theorem gridWindows_vertex {l' : ℕ} {D : ∀ r, IntSimplex (K r).len l}
    {D₀ : ∀ r, IntSimplex (K r).len l'} {v : Fin (l + 1)} {w : Fin (l' + 1)}
    (h : ∀ r x, (D r).a x (ExtSimplex.vertex v) = (D₀ r).a x (ExtSimplex.vertex w) ∧
      (D r).b x (ExtSimplex.vertex v) = (D₀ r).b x (ExtSimplex.vertex w))
    (i : Fin (c + 1 + (m + 1))) (x) :
    (gridWindows c m D i).a x (ExtSimplex.vertex v) =
        (gridWindows c m D₀ i).a x (ExtSimplex.vertex w) ∧
      (gridWindows c m D i).b x (ExtSimplex.vertex v) =
        (gridWindows c m D₀ i).b x (ExtSimplex.vertex w) := by
  cases m with
  | zero => exact gridIntervals_vertex h c i x
  | succ m => exact gridIntervals_vertex h (c + 1 + m) i x

/-- The spans of the plane at a face. -/
theorem inSpan_gridWindows {D : ∀ r, IntSimplex (K r).len l} {θ : K' ⟶ K} {p : ℝ × ℝ}
    {s : ExtSimplex l} :
    Bowl.InSpan (c := c) (m := m) ((gridWindows c m D).face θ) p s ↔
      (((D 0).a ((θ 0).toOrderHom 0) s < p.1 ∧
        p.1 < (D 0).b ((θ 0).toOrderHom (Fin.last _)) s) ∧
      (D 1).a ((θ 1).toOrderHom 0) s < p.2 ∧
        p.2 < (D 1).b ((θ 1).toOrderHom (Fin.last _)) s) := by
  obtain ⟨⟨a₀, b₀⟩, -⟩ := gridWindows_face_plane (c := c) (m := m) D θ (spaceAxis c m) 0
    (by simp [sphereAxis])
  obtain ⟨⟨a₁, b₁⟩, -⟩ := gridWindows_face_plane (c := c) (m := m) D θ (timeAxis c m) 1
    (by simp [sphereAxis]; omega)
  exact Iff.of_eq (by rw [Bowl.InSpan, a₀, b₀, a₁, b₁])

/-- **A clear graph gives a clear bowl** when the span in time is not far above it. -/
theorem isClearAt_graphBowl {D : ∀ r, IntSimplex (K r).len l} {θ : K' ⟶ K}
    (h : (graphPath F hF).IsClear D θ)
    (hlow : ∀ τ (s : ExtSimplex l), (D 0).a 0 s < τ → τ < (D 0).b (Fin.last _) s →
      (D 1).b (Fin.last _) s < F (τ, s.1) + 56250) :
    (graphBowl F hF).IsClearAt (gridWindows c m D) θ where
  fixed i hi t s := fun ⟨h₁, h₂⟩ ↦
    (gridWindows_face_off D θ i (by omega) t s).elim (fun e ↦ by linarith) fun e ↦ by linarith
  outer k t s :=
    (gridWindows_face_off D θ (bowlAxis c m k) (by simp [sphereAxis]) t s).imp
      (fun e ↦ e.trans (by norm_num)) fun e ↦ (by norm_num : (3 / 4 : ℝ) ≤ 1).trans e
  small p s hp := by
    obtain ⟨⟨h₁, h₂⟩, -, h₄⟩ := inSpan_gridWindows.1 hp
    have := hlow p.1 s (((D 0).a_mono 0 _ (Fin.zero_le _) s).trans_lt h₁)
      (h₂.trans_le ((D 0).b_mono _ _ (Fin.le_last _) s))
    have := h₄.trans_le ((D 1).b_mono _ _ (Fin.le_last _) s)
    change -(F (p.1, s.1) - p.2) < 9 / 16 * 100000
    linarith
  avoid p s hp x hx₁ hx₂ e := by
    obtain ⟨h₁, h₂⟩ := inSpan_gridWindows.1 hp
    obtain ⟨-, hx⟩ := gridWindows_face_plane (c := c) (m := m) D θ (spaceAxis c m) 0
      (by simp [sphereAxis])
    obtain ⟨y, ha, hb⟩ := hx x
    rw [ha] at hx₁
    rw [hb] at hx₂
    have e' : F (p.1, s.1) = p.2 := sub_eq_zero.1 e
    exact absurd (h.avoid p.1 s h₁ (by rw [graphPath_point, e']; exact h₂) y hx₁) (not_lt.2 hx₂)
  transverse p s hp x hx₁ hx₂ e := by
    obtain ⟨h₁, -⟩ := inSpan_gridWindows.1 hp
    obtain ⟨-, hx⟩ := gridWindows_face_plane (c := c) (m := m) D θ (timeAxis c m) 1
      (by simp [sphereAxis]; omega)
    obtain ⟨y, ha, hb⟩ := hx x
    rw [ha] at hx₁
    rw [hb] at hx₂
    have e' : F (p.1, s.1) = p.2 := sub_eq_zero.1 e
    rw [(slope_graphBowl p s.1).1]
    exact h.transverse p.1 s h₁ y (by rwa [graphPath_point, e']) (by rwa [graphPath_point, e'])
  southern p s _ _ _ := (slope_graphBowl p s.1).2.trans_lt (by norm_num)

end TangleGeneral.Values

end
