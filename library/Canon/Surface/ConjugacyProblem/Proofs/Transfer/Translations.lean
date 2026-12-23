/-
Deck transformations along the lines over a necklace.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Lines

/-!
# Translations along lines

The line of a wall over a necklace is moved by a turn by a deck transformation.  A path which a
transformation moves by a period as it moves the line by whole turns is, far out in both
directions, on the sides of every other wall on which the line is.

## Main results

* `NormalSurfaces.Conjugacy.exists_translation`: the translation of a line.
* `NormalSurfaces.Conjugacy.exists_bound_side_line`: the sides far out.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold

namespace NormalSurfaces.Conjugacy

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} [T2Space F] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F} {hp : IsCoveringMap p}
  {D : (N.family hp).Wall} {L : ℝ → E} (hL : Continuous L)
  (hLp : ∀ s, p (L s) = N.band D.1.1 (s, 0))
include hL hLp

/-- A line is moved by a turn by a deck transformation. -/
theorem exists_translation : ∃ γ : deckTransformations p, ∀ s, L (s + 1) = γ • L s := by
  have hper : ∀ s, p (L (s + 1)) = p (L s) := fun s => by
    rw [hLp, hLp, (N.isAnnularBand _).periodic]
  obtain ⟨γ, hγ⟩ := exists_deckTransformation_apply_eq hp (hper 0)
  refine ⟨γ, fun s => (congrFun (hp.eq_of_comp_eq (g₁ := fun s => L (s + 1))
    (g₂ := fun s => γ • L s) (hL.comp (continuous_id.add continuous_const))
    (γ.1.continuous.comp hL) (funext fun u => ?_) 0 hγ.symm) s)⟩
  show p (L (u + 1)) = p (γ.1 (L u))
  rw [γ.2, hper]

/-- A line stays on one side of a wall until it meets it. -/
theorem side_line_eq {V : (N.family hp).Wall} (hV : V.1.1 ≠ D.1.1) {u s s' : ℝ}
    (hu : L u ∈ V.1.2) (h : s < u ∧ s' < u ∨ u < s ∧ u < s') :
    (N.family hp).configuration.side V (L s) = (N.family hp).configuration.side V (L s') := by
  have hoff : ∀ t, t ≠ u → L t ∉ V.1.2 := fun t ht hm =>
    ht (Necklace.eq_of_line_mem hLp hL hV hm hu)
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact TwoSidedFamily.side_eq_of_isPreconnected (D := V) hL isPreconnected_Iio
      (fun t ht => hoff t (ne_of_lt ht)) (mem_Iio.2 h) (mem_Iio.2 h')
  · exact TwoSidedFamily.side_eq_of_isPreconnected (D := V) hL isPreconnected_Ioi
      (fun t ht => hoff t (ne_of_gt ht)) (mem_Ioi.2 h) (mem_Ioi.2 h')

variable {c : deckTransformations p} {k : ℤ} (hc : ∀ s, c • L s = L (s + k))
include hc

omit hL hLp [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Powers shift a line by multiples. -/
theorem zpow_smul_line (j : ℤ) (s : ℝ) : c ^ j • L s = L (s + k * j) := by
  have hstep : ∀ t : ℝ, L (s + k * (t + 1)) = c • L (s + k * t) := fun t => by
    rw [hc]
    congr 1
    ring
  have h := deckTransformations_apply_add_int (f := fun t => L (s + k * t)) c hstep 0 j
  simpa using h.symm

/-- **Sides far out.**  A path which a deck transformation moves by a period as it moves a line by
`k` turns is, at whole times far out, on the side of any other wall on which the line is. -/
theorem exists_bound_side_line (hn : 5 ≤ n) (hr : range L = D.1.2) (hk : k ≠ 0)
    {V : (N.family hp).Wall} (hVD : V ≠ D) {π : ℝ → E} (hπ : ∀ t, π (t + 1) = c • π t) :
    ∃ M : ℕ, ∀ j : ℤ, M ≤ j.natAbs → (N.family hp).configuration.side V (π j) =
      (N.family hp).configuration.side V (L (k * j)) := by
  obtain ⟨y, hyV, hy⟩ : ∃ y ∈ V.1.2, ∀ j : ℤ, j ≠ 0 → c ^ j • y ∉ V.1.2 := by
    by_cases hmeet : ∃ u, L u ∈ V.1.2
    · obtain ⟨u, hu⟩ := hmeet
      have hs : V.1.1 ≠ D.1.1 := fun e => hVD
        (TwoSidedFamily.Wall.eq_of_mem e hu (hr ▸ mem_range_self u))
      refine ⟨L u, hu, fun j hj hm => ?_⟩
      rw [zpow_smul_line hc] at hm
      have h0 : ((k * j : ℤ) : ℝ) = 0 := by
        push_cast
        linarith [Necklace.eq_of_line_mem hLp hL hs hm hu]
      exact mul_ne_zero hk hj (by exact_mod_cast h0)
    · obtain ⟨y, hy⟩ := exists_mem_wall V
      refine ⟨y, hy, fun j hj hm => ?_⟩
      have hfixV : moveWall (c ^ j) V = V :=
        TwoSidedFamily.Wall.eq_of_mem rfl (smul_mem_moveWall (c ^ j) hy) hm
      have hfixD : moveWall (c ^ j) D = D := by
        refine TwoSidedFamily.Wall.eq_of_mem rfl (smul_mem_moveWall (c ^ j)
          (show L 0 ∈ D.1.2 from hr ▸ mem_range_self 0)) ?_
        rw [← hr]
        exact ⟨_, (zpow_smul_line hc j 0).symm⟩
      have hne : c ^ j ≠ 1 := fun e => by
        have h1 := zpow_smul_line hc j 0
        rw [e, one_smul] at h1
        have h2 : ((k * j : ℤ) : ℝ) = 0 := by
          push_cast
          linarith [Necklace.injective_line hp hLp hL h1]
        exact mul_ne_zero hk hj (by exact_mod_cast h2)
      exact false_of_disjoint_invariant hn hne (disjoint_left.2 fun z hzD hzV => hmeet
        (by obtain ⟨u, rfl⟩ := hr.symm ▸ hzD; exact ⟨u, hzV⟩)) hfixD hfixV
  have : NeZero n := ⟨by omega⟩
  have hδ : ∀ t : ℝ, L (k * (t + 1)) = c • L (k * t) := fun t => by
    rw [hc]
    congr 1
    ring
  obtain ⟨M, hM⟩ := TwoSidedFamily.exists_bound_side_eq (F := N.family hp) c V hyV hy hπ
    (δ := fun t => L (k * t)) hδ
  exact ⟨M, fun j hj => hM j hj⟩

end NormalSurfaces.Conjugacy

end
