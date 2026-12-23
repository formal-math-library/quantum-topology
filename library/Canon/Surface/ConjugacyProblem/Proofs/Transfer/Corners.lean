/-
Distances between crossings of walls from single steps.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Setting
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Descent

/-!
# Distances between crossings

A crossing is an ordered pair of walls of different circles which meet.  If a distance of crossings
grows by at most `b` when the pair is swapped and when the first wall moves by less than a turn
along the line of the second, then, as the walls are chained by meetings and lines are met every
half turn, any two crossings are at most a fixed multiple of `b` apart.  Translating, the distance
of a crossing from its translate grows at most linearly in the length of the translation.

## Main results

* `NormalSurfaces.Conjugacy.exists_corner_bound`: the bound.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Canon
open scoped Manifold
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X]
  [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X}
  {n : ℕ} {N : Necklace X n} {hp : IsCoveringMap p}

variable (N hp) in
/-- A distance of pairs of walls which single moves of crossings change by at most `b`. -/
private def IsStepDist
    (D : (N.family hp).Wall × (N.family hp).Wall → (N.family hp).Wall × (N.family hp).Wall → ℕ)
    (b : ℕ) : Prop :=
  (∀ c c' c'', D c c'' ≤ D c c' + D c' c'') ∧ (∀ c, D c c = 0) ∧
    (∀ U V : (N.family hp).Wall, U.1.1 ≠ V.1.1 → (U.1.2 ∩ V.1.2).Nonempty →
      D (U, V) (V, U) ≤ b) ∧
    ∀ (V U U' : (N.family hp).Wall) (L : ℝ → E) (u u' : ℝ), Continuous L →
      (∀ s, p (L s) = N.band V.1.1 (s, 0)) → range L = V.1.2 → U.1.1 ≠ V.1.1 →
      U'.1.1 ≠ V.1.1 → L u ∈ U.1.2 → L u' ∈ U'.1.2 → |u' - u| < 1 →
      D (U, V) (U', V) ≤ b

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Two crossings on one line are at most the number of half turns between them apart. -/
private theorem exists_reach_line {V : (N.family hp).Wall} {L : ℝ → E} (hL : Continuous L)
    (hLp : ∀ s, p (L s) = N.band V.1.1 (s, 0)) (hr : range L = V.1.2)
    {U : (N.family hp).Wall} (hU : U.1.1 ≠ V.1.1) {u : ℝ} (hu : L u ∈ U.1.2) (k : ℕ) :
    ∀ (U' : (N.family hp).Wall) (u' : ℝ), U'.1.1 ≠ V.1.1 → L u' ∈ U'.1.2 →
      2 * |u' - u| < k + 2 → ∀ D b, IsStepDist N hp D b → D (U, V) (U', V) ≤ (k + 1) * b := by
  induction k with
  | zero =>
    intro U' u' hU' hu' hlt D b hD
    rw [Nat.cast_zero, zero_add] at hlt
    rw [zero_add, one_mul]
    exact hD.2.2.2 V U U' L u u' hL hLp hr hU hU' hu hu' (by linarith)
  | succ k ih =>
    intro U' u' hU' hu' hlt D b hD
    push_cast at hlt
    have htri := hD.1
    have hstep := hD.2.2.2
    by_cases h1 : |u' - u| < 1
    · exact (hstep V U U' L u u' hL hLp hr hU hU' hu hu' h1).trans
        (Nat.le_mul_of_pos_left b (Nat.succ_pos _))
    obtain ⟨c, -, j, hj⟩ := Necklace.index_of_line_mem hLp hU' hu'
    -- a crossing half a turn nearer
    obtain ⟨w, hw, hwu, c', j', hj'⟩ : ∃ w, |w - u'| = 1 / 2 ∧ |w - u| = |u' - u| - 1 / 2 ∧
        ∃ (c' : Bool) (j' : ℤ), w = (bif c' then (1 : ℝ) / 2 else 0) + j' := by
      rcases le_total u u' with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 h)] at h1 ⊢
        refine ⟨u' - 1 / 2, by norm_num, ?_, !c, if c then j else j - 1, ?_⟩
        · rw [abs_of_nonneg (by linarith)]
          ring
        · cases c <;> simp [hj]
          ring
      · rw [abs_of_nonpos (sub_nonpos.2 h)] at h1 ⊢
        refine ⟨u' + 1 / 2, by norm_num, ?_, !c, if c then j + 1 else j, ?_⟩
        · rw [abs_of_nonpos (by linarith)]
          ring
        · cases c <;> simp [hj] <;> ring
    obtain ⟨U₁, hU₁, hu₁⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := L w)
      (i := bif c' then V.1.1 + 1 else V.1.1 - 1)
      (show p (L w) ∈ N.core _ by rw [hj']; exact Necklace.line_proj_mem_nbr hLp c' j')
    have hne : U₁.1.1 ≠ V.1.1 := hU₁ ▸ N.nbr_ne V.1.1 c'
    refine (htri _ (U₁, V) _).trans ((Nat.add_le_add
      (ih U₁ w hne hu₁ (by rw [hwu]; linarith) D b hD)
      (hstep V U₁ U' L w u' hL hLp hr hne hU' hu₁ hu'
        (by rw [abs_sub_comm, hw]; norm_num))).trans (Nat.le_of_eq ?_))
    ring

/-- Any two crossings are at most some multiple of the step apart. -/
private theorem exists_reach [NeZero n] (hn : 5 ≤ n) {U V U' V' : (N.family hp).Wall}
    (hU : U.1.1 ≠ V.1.1) (hUV : (U.1.2 ∩ V.1.2).Nonempty) (hU' : U'.1.1 ≠ V'.1.1)
    (hUV' : (U'.1.2 ∩ V'.1.2).Nonempty) :
    ∃ r, ∀ D b, IsStepDist N hp D b → D (U, V) (U', V') ≤ r * b := by
  have hline : ∀ {U U' V : (N.family hp).Wall}, U.1.1 ≠ V.1.1 → (U.1.2 ∩ V.1.2).Nonempty →
      U'.1.1 ≠ V.1.1 → (U'.1.2 ∩ V.1.2).Nonempty →
      ∃ r, ∀ D b, IsStepDist N hp D b → D (U, V) (U', V) ≤ r * b := by
    intro U U' V hU hUV hU' hUV'
    obtain ⟨L, hL, hLp, hr⟩ := exists_line V
    obtain ⟨y, hyU, hyV⟩ := hUV
    obtain ⟨y', hyU', hyV'⟩ := hUV'
    obtain ⟨u, rfl⟩ := hr.symm ▸ hyV
    obtain ⟨u', rfl⟩ := hr.symm ▸ hyV'
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * |u' - u|)
    exact ⟨k + 1, exists_reach_line hL hLp hr hU hyU k U' u' hU' hyU' (by linarith)⟩
  induction reflTransGen_meet hn V V' using Relation.ReflTransGen.head_induction_on
    generalizing U with
  | refl => exact hline hU hUV hU' hUV'
  | @head A B hAB _ ih =>
    rcases eq_or_ne A.1.1 B.1.1 with e | e
    · obtain rfl : A = B :=
        TwoSidedFamily.Wall.eq_of_mem e hAB.choose_spec.1 hAB.choose_spec.2
      exact ih hU hUV
    have hBA : (B.1.2 ∩ A.1.2).Nonempty := by rwa [inter_comm]
    obtain ⟨r, hr⟩ := hline hU hUV e.symm hBA
    obtain ⟨r', hr'⟩ := ih e hAB
    refine ⟨r + 1 + r', fun D b hD => ?_⟩
    rw [add_mul, add_mul, one_mul]
    exact (hD.1 _ (A, B) _).trans (Nat.add_le_add ((hD.1 _ (B, A) _).trans
      (Nat.add_le_add (hr D b hD) (hD.2.2.1 B A e.symm hBA))) (hr' D b hD))

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Translated crossings have the translated distance. -/
private theorem IsStepDist.comp_smul
    {D : (N.family hp).Wall × (N.family hp).Wall → (N.family hp).Wall × (N.family hp).Wall → ℕ}
    {b : ℕ} (hD : IsStepDist N hp D b) (g : Canon.deckTransformations p) :
    IsStepDist N hp (fun c c' => D (g • c.1, g • c.2) (g • c'.1, g • c'.2)) b := by
  obtain ⟨htri, hrefl, hswap, hstep⟩ := hD
  refine ⟨fun c c' c'' => htri _ _ _, fun c => hrefl _, fun U V hU ⟨y, hyU, hyV⟩ =>
    hswap _ _ hU ⟨g • y, smul_mem_moveWall g hyU, smul_mem_moveWall g hyV⟩,
    fun V U U' L u u' hL hLp hr hU hU' hu hu' hlt =>
      hstep (g • V) (g • U) (g • U') (fun s => g • L s) u u' (g.1.continuous.comp hL)
        (fun s => (g.2 _).trans (hLp s)) ?_ hU hU' (smul_mem_moveWall g hu)
        (smul_mem_moveWall g hu') hlt⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨s, rfl⟩
    exact smul_mem_moveWall g (hr ▸ mem_range_self s)
  · obtain ⟨s, hs⟩ := hr.symm ▸ (smul_mem_moveWall_iff (F := N.family hp) g).1
      (show g • (g⁻¹ • y) ∈ _ by rwa [smul_inv_smul])
    exact ⟨s, show g • L s = y by rw [hs, smul_inv_smul]⟩

/-- **Corners.**  There is a crossing whose distance from its translates grows at most linearly in
their lengths, for every distance which single moves change little. -/
theorem exists_corner_bound [NeZero n] (hn : 5 ≤ n) (hps : Surjective p)
    (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p) :
    ∃ (A₀ B₀ : (N.family hp).Wall) (R : ℕ), A₀.1.1 ≠ B₀.1.1 ∧ (A₀.1.2 ∩ B₀.1.2).Nonempty ∧
      ∀ (g : Canon.deckTransformations p) (l : ℕ), HasLengthLE (ψ.symm g) l →
      ∀ (D : (N.family hp).Wall × (N.family hp).Wall → (N.family hp).Wall × (N.family hp).Wall → ℕ)
        (b : ℕ), (∀ c c' c'', D c c'' ≤ D c c' + D c' c'') → (∀ c, D c c = 0) →
        (∀ U V : (N.family hp).Wall, U.1.1 ≠ V.1.1 → (U.1.2 ∩ V.1.2).Nonempty →
          D (U, V) (V, U) ≤ b) →
        (∀ (V U U' : (N.family hp).Wall) (L : ℝ → E) (u u' : ℝ), Continuous L →
          (∀ s, p (L s) = N.band V.1.1 (s, 0)) → range L = V.1.2 → U.1.1 ≠ V.1.1 →
          U'.1.1 ≠ V.1.1 → L u ∈ U.1.2 → L u' ∈ U'.1.2 → |u' - u| < 1 →
          D (U, V) (U', V) ≤ b) →
        D (A₀, B₀) (g • A₀, g • B₀) ≤ l * R * b := by
  obtain ⟨y, hy⟩ := hps (N.band 0 (0, 0))
  obtain ⟨B, hB, hyB⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := y) (i := 0)
    (show p y ∈ N.core 0 from ⟨0, hy.symm⟩)
  obtain ⟨A, hA, hyA⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := y) (i := 0 - 1)
    (show p y ∈ N.core (0 - 1) from ⟨1 / 2, (N.band_zero 0).symm.trans hy.symm⟩)
  have hne : A.1.1 ≠ B.1.1 := by
    rw [hA, hB]
    exact N.nbr_ne 0 false
  let mk : List ((Fin 2 × Fin 2) × Bool) → Canon.deckTransformations p := fun w =>
    ψ (PresentedGroup.mk {Canon.SurfaceWord.orientableWord 2} (FreeGroup.mk w))
  choose r hr using fun a : (Fin 2 × Fin 2) × Bool =>
    exists_reach hn hne ⟨y, hyA, hyB⟩ (U' := mk [a] • A) (V' := mk [a] • B) hne
      ⟨mk [a] • y, smul_mem_moveWall _ hyA, smul_mem_moveWall _ hyB⟩
  refine ⟨A, B, Finset.univ.sup r, hne, ⟨y, hyA, hyB⟩, fun g l hg D b h1 h2 h3 h4 => ?_⟩
  obtain ⟨w, hwl, hw⟩ := hg
  suffices ∀ (w : List ((Fin 2 × Fin 2) × Bool)) D, IsStepDist N hp D b →
      D (A, B) (mk w • A, mk w • B) ≤ w.length * Finset.univ.sup r * b by
    have := this w D ⟨h1, h2, h3, h4⟩
    rw [show mk w = g from (congrArg ψ hw).trans (ψ.apply_symm_apply g)] at this
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hwl))
  intro w
  induction w with
  | nil =>
    intro D hD
    rw [show mk [] = 1 by simp [mk, ← FreeGroup.one_eq_mk], one_smul, one_smul, hD.2.1]
    exact Nat.zero_le _
  | cons a w ih =>
    intro D hD
    rw [show mk (a :: w) = mk [a] * mk w by simp [mk, ← map_mul, FreeGroup.mul_mk],
      mul_smul, mul_smul, List.length_cons, add_one_mul, add_mul, add_comm]
    refine (hD.1 _ (mk [a] • A, mk [a] • B) _).trans (Nat.add_le_add ?_ (ih _ (hD.comp_smul _)))
    exact (hr a D b hD).trans (Nat.mul_le_mul_right b (Finset.le_sup (Finset.mem_univ a)))

end NormalSurfaces.Conjugacy

end
