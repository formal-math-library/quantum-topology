/-
Halves of walls moved by deck transformations, and walls across an axis.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.PingPong
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Crossings

/-!
# Halves of walls

The two sides of a wall, the wall left out, are its halves.  A deck transformation keeping a set
which avoids a wall, and moving the wall, carries the half away from the set into the half with
it.  A deck transformation which carries a point of one half to a point of the other keeps the
order of the halves or folds one into the other.  An equivariant path meets every wall across the
axis of its transformation, and walls across an axis for one pair of points are no translates of
one another, so they are no more than the times of a period.

## Main definitions

* `NormalSurfaces.Conjugacy.halfSet`.

## Main results

* `NormalSurfaces.Conjugacy.folds_of_avoids`, `NormalSurfaces.Conjugacy.ordered_or_folds`.
* `NormalSurfaces.Conjugacy.encard_across_le_times`: the count of the walls across an axis.
-/

noncomputable section

open Set Filter Topology Canon

namespace NormalSurfaces.Conjugacy

variable {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [T2Space X]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {F : TwoSidedFamily ι X E}

/-- The points off a wall on one of its sides. -/
def halfSet (W : F.Wall) (s : Bool) : Set E :=
  {q | q ∉ W.1.2 ∧ F.configuration.side W q = s}

/-- The two halves are disjoint. -/
theorem disjoint_halfSet (W : F.Wall) (s : Bool) : Disjoint (halfSet W (!s)) (halfSet W s) :=
  disjoint_left.2 fun _ h h' => Bool.not_ne_self s (h.2.symm.trans h'.2)

/-- A deck transformation carries halves to halves. -/
theorem smul_mem_halfSet_iff (h : deckTransformations F.proj) {W : F.Wall} {s : Bool} {x : E} :
    h • x ∈ halfSet (moveWall h W) s ↔ x ∈ halfSet W s := by
  simp only [halfSet, mem_ofPred_eq, smul_mem_moveWall_iff]
  exact and_congr_right fun hx => by rw [side_smul h hx]

/-- The translate of a half is read by the inverse. -/
theorem inv_smul_mem_halfSet_iff (h : deckTransformations F.proj) {W : F.Wall} {s : Bool}
    {x : E} : h⁻¹ • x ∈ halfSet W s ↔ x ∈ halfSet (moveWall h W) s := by
  rw [← smul_mem_halfSet_iff h (W := W), smul_inv_smul]

variable [Subsingleton ι]

/-- Beyond one of two walls, seen from the other, all lies on one side of the other. -/
theorem mem_halfSet_of_beyond {D V : F.Wall} (hne : D ≠ V) {q y e : E} {t : Bool}
    (hq : q ∈ halfSet V t) (hy : y ∈ D.1.2) (ht : F.configuration.side V y ≠ t) (he : e ∈ V.1.2) :
    q ∈ halfSet D (F.configuration.side D e) := by
  refine ⟨fun hqD => ht ?_, side_eq_side_of_ne hne hq.1 hy he (hq.2.symm ▸ ht.symm)⟩
  rw [← hq.2]
  exact F.configuration.side_eq
    (fun ⟨hne', u, h1, h2⟩ => notMem_of_ne hne' h1 h2) hne.symm hy hqD

/-- **Transformations with a fixed set.**  A transformation which keeps a set avoiding a wall and
moves the wall carries the half away from the set into the one with it, as does its inverse. -/
theorem folds_of_avoids [Finite ι] {Z : Set E} (hZ : IsPreconnected Z) {z₀ : E} (hz₀ : z₀ ∈ Z)
    (h : deckTransformations F.proj) (hh : ∀ j : ℤ, ∀ z ∈ Z, h ^ j • z ∈ Z) {W : F.Wall}
    (hoff : ∀ z ∈ Z, z ∉ W.1.2) (hne : moveWall h W ≠ W) :
    Folds h (halfSet W (!F.configuration.side W z₀))
      (halfSet W (F.configuration.side W z₀)) := by
  have key : ∀ g : deckTransformations F.proj, (∀ j : ℤ, ∀ z ∈ Z, g ^ j • z ∈ Z) →
      moveWall g W ≠ W → ∀ x ∈ halfSet W (!F.configuration.side W z₀),
        g • x ∈ halfSet W (F.configuration.side W z₀) := by
    intro g hg hgne x hx
    obtain ⟨w, hw⟩ := exists_mem_wall W
    obtain ⟨e, he⟩ := exists_mem_wall (moveWall g W)
    have hzg : ∀ z ∈ Z, g⁻¹ • z ∈ Z := fun z hz => by simpa using hg (-1) z hz
    have hV : F.configuration.side (moveWall g W) z₀ = F.configuration.side W z₀ := by
      rw [← smul_inv_smul g z₀, side_smul g (hoff _ (hzg z₀ hz₀)), smul_inv_smul,
        side_eq_of_mem hZ hz₀ hoff (hzg z₀ hz₀)]
    have hside := not_nested hZ hz₀ g hg hoff he (notMem_of_ne hgne he)
    -- the wall is on the side of the set of its translate
    have hW : F.configuration.side (moveWall g W) w = F.configuration.side W z₀ := by
      have hback : moveWall g⁻¹ (moveWall g W) = W := moveWall_inv_moveWall g W
      have := not_nested hZ hz₀ g⁻¹ (fun j z hz => by simpa using hg (-j) z hz)
        (D := moveWall g W) (fun z hz hz' => hoff _ (hzg z hz)
          ((smul_mem_moveWall_iff g).1 (by rwa [smul_inv_smul]))) (y := w)
        (by rwa [hback]) (notMem_of_ne hgne.symm hw)
      rw [this, hV]
    rw [← hside]
    exact mem_halfSet_of_beyond hgne.symm ((smul_mem_halfSet_iff g).2 hx) hw
      (by rw [hW]; exact (Bool.not_ne_self _).symm) he
  refine ⟨key h hh hne, key h⁻¹ (fun j z hz => by simpa using hh (-j) z hz) fun e => hne ?_⟩
  conv_lhs => rw [← e]
  rw [← moveWall_mul, mul_inv_cancel, moveWall_one]

/-- **Order or fold.**  A transformation which carries a point of one half to a point of the
other keeps the order of the halves or folds one of them into the other. -/
theorem ordered_or_folds (a : deckTransformations F.proj) {W : F.Wall} {s : Bool} {q₂ : E}
    (h₂ : q₂ ∈ halfSet W (!s)) (ha : a⁻¹ • q₂ ∈ halfSet W s) :
    ((∀ x ∈ halfSet W (!s), a • x ∈ halfSet W (!s)) ∧
        ∀ x ∈ halfSet W s, a⁻¹ • x ∈ halfSet W s) ∨
      Folds a (halfSet W (!s)) (halfSet W s) ∨ Folds a (halfSet W s) (halfSet W (!s)) := by
  have h₂' : q₂ ∈ halfSet (moveWall a W) s := (inv_smul_mem_halfSet_iff a).1 ha
  have hne : W ≠ moveWall a W := fun e => disjoint_left.1 (disjoint_halfSet W s) h₂ (e ▸ h₂')
  obtain ⟨w, hw⟩ := exists_mem_wall W
  obtain ⟨e, he⟩ := exists_mem_wall (moveWall a W)
  -- beyond the translate and beyond the wall
  have h₁ : ∀ {t x}, x ∈ halfSet W t → F.configuration.side (moveWall a W) w ≠ t →
      a • x ∈ halfSet W (F.configuration.side W e) := fun hx ht =>
    mem_halfSet_of_beyond hne ((smul_mem_halfSet_iff a).2 hx) hw ht he
  have h₁' : ∀ {t x}, x ∈ halfSet W t → F.configuration.side W e ≠ t →
      a⁻¹ • x ∈ halfSet W (F.configuration.side (moveWall a W) w) := fun hx ht =>
    (inv_smul_mem_halfSet_iff a).2 (mem_halfSet_of_beyond hne.symm hx he ht hw)
  by_cases hσ : F.configuration.side W e = s
  · by_cases hρ : F.configuration.side (moveWall a W) w = s
    · right; left
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simpa [hσ] using h₁ hx (by simp [hρ])
      · simpa [hρ] using h₁' hx (by simp [hσ])
    · exfalso
      have := h₁ ha hρ
      rw [smul_inv_smul, hσ] at this
      exact disjoint_left.1 (disjoint_halfSet W s) h₂ this
  · have hσ' : F.configuration.side W e = !s := by cases s <;> simpa using hσ
    by_cases hρ : F.configuration.side (moveWall a W) w = s
    · left
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simpa [hσ'] using h₁ hx (by simp [hρ])
      · simpa [hρ] using h₁' hx hσ
    · have hρ' : F.configuration.side (moveWall a W) w = !s := by cases s <;> simpa using hρ
      right; right
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simpa [hσ'] using h₁ hx hρ
      · simpa [hρ'] using h₁' hx hσ

omit [Subsingleton ι] in
/-- A power other than the identity of a transformation with its axis across a wall carries it to
a wall which does not separate the two points. -/
theorem side_moveWall_pow_eq {h : deckTransformations F.proj} {W : F.Wall} {s : Bool} {q₁ q₂ : E}
    (H : IsAxisAcross h (halfSet W (!s)) (halfSet W s) q₁ q₂) (n : ℕ) :
    q₁ ∈ halfSet (moveWall (h ^ (n + 1)) W) s ∧ q₂ ∈ halfSet (moveWall (h ^ (n + 1)) W) s := by
  rw [← inv_smul_mem_halfSet_iff, ← inv_smul_mem_halfSet_iff, ← inv_pow]
  exact ⟨H.inv_pow_mem _, H.inv_pow_succ_mem n⟩

variable [Finite ι]

/-- **Walls across an axis.**  The walls with the axis of `h` across them, for one pair of
points, are no more than the times of a period at which a path moved by `h` is over the set. -/
theorem encard_across_le_times {h : deckTransformations F.proj} {γ : ℝ → E} (hγc : Continuous γ)
    (hγ : ∀ t, γ (t + 1) = h • γ t) {q₁ q₂ : E} {S : Set F.Wall}
    (hS : ∀ W ∈ S, ∃ s, IsAxisAcross h (halfSet W (!s)) (halfSet W s) q₁ q₂) (i : ι) :
    S.encard ≤ (Ico (0 : ℝ) 1 ∩ (fun t => F.proj (γ t)) ⁻¹' F.set i).encard := by
  have hpow : ∀ W ∈ S, ∀ n : ℕ, moveWall (h ^ (n + 1)) W ∉ S := fun W hW n hn => by
    obtain ⟨s, H⟩ := hS W hW
    obtain ⟨s', H'⟩ := hS _ hn
    obtain ⟨e₁, e₂⟩ := side_moveWall_pow_eq H n
    have := H'.mem₂.2.symm.trans (e₂.2.trans (e₁.2.symm.trans H'.mem₁.2))
    exact Bool.not_ne_self s' this
  have hzpow : ∀ W ∈ S, ∀ j : ℤ, j ≠ 0 → moveWall (h ^ j) W ∉ S := by
    intro W hW j hj hjS
    obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg <;> obtain _ | n := n
    · simp at hj
    · rw [zpow_natCast] at hjS
      exact hpow W hW n hjS
    · simp at hj
    · refine hpow _ hjS n ?_
      rwa [← moveWall_mul, zpow_neg, zpow_natCast, mul_inv_cancel, moveWall_one]
  have htime : ∀ W ∈ S, ∃ t : ℝ, γ t ∈ W.1.2 := by
    intro W hW
    obtain ⟨s, H⟩ := hS W hW
    obtain ⟨w, hw⟩ := exists_mem_wall W
    have hkeep : ∀ j : ℤ, j ≠ 0 → h ^ j • w ∉ W.1.2 := fun j hj hjW => hzpow W hW j hj <| by
      rwa [← TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) hjW
        (smul_mem_moveWall (h ^ j) hw)]
    obtain ⟨K₁, hK₁⟩ := ((TwoSidedFamily.finite_setOf_side_ne h W hw hkeep
      (γ 0) q₁).image Int.natAbs).bddAbove
    obtain ⟨K₂, hK₂⟩ := ((TwoSidedFamily.finite_setOf_side_ne h W hw hkeep
      (γ 0) q₂).image Int.natAbs).bddAbove
    set K : ℕ := K₁ + K₂ + 1 with hK
    have hl : F.configuration.side W (γ (-(K : ℤ) : ℤ)) = s := by
      rw [← zero_add (((-(K : ℤ)) : ℤ) : ℝ), deckTransformations_apply_add_int h hγ]
      by_contra hne
      have : (-(K : ℤ)).natAbs ≤ K₁ := hK₁ ⟨_, fun e => hne (e.trans (by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact (H.inv_pow_mem K).2)), rfl⟩
      omega
    have hr : F.configuration.side W (γ ((K : ℤ) : ℝ)) = !s := by
      rw [← zero_add (((K : ℤ)) : ℝ), deckTransformations_apply_add_int h hγ]
      by_contra hne
      have : (K : ℤ).natAbs ≤ K₂ := hK₂ ⟨_, fun e => hne (e.trans (by
        rw [zpow_natCast]
        exact (H.pow_mem K).2)), rfl⟩
      omega
    obtain ⟨t, -, ht⟩ := TwoSidedFamily.exists_mem_of_side_ne hγc (D := W)
      (a := ((-(K : ℤ) : ℤ) : ℝ)) (c := ((K : ℤ) : ℝ)) (Int.cast_le.2 (by omega))
      (by rw [hl, hr]; exact (Bool.not_ne_self s).symm)
    exact ⟨t, ht⟩
  choose! t ht using htime
  refine encard_le_encard_of_injOn (f := fun W => Int.fract (t W))
    (fun W hW => ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩) fun W hW V hV e => ?_
  · have hproj : ∀ j : ℤ, F.proj (γ (t W + j)) = F.proj (γ (t W)) := fun j => by
      rw [deckTransformations_apply_add_int h hγ]
      exact (h ^ j).2 _
    show F.proj (γ (Int.fract (t W))) ∈ F.set i
    rw [show Int.fract (t W) = t W + ((-⌊t W⌋ : ℤ) : ℝ) by
      rw [Int.fract, Int.cast_neg, ← sub_eq_add_neg], hproj, Subsingleton.elim i W.1.1]
    exact W.proj_mem (ht W hW)
  · obtain ⟨j, hj⟩ := Int.fract_eq_fract.1 e.symm
    have hV' : V = moveWall (h ^ j) W := by
      refine TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) (ht V hV) ?_
      rw [show t V = t W + (j : ℝ) by linarith, deckTransformations_apply_add_int h hγ]
      exact smul_mem_moveWall _ (ht W hW)
    by_contra hne
    refine hzpow W hW j (fun h0 => hne ?_) (hV' ▸ hV)
    rw [hV', h0, zpow_zero, moveWall_one]

end NormalSurfaces.Conjugacy

end
