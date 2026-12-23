/-
Deck transformations as products of steps across sides of tiles.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Walls
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Tiles

/-!
# Steps across sides

Over a necklace a place in another tile is separated from a tile by the wall of one of its sides,
and behind this wall is a tile separated from the first by it alone.  So every deck transformation
is a product of at most as many steps from a finite set as walls separate a place from its
translate.

## Main results

* `NormalSurfaces.Conjugacy.exists_steps`: deck transformations as products of few steps.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Canon
open scoped Manifold

namespace NormalSurfaces.Conjugacy

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} {E : Type*} [TopologicalSpace E] {p : E → F} [T2Space F]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {hp : IsCoveringMap p}

/-- A step across a side of a base tile. -/
theorem exists_step_across {e : Bool × Bool → E} {σ : Bool × Bool → F → E}
    (he : ∀ q, p (e q) = N.model q 0) (hσ : ∀ q, IsTile N p q (σ q))
    (hσe : ∀ q, σ q (N.model q 0) = e q) (q : Bool × Bool) (j : ZMod n) :
    ∃ δ : deckTransformations p, ∃ q', ∀ D : (N.family hp).Wall, D.1.1 = j →
      σ q (sideMid N q j) ∈ D.1.2 → ∀ W : (N.family hp).Wall,
      ((N.family hp).configuration.side W (e q) ≠
        (N.family hp).configuration.side W (δ • e q') ↔ W = D) := by
  have hm : sideMid N q j ∈ N.closedQuarter q :=
    band_mem_closedQuarter q j (by norm_num) (by norm_num)
  obtain ⟨D, hD, hmD⟩ := TwoSidedFamily.exists_wall (F := N.family hp)
    (y := σ q (sideMid N q j)) (i := j)
    (show p (σ q (sideMid N q j)) ∈ N.core j by rw [(hσ q).2 _ hm]; exact ⟨_, rfl⟩)
  obtain ⟨q', τ, hτ, -, hW⟩ := exists_neighbour (hσ q) hD hmD
  have h0q := (quarter_subset q' (model_zero_mem (N := N) q')).1
  obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hp ((hτ.2 _ h0q).trans (he q').symm)
  refine ⟨δ, q', fun D' hD' hmD' W => ?_⟩
  obtain rfl := TwoSidedFamily.Wall.eq_of_mem (hD'.trans hD.symm) hmD' hmD
  rw [hδ, ← hσe q]
  exact hW W

variable (N) in
/-- **Steps.**  Some finite set of deck transformations makes each as a product of at most as
many as walls separate a place from its translate. -/
theorem exists_steps [NeZero n] (hp : IsCoveringMap p) (hsurj : Surjective p) :
    ∃ (o : Place N p) (S : Finset (deckTransformations p)), ∀ g : deckTransformations p,
      ∃ w : List (deckTransformations p), (∀ x ∈ w, x ∈ S) ∧ w.prod = g ∧
        w.length ≤ (sepWalls (N.family hp) o.1 (g • o.1)).ncard := by
  classical
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  choose e he using fun q => hsurj (N.model q 0)
  choose σ hσ hσe using fun q => exists_tile hp q h0 (he q)
  let o : Bool × Bool → Place N p := fun q =>
    ⟨e q, by rw [he]; exact (quarter_subset q (model_zero_mem q)).2⟩
  choose δ q' hδ using fun q j => exists_step_across (hp := hp) he hσ hσe q j
  refine ⟨o (true, true), Finset.univ.image (fun v : (Bool × Bool) × ZMod n => (δ v.1 v.2)⁻¹),
    ?_⟩
  suffices key : ∀ k, ∀ (g : deckTransformations p) q,
      (sepWalls (N.family hp) (o (true, true)).1 (g • o q).1).ncard = k →
      ∃ w : List (deckTransformations p),
        (∀ x ∈ w, x ∈ Finset.univ.image fun v : (Bool × Bool) × ZMod n => (δ v.1 v.2)⁻¹) ∧
        w.prod = g ∧ w.length ≤ k from fun g => key _ g (true, true) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro g q hk
    set x := g⁻¹ • o (true, true) with hx
    rcases mem_image_or_exists_side_ne (hp := hp) (hσ q) x with ⟨y, hy, hyx⟩ | hside
    · have hpy : y = N.model (true, true) 0 := by
        rw [← (hσ q).2 y hy, hyx, ← he (true, true)]
        exact (g⁻¹).2 _
      have hyg : y ∉ N.graph := by
        rw [← (hσ q).2 y hy, hyx]
        exact x.2
      have hq : q = (true, true) := by
        have h1 := (side_of_mem_closedQuarter hy hyg).2
        rw [hpy] at h1
        have h2 := (side_of_mem_closedQuarter (quarter_subset _
          (model_zero_mem (N := N) (true, true))).1 (quarter_subset _ (model_zero_mem _)).2).2
        exact Prod.ext ((h1 false).symm.trans (h2 false)) ((h1 true).symm.trans (h2 true))
      subst hq
      rw [hpy, hσe] at hyx
      have hg : g = 1 := inv_eq_one.1 (eq_one_of_smul_eq hp
        (show g⁻¹ • e (true, true) = e (true, true) from hyx.symm))
      exact ⟨[], by simp, by simp [hg], Nat.zero_le _⟩
    obtain ⟨j, D, hDj, hmD, hne⟩ := hside
    rw [hσe] at hne
    have hnb := hδ q j D hDj hmD
    have hs : ∀ (W : (N.family hp).Wall) (v : Place N p),
        placeSide N hp (g • W) (g • v) = placeSide N hp W v := fun W v =>
      side_smul (F := N.family hp) g (place_notMem v W)
    set g' := g * δ q j
    have hgD : placeSide N hp (g • D) (o (true, true)) ≠ placeSide N hp (g • D) (g • o q) := by
      rw [hs, ← smul_inv_smul g (o (true, true)), hs]
      exact hne
    have hset : sepWalls (N.family hp) (o (true, true)).1 (g' • o (q' q j)).1 =
        sepWalls (N.family hp) (o (true, true)).1 (g • o q).1 \ {g • D} := by
      ext W
      have hW : placeSide N hp (g⁻¹ • W) (o q) ≠ placeSide N hp (g⁻¹ • W) (δ q j • o (q' q j)) ↔
          g⁻¹ • W = D := hnb _
      rw [← hs (g⁻¹ • W), ← hs (g⁻¹ • W), smul_inv_smul, smul_smul,
        inv_smul_eq_iff] at hW
      show placeSide N hp W _ ≠ placeSide N hp W _ ↔ placeSide N hp W _ ≠ placeSide N hp W _ ∧ _
      simp only [mem_singleton_iff]
      by_cases hWD : W = g • D
      · subst hWD
        have h2 := hW.2 rfl
        simp only [not_true_eq_false, and_false, iff_false, not_not]
        revert h2 hgD
        cases placeSide N hp (g • D) (o (true, true)) <;>
          cases placeSide N hp (g • D) (g • o q) <;>
          cases placeSide N hp (g • D) (g' • o (q' q j)) <;> simp
      · have : placeSide N hp W (g • o q) = placeSide N hp W (g' • o (q' q j)) :=
          not_not.1 fun e => hWD (hW.1 e)
        simp [hWD, this]
    have hmem : g • D ∈ sepWalls (N.family hp) (o (true, true)).1 (g • o q).1 := hgD
    have hlt := ncard_sdiff_singleton_lt_of_mem hmem (finite_sepWalls _ _)
    rw [← hset, hk] at hlt
    obtain ⟨w, hw, hprod, hlen⟩ := ih _ hlt g' (q' q j) rfl
    refine ⟨w ++ [(δ q j)⁻¹], fun y hy => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hw y hy
      · exact Finset.mem_image.2 ⟨(q, j), Finset.mem_univ _, (List.mem_singleton.1 hy).symm⟩
    · rw [List.prod_append, hprod, List.prod_singleton, mul_inv_cancel_right]
    · rw [List.length_append, List.length_singleton]
      omega

end NormalSurfaces.Conjugacy

end
