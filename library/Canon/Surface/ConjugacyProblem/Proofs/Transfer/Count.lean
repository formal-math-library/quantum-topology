/-
Walls changed along one period of a carried wall.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.Carrying

/-!
# Changes along a period

Up to the marked surface there are at most `n m` walls.  Let two carryings send the curves below
to curves any two of which, if not one, are transverse with at most `B` common points.  Then along
one period of a wall carried by the one, at most `n m (B + 1)` of the sides pulled back along the
other change.

## Main results

* `NormalSurfaces.Conjugacy.exists_orbit_reps`: the orbits of walls.
* `NormalSurfaces.Conjugacy.Carrying.ncard_pulledSide_ne_le`: the count of the changes.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X]
  [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X}
  {ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p} {n : ℕ} {N : Necklace X n}
  {hp : IsCoveringMap p} {m : ℕ} {M : MarkedSurface (m + 1)}

/-- **Orbits of walls.**  The walls are the translates of `n m` of them by the elements of genus
`m + 1`. -/
theorem exists_orbit_reps (hm : 0 < m) (hps : Surjective p) :
    ∃ rep : ZMod n × Fin m → (N.family hp).Wall, ∀ W,
      ∃ q, ∃ x : SurfaceGroup (m + 1), moveBy ψ x (rep q) = W := by
  have hbase : ∀ j, ∃ W : (N.family hp).Wall, W.1.1 = j := fun j => by
    obtain ⟨u, hu⟩ := hps (N.band j (0, 0))
    obtain ⟨W, hW, -⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := u) (i := j)
      (show p u ∈ N.core j from ⟨0, hu.symm⟩)
    exact ⟨W, hW⟩
  choose W₀ hW₀ using hbase
  refine ⟨fun q => moveWall (ψ (turnGen ^ (q.2 : ℕ))) (W₀ q.1), fun W => ?_⟩
  obtain ⟨L, hL, hLp, hr⟩ := exists_line (W₀ W.1.1)
  obtain ⟨L', hL', hLp', hr'⟩ := exists_line W
  obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp
    (show p (L' 0) = p (L 0) by rw [hLp, hLp', hW₀])
  obtain ⟨x, k, hk, hx⟩ := exists_eq_toGenusTwo_mul_pow hm (ψ.symm g)
  refine ⟨(W.1.1, ⟨k, hk⟩), x, ?_⟩
  show moveWall (F := N.family hp) _ (moveWall (F := N.family hp) _ _) = W
  refine (moveWall_mul (F := N.family hp) _ _ _).symm.trans ?_
  refine TwoSidedFamily.Wall.eq_of_mem (hW₀ _)
    (smul_mem_moveWall _ (show L 0 ∈ (W₀ W.1.1).1.2 from hr ▸ mem_range_self 0)) ?_
  show (ψ (toGenusTwo m x) * ψ (turnGen ^ k)) • L 0 ∈ W.1.2
  rw [show ψ (toGenusTwo m x) * ψ (turnGen ^ k) = g by rw [← map_mul, ← hx, ψ.apply_symm_apply]]
  exact (show g • L 0 = L' 0 from hg) ▸ hr' ▸ mem_range_self 0

variable {A : AdaptedCover p ψ M}

/-- Few times within one period are over a set which a curve meets few times. -/
theorem encard_times_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (c : SimpleClosedCurve (𝓡 2) Y) {S : Set Y}
    {B : ℕ} (hfin : (c.range ∩ S).Finite) (hB : (c.range ∩ S).ncard ≤ B) {s s' : ℝ}
    (hss : |s' - s| ≤ 1) :
    ({t ∈ uIcc s s' | c t ∈ S}).encard ≤ ((B + 1 : ℕ) : ℕ∞) := by
  have hinj : InjOn c.toFun (Ico (min s s') (min s s' + 1)) := fun a ha b hb e => by
    obtain ⟨k, hk⟩ := c.injective_mod _ _ e
    have h1 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simpa using hk.symm
  have hsub : {t ∈ uIcc s s' | c t ∈ S} ⊆
      (Ico (min s s') (min s s' + 1) ∩ c.toFun ⁻¹' S) ∪ {max s s'} := by
    rintro t ⟨⟨h1, h2⟩, ht⟩
    rcases h2.eq_or_lt with e | h
    · exact .inr e
    · refine .inl ⟨⟨h1, lt_of_lt_of_le h ?_⟩, ht⟩
      linarith [max_sub_min_eq_abs s s']
  refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
  rw [encard_singleton, Nat.cast_add, Nat.cast_one]
  refine add_le_add ?_ le_rfl
  rw [← (hinj.mono inter_subset_left).encard_image]
  exact (encard_le_encard (show _ ⊆ c.range ∩ S by
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩; exact ⟨mem_range_self t, ht⟩)).trans
    (hfin.cast_ncard_eq ▸ Nat.cast_le.2 hB)

namespace Carrying

variable {α γ : MulAut (SurfaceGroup (m + 1))} (C : Carrying N hp A α) (T : Carrying N hp A γ)

/-- **Changes along a period.**  Along a period of a wall carried by the one, few sides pulled
back along the other change. -/
theorem ncard_pulledSide_ne_le [NeZero n] (hps : Surjective p) {B : ℕ}
    (hB : ∀ V W, C.curve V = T.curve W ∨ ((C.curve V).range ∩ (T.curve W).range).Finite ∧
      ((C.curve V).range ∩ (T.curve W).range).ncard ≤ B)
    {V : (N.family hp).Wall} {β : C(ℝ, E)} (hβ : ∀ t, A.cover (β t) = C.curve V t) {s s' : ℝ}
    (hss : |s' - s| ≤ 1) :
    {W | T.pulledSide W (β s) ≠ T.pulledSide W (β s')}.Finite ∧
      {W | T.pulledSide W (β s) ≠ T.pulledSide W (β s')}.ncard ≤ n * m * (B + 1) := by
  classical
  have hm : 0 < m := by have := M.two_le; omega
  obtain ⟨rep, hrep⟩ := exists_orbit_reps (N := N) (hp := hp) (ψ := ψ) hm hps
  choose key x hkey using hrep
  set S := {W | T.pulledSide W (β s) ≠ T.pulledSide W (β s')}
  have hhit : ∀ W ∈ S, ∃ t ∈ uIcc s s', β t ∈ T.homeo W '' W.1.2 := fun W hW => by
    by_contra hno
    push Not at hno
    exact hW (T.pulledSide_eq isPreconnected_uIcc hno left_mem_uIcc right_mem_uIcc)
  choose! τ hτI hτ using hhit
  have hover : ∀ W ∈ S, C.curve V (τ W) ∈ (T.curve W).range := fun W hW => by
    obtain ⟨v, hv, hve⟩ := hτ W hW
    rw [← hβ, ← hve]
    exact (T.cover_mem W v).2 ⟨v, hv, rfl⟩
  have hne : ∀ W ∈ S, C.curve V ≠ T.curve W := fun W hW he => by
    obtain ⟨v, hv, hve⟩ := hτ W hW
    have hall : ∀ u, T.pulledSide W (β u) = false := fun u => by
      have hu : β u ∈ T.homeo W '' W.1.2 := by
        rw [T.image_eq hv, hve, ← he,
          (C.curve V).component_eq_range A.isCoveringMap β.continuous hβ]
        exact mem_range_self u
      obtain ⟨w, hw, hwe⟩ := hu
      show decide (0 < W.sideFun ((T.homeo W).symm (β u))) = false
      rw [← hwe, Homeomorph.symm_apply_apply, (W.sideFun_eq_zero w).2 hw]
      exact decide_eq_false (lt_irrefl 0)
    exact hW ((hall s).trans (hall s').symm)
  have hpiece : ∀ q, {W ∈ S | key W = q}.encard ≤ ((B + 1 : ℕ) : ℕ∞) := fun q => by
    rcases eq_empty_or_nonempty {W ∈ S | key W = q} with h | ⟨W₁, hW₁, hq₁⟩
    · rw [h, encard_empty]
      exact zero_le
    have hsame : ∀ W, key W = q →
        T.homeo W = T.homeo (rep q) ∧ T.curve W = T.curve (rep q) := fun W hq =>
      ⟨by rw [← hkey W, hq, T.homeo_moveBy], by rw [← hkey W, hq, T.curve_moveBy]⟩
    obtain ⟨hfin, hcard⟩ := (hB V W₁).resolve_left (hne W₁ hW₁)
    rw [(hsame W₁ hq₁).2] at hfin hcard
    refine le_trans ?_ (encard_times_le (C.curve V) hfin hcard hss)
    refine encard_le_encard_of_injOn (f := τ)
      (fun W hW => ⟨hτI W hW.1, (hsame W hW.2).2 ▸ hover W hW.1⟩) fun W hW W' hW' e => ?_
    obtain ⟨v, hv, hve⟩ := hτ W hW.1
    obtain ⟨v', hv', hve'⟩ := hτ W' hW'.1
    rw [(hsame W hW.2).1, e] at hve
    rw [(hsame W' hW'.2).1] at hve'
    obtain rfl := (T.homeo (rep q)).injective (hve.trans hve'.symm)
    refine TwoSidedFamily.Wall.eq_of_mem ?_ hv hv'
    rw [← hkey W, ← hkey W', hW.2, hW'.2]
    rfl
  have hfinq : ∀ q, {W ∈ S | key W = q}.Finite := fun q =>
    finite_of_encard_le_coe (hpiece q)
  have hS : S = ⋃ q ∈ (Finset.univ : Finset (ZMod n × Fin m)), {W ∈ S | key W = q} := by
    ext W
    simp
  refine ⟨hS ▸ (Finset.finite_toSet _).biUnion fun q _ => hfinq q, ?_⟩
  rw [hS]
  refine (Finset.set_ncard_biUnion_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B + 1)
    fun q _ => ?_).trans ?_)
  · have := hpiece q
    rw [← (hfinq q).cast_ncard_eq] at this
    exact_mod_cast this
  · simp

end Carrying

end NormalSurfaces.Conjugacy

end
