import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.LiftedWalls

/-!
# Sides of the lifted walls along paths

Walls over a finite two-sided family in a simply connected covering are locally finite, deck
transformations carry walls to walls, and a wall which is not carried to itself by the powers of
a deck transformation has far out, in both directions, the same side at the translates of any
two points.

## Main results

* `Canon.TwoSidedFamily.finite_setOf_inter_nonempty`: a compact set meets finitely many walls.
* `Canon.TwoSidedFamily.finite_setOf_side_ne`: the sides of translates agree far out.
* `Canon.TwoSidedFamily.exists_bound_side_eq`: equivariant paths have equal sides far out.
* `Canon.TwoSidedFamily.side_ne_of_flip`: a single change of side separates the ends of a path.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- A path which a deck transformation moves by one period is moved by its powers by as many
periods. -/
theorem deckTransformations_apply_add_int {X E : Type*} [TopologicalSpace E] {p : E → X}
    {f : ℝ → E} (g : deckTransformations p) (hf : ∀ s, f (s + 1) = g • f s) (s : ℝ) (j : ℤ) :
    f (s + j) = g ^ j • f s := by
  induction j using Int.induction_on generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hf, ih, smul_smul, ← zpow_one_add, add_comm 1]
  | pred k ih =>
    rw [zpow_sub_one, mul_smul, show f s = g • f (s - 1) by rw [← hf, sub_add_cancel],
      inv_smul_smul, ← ih]
    congr 1
    push_cast
    ring

/-- A continuous map over the base is a deck transformation. -/
theorem exists_smul_eq_deck {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (x : E) {d : E → E} (hd : Continuous d) (hpd : ∀ e, p (d e) = p e) :
    ∃ g : deckTransformations p, ∀ e, g • e = d e :=
  let ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp (hpd x)
  ⟨g, congrFun (hp.eq_of_comp_eq g.1.continuous hd
    (funext fun e => (g.2 e).trans (hpd e).symm) x hg)⟩

namespace TwoSidedFamily

variable {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {F : TwoSidedFamily ι X E}

/-- A point over a set lies on a wall of it. -/
theorem exists_wall {y : E} {i : ι} (hy : F.proj y ∈ F.set i) :
    ∃ D : F.Wall, D.1.1 = i ∧ y ∈ D.1.2 :=
  ⟨⟨(i, connectedComponentIn (F.proj ⁻¹' F.set i) y), y, hy, rfl⟩, rfl,
    mem_connectedComponentIn hy⟩

/-- A wall is preconnected. -/
theorem Wall.isPreconnected (D : F.Wall) : IsPreconnected D.1.2 := by
  obtain ⟨x, -, e⟩ := D.2
  rw [e]
  exact isPreconnected_connectedComponentIn

/-- A deck transformation which takes one point of a wall to a wall over the same set takes every
point of it there. -/
theorem smul_mem (g : deckTransformations F.proj) {D V : F.Wall} (h : D.1.1 = V.1.1) {z x : E}
    (hz : z ∈ D.1.2) (hgz : g • z ∈ V.1.2) (hx : x ∈ D.1.2) : g • x ∈ V.1.2 := by
  have hs : (fun e => g • e) '' D.1.2 ⊆ F.proj ⁻¹' F.set V.1.1 := by
    rintro _ ⟨e, he, rfl⟩
    rw [mem_preimage, ← h]
    exact (g.2 e).symm ▸ D.proj_mem he
  rw [V.eq_connectedComponentIn hgz]
  exact (D.isPreconnected.image _ g.1.continuous.continuousOn).subset_connectedComponentIn
    ⟨z, hz, rfl⟩ hs ⟨x, hx, rfl⟩

variable [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- On a preconnected set of times at which a path avoids a wall it stays on one side of it. -/
theorem side_eq_of_isPreconnected {γ : ℝ → E} (hγ : Continuous γ) {D : F.Wall} {S : Set ℝ}
    (hS : IsPreconnected S) (h : ∀ s ∈ S, γ s ∉ D.1.2) {a c : ℝ} (ha : a ∈ S) (hc : c ∈ S) :
    F.configuration.side D (γ a) = F.configuration.side D (γ c) :=
  decide_eq_decide.2 <| TwoSidedLift.pos_iff_of_isPreconnected ((map_continuous D.sideFun).comp hγ)
    hS (fun s hs e => h s hs ((D.sideFun_eq_zero _).1 e)) ha hc

/-- A path whose side of a wall changes meets it in between. -/
theorem exists_mem_of_side_ne {γ : ℝ → E} (hγ : Continuous γ) {D : F.Wall} {a c : ℝ} (hac : a ≤ c)
    (h : F.configuration.side D (γ a) ≠ F.configuration.side D (γ c)) :
    ∃ s ∈ Icc a c, γ s ∈ D.1.2 := by
  by_contra! hn
  exact h (side_eq_of_isPreconnected hγ isPreconnected_Icc hn (left_mem_Icc.2 hac)
    (right_mem_Icc.2 hac))

/-- A path which meets a wall once, changing its side there, has its ends on different sides. -/
theorem side_ne_of_flip {γ : ℝ → E} (hγ : Continuous γ) {D : F.Wall} {a t c : ℝ} (hat : a < t)
    (htc : t < c) (honly : ∀ s ∈ Icc a c, γ s ∈ D.1.2 → s = t) {b : Bool}
    (hl : ∀ᶠ s in 𝓝[<] t, F.configuration.side D (γ s) = b)
    (hr : ∀ᶠ s in 𝓝[>] t, F.configuration.side D (γ s) = !b) :
    F.configuration.side D (γ a) ≠ F.configuration.side D (γ c) := by
  obtain ⟨s, hs, hsa⟩ := (hl.and (Ioo_mem_nhdsLT hat)).exists
  obtain ⟨s', hs', hsc⟩ := (hr.and (Ioo_mem_nhdsGT htc)).exists
  rw [side_eq_of_isPreconnected hγ isPreconnected_Ico
      (fun u hu h => hu.2.ne (honly u ⟨hu.1, (hu.2.trans htc).le⟩ h))
      (left_mem_Ico.2 hat) ⟨hsa.1.le, hsa.2⟩,
    ← side_eq_of_isPreconnected hγ isPreconnected_Ioc
      (fun u hu h => hu.1.ne' (honly u ⟨(hat.trans hu.1).le, hu.2⟩ h))
      ⟨hsc.1, hsc.2.le⟩ (right_mem_Ioc.2 htc), hs, hs']
  cases b <;> simp

variable [Finite ι]

/-- Near a point only the walls through it are met. -/
theorem eventually_mem (y : E) : ∀ᶠ z in 𝓝 y, ∀ D : F.Wall, z ∈ D.1.2 → y ∈ D.1.2 := by
  suffices h : ∀ᶠ z in 𝓝 y, ∀ i, ∀ D : F.Wall, D.1.1 = i → z ∈ D.1.2 → y ∈ D.1.2 by
    filter_upwards [h] with z hz D hD using hz _ D rfl hD
  rw [eventually_all]
  intro i
  by_cases hy : F.proj y ∈ F.set i
  · obtain ⟨V, rfl, hyV⟩ := exists_wall hy
    have hr : ∀ᶠ z in 𝓝 y, F.proj z ∈ range (F.collar V.1.1) :=
      F.isCoveringMap.continuous.continuousAt.eventually_mem
        ((F.isOpenEmbedding _).isOpen_range.mem_nhds
          (TwoSidedLift.subset_range (F.collar_zero _) hy))
    filter_upwards [hr, V.eventually_sign_sideFun hyV] with z hzr hsgn D hD hz
    rw [(TwoSidedLift.height_eq_zero_iff (F.isOpenEmbedding _) (F.collar_zero _) hzr).2
      (hD ▸ D.proj_mem hz), sign_zero, sign_eq_zero_iff, V.sideFun_eq_zero] at hsgn
    rw [Wall.eq_of_mem hD hz hsgn]
    exact hyV
  · filter_upwards [F.isCoveringMap.continuous.continuousAt.eventually_mem
      ((F.isCompact i).isClosed.isOpen_compl.mem_nhds hy)] with z hz D hD hzD
    exact absurd (hD ▸ D.proj_mem hzD) hz

/-- A compact set meets finitely many walls. -/
theorem finite_setOf_inter_nonempty {A : Set E} (hA : IsCompact A) :
    {D : F.Wall | (D.1.2 ∩ A).Nonempty}.Finite := by
  have hfin : ∀ y : E, {D : F.Wall | y ∈ D.1.2}.Finite := fun y =>
    Set.Finite.of_injOn (f := fun D : F.Wall => D.1.1) (mapsTo_univ _ _)
      (fun D hD V hV e => Wall.eq_of_mem e hD hV) finite_univ
  obtain ⟨s, -, hs⟩ := hA.elim_nhds_subcover (fun y => {z | ∀ D : F.Wall, z ∈ D.1.2 → y ∈ D.1.2})
    fun y _ => eventually_mem y
  refine (s.finite_toSet.biUnion fun y _ => hfin y).subset ?_
  rintro D ⟨z, hzD, hzA⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hs hzA)
  exact mem_biUnion hy (hzy D hzD)

/-- If no power of a deck transformation keeps the point `y` of a wall on it, then the translates
of two points are on one side of the wall for all but finitely many powers. -/
theorem finite_setOf_side_ne (g : deckTransformations F.proj) (W : F.Wall) {y : E}
    (hy : y ∈ W.1.2) (hW : ∀ j : ℤ, j ≠ 0 → g ^ j • y ∉ W.1.2) (u v : E) :
    {j : ℤ | F.configuration.side W (g ^ j • u) ≠ F.configuration.side W (g ^ j • v)}.Finite := by
  obtain ⟨α⟩ := PathConnectedSpace.joined u v
  have hA : IsCompact (range α) := isCompact_range α.continuous
  refine ((finite_setOf_inter_nonempty (F := F) hA).biUnion (t := fun D =>
    {j : ℤ | D.1.1 = W.1.1 ∧ ∃ z ∈ D.1.2, g ^ j • z ∈ W.1.2}) fun D _ => ?_).subset ?_
  · refine Set.Subsingleton.finite fun j hj k hk => ?_
    obtain ⟨hD, z, hz, hzW⟩ := hj
    obtain ⟨-, z', hz', hzW'⟩ := hk
    by_contra hjk
    have h1 : (g ^ j)⁻¹ • y ∈ D.1.2 :=
      smul_mem _ hD.symm hzW (by rwa [inv_smul_smul]) hy
    have h2 := smul_mem (g ^ k) hD hz' hzW' h1
    rw [smul_smul, ← zpow_neg, ← zpow_add] at h2
    exact hW _ (by omega) h2
  · intro j hj
    obtain ⟨z, hzα, hzW⟩ : ∃ z ∈ range α, g ^ j • z ∈ W.1.2 := by
      by_contra! hn
      exact hj <| decide_eq_decide.2 <| TwoSidedLift.pos_iff_of_isPreconnected
        (map_continuous W.sideFun) ((isPreconnected_range α.continuous).image _
          (g ^ j).1.continuous.continuousOn)
        (by rintro _ ⟨z, hz, rfl⟩ e; exact hn z hz ((W.sideFun_eq_zero _).1 e))
        ⟨u, ⟨0, α.source⟩, rfl⟩ ⟨v, ⟨1, α.target⟩, rfl⟩
    obtain ⟨D, hD, hzD⟩ := exists_wall (F := F) (y := z) (i := W.1.1)
      ((g ^ j).2 z ▸ W.proj_mem hzW)
    exact mem_biUnion (show D ∈ _ from ⟨z, hzD, hzα⟩) ⟨hD, z, hzD, hzW⟩

/-- Two paths moved alike by a deck transformation are on one side of such a wall at all whole
times far out. -/
theorem exists_bound_side_eq (g : deckTransformations F.proj) (W : F.Wall) {y : E}
    (hy : y ∈ W.1.2) (hW : ∀ j : ℤ, j ≠ 0 → g ^ j • y ∉ W.1.2) {γ δ : ℝ → E}
    (hγ : ∀ s, γ (s + 1) = g • γ s) (hδ : ∀ s, δ (s + 1) = g • δ s) :
    ∃ M : ℕ, ∀ j : ℤ, M ≤ j.natAbs →
      F.configuration.side W (γ j) = F.configuration.side W (δ j) := by
  obtain ⟨M, hM⟩ := ((finite_setOf_side_ne g W hy hW (γ 0) (δ 0)).image Int.natAbs).bddAbove
  refine ⟨M + 1, fun j hj => by_contra fun hne => ?_⟩
  rw [← zero_add (j : ℝ), deckTransformations_apply_add_int g hγ,
    deckTransformations_apply_add_int g hδ] at hne
  exact absurd (hM ⟨j, hne, rfl⟩) (by omega)

end TwoSidedFamily

end Canon

end
