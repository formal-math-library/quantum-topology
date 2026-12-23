/-
Walls carried to curves in minimal position.
-/
import Canon.Surface.ConjugacyProblem.Proofs.MinimalLifts
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Walls
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Descent
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.Periods

/-!
# Carried walls

Let every wall over a necklace be carried, by a homeomorphism of the covering which turns the
deck transformations over a marked surface by one automorphism, to a component over one of a
family of curves in minimal position, alike along each orbit.  Then disjoint walls go to disjoint
components on the sides on which the walls are, two walls which meet go to components which meet
once, and two walls which meet a third one within less than a period do so after being carried
within one period.

## Main definitions

* `NormalSurfaces.Conjugacy.moveBy`: the action on the walls.
* `NormalSurfaces.Conjugacy.Carrying`: the carried walls.
* `NormalSurfaces.Conjugacy.Carrying.pulledSide`: sides pulled back along the carrying.

## Main results

* `NormalSurfaces.Conjugacy.Carrying.disjoint_image`: disjoint walls stay so.
* `NormalSurfaces.Conjugacy.Carrying.nonempty_inter_image`: meeting walls meet.
* `NormalSurfaces.Conjugacy.Carrying.abs_sub_le_one`: neighbouring crossings stay within a period.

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

variable (ψ) in
/-- An element of the marked surface moves a wall as its name in the base does. -/
def moveBy (x : SurfaceGroup (m + 1)) (V : (N.family hp).Wall) : (N.family hp).Wall :=
  moveWall (F := N.family hp) (ψ (toGenusTwo m x)) V

variable (N hp) in
/-- The walls carried to components over curves in minimal position, turning the elements by
`α`. -/
structure Carrying (A : AdaptedCover p ψ M) (α : MulAut (SurfaceGroup (m + 1))) where
  /-- The homeomorphisms. -/
  homeo : (N.family hp).Wall → (E ≃ₜ E)
  /-- The curves. -/
  curve : (N.family hp).Wall → SimpleClosedCurve (𝓡 2) M.carrier
  /-- The homeomorphisms turn the elements. -/
  homeo_smul : ∀ V x e, homeo V (A.deck x • e) = A.deck (α x) • homeo V e
  /-- They are alike along orbits. -/
  homeo_moveBy : ∀ (x : SurfaceGroup (m + 1)) V, homeo (moveBy ψ x V) = homeo V
  /-- So are the curves. -/
  curve_moveBy : ∀ (x : SurfaceGroup (m + 1)) V, curve (moveBy ψ x V) = curve V
  /-- What is below a wall goes to what is over its curve. -/
  cover_mem : ∀ V z,
    A.cover (homeo V z) ∈ (curve V).range ↔ A.cover z ∈ A.cover '' V.1.2
  /-- The curves are not null-homotopic. -/
  not_null : ∀ V z, ¬ LoopHomotopic (curve V).toFun fun _ => z
  /-- Two of them are one or are in minimal position. -/
  minimal : ∀ V W, curve V = curve W ∨
    (curve V).IsTransverse (curve W) ∧ (curve V).IsMinimalWith (curve W)

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A point moved by an element is on the moved wall. -/
theorem smul_mem_moveBy (A : AdaptedCover p ψ M) (x : SurfaceGroup (m + 1))
    {V : (N.family hp).Wall} {z : E} (hz : z ∈ V.1.2) : A.deck x • z ∈ (moveBy ψ x V).1.2 := by
  rw [A.deck_smul]
  exact smul_mem_moveWall _ hz

namespace Period

variable {A : AdaptedCover p ψ M} {V : (N.family hp).Wall} (P : Period A V)

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A power of the element shifts the line by a multiple of the turns. -/
theorem zpow_smul_line (l : ℤ) (s : ℝ) :
    A.deck (P.elt ^ l) • P.line s = P.line (s + P.turns * l) := by
  rw [map_zpow, NormalSurfaces.Conjugacy.zpow_smul_line (k := (P.turns : ℤ))
    (fun t => by rw [P.smul_line]; norm_num) l s]
  norm_num

/-- A power of the element other than the trivial one fixes no other wall. -/
theorem moveBy_ne (hn : 5 ≤ n) {W : (N.family hp).Wall} (hVW : V ≠ W) {l : ℤ} (hl : l ≠ 0) :
    moveBy ψ (P.elt ^ l) W ≠ W := by
  intro he
  have hk : (P.turns : ℝ) * l ≠ 0 :=
    mul_ne_zero (by exact_mod_cast P.turns_pos.ne') (by exact_mod_cast hl)
  have hshift : ∀ {w}, w ∈ W.1.2 → A.deck (P.elt ^ l) • w ∈ W.1.2 := fun hw => by
    have := smul_mem_moveBy A (P.elt ^ l) hw
    rwa [he] at this
  by_cases hmeet : ∃ u, P.line u ∈ W.1.2
  · obtain ⟨u, hu⟩ := hmeet
    have hs : W.1.1 ≠ V.1.1 := fun e => hVW
      (TwoSidedFamily.Wall.eq_of_mem e.symm (P.range_line ▸ mem_range_self u) hu)
    have h2 := hshift hu
    rw [P.zpow_smul_line] at h2
    exact hk (by linarith [Necklace.eq_of_line_mem P.proj_line P.continuous hs h2 hu])
  · refine false_of_disjoint_invariant hn (c := ψ (toGenusTwo m (P.elt ^ l))) (fun e => hk ?_)
      (D := V) (D' := W) (disjoint_left.2 fun z hzV hzW => hmeet ?_) ?_ he
    · have h1 := (A.deck_smul (P.elt ^ l) (P.line 0)).symm
      rw [e, one_smul, P.zpow_smul_line] at h1
      linarith [Necklace.injective_line hp P.proj_line P.continuous h1]
    · obtain ⟨u, rfl⟩ := P.range_line.symm ▸ hzV
      exact ⟨u, hzW⟩
    · refine TwoSidedFamily.Wall.eq_of_mem rfl (smul_mem_moveWall _
        (show P.line 0 ∈ V.1.2 from P.range_line ▸ mem_range_self _)) ?_
      show ψ (toGenusTwo m (P.elt ^ l)) • P.line 0 ∈ V.1.2
      rw [← A.deck_smul, P.zpow_smul_line, ← P.range_line]
      exact mem_range_self _

end Period

namespace Carrying

variable {A : AdaptedCover p ψ M} {α : MulAut (SurfaceGroup (m + 1))} (C : Carrying N hp A α)
  {V W : (N.family hp).Wall}

/-- The side of a point with respect to a carried wall. -/
def pulledSide (W : (N.family hp).Wall) (z : E) : Bool :=
  (N.family hp).configuration.side W ((C.homeo W).symm z)

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The inverses turn the elements back. -/
theorem symm_smul (W : (N.family hp).Wall) (x : SurfaceGroup (m + 1)) (e : E) :
    (C.homeo W).symm (A.deck (α x) • e) = A.deck x • (C.homeo W).symm e := by
  apply (C.homeo W).injective
  rw [C.homeo_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Moving a point of a carried wall by a turned element moves it to the moved one. -/
theorem smul_mem_image_moveBy (x : SurfaceGroup (m + 1)) {z : E}
    (hz : z ∈ C.homeo V '' V.1.2) :
    A.deck (α x) • z ∈ C.homeo (moveBy ψ x V) '' (moveBy ψ x V).1.2 := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [← C.homeo_smul, C.homeo_moveBy]
  exact ⟨_, smul_mem_moveBy A x hw, rfl⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A carried wall is a component over its curve. -/
theorem image_eq {z : E} (hz : z ∈ V.1.2) :
    C.homeo V '' V.1.2 =
      connectedComponentIn (A.cover ⁻¹' (C.curve V).range) (C.homeo V z) := by
  have hmem : z ∈ A.cover ⁻¹' (A.cover '' V.1.2) := ⟨z, hz, rfl⟩
  have hV : connectedComponentIn (A.cover ⁻¹' (A.cover '' V.1.2)) z = V.1.2 := by
    refine subset_antisymm ?_ (V.isPreconnected.subset_connectedComponentIn hz
      fun w hw => ⟨w, hw, rfl⟩)
    refine (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hmem) fun w hw => ?_).trans_eq (V.eq_connectedComponentIn hz).symm
    obtain ⟨v, hv, hvw⟩ := connectedComponentIn_subset _ _ hw
    have h := V.proj_mem hv
    show p w ∈ N.core V.1.1
    rw [← A.proj_cover w, ← hvw, A.proj_cover]
    exact h
  have himage : C.homeo V '' (A.cover ⁻¹' (A.cover '' V.1.2)) =
      A.cover ⁻¹' (C.curve V).range := by
    ext w
    refine ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ (C.cover_mem V v).2 hv, fun hw =>
      ⟨(C.homeo V).symm w, (C.cover_mem V _).1 (by rwa [Homeomorph.apply_symm_apply]),
        Homeomorph.apply_symm_apply _ _⟩⟩
  conv_lhs => rw [← hV]
  rw [(C.homeo V).image_connectedComponentIn hmem, himage]

/-- A carried wall is the image of a lift of its curve moved by a period by the turned element
of the wall or its inverse. -/
theorem exists_line (P : Period A V) :
    ∃ (β : C(ℝ, E)) (δ : ℤ), (δ = 1 ∨ δ = -1) ∧ (∀ t, A.cover (β t) = C.curve V t) ∧
      range β = C.homeo V '' V.1.2 ∧
      ∀ t, β (t + 1) = A.deck (α (P.elt ^ δ)) • β t := by
  have hz : P.line 0 ∈ V.1.2 := P.range_line ▸ mem_range_self 0
  obtain ⟨t₀, ht₀⟩ := (C.cover_mem V _).2 ⟨_, hz, rfl⟩
  obtain ⟨β, ⟨hβ₀, hβ⟩, -⟩ := A.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨(C.curve V).toFun, (C.curve V).contMDiff_toFun.continuous⟩ t₀ _ ht₀.symm
  have hβc : ∀ t, A.cover (β t) = C.curve V t := congrFun hβ
  have hrange : range β = C.homeo V '' V.1.2 := by
    rw [C.image_eq hz, ← hβ₀, (C.curve V).component_eq_range A.isCoveringMap β.continuous hβc]
  obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq A.isCoveringMap
    (show A.cover (β 1) = A.cover (β 0) by
      rw [hβc, hβc, show (1 : ℝ) = 0 + 1 by norm_num]
      exact (C.curve V).periodic 0)
  obtain ⟨x, rfl⟩ := A.deck.surjective g
  have hper : ∀ t, β (t + 1) = A.deck x • β t := congrFun (A.isCoveringMap.eq_of_comp_eq
    (g₁ := fun t => β (t + 1)) (g₂ := fun t => A.deck x • β t)
    (β.continuous.comp (continuous_id.add continuous_const))
    ((A.deck x).1.continuous.comp β.continuous)
    (funext fun t => by
      show A.cover (β (t + 1)) = A.cover ((A.deck x).1 (β t))
      rw [(A.deck x).2, hβc, hβc]
      exact (C.curve V).periodic t) 0 (by rw [zero_add]; exact hg.symm))
  obtain ⟨l, hl⟩ : ∃ l : ℤ, α.symm x = P.elt ^ l := by
    obtain ⟨w, hw, hwe⟩ : β 0 ∈ C.homeo V '' V.1.2 := hrange ▸ mem_range_self 0
    obtain ⟨w', hw', hwe'⟩ : β (0 + 1) ∈ C.homeo V '' V.1.2 := hrange ▸ mem_range_self _
    refine P.exists_eq_zpow _ (TwoSidedFamily.Wall.eq_of_mem rfl
      (smul_mem_moveWall (ψ (toGenusTwo m (α.symm x))) hw) ?_)
    obtain rfl : ψ (toGenusTwo m (α.symm x)) • w = w' := (C.homeo V).injective (by
      rw [hwe', ← A.deck_smul, C.homeo_smul, MulEquiv.apply_symm_apply, hwe, hper])
    exact hw'
  obtain ⟨j, hj⟩ : ∃ j : ℤ, A.deck (α P.elt) • β 0 = β (0 + j) := by
    obtain ⟨w, hw, hwe⟩ : β 0 ∈ C.homeo V '' V.1.2 := hrange ▸ mem_range_self 0
    obtain ⟨u, rfl⟩ := P.range_line.symm ▸ hw
    obtain ⟨v, hv⟩ : A.deck (α P.elt) • β 0 ∈ range β := by
      rw [hrange, ← hwe, ← C.homeo_smul, P.smul_line]
      exact ⟨_, P.range_line ▸ mem_range_self _, rfl⟩
    obtain ⟨j, hj⟩ := (C.curve V).injective_mod 0 v (by
      rw [← hβc, ← hβc, hv]
      exact ((A.deck (α P.elt)).2 _).symm)
    exact ⟨j, by rw [← hv, hj]⟩
  have hmul : P.elt = P.elt ^ (l * j) := by
    rw [deckTransformations_apply_add_int (A.deck x) hper, ← map_zpow] at hj
    have h1 := A.deck.injective (eq_of_smul_eq_smul A.isCoveringMap hj)
    rw [zpow_mul, ← hl, ← map_zpow, MulEquiv.eq_symm_apply]
    exact h1
  have hlj : l * j = 1 := by
    have h1 := P.zpow_smul_line 1 0
    rw [zpow_one, hmul, P.zpow_smul_line] at h1
    have h2 := Necklace.injective_line hp P.proj_line P.continuous h1
    have hk : (P.turns : ℝ) ≠ 0 := by exact_mod_cast P.turns_pos.ne'
    have h3 : ((l * j : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := mul_left_cancel₀ hk (by linarith)
    exact_mod_cast h3
  refine ⟨β, l, Int.eq_one_or_neg_one_of_mul_eq_one hlj, hβc, hrange, fun t => ?_⟩
  rw [← hl, MulEquiv.apply_symm_apply, hper]

variable (P : Period A V) (hn : 5 ≤ n) {β : C(ℝ, E)} {δ : ℤ}
include hn

/-- The pulled back sides far out are those of the line. -/
theorem exists_bound_pulledSide (hVW : V ≠ W) (hδ : δ = 1 ∨ δ = -1)
    (hper : ∀ t, β (t + 1) = A.deck (α (P.elt ^ δ)) • β t) :
    ∃ M₀ : ℕ, ∀ j : ℤ, M₀ ≤ j.natAbs → C.pulledSide W (β j) =
      (N.family hp).configuration.side W (P.line ((δ * P.turns : ℤ) * j)) := by
  refine exists_bound_side_line (hp := hp) P.continuous P.proj_line
    (c := ψ (toGenusTwo m (P.elt ^ δ))) (k := δ * P.turns) (fun s => ?_) hn P.range_line
    (mul_ne_zero (by rcases hδ with rfl | rfl <;> norm_num) (by exact_mod_cast P.turns_pos.ne'))
    hVW.symm (π := fun t => (C.homeo W).symm (β t)) fun t => ?_
  · rw [← A.deck_smul, P.zpow_smul_line]
    congr 1
    push_cast
    ring
  · rw [hper, C.symm_smul, A.deck_smul]

/-- A carried wall is met by another at most once. -/
theorem eq_of_mem_image (hVW : V ≠ W) (hβ : ∀ t, A.cover (β t) = C.curve V t)
    (hrange : range β = C.homeo V '' V.1.2)
    (hper : ∀ t, β (t + 1) = A.deck (α (P.elt ^ δ)) • β t)
    {s t : ℝ} (hs : β s ∈ C.homeo W '' W.1.2)
    (ht : β t ∈ C.homeo W '' W.1.2) : s = t := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨w, hw⟩ := exists_mem_wall W
  rcases C.minimal V W with he | ⟨htr, hmin⟩
  · -- one component over one curve would be fixed
    exfalso
    refine P.moveBy_ne hn hVW one_ne_zero ?_
    have hsame : C.homeo V '' V.1.2 = C.homeo W '' W.1.2 := by
      obtain ⟨v, hv, hve⟩ : β s ∈ C.homeo V '' V.1.2 := hrange ▸ mem_range_self s
      obtain ⟨v', hv', hve'⟩ := hs
      rw [C.image_eq hv, C.image_eq hv', hve, hve', he]
    obtain ⟨v, hv⟩ : ∃ v, v ∈ W.1.2 := ⟨w, hw⟩
    obtain ⟨u, hu, huv⟩ : C.homeo W v ∈ C.homeo V '' V.1.2 := hsame ▸ ⟨v, hv, rfl⟩
    obtain ⟨u', rfl⟩ := P.range_line.symm ▸ hu
    have h2 : A.deck (α P.elt) • C.homeo W v ∈ C.homeo W '' W.1.2 := by
      rw [← hsame, ← huv, ← C.homeo_smul, P.smul_line]
      exact ⟨_, P.range_line ▸ mem_range_self _, rfl⟩
    rw [← C.homeo_smul, (C.homeo W).injective.mem_set_image] at h2
    rw [zpow_one]
    exact TwoSidedFamily.Wall.eq_of_mem rfl (smul_mem_moveBy A P.elt hv) h2
  obtain ⟨v, hv, hve⟩ := hs
  have hta : C.curve V s ∈ (C.curve W).range := by
    rw [← hβ, ← hve]
    exact (C.cover_mem W v).2 ⟨v, hv, rfl⟩
  rw [C.image_eq hv, hve] at ht
  exact eq_of_mem_component o htr.symm (C.not_null W) hmin A.isCoveringMap A.surjective hβ hper
    hta ht

/-- A carried wall changes sides of another where it meets it. -/
theorem pulledSide_ne (hVW : V ≠ W) (hβ : ∀ t, A.cover (β t) = C.curve V t)
    (hrange : range β = C.homeo V '' V.1.2)
    (hper : ∀ t, β (t + 1) = A.deck (α (P.elt ^ δ)) • β t) {a t b : ℝ}
    (ht : β t ∈ C.homeo W '' W.1.2) (hat : a < t) (htb : t < b) :
    C.pulledSide W (β a) ≠ C.pulledSide W (β b) := by
  have honce : ∀ s, β s ∈ C.homeo W '' W.1.2 → s = t := fun s hs =>
    C.eq_of_mem_image P hn hVW hβ hrange hper hs ht
  rcases C.minimal V W with he | ⟨htr, -⟩
  · exfalso
    obtain ⟨v, hv, hve⟩ := ht
    obtain ⟨v', hv', hve'⟩ : β t ∈ C.homeo V '' V.1.2 := hrange ▸ mem_range_self t
    refine hat.ne (honce a ?_)
    rw [C.image_eq hv, hve, ← he, ← hve', ← C.image_eq hv', ← hrange]
    exact mem_range_self a
  intro heq
  have : NeZero n := ⟨by omega⟩
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨F, hFp, hFset, hflip⟩ := exists_wallFamily o (C.curve W) A.isCoveringMap
  obtain ⟨v, hv, hve⟩ := ht
  have htD : F.proj (β t) ∈ F.set () := by
    rw [hFp, hFset, ← hve]
    exact (C.cover_mem W v).2 ⟨v, hv, rfl⟩
  obtain ⟨D, hD, hDt⟩ := TwoSidedFamily.exists_wall (F := F) (y := β t) (i := ()) htD
  have hDset : D.1.2 = C.homeo W '' W.1.2 := by
    have h := D.eq_connectedComponentIn hDt
    simp only [hFp, hFset] at h
    rw [h, C.image_eq hv, hve]
  have hoff : ∀ s, s ≠ t → (C.homeo W).symm (β s) ∉ W.1.2 := fun s hs hm =>
    hs (honce s ⟨_, hm, Homeomorph.apply_symm_apply _ _⟩)
  obtain ⟨S, hS, haS, hbS, hSW⟩ := exists_preconnected_of_side_eq hn (hoff a hat.ne)
    (hoff b htb.ne') heq
  refine hflip htr.symm hβ hat htb hDt (fun s _ hs => honce s (hDset ▸ hs)) ?_
  have haD : β a ∈ C.homeo W '' S := ⟨_, haS, Homeomorph.apply_symm_apply _ _⟩
  have hbD : β b ∈ C.homeo W '' S := ⟨_, hbS, Homeomorph.apply_symm_apply _ _⟩
  refine decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected (map_continuous D.sideFun)
    (hS.image _ (C.homeo W).continuous.continuousOn) ?_ haD hbD)
  rintro _ ⟨z, hz, rfl⟩ e
  refine hSW z hz ?_
  have hmem := (D.sideFun_eq_zero _).1 e
  rwa [hDset, (C.homeo W).injective.mem_set_image] at hmem

omit hn in
/-- The pulled back sides do not change between meetings. -/
theorem pulledSide_eq {S : Set ℝ} (hS : IsPreconnected S)
    (hoff : ∀ s ∈ S, β s ∉ C.homeo W '' W.1.2) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    C.pulledSide W (β a) = C.pulledSide W (β b) :=
  TwoSidedFamily.side_eq_of_isPreconnected (D := W) (γ := fun s => (C.homeo W).symm (β s))
    ((C.homeo W).symm.continuous.comp β.continuous) hS
    (fun s hs hm => hoff s hs ⟨_, hm, Homeomorph.apply_symm_apply _ _⟩) ha hb

include P

/-- **Disjoint walls stay disjoint**, on the sides on which they are. -/
theorem disjoint_image (hVW : V ≠ W) (hd : Disjoint V.1.2 W.1.2) :
    Disjoint (C.homeo V '' V.1.2) (C.homeo W '' W.1.2) ∧
      ∀ z ∈ C.homeo V '' V.1.2, ∀ v ∈ V.1.2,
        C.pulledSide W z = (N.family hp).configuration.side W v := by
  obtain ⟨β, δ, hδ, hβ, hrange, hper⟩ := C.exists_line P
  obtain ⟨M₀, hM⟩ := C.exists_bound_pulledSide P hn hVW hδ hper
  have hmemV : ∀ u, P.line u ∈ V.1.2 := fun u => P.range_line ▸ mem_range_self u
  have hconst : ∀ u v, v ∈ V.1.2 → (N.family hp).configuration.side W (P.line u) =
      (N.family hp).configuration.side W v := fun u v hv =>
    side_eq_on V.isPreconnected (fun z hz => disjoint_left.1 hd hz) (hmemV u) hv
  have hoff : ∀ t, β t ∉ C.homeo W '' W.1.2 := fun t ht => by
    obtain ⟨J, hJ, hJt⟩ : ∃ J : ℕ, M₀ ≤ J ∧ |t| < J :=
      ⟨max M₀ (⌈|t|⌉₊ + 1), le_max_left _ _, lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hJt
    refine C.pulledSide_ne P hn hVW hβ hrange hper ht (a := ((-(J : ℤ) : ℤ) : ℝ))
      (b := ((J : ℤ) : ℝ)) (by push_cast; linarith) (by push_cast; linarith) ?_
    rw [hM _ (by omega), hM _ (by omega)]
    exact (hconst _ _ (hmemV 0)).trans (hconst _ _ (hmemV 0)).symm
  rw [← hrange]
  refine ⟨disjoint_left.2 fun z ⟨t, ht⟩ hz => hoff t (ht ▸ hz), ?_⟩
  rintro _ ⟨t, rfl⟩ v hv
  rw [C.pulledSide_eq isPreconnected_univ (fun s _ => hoff s)
    (mem_univ t) (mem_univ ((M₀ : ℤ) : ℝ)), hM _ (by omega)]
  exact hconst _ v hv

/-- **Meeting walls meet**, after being carried. -/
theorem nonempty_inter_image (hVW : V ≠ W) (hmeet : (V.1.2 ∩ W.1.2).Nonempty) :
    (C.homeo V '' V.1.2 ∩ C.homeo W '' W.1.2).Nonempty := by
  obtain ⟨β, δ, hδ, hβ, hrange, hper⟩ := C.exists_line P
  obtain ⟨M₀, hM⟩ := C.exists_bound_pulledSide P hn hVW hδ hper
  obtain ⟨z, hzV, hzW⟩ := hmeet
  obtain ⟨u, rfl⟩ := P.range_line.symm ▸ hzV
  have hs : W.1.1 ≠ V.1.1 := fun e => hVW
    (TwoSidedFamily.Wall.eq_of_mem e.symm hzV hzW)
  obtain ⟨J, hJ, hJu⟩ : ∃ J : ℕ, M₀ ≤ J ∧ |u| < J :=
    ⟨max M₀ (⌈|u|⌉₊ + 1), le_max_left _ _, lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hJu
  have hk : (1 : ℝ) ≤ P.turns := by exact_mod_cast P.turns_pos
  have hne : C.pulledSide W (β ((-(J : ℤ) : ℤ) : ℝ)) ≠ C.pulledSide W (β ((J : ℤ) : ℝ)) := by
    rw [hM _ (by omega), hM _ (by omega)]
    rcases hδ with rfl | rfl
    · exact Necklace.side_line_ne P.proj_line P.continuous hs hzW (by push_cast; nlinarith)
        (by push_cast; nlinarith)
    · exact (Necklace.side_line_ne P.proj_line P.continuous hs hzW (by push_cast; nlinarith)
        (by push_cast; nlinarith)).symm
  by_contra hno
  refine hne (C.pulledSide_eq isPreconnected_univ (fun s _ hs => ?_)
    (mem_univ _) (mem_univ _))
  exact hno ⟨_, hrange ▸ mem_range_self s, hs⟩

/-- Two carried walls meet once. -/
theorem subsingleton_inter_image (hVW : V ≠ W) :
    (C.homeo V '' V.1.2 ∩ C.homeo W '' W.1.2).Subsingleton := by
  obtain ⟨β, δ, hδ, hβ, hrange, hper⟩ := C.exists_line P
  rintro z ⟨hzV, hzW⟩ z' ⟨hz'V, hz'W⟩
  obtain ⟨s, rfl⟩ := hrange.symm ▸ hzV
  obtain ⟨t, rfl⟩ := hrange.symm ▸ hz'V
  rw [C.eq_of_mem_image P hn hVW hβ hrange hper hzW hz'W]

/-- **Neighbouring crossings stay within a period.**  If two walls meet a third one at turns less
than a period apart then their carried walls meet the carried third one at times at most one
period apart. -/
theorem abs_sub_le_one (hδ : δ = 1 ∨ δ = -1) (hβ : ∀ t, A.cover (β t) = C.curve V t)
    (hrange : range β = C.homeo V '' V.1.2)
    (hper : ∀ t, β (t + 1) = A.deck (α (P.elt ^ δ)) • β t)
    (PU : ∀ U : (N.family hp).Wall, Period A U) {U U' : (N.family hp).Wall} (hU : U.1.1 ≠ V.1.1)
    (hU' : U'.1.1 ≠ V.1.1) {u u' : ℝ} (hu : P.line u ∈ U.1.2) (hu' : P.line u' ∈ U'.1.2)
    (huu : |u' - u| < P.turns) {s s' : ℝ} (hs : β s ∈ C.homeo U '' U.1.2)
    (hs' : β s' ∈ C.homeo U' '' U'.1.2) : |s' - s| ≤ 1 := by
  have hne : ∀ {S : (N.family hp).Wall}, S.1.1 ≠ V.1.1 → V ≠ S := fun hS e => hS (e ▸ rfl)
  have key : ∀ e : ℤ, e = 1 ∨ e = -1 → (e : ℝ) * (s' - s) ≤ 1 := by
    intro e he
    by_contra hgt
    rw [not_le] at hgt
    set W₀ := moveBy ψ (P.elt ^ (δ * e)) U
    have hW₀ : W₀.1.1 = U.1.1 := rfl
    have hWV : W₀.1.1 ≠ V.1.1 := hW₀ ▸ hU
    have hlW : P.line (u + P.turns * (δ * e : ℤ)) ∈ W₀.1.2 := by
      rw [← P.zpow_smul_line]
      exact smul_mem_moveBy A _ hu
    have hk : (1 : ℝ) ≤ P.turns := by exact_mod_cast P.turns_pos
    obtain ⟨h₁, h₂⟩ := abs_lt.1 huu
    have hd : Disjoint U'.1.2 W₀.1.2 := by
      refine disjoint_of_line_mem hn P.proj_line hU' hWV hu' hlW fun e' => ?_
      have := Necklace.eq_of_line_mem P.proj_line P.continuous hU' hu' (e' ▸ hlW)
      rcases hδ with rfl | rfl <;> rcases he with rfl | rfl <;> push_cast at this <;> linarith
    have hU'W : U' ≠ W₀ := fun e' => disjoint_left.1 hd hu' (e' ▸ hu')
    have hhit : β (s + e) ∈ C.homeo W₀ '' W₀.1.2 := by
      rw [deckTransformations_apply_add_int _ hper, ← map_zpow, ← map_zpow α, ← zpow_mul]
      exact C.smul_mem_image_moveBy _ hs
    obtain ⟨hdimg, hside⟩ := C.disjoint_image (PU U') hn hU'W hd
    have hside' := hside _ hs' _ hu'
    obtain ⟨M₀, hM⟩ := C.exists_bound_pulledSide P hn (hne hWV) hδ hper
    -- far out against the direction of `e`
    obtain ⟨J', hJ'⟩ := exists_nat_gt (|s| + |u| + 2)
    set J := max M₀ J'
    have hJ : (J' : ℝ) ≤ J := by exact_mod_cast le_max_right _ _
    have hJM : M₀ ≤ J := le_max_left _ _
    obtain ⟨a₁, a₂⟩ := abs_le.1 (show |s| ≤ (J : ℝ) - 1 by linarith [abs_nonneg u])
    obtain ⟨b₁, b₂⟩ := abs_le.1 (show |u| ≤ (J : ℝ) - 2 by linarith [abs_nonneg s])
    have hline : (N.family hp).configuration.side W₀ (P.line u') =
        (N.family hp).configuration.side W₀
          (P.line ((δ * P.turns : ℤ) * ((-e * (J : ℤ) : ℤ) : ℝ))) := by
      refine side_line_eq P.continuous P.proj_line hWV hlW ?_
      rcases hδ with rfl | rfl <;> rcases he with rfl | rfl <;> push_cast <;>
        first
          | (left; constructor <;> nlinarith)
          | (right; constructor <;> nlinarith)
    rw [hline, ← hM _ (by rcases he with rfl | rfl <;> simp <;> omega)] at hside'
    rcases he with rfl | rfl <;> push_cast at hgt hhit hside'
    · exact C.pulledSide_ne P hn (hne hWV) hβ hrange hper hhit (a := -1 * (J : ℝ))
        (b := s') (by linarith) (by linarith) hside'.symm
    · exact C.pulledSide_ne P hn (hne hWV) hβ hrange hper hhit (a := s')
        (b := 1 * (J : ℝ)) (by linarith) (by linarith) hside'
  have h1 := key 1 (.inl rfl)
  have h2 := key (-1) (.inr rfl)
  push_cast at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Carrying

end NormalSurfaces.Conjugacy

end
