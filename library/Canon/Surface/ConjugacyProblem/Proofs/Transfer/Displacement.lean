/-
Places displaced little by the turned generators.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Lengths
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.Corners
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.Families

/-!
# Displacement

The sides pulled back along a carrying by the identity are, at any point, those of a tile.  At
neighbouring crossings of the walls carried by a twisted carrying they differ at few walls, and
crossings from a fixed one to its translate by a turned generator are boundedly many.  So one
tile is moved across few walls by all turned generators, which makes one conjugate of all short.

## Main results

* `NormalSurfaces.Conjugacy.Carrying.isCoherent_pulledSide`: pulled back sides are coherent.
* `NormalSurfaces.Conjugacy.Carrying.exists_moved_point`: a point moved across few sides.
* `NormalSurfaces.Conjugacy.exists_conj_bound`: one short conjugate of the turned generators.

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
  {hp : IsCoveringMap p} {m : ℕ} {M : MarkedSurface (m + 1)} {A : AdaptedCover p ψ M}

namespace Carrying

variable (T : Carrying N hp A 1)

/-- **Pulled back sides are coherent.** -/
theorem isCoherent_pulledSide (hn : 5 ≤ n) (per : ∀ U : (N.family hp).Wall, Period A U) (z : E) :
    IsCoherent N hp fun W => T.pulledSide W z := by
  intro U W hd a ha b hb hne
  have hUW : U ≠ W := fun e => disjoint_left.1 hd ha (e ▸ ha)
  obtain ⟨hdimg, hsideW⟩ := T.disjoint_image (per U) hn hUW hd
  obtain ⟨-, hsideU⟩ := T.disjoint_image (per W) hn hUW.symm hd.symm
  obtain ⟨w, rfl⟩ := (T.homeo U).surjective z
  by_cases hw : w ∈ U.1.2
  · exact hsideW _ ⟨w, hw, rfl⟩ a ha
  obtain ⟨γ, t, hγ, ht, h0, htU, hoff⟩ := exists_firstHit U hw ha
  have hπ : Continuous fun s => T.homeo U (γ s) := (T.homeo U).continuous.comp hγ
  have hW : ∀ s ∈ Icc 0 t, T.homeo U (γ s) ∉ T.homeo W '' W.1.2 := fun s hs hsW => by
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact disjoint_left.1 hdimg ⟨_, htU, rfl⟩ hsW
    · refine hne ?_
      have e := hsideU _ hsW b hb
      rw [pulledSide, Homeomorph.symm_apply_apply] at e
      have e' := TwoSidedFamily.side_eq_of_isPreconnected (D := U) hγ isPreconnected_Ico hoff
        (left_mem_Ico.2 ht) ⟨hs.1, hlt⟩
      rw [h0] at e'
      show T.pulledSide U (T.homeo U w) = _
      rw [pulledSide, Homeomorph.symm_apply_apply]
      exact e'.trans e
  have e := T.pulledSide_eq (β := ⟨_, hπ⟩) (W := W) isPreconnected_Icc hW
    (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le)
  simp only [ContinuousMap.coe_mk, h0] at e
  exact e.trans (hsideW _ ⟨_, htU, rfl⟩ a ha)

/-- Pulled back sides differ from those of a point at finitely many walls. -/
theorem finite_pulledSide_ne [NeZero n] (hps : Surjective p) (z c : E) :
    {W | T.pulledSide W z ≠ (N.family hp).configuration.side W c}.Finite := by
  obtain ⟨rep, hrep⟩ := exists_orbit_reps (N := N) (hp := hp) (ψ := ψ)
    (show 0 < m by have := M.two_le; omega) hps
  refine (finite_iUnion fun q => finite_sepWalls (F := N.family hp)
    ((T.homeo (rep q)).symm z) c).subset fun W hW => ?_
  obtain ⟨q, x, rfl⟩ := hrep W
  refine mem_iUnion.2 ⟨q, ?_⟩
  have h : T.pulledSide (moveBy ψ x (rep q)) z ≠ _ := hW
  rw [pulledSide, T.homeo_moveBy] at h
  exact h

/-- Pulled back sides move with the points. -/
theorem pulledSide_smul (y : SurfaceGroup (m + 1)) (W : (N.family hp).Wall) (z : E) :
    T.pulledSide (moveBy ψ y W) (A.deck y • z) = T.pulledSide W z := by
  have h : (T.homeo W).symm (A.deck y • z) = A.deck y • (T.homeo W).symm z := T.symm_smul W y z
  rw [pulledSide, pulledSide, T.homeo_moveBy, h, A.deck_smul]
  set w := (T.homeo W).symm z
  by_cases hw : w ∈ W.1.2
  · have e : ∀ {V : (N.family hp).Wall} {v : E}, v ∈ V.1.2 →
        (N.family hp).configuration.side V v = false := fun {V v} hv => by
      show decide (0 < V.sideFun v) = false
      rw [(V.sideFun_eq_zero v).2 hv]
      exact decide_eq_false (lt_irrefl 0)
    rw [e hw]
    exact e (smul_mem_moveWall _ hw)
  · exact side_smul (F := N.family hp) (ψ (toGenusTwo m y)) hw

end Carrying

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Two lines of a wall differ by whole turns. -/
theorem exists_line_shift {V : (N.family hp).Wall} {L L' : ℝ → E} (hL : Continuous L)
    (hLp : ∀ s, p (L s) = N.band V.1.1 (s, 0)) (hr : range L = V.1.2) (hL' : Continuous L')
    (hLp' : ∀ s, p (L' s) = N.band V.1.1 (s, 0)) (hr' : range L' = V.1.2) :
    ∃ k : ℤ, ∀ s, L s = L' (s + k) := by
  obtain ⟨w, hw⟩ : L 0 ∈ range L' := hr' ▸ hr ▸ mem_range_self 0
  obtain ⟨-, k, hk⟩ := (N.isAnnularBand V.1.1).injective_mod (w, 0) (0, 0)
    (by rw [← hLp', hw, hLp])
  obtain ⟨j, hj⟩ : ∃ j : ℤ, w = j := ⟨-k, by push_cast; simp only at hk; linarith⟩
  refine ⟨j, congrFun (hp.eq_of_comp_eq hL (hL'.comp (continuous_id.add continuous_const))
    (funext fun s => show p (L s) = p (L' (s + j)) by
      rw [hLp, hLp', (N.isAnnularBand _).apply_add_int]) 0
    (show L 0 = L' (0 + j) by rw [zero_add, ← hj, hw]))⟩

/-- The crossings of the walls carried by the one are moved across few sides pulled back along
the other by the turned elements. -/
theorem Carrying.exists_moved_point [NeZero n] (hn : 5 ≤ n) (hps : Surjective p)
    {α : MulAut (SurfaceGroup (m + 1))} (C : Carrying N hp A α) (T : Carrying N hp A 1)
    (per : ∀ U : (N.family hp).Wall, Period A U) {B R : ℕ}
    (hB : ∀ V W, C.curve V = T.curve W ∨ ((C.curve V).range ∩ (T.curve W).range).Finite ∧
      ((C.curve V).range ∩ (T.curve W).range).ncard ≤ B)
    {A₀ B₀ : (N.family hp).Wall} (hAB : A₀.1.1 ≠ B₀.1.1) (hmeet : (A₀.1.2 ∩ B₀.1.2).Nonempty)
    (hR : ∀ (g : Canon.deckTransformations p) (l : ℕ), HasLengthLE (ψ.symm g) l →
      ∀ (D : (N.family hp).Wall × (N.family hp).Wall → (N.family hp).Wall × (N.family hp).Wall → ℕ)
        (b : ℕ), (∀ c c' c'', D c c'' ≤ D c c' + D c' c'') → (∀ c, D c c = 0) →
        (∀ U V : (N.family hp).Wall, U.1.1 ≠ V.1.1 → (U.1.2 ∩ V.1.2).Nonempty →
          D (U, V) (V, U) ≤ b) →
        (∀ (V U U' : (N.family hp).Wall) (L : ℝ → E) (u u' : ℝ), Continuous L →
          (∀ s, p (L s) = N.band V.1.1 (s, 0)) → range L = V.1.2 → U.1.1 ≠ V.1.1 →
          U'.1.1 ≠ V.1.1 → L u ∈ U.1.2 → L u' ∈ U'.1.2 → |u' - u| < 1 →
          D (U, V) (U', V) ≤ b) →
        D (A₀, B₀) (g • A₀, g • B₀) ≤ l * R * b) :
    ∃ z₀ : E, ∀ (x : SurfaceGroup (m + 1)) l, HasLengthLE (toGenusTwo m x) l →
      {W | T.pulledSide W z₀ ≠ T.pulledSide W (A.deck (α x) • z₀)}.ncard ≤
        l * R * (n * m * (B + 1)) := by
  classical
  obtain ⟨w₀, -⟩ := id hmeet
  let zc : (N.family hp).Wall × (N.family hp).Wall → E := fun c =>
    if h : (C.homeo c.1 '' c.1.1.2 ∩ C.homeo c.2 '' c.2.1.2).Nonempty then h.some else w₀
  have hzc : ∀ U V : (N.family hp).Wall, U.1.1 ≠ V.1.1 → (U.1.2 ∩ V.1.2).Nonempty →
      zc (U, V) ∈ C.homeo U '' U.1.2 ∩ C.homeo V '' V.1.2 := fun U V hne h => by
    have h' := C.nonempty_inter_image (per U) hn (fun e => hne (e ▸ rfl)) h
    show (if h : (C.homeo U '' U.1.2 ∩ C.homeo V '' V.1.2).Nonempty then h.some else w₀) ∈ _
    rw [dif_pos h']
    exact h'.some_mem
  have hone : ∀ {U V : (N.family hp).Wall}, U.1.1 ≠ V.1.1 →
      (C.homeo U '' U.1.2 ∩ C.homeo V '' V.1.2).Subsingleton := fun {U V} hne =>
    C.subsingleton_inter_image (per U) hn fun e => hne (e ▸ rfl)
  let D : (N.family hp).Wall × (N.family hp).Wall → (N.family hp).Wall × (N.family hp).Wall → ℕ :=
    fun c c' => {W | T.pulledSide W (zc c) ≠ T.pulledSide W (zc c')}.ncard
  have hfinD : ∀ u v, {W | T.pulledSide W u ≠ T.pulledSide W v}.Finite := fun u v =>
    ((T.finite_pulledSide_ne hps u w₀).union (T.finite_pulledSide_ne hps v w₀)).subset
      fun W hW => by
        by_contra h
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
        exact hW (h.1.trans h.2.symm)
  have htri : ∀ c c' c'', D c c'' ≤ D c c' + D c' c'' := fun c c' c'' =>
    (ncard_le_ncard (fun W hW => by
      by_cases h : T.pulledSide W (zc c) = T.pulledSide W (zc c')
      · exact .inr fun e => hW (h.trans e)
      · exact .inl h) ((hfinD _ _).union (hfinD _ _))).trans (ncard_union_le _ _)
  set b := n * m * (B + 1)
  have hswap : ∀ U V : (N.family hp).Wall, U.1.1 ≠ V.1.1 → (U.1.2 ∩ V.1.2).Nonempty →
      D (U, V) (V, U) ≤ b := fun U V hne h => by
    have e : zc (U, V) = zc (V, U) := hone hne (hzc U V hne h)
      (inter_comm (C.homeo V '' V.1.2) (C.homeo U '' U.1.2) ▸
        hzc V U hne.symm (h.mono (inter_comm _ _).subset))
    simp [D, e]
  have hstep : ∀ (V U U' : (N.family hp).Wall) (L : ℝ → E) (u u' : ℝ), Continuous L →
      (∀ s, p (L s) = N.band V.1.1 (s, 0)) → range L = V.1.2 → U.1.1 ≠ V.1.1 →
      U'.1.1 ≠ V.1.1 → L u ∈ U.1.2 → L u' ∈ U'.1.2 → |u' - u| < 1 →
      D (U, V) (U', V) ≤ b := by
    intro V U U' L u u' hL hLp hr hU hU' hu hu' huu
    obtain ⟨β, δ, hδ, hβ, hβr, hβp⟩ := C.exists_line (per V)
    have hmem : ∀ {S : (N.family hp).Wall} {v : ℝ}, S.1.1 ≠ V.1.1 → L v ∈ S.1.2 →
        zc (S, V) ∈ C.homeo S '' S.1.2 ∩ range β := fun {S v} hS hv => by
      rw [hβr]
      exact hzc S V hS ⟨L v, hv, hr ▸ mem_range_self v⟩
    obtain ⟨hs, s, hsz⟩ := hmem hU hu
    obtain ⟨hs', s', hsz'⟩ := hmem hU' hu'
    obtain ⟨k, hk⟩ := exists_line_shift hL hLp hr (per V).continuous (per V).proj_line
      (per V).range_line
    rw [← hsz] at hs
    rw [← hsz'] at hs'
    have h1 : |s' - s| ≤ 1 := by
      refine C.abs_sub_le_one (per V) hn hδ hβ hβr hβp per hU hU' (u := u + k) (u' := u' + k)
        (hk u ▸ hu) (hk u' ▸ hu') ?_ hs hs'
      rw [add_sub_add_right_eq_sub]
      exact huu.trans_le (by exact_mod_cast (per V).turns_pos)
    show ncard _ ≤ b
    rw [← hsz, ← hsz']
    exact (C.ncard_pulledSide_ne_le T hps hB hβ h1).2
  refine ⟨zc (A₀, B₀), fun x l hl => ?_⟩
  set g := ψ (toGenusTwo m x)
  have hbound := hR g l (by rwa [ψ.symm_apply_apply]) D b htri (fun c => by simp [D]) hswap hstep
  have hmove : zc (g • A₀, g • B₀) = A.deck (α x) • zc (A₀, B₀) := by
    refine hone (U := g • A₀) (V := g • B₀) hAB (hzc _ _ hAB ?_) ?_
    · obtain ⟨y, hyA, hyB⟩ := hmeet
      exact ⟨g • y, smul_mem_moveWall (F := N.family hp) g hyA,
        smul_mem_moveWall (F := N.family hp) g hyB⟩
    · obtain ⟨h1, h2⟩ := hzc A₀ B₀ hAB hmeet
      exact ⟨C.smul_mem_image_moveBy x h1, C.smul_mem_image_moveBy x h2⟩
  rw [← hmove]
  exact hbound

/-- The sides pulled back at a point along a carrying by the identity are those of the centre of a
tile, and so are their moves. -/
theorem Carrying.exists_centre [NeZero n] (hn : 5 ≤ n) (hps : Surjective p)
    (T : Carrying N hp A 1) (per : ∀ U : (N.family hp).Wall, Period A U) (z₀ : E) :
    ∃ (q : Bool × Bool) (P₀ : E), p P₀ = N.model q 0 ∧ ∀ y : SurfaceGroup (m + 1),
      sepWalls (N.family hp) P₀ (A.deck y • P₀) =
        {W | T.pulledSide W z₀ ≠ T.pulledSide W (A.deck y • z₀)} := by
  obtain ⟨q₁, σ₁, -, hσ₁, -, -⟩ := exists_tile_at N hp z₀
  obtain ⟨q, τ, hτ, hτs⟩ := exists_tile_of_isCoherent hn (T.isCoherent_pulledSide hn per z₀) hσ₁
    (T.finite_pulledSide_ne hps z₀ _)
  have hqc := quarter_subset (N := N) q (model_zero_mem q)
  refine ⟨q, τ (N.model q 0), hτ.2 _ hqc.1, fun y => ?_⟩
  ext W
  obtain ⟨W', rfl⟩ : ∃ W', moveBy ψ y W' = W := ⟨moveBy ψ y⁻¹ W, by
    rw [moveBy, moveBy, map_inv, map_inv]
    refine (moveWall_mul (F := N.family hp) _ _ W).symm.trans ?_
    show moveWall (F := N.family hp) (ψ (toGenusTwo m y) * (ψ (toGenusTwo m y))⁻¹) W = W
    rw [mul_inv_cancel]
    exact moveWall_one (F := N.family hp) W⟩
  have h1 : (N.family hp).configuration.side (moveBy ψ y W') (A.deck y • τ (N.model q 0)) =
      T.pulledSide (moveBy ψ y W') (A.deck y • z₀) := by
    rw [T.pulledSide_smul, A.deck_smul]
    exact (side_smul (F := N.family hp) (ψ (toGenusTwo m y))
      (hτ.notMem_wall hqc.1 hqc.2 W')).trans (hτs W')
  show _ ≠ _ ↔ _ ≠ _
  rw [hτs, h1]

/-- **One short conjugate.**  If the images of short curves cross short curves at most `B` times
then one conjugate of the images of all generators is short. -/
theorem exists_conj_bound [NeZero n] (N : Necklace X n) (hn : 5 ≤ n) (hp : IsCoveringMap p)
    (hps : Surjective p)
    (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p) :
    ∃ ℓ K : ℕ, ∀ {m : ℕ} {M : MarkedSurface (m + 1)}, AdaptedCover p ψ M →
      ∀ (φ : MulAut (SurfaceGroup (m + 1))) (B : ℕ),
        (∀ c d : M.Curve, classLength c.1 ≤ (4 * m + 1) * (m * ℓ + 2 * m) →
          classLength d.1 ≤ (4 * m + 1) * (m * ℓ + 2 * m) → M.inter (φ • c) d ≤ B) →
        ∃ w : SurfaceGroup (m + 1), ∀ s, HasLengthLE (w * φ (PresentedGroup.of s) * w⁻¹)
          ((4 * m + 1) * (K * (((2 * m + 1) * (m * (B + 1))) + 1) + 2 * m)) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_period (ψ := ψ) (N := N) (hp := hp) hps
  obtain ⟨A₀, B₀, R, hAB, hmeet, hR⟩ := exists_corner_bound (N := N) (hp := hp) hn hps ψ
  obtain ⟨o, K₀, hK₀⟩ := exists_length_walls N hp hps ψ.symm
  choose e he using fun q => hps (N.model q 0)
  set K' := Finset.univ.sup fun q => (sepWalls (N.family hp) o.1 (e q)).ncard
  refine ⟨ℓ, K₀ * (R * n + 2 * K'), fun {m M} A φ B hinter => ?_⟩
  have hm : 0 < m := by have := M.two_le; omega
  choose per hper using fun V => hℓ A V
  obtain ⟨z, C, T, hB⟩ := exists_carrying_pair per hps φ
    (fun V => classLength_le_iff_isSmallClass.2 (hper V)) hinter
  obtain ⟨z₀, hz₀⟩ := C.exists_moved_point hn hps T per hB hAB hmeet hR
  obtain ⟨q, P₀, hpP, hsides⟩ := T.exists_centre hn hps per z₀
  obtain ⟨h₀, hh₀⟩ := exists_deckTransformation_apply_eq hp (show p P₀ = p (e q) by rw [hpP, he])
  have hgraph : p (e q) ∉ N.graph := by
    rw [he]
    exact (quarter_subset (N := N) q (model_zero_mem q)).2
  obtain ⟨u, k, hk, hu⟩ := exists_eq_toGenusTwo_mul_pow hm (ψ.symm h₀)
  refine ⟨u⁻¹ * z, fun s => ?_⟩
  set x : SurfaceGroup (m + 1) := PresentedGroup.of s
  set b := n * m * (B + 1)
  set g' := ψ (toGenusTwo m ((MulAut.conj z * φ) x))
  have hsep : (sepWalls (N.family hp) (e q) ((h₀⁻¹ * g' * h₀) • e q)).ncard ≤
      (2 * m + 1) * R * b := by
    have e0 : h₀ • e q = P₀ := hh₀
    have h1 := ncard_sepWalls_smul (F := N.family hp) h₀ (u := e q)
      (v := (h₀⁻¹ * g' * h₀) • e q) hgraph
      (by show p ((h₀⁻¹ * g' * h₀) • e q) ∉ N.graph
          rwa [show p ((h₀⁻¹ * g' * h₀) • e q) = p (e q) from (h₀⁻¹ * g' * h₀).2 _])
    have e1 : h₀ • (h₀⁻¹ * g' * h₀) • e q = A.deck ((MulAut.conj z * φ) x) • P₀ := by
      rw [A.deck_smul, mul_smul, mul_smul, smul_inv_smul, e0]
    refine (le_of_eq_of_le ?_ (hz₀ x _ (by simpa using hasLengthLE_toGenusTwo (hasLengthLE_of s))))
    rw [← hsides, ← e1, ← e0]
    exact h1.symm
  -- lengths
  have hKq : (sepWalls (N.family hp) o.1 (e q)).ncard ≤ K' :=
    Finset.le_sup (f := fun q => (sepWalls (N.family hp) o.1 (e q)).ncard) (Finset.mem_univ q)
  set κ := h₀⁻¹ * g' * h₀
  have hlen : HasLengthLE (ψ.symm κ) (K₀ * (K' + (2 * m + 1) * R * b + K')) := by
    refine (hK₀ κ).1.mono (Nat.mul_le_mul_left _ ?_)
    refine (ncard_sepWalls_le_add _ (e q) _).trans ?_
    rw [add_assoc]
    refine Nat.add_le_add hKq ((ncard_sepWalls_le_add _ (κ • e q) _).trans ?_)
    refine Nat.add_le_add hsep ?_
    refine (ncard_sepWalls_smul (F := N.family hp) κ hgraph o.2).trans_le ?_
    rw [sepWalls_comm]
    exact hKq
  have hconj : toGenusTwo m (u⁻¹ * z * φ x * (u⁻¹ * z)⁻¹) =
      turnGen ^ k * ψ.symm κ * (turnGen ^ k)⁻¹ := by
    have e1 : u⁻¹ * z * φ x * (u⁻¹ * z)⁻¹ = u⁻¹ * (MulAut.conj z * φ) x * u := by
      show _ = u⁻¹ * (z * φ x * z⁻¹) * u
      group
    rw [e1, map_mul, map_mul, map_inv, show toGenusTwo m u = ψ.symm h₀ * (turnGen ^ k)⁻¹ by
      rw [hu, mul_inv_cancel_right]]
    simp only [κ, g', map_mul, map_inv, ψ.symm_apply_apply]
    group
  refine hasLengthLE_of_toGenusTwo hm ?_
  rw [hconj]
  refine (((hasLengthLE_turnGen_pow k).mul hlen).mul (hasLengthLE_turnGen_pow k).inv).mono ?_
  have h2 : K₀ * (K' + (2 * m + 1) * R * b + K') ≤
      K₀ * (R * n + 2 * K') * ((2 * m + 1) * (m * (B + 1)) + 1) := by
    simp only [b]
    nlinarith [Nat.zero_le (K₀ * (2 * K') * ((2 * m + 1) * (m * (B + 1)))),
      Nat.zero_le (K₀ * (R * n))]
  omega

end NormalSurfaces.Conjugacy

end
