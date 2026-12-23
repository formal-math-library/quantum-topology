/-
Two short arcs of curves in minimal position cross at most twice.
-/
import Canon.Surface.ConjugacyProblem.Proofs.MinimalLifts
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Pinch
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Walls
import Canon.Surface.ConjugacyProblem.Proofs.WallParity

/-!
# Three crossings

Let two arcs of transverse curves in minimal position, off a multicurve, have weights with sum
less than the short bound.  They have no three crossings consecutive on one of them: in the
simply connected covering the three lifts of the second curve through lifts of these crossings
would be distinct walls, one between the others, and translates of one another along lifts of
curves missing the second curve, against the parity of the walls between such translates.

## Main results

* `NormalSurfaces.Conjugacy.false_of_three_crossings`.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology Interval

namespace NormalSurfaces.Conjugacy

/-- A deck transformation keeps a set as its inverse does. -/
theorem zpow_inv_smul_mem {X E : Type*} [TopologicalSpace E] {p : E → X}
    {g : deckTransformations p} {Z : Set E} (h : ∀ k : ℤ, ∀ x ∈ Z, g ^ k • x ∈ Z) (k : ℤ) {x : E}
    (hx : x ∈ Z) : g⁻¹ ^ k • x ∈ Z := by
  simpa using h (-k) x hx

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {ι κ : Type} [Fintype ι]
  [Finite κ]

omit [T2Space F] [CompactSpace F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- Through a point over a curve there is a lift of the curve, in one wall over it. -/
theorem exists_lift_wall {d : SimpleClosedCurve (𝓡 2) F} {E : Type} [TopologicalSpace E]
    {W : TwoSidedFamily Unit F E} (hp : IsCoveringMap W.proj) (hWset : ∀ i, W.set i = d.range)
    {y : ℝ} {z : E} (hz : W.proj z = d y) : ∃ (β : C(ℝ, E)) (D : W.Wall),
      (∀ t, W.proj (β t) = d t) ∧ β y = z ∧ ∀ t, β t ∈ D.1.2 := by
  obtain ⟨β, ⟨hβy, hβ⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨d.toFun, d.contMDiff_toFun.continuous⟩ y z hz
  have hmem : ∀ t, β t ∈ W.proj ⁻¹' W.set () := fun t => by
    rw [mem_preimage, hWset, show W.proj (β t) = d t from congrFun hβ t]
    exact mem_range_self t
  obtain ⟨D, -, hD⟩ := TwoSidedFamily.exists_wall (F := W) (i := ()) (y := z)
    (hβy ▸ hmem y)
  refine ⟨β, D, congrFun hβ, hβy, fun t => ?_⟩
  rw [D.eq_connectedComponentIn hD]
  exact (isPreconnected_range β.continuous).subset_connectedComponentIn ⟨y, hβy⟩
    (range_subset_iff.2 hmem) (mem_range_self t)

variable {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

omit [CompactSpace F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The walls between two walls do not depend on the point of the second. -/
theorem between_congr {W : TwoSidedFamily Unit F E} {D V : W.Wall} {u v v' : E}
    (hv : v ∈ V.1.2) (hv' : v' ∈ V.1.2) : between D V u v = between D V u v' := by
  ext Y
  simp only [between, mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  rw [W.configuration.side_eq (fun ⟨hn, z, hz, hz'⟩ => notMem_of_ne hn hz hz') h hv hv']

omit [CompactSpace F] [T2Space F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
/-- A deck transformation which moves one lift to another carries the wall of the one onto the
wall of the other. -/
theorem smul_mem_wall_of_lift {W : TwoSidedFamily Unit F E} {g : deckTransformations W.proj}
    {β β' : C(ℝ, E)} {A B : W.Wall} (hg : ∀ t, g • β t = β' t) (hA : ∀ t, β t ∈ A.1.2)
    (hB : ∀ t, β' t ∈ B.1.2) :
    (∀ r ∈ A.1.2, g • r ∈ B.1.2) ∧ ∀ r ∈ B.1.2, g⁻¹ • r ∈ A.1.2 :=
  ⟨fun _ hr => TwoSidedFamily.smul_mem g (Subsingleton.elim _ _) (hA 0) (hg 0 ▸ hB 0) hr,
    fun _ hr => TwoSidedFamily.smul_mem g⁻¹ (Subsingleton.elim _ _) (hB 0)
      (by rw [← hg, inv_smul_smul]; exact hA 0) hr⟩

omit [ConnectedSpace F] in
/-- **Two crossings with no third between them.**  The lift of the second curve through the first
is moved to the one through the second along a set which avoids all walls. -/
theorem exists_translation_of_pair {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ}
    {C : κ → SimpleClosedCurve (𝓡 2) F} {c d : SimpleClosedCurve (𝓡 2) F} {σ : ℕ∞}
    (hshort : IsShortBoundOff a w C c d.range σ) {W : TwoSidedFamily Unit F E}
    (hp : IsCoveringMap W.proj) (hWset : ∀ i, W.set i = d.range)
    (hcC : ∀ j, Disjoint c.range (C j).range) (hdC : ∀ j, Disjoint d.range (C j).range)
    {γ : C(ℝ, E)} (hγ : ∀ t, W.proj (γ t) = c t) {x x' y y' : ℝ} (hx : x < x') (hx' : x' < x + 1)
    (hy : y ≠ y') (hwt : |y' - y| < 1 ∧
      arcWeight a w c.toFun (Ioo x x') + arcWeight a w d.toFun (Ioo (min y y') (max y y')) < σ)
    (he : ∀ i, c x ∉ (a i).range) (he' : ∀ i, c x' ∉ (a i).range) {β β' : C(ℝ, E)}
    {D D' : W.Wall} (hβ : ∀ t, W.proj (β t) = d t) (hβ' : ∀ t, W.proj (β' t) = d t)
    (hb : β y = γ x) (hb' : β' y' = γ x') (hD : ∀ t, β t ∈ D.1.2) (hD' : ∀ t, β' t ∈ D'.1.2)
    (hne : D ≠ D') (hfree : ∀ u ∈ Icc x x', ∀ v ∈ [[y, y']], c u = d v →
      (u = x ∧ v = y) ∨ (u = x' ∧ v = y')) :
    ∃ g : deckTransformations W.proj, (∀ t, g • β t = β' t) ∧
      ∃ (Z : Set E) (z : E), IsPreconnected Z ∧ z ∈ Z ∧
        (∀ D : W.Wall, ∀ x ∈ Z, x ∉ D.1.2) ∧ ∀ k : ℤ, ∀ x ∈ Z, g ^ k • x ∈ Z := by
  obtain ⟨g, hg, h | ⟨Z, z, hZ, hz, hZC, hinv⟩⟩ := exists_move_of_pair hshort hp hcC hγ hβ hβ'
    hx hx' (fun j v _ => disjoint_left.1 (hdC j) (mem_range_self v)) hy hwt.1 hb hb' hfree he he'
    hwt.2
  · refine absurd (TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) (hD y) ?_) hne
    have := hg y
    rw [h, one_smul] at this
    exact this ▸ hD' y
  · exact ⟨g, hg, Z, z, hZ, hz, fun D x hx hxD => hZC x hx (hWset D.1.1 ▸ D.proj_mem hxD), hinv⟩

omit [CompactSpace F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- **The middle crossing.**  Of three walls in a row the outer two are not translates of the
middle one along sets avoiding all walls in the way that a pinched loop moves them. -/
theorem false_of_middle {W : TwoSidedFamily Unit F E} {D₁ D₂ D₃ : W.Wall} {u₁ u₂ u₃ v z z' : E}
    (h₁ : u₁ ∈ D₁.1.2) (h₂ : u₂ ∈ D₂.1.2) (h₃ : u₃ ∈ D₃.1.2) (hw : v ∈ D₂.1.2) (hne₁₂ : D₁ ≠ D₂)
    (hne₂₃ : D₂ ≠ D₃) (hsep : W.configuration.side D₂ u₁ ≠ W.configuration.side D₂ u₃)
    {Z Z' : Set E} {g₁ g₂ g : deckTransformations W.proj} (hZ : IsPreconnected Z) (hz : z ∈ Z)
    (hZoff : ∀ D : W.Wall, ∀ x ∈ Z, x ∉ D.1.2) (hinv : ∀ k : ℤ, ∀ x ∈ Z, g₁ ^ k • x ∈ Z)
    (hg₁ : g₁ • u₁ ∈ D₂.1.2) (hZ' : IsPreconnected Z') (hz' : z' ∈ Z')
    (hZoff' : ∀ D : W.Wall, ∀ x ∈ Z', x ∉ D.1.2) (hinv' : ∀ k : ℤ, ∀ x ∈ Z', g₂ ^ k • x ∈ Z')
    (hx₃V : u₃ ∈ (moveWall g₂ D₂).1.2) (hg : g • u₁ = g₂⁻¹ • v)
    (hout : g = 1 ∨ ∃ (Y : Set E) (y : E), IsPreconnected Y ∧ y ∈ Y ∧
      (∀ D : W.Wall, ∀ x ∈ Y, x ∉ D.1.2) ∧ ∀ k : ℤ, ∀ x ∈ Y, g ^ k • x ∈ Y) : False := by
  set D₀ := moveWall g₂⁻¹ D₂
  have hy₀ : g₂⁻¹ • u₂ ∈ D₀.1.2 := smul_mem_moveWall _ h₂
  have hgD : g • u₁ ∈ D₀.1.2 := hg ▸ smul_mem_moveWall _ hw
  have hinv₀ : ∀ k : ℤ, ∀ x ∈ Z', g₂⁻¹ ^ k • x ∈ Z' := fun k x hx' =>
    zpow_inv_smul_mem hinv' k hx'
  have hne₂₀ : D₂ ≠ D₀ := fun e => hne₂₃ <| by
    have h := smul_mem_moveWall g₂ (e.symm ▸ hy₀ : g₂⁻¹ • u₂ ∈ D₂.1.2)
    rw [smul_inv_smul] at h
    have e₁ : D₂ = moveWall g₂ D₂ :=
      TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) h₂ h
    rw [← e₁] at hx₃V
    exact TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) hx₃V h₃
  have hsep₀ : W.configuration.side D₂ (u₁) ≠
      W.configuration.side D₂ (g₂⁻¹ • u₂) := by
    rw [not_nested hZ' hz' g₂⁻¹ hinv₀ (hZoff' _) hy₀ (notMem_of_ne hne₂₀.symm hy₀),
      ← not_nested hZ' hz' g₂ hinv' (hZoff' _) hx₃V (notMem_of_ne hne₂₃.symm h₃)]
    exact hsep
  have hne₁₀ : D₁ ≠ D₀ := fun e => hsep₀ (W.configuration.side_eq
    (fun ⟨hn, z, hz, hz'⟩ => notMem_of_ne hn hz hz') hne₁₂.symm h₁ (e.symm ▸ hy₀))
  rcases hout with rfl | ⟨Y, y, hY, hy, hYoff, hYinv⟩
  · exact hne₁₀ (TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) h₁
      (by simpa using hgD))
  have e₁₂ : Even (between D₁ D₂ (u₁) (u₂)).ncard := by
    rw [between_congr h₂ hg₁]
    exact even_ncard_between hZ hz hZoff g₁ hinv h₁ hg₁ hne₁₂
  have e₂₀ := even_ncard_between hZ' hz' hZoff' g₂⁻¹ hinv₀ h₂ hy₀ hne₂₀
  have e₁₀ : Even (between D₁ D₀ (u₁) (g₂⁻¹ • u₂)).ncard := by
    rw [between_congr hy₀ hgD]
    exact even_ncard_between hY hy hYoff g hYinv h₁ hgD hne₁₀
  rw [ncard_between_eq h₁ h₂ hy₀ hne₁₂ hne₂₀ hsep₀] at e₁₀
  exact Nat.even_add_one.1 e₁₀ (e₁₂.add e₂₀)

omit [CompactSpace F] in
/-- A lift of a curve in minimal position with `d` meets a wall over `d` at most once. -/
theorem eq_of_mem_wall (o : ManifoldOrientation (𝓡 2) F) {c d : SimpleClosedCurve (𝓡 2) F}
    (ht : c.IsTransverse d) (hd : ∀ z, ¬ LoopHomotopic d.toFun fun _ => z)
    (hmin : c.IsMinimalWith d) {W : TwoSidedFamily Unit F E} (hp : IsCoveringMap W.proj)
    (hps : Surjective W.proj) {γ : C(ℝ, E)} {g : deckTransformations W.proj}
    (hγ : ∀ t, W.proj (γ t) = c t) (hg : ∀ t, γ (t + 1) = g • γ t)
    (hWset : ∀ i, W.set i = d.range) {D : W.Wall} {s t : ℝ} (hs : γ s ∈ D.1.2)
    (hD : γ t ∈ D.1.2) : s = t := by
  refine eq_of_mem_component o ht.symm hd hmin hp hps hγ hg ?_ ?_
  · rw [← hγ, ← hWset D.1.1]
    exact D.proj_mem hs
  · rw [← hWset D.1.1, ← D.eq_connectedComponentIn hs]
    exact hD

/-- **Three crossings.**  Two arcs of small weight have no three consecutive crossings. -/
theorem false_of_three_crossings (o : ManifoldOrientation (𝓡 2) F)
    {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ} {C : κ → SimpleClosedCurve (𝓡 2) F}
    {c d : SimpleClosedCurve (𝓡 2) F} {σ : ℕ∞} (ht : c.IsTransverse d)
    (hd : ∀ z, ¬ LoopHomotopic d.toFun fun _ => z) (hmin : c.IsMinimalWith d)
    (hshort : IsShortBoundOff a w C c d.range σ) (hcC : ∀ j, Disjoint c.range (C j).range)
    (hdC : ∀ j, Disjoint d.range (C j).range) {x₁ x₂ x₃ y₁ y₂ y₃ lo hi : ℝ} (hx₁₂ : x₁ < x₂)
    (hx₂₃ : x₂ < x₃) (hx : x₃ < x₁ + 1) (hlohi : hi < lo + 1) (hy₁ : y₁ ∈ Icc lo hi)
    (hy₂ : y₂ ∈ Icc lo hi) (hy₃ : y₃ ∈ Icc lo hi) (h₁ : c x₁ = d y₁) (h₂ : c x₂ = d y₂)
    (h₃ : c x₃ = d y₃)
    (hfree : ∀ x ∈ Icc x₁ x₃, ∀ y ∈ Icc lo hi, c x = d y →
      (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂) ∨ (x = x₃ ∧ y = y₃))
    (hend : ∀ i, c x₁ ∉ (a i).range ∧ c x₂ ∉ (a i).range ∧ c x₃ ∉ (a i).range)
    (hwt : arcWeight a w c.toFun (Ioo x₁ x₃) + arcWeight a w d.toFun (Ioo lo hi) < σ) : False := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_simplyConnected_covering (X := F)
    (exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := F))
  obtain ⟨e₀, he₀⟩ := hps (c 0)
  obtain ⟨γ, gc, -, hγ, hgc⟩ :=
    exists_periodic_lift hp c.contMDiff_toFun.continuous c.periodic he₀
  obtain ⟨W, hWp, hWset, hflip⟩ := exists_wallFamily o d hp
  subst hWp
  -- the lifts of `d` through the crossings and their walls
  obtain ⟨β₁, D₁, hβ₁, hb₁, hD₁⟩ := exists_lift_wall hp hWset ((hγ x₁).trans h₁)
  obtain ⟨β₂, D₂, hβ₂, hb₂, hD₂⟩ := exists_lift_wall hp hWset ((hγ x₂).trans h₂)
  obtain ⟨β₃, D₃, hβ₃, hb₃, hD₃⟩ := exists_lift_wall hp hWset ((hγ x₃).trans h₃)
  have hp₁ : γ x₁ ∈ D₁.1.2 := hb₁ ▸ hD₁ y₁
  have hp₂ : γ x₂ ∈ D₂.1.2 := hb₂ ▸ hD₂ y₂
  have hp₃ : γ x₃ ∈ D₃.1.2 := hb₃ ▸ hD₃ y₃
  -- the lift of `c` meets a wall once
  have honce : ∀ {D : W.Wall} {s t}, γ s ∈ D.1.2 → γ t ∈ D.1.2 → s = t := fun {D s t} =>
    eq_of_mem_wall o ht hd hmin hp hps hγ hgc hWset
  have hne₁₂ : D₁ ≠ D₂ := fun e => hx₁₂.ne (honce hp₁ (e.symm ▸ hp₂))
  have hne₂₃ : D₂ ≠ D₃ := fun e => hx₂₃.ne (honce hp₂ (e.symm ▸ hp₃))
  have hne₁₃ : D₁ ≠ D₃ := fun e => (hx₁₂.trans hx₂₃).ne (honce hp₁ (e.symm ▸ hp₃))
  have hsep : W.configuration.side D₂ (γ x₁) ≠ W.configuration.side D₂ (γ x₃) :=
    hflip ht.symm hγ hx₁₂ hx₂₃ hp₂ fun s _ hs => honce hs hp₂
  have hoff : ∀ {Z : Set E}, (∀ x ∈ Z, W.proj x ∉ d.range) →
      ∀ (D : W.Wall), ∀ z ∈ Z, z ∉ D.1.2 := fun {Z} hZ D z hz hzD =>
    hZ z hz (hWset D.1.1 ▸ D.proj_mem hzD)
  have hwle : ∀ {x x' y y'}, x₁ ≤ x → x' ≤ x₃ → y ∈ Icc lo hi → y' ∈ Icc lo hi → |y' - y| < 1 ∧
      arcWeight a w c.toFun (Ioo x x') + arcWeight a w d.toFun (Ioo (min y y') (max y y')) < σ :=
    fun {x x' y y'} hl hr hy hy' =>
      ⟨abs_sub_lt_iff.2 ⟨by linarith [hy'.2, hy.1], by linarith [hy.2, hy'.1]⟩,
        (add_le_add (arcWeight_mono (Ioo_subset_Ioo hl hr))
          (arcWeight_mono (Ioo_subset_Ioo (le_min hy.1 hy'.1) (max_le hy.2 hy'.2)))).trans_lt hwt⟩
  have huI : ∀ {u v}, u ∈ Icc lo hi → v ∈ Icc lo hi → [[u, v]] ⊆ Icc lo hi :=
    fun {u v} hu hv => uIcc_subset_Icc hu hv
  have hyne : ∀ {x x' y y'}, c x = d y → c x' = d y' → x₁ ≤ x → x < x' → x' ≤ x₃ → y ≠ y' :=
    fun {x x' y y'} h h' hl hlt hr e => hlt.ne (eq_of_abs_sub_lt c.injective_mod
      (by rw [h, h', e]) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
  have hy₁₂ : y₁ ≠ y₂ := hyne h₁ h₂ le_rfl hx₁₂ hx₂₃.le
  have hy₂₃ : y₂ ≠ y₃ := hyne h₂ h₃ hx₁₂.le hx₂₃ le_rfl
  have hy₁₃ : y₁ ≠ y₃ := hyne h₁ h₃ le_rfl (hx₁₂.trans hx₂₃) le_rfl
  obtain ⟨g₁₂, hg₁₂, Z, z, hZ, hz, hZoff, hinv⟩ := exists_translation_of_pair hshort hp hWset
    hcC hdC hγ hx₁₂ (by linarith) hy₁₂ (hwle le_rfl hx₂₃.le hy₁ hy₂)
    (fun i => (hend i).1) (fun i => (hend i).2.1) hβ₁ hβ₂ hb₁ hb₂ hD₁ hD₂ hne₁₂ (by
      intro u hu v hv e
      rcases hfree u ⟨hu.1, hu.2.trans hx₂₃.le⟩ v (huI hy₁ hy₂ hv) e with h | h | ⟨h, -⟩
      exacts [.inl h, .inr h, absurd h (hu.2.trans_lt hx₂₃).ne])
  obtain ⟨g₂₃, hg₂₃, Z', z', hZ', hz', hZoff', hinv'⟩ := exists_translation_of_pair hshort hp
    hWset hcC hdC hγ hx₂₃ (by linarith) hy₂₃ (hwle hx₁₂.le le_rfl hy₂ hy₃)
    (fun i => (hend i).2.1) (fun i => (hend i).2.2) hβ₂ hβ₃ hb₂ hb₃ hD₂ hD₃ hne₂₃ (by
      intro u hu v hv e
      rcases hfree u ⟨hx₁₂.le.trans hu.1, hu.2⟩ v (huI hy₂ hy₃ hv) e with ⟨h, -⟩ | h | h
      exacts [absurd h (hx₁₂.trans_le hu.1).ne', .inl h, .inr h])
  by_cases hmid : y₁ < y₂ ∧ y₂ < y₃ ∨ y₃ < y₂ ∧ y₂ < y₁
  · -- the middle crossing is in the middle on both arcs
    obtain ⟨hlen, hle⟩ := hwle le_rfl le_rfl hy₁ hy₃
    obtain ⟨g, hg, hout⟩ := exists_move_of_pinch o ht hshort hp hcC hdC hγ hβ₂ hx₁₂ hx₂₃ hx
      hmid hlen h₁ hb₂ (g' := g₂₃) (by rw [hg₂₃, hb₃])
      (fun u hu v hv => hfree u hu v (huI hy₁ hy₃ hv)) (fun i => (hend i).1)
      (fun i => (hend i).2.1) (fun i => (hend i).2.2)
      hle
    refine false_of_middle hp₁ hp₂ hp₃ (hD₂ y₁) hne₁₂ hne₂₃ hsep hZ hz hZoff hinv ?_ hZ' hz'
      hZoff' hinv' ?_ hg ?_
    · rw [← hb₁, hg₁₂]
      exact hD₂ y₁
    · rw [← hb₃, ← hg₂₃]
      exact smul_mem_moveWall _ (hD₂ y₃)
    · exact hout.imp_right fun ⟨Y, y, hY, hy, hYC, hYinv⟩ => ⟨Y, y, hY, hy, hoff hYC, hYinv⟩
  · -- all three pairs are joined by loops without double points
    obtain ⟨g₁₃, hg₁₃, Y, y, hY, hy, hYoff, hYinv⟩ := exists_translation_of_pair hshort hp hWset
      hcC hdC hγ (hx₁₂.trans hx₂₃) hx hy₁₃ (hwle le_rfl le_rfl hy₁ hy₃)
      (fun i => (hend i).1) (fun i => (hend i).2.2) hβ₁ hβ₃ hb₁ hb₃ hD₁ hD₃ hne₁₃ (by
        intro u hu v hv e
        rcases hfree u hu v (huI hy₁ hy₃ hv) e with h | ⟨-, rfl⟩ | h
        · exact .inl h
        · refine absurd ?_ hmid
          rcases mem_uIcc.1 hv with h | h
          · exact .inl ⟨h.1.lt_of_ne hy₁₂, h.2.lt_of_ne hy₂₃⟩
          · exact .inr ⟨h.1.lt_of_ne hy₂₃.symm, h.2.lt_of_ne hy₁₂.symm⟩
        · exact .inr h)
    refine false_of_between hp₁ hp₂ hp₃ hne₁₂ hne₂₃ hne₁₃ hsep
      fun {D V u v} hu hv hne hD hV => ?_
    obtain ⟨s₁₂, s₂₁⟩ := smul_mem_wall_of_lift hg₁₂ hD₁ hD₂
    obtain ⟨s₂₃, s₃₂⟩ := smul_mem_wall_of_lift hg₂₃ hD₂ hD₃
    obtain ⟨s₁₃, s₃₁⟩ := smul_mem_wall_of_lift hg₁₃ hD₁ hD₃
    rcases hD with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | exact ⟨Z, z, g₁₂, hZ, hZoff, hz, hinv, s₁₂ u hu⟩
      | exact ⟨Z, z, g₁₂⁻¹, hZ, hZoff, hz, fun k _ => zpow_inv_smul_mem hinv k, s₂₁ u hu⟩
      | exact ⟨Z', z', g₂₃, hZ', hZoff', hz', hinv', s₂₃ u hu⟩
      | exact ⟨Z', z', g₂₃⁻¹, hZ', hZoff', hz', fun k _ => zpow_inv_smul_mem hinv' k, s₃₂ u hu⟩
      | exact ⟨Y, y, g₁₃, hY, hYoff, hy, hYinv, s₁₃ u hu⟩
      | exact ⟨Y, y, g₁₃⁻¹, hY, hYoff, hy, fun k _ => zpow_inv_smul_mem hYinv k, s₃₁ u hu⟩

end NormalSurfaces.Conjugacy

end
