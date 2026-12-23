/-
Lengths and crossing numbers against the meetings of a curve with the graph of a necklace.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterSupported
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Relative
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Cover
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.CurveCrossings
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Tiles

/-!
# Meetings with the graph

On a marked surface over the surface of genus 2, let a curve meet the preimage of the graph of a
necklace at most `B` times.  Then its class is no longer than a linear function of `B`, as its
lift passes that many tiles.  Its crossing number with any other curve is at most a constant times
`B` times the length of the other, as its walls which separate a place from a translate by a
letter of genus 2 reach the graph in a fixed compact set.

## Main results

* `NormalSurfaces.Conjugacy.AdaptedCover.exists_lift`: lifts of curves with a given translation.
* `NormalSurfaces.Conjugacy.exists_inter_le_meetings`: crossings against lengths and meetings.
* `NormalSurfaces.Conjugacy.exists_classLength_le_meetings`: lengths against meetings.
-/

noncomputable section

open Set Function Filter Topology Metric Surface Canon
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [TopologicalSpace E] {p : E → X} {n : ℕ}

/-- The discs of a necklace: they cover, their interiors are open, their rims are in the graph. -/
theorem necklace_discs (N : Necklace X n) :
    (∀ k, IsOpen (N.model k '' ball 0 1)) ∧ (∀ x, ∃ k, x ∈ N.model k '' closedBall 0 1) ∧
      ∀ k, N.model k '' sphere 0 1 ⊆ N.graph := by
  refine ⟨fun k => ?_, fun x => ?_, fun k => ?_⟩
  · rw [(N.isDiscModel k).image_ball]
    exact (isOpen_lt continuous_const (continuous_const.mul (N.height false).continuous)).inter
      (isOpen_lt continuous_const (continuous_const.mul (N.height true).continuous))
  · refine ⟨(decide (0 ≤ N.height false x), decide (0 ≤ N.height true x)), ?_⟩
    rw [(N.isDiscModel _).image_closedBall]
    constructor <;> simp only <;>
      first
      | (by_cases h : 0 ≤ N.height false x <;> simp [h]; linarith)
      | (by_cases h : 0 ≤ N.height true x <;> simp [h]; linarith)
  · rintro _ ⟨w, hw, rfl⟩
    by_contra hg
    have hK : N.model k w ∈ N.closedQuarter k :=
      (N.isDiscModel k).image_closedBall.subset
        (mem_image_of_mem _ (sphere_subset_closedBall hw))
    have hU := N.mem_quarter_of_notMem_graph hK hg
    rw [show N.quarter k = N.model k '' ball 0 1 from (N.isDiscModel k).image_ball.symm] at hU
    obtain ⟨v, hv, hvw⟩ := hU
    have hvw' := (N.isDiscModel k).injOn (ball_subset_closedBall hv)
      (sphere_subset_closedBall hw) hvw
    subst hvw'
    exact (mem_ball.1 hv).ne hw

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {m : ℕ}
  {ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p} {M : MarkedSurface (m + 1)}

/-- **Lifts.**  A curve which carries the class of an element has a lift which the element or its
inverse moves by one period. -/
theorem AdaptedCover.exists_lift
    (A : AdaptedCover p ψ M) {γ : SimpleClosedCurve (𝓡 2) M.carrier} {q : ElementClass (m + 1)}
    (hγ : M.Carries γ q) {x : SurfaceGroup (m + 1)} (hx : elementClass x = q) :
    ∃ (f : C(ℝ, E)) (y : SurfaceGroup (m + 1)), (y = x ∨ y = x⁻¹) ∧
      (∀ t, A.cover (f t) = γ t) ∧ ∀ t, f (t + 1) = A.deck y • f t := by
  obtain ⟨e₀, he₀⟩ := A.surjective (γ 0)
  obtain ⟨L, g, -, hL, hg⟩ := exists_periodic_lift A.isCoveringMap
    γ.contMDiff_toFun.continuous γ.periodic he₀
  obtain ⟨y₀, rfl⟩ := A.deck.surjective g
  obtain ⟨z, -, hz, hrep⟩ := hγ
  have hy : IsConj y₀ z := M.isConj_elt_iff.1 <|
    ((show (fun t => A.cover (L t)) = γ.toFun from funext hL) ▸ A.loopRepresents L y₀ hg :
      LoopRepresents γ.toFun (M.elt y₀)).isConj hrep
  have hyx : elementClass y₀ = elementClass x := by
    rw [hx, ← hz]
    exact elementClass_eq_iff.2 (.inl hy)
  have hmove : ∀ c y, c * y₀ * c⁻¹ = y →
      ∃ f : C(ℝ, E), (∀ t, A.cover (f t) = γ t) ∧ ∀ t, f (t + 1) = A.deck y • f t :=
    fun c y hc => ⟨⟨fun t => A.deck c • L t, (A.deck c).1.continuous.comp L.continuous⟩,
      fun t => ((A.deck c).2 _).trans (hL t), fun t => by
        show A.deck c • L (t + 1) = A.deck y • A.deck c • L t
        rw [hg, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ← hc, inv_mul_cancel_right]⟩
  rcases elementClass_eq_iff.1 hyx with h | h <;> obtain ⟨c, hc⟩ := isConj_iff.1 h <;>
    obtain ⟨f, hf⟩ := hmove c _ hc
  exacts [⟨f, x, .inl rfl, hf⟩, ⟨f, x⁻¹, .inr rfl, hf⟩]

/-- **No wall is compact.**  A wall over a curve which carries a class contains a line. -/
theorem AdaptedCover.not_subset_of_isCompact
    (A : AdaptedCover p ψ M) {d : SimpleClosedCurve (𝓡 2) M.carrier} {q : ElementClass (m + 1)}
    (hd : M.Carries d q) {W : TwoSidedFamily Unit M.carrier E} (hW : W.proj = A.cover)
    (hset : ∀ i, W.set i = d.range) (D : W.Wall) {K : Set E} (hK : IsCompact K) :
    ¬ D.1.2 ⊆ K := by
  intro hsub
  obtain ⟨x, hx1, hxq, -⟩ := id hd
  obtain ⟨β, y, hy, hβ, hper⟩ := A.exists_lift hd hxq
  obtain ⟨z, hz, he⟩ := D.2
  obtain ⟨s, hs⟩ : A.cover z ∈ d.range := by rw [← hW, ← hset D.1.1]; exact hz
  obtain ⟨k, hk⟩ := exists_deckTransformation_apply_eq A.isCoveringMap
    (show A.cover z = A.cover (β s) by rw [hβ]; exact hs.symm)
  have hmem : ∀ t, k • β t ∈ D.1.2 := by
    intro t
    rw [he]
    refine (isPreconnected_range (k.1.continuous.comp β.continuous)).subset_connectedComponentIn
      ⟨s, hk⟩ ?_ ⟨t, rfl⟩
    rintro _ ⟨u, rfl⟩
    show W.proj (k • β u) ∈ W.set D.1.1
    rw [hset]
    refine (congrArg (fun f : E → M.carrier => f (k • β u) ∈ d.range) hW).mpr ?_
    show A.cover (k • β u) ∈ d.range
    rw [show A.cover (k • β u) = A.cover (β u) from k.2 _, hβ]
    exact mem_range_self u
  have hfin : (A.cover ⁻¹' {d 0} ∩ K).Finite := by
    have : T2Space E := Canon.t2Space_of_isCoveringMap A.isCoveringMap
    refine (hK.inter_left (isClosed_singleton.preimage A.isCoveringMap.continuous)).finite
      (IsDiscrete.of_openPartialHomeomorph A.cover (x := d 0) inter_subset_left fun e _ => ?_)
    obtain ⟨φ, hφ, hφe⟩ := A.isCoveringMap.isLocalHomeomorph e
    exact ⟨φ, hφ, hφe.symm⟩
  obtain ⟨a, -, b, -, hab, he'⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun a : ℤ => k • β a) (fun a _ => show k • β a ∈ A.cover ⁻¹' {d 0} ∩ K from
      ⟨by
        show A.cover (k • β a) = d 0
        rw [show A.cover (k • β a) = A.cover (β a) from k.2 _, hβ,
          show (a : ℝ) = 0 + (a : ℝ) * 1 by ring]
        exact d.periodic.int_mul a 0, hsub (hmem a)⟩) hfin
  have hpow : A.deck y ^ a • β 0 = A.deck y ^ b • β 0 := by
    rw [← deckTransformations_apply_add_int _ hper, ← deckTransformations_apply_add_int _ hper,
      zero_add, zero_add]
    exact smul_left_cancel k he'
  have := eq_of_smul_eq_smul A.isCoveringMap hpow
  rw [← map_zpow, ← map_zpow] at this
  have htf : IsMulTorsionFree (SurfaceGroup (m + 1)) :=
    Canon.isMulTorsionFree_of_residuallyFree fun w hw =>
      Canon.SurfaceWord.exists_hom_freeGroup_orientableWord (m + 1) hw
  have hy1 : y ^ (a - b) = 1 := by
    rw [zpow_sub, ← A.deck.injective this.symm, mul_inv_cancel]
  refine hx1 ?_
  have := (IsMulTorsionFree.zpow_eq_one_iff_left (sub_ne_zero.2 hab)).1 hy1
  rcases hy with rfl | rfl
  exacts [this, inv_eq_one.1 this]

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Walls between a point and its translate by a word, from those for the letters. -/
theorem ncard_sepWalls_le_of_hasLengthLE {ι Y : Type*} [Finite ι] [TopologicalSpace Y] [T2Space Y]
    {W : TwoSidedFamily ι Y E}
    {act : SurfaceGroup 2 → E} {B : ℕ}
    (hB : ∀ u s, (sepWalls W (act u) (act (u * PresentedGroup.of s))).ncard ≤ B)
    {z : SurfaceGroup 2} {L : ℕ} (hz : HasLengthLE z L) :
    (sepWalls W (act 1) (act z)).ncard ≤ L * B := by
  obtain ⟨w, hw, rfl⟩ := hz
  suffices h : ∀ u, (sepWalls W (act u)
      (act (u * PresentedGroup.mk _ (FreeGroup.mk w)))).ncard ≤ w.length * B by
    have := h 1
    rw [one_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hw)
  clear hw
  induction w with
  | nil => intro u; simp [← FreeGroup.one_eq_mk, sepWalls_self]
  | cons l w ih =>
    intro u
    refine (ncard_sepWalls_le_add _
      (act (u * PresentedGroup.mk _ (FreeGroup.mk [l]))) _).trans ?_
    rw [show FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w from rfl, map_mul,
      List.length_cons, Nat.succ_mul, add_comm (w.length * B), ← mul_assoc]
    refine Nat.add_le_add ?_ (ih _)
    obtain ⟨s, _ | _⟩ := l
    · rw [show FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ from rfl, map_inv, sepWalls_comm]
      have := hB (u * (PresentedGroup.of s)⁻¹) s
      rw [inv_mul_cancel_right] at this
      exact this
    · exact hB u s

variable [T2Space X]

/-- **Crossings against lengths and meetings.**  A curve which meets the preimage of the graph at
most `B` times crosses each curve at most a constant times `B` times the length of that curve. -/
theorem exists_inter_le_meetings [NeZero n] (N : Necklace X n) (hp : IsCoveringMap p)
    (hps : Surjective p) (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p) :
    ∃ T : ℕ, ∀ {m : ℕ} {M : MarkedSurface (m + 1)} (A : AdaptedCover p ψ M)
      (b : SimpleClosedCurve (𝓡 2) M.carrier) (c d : M.Curve) (B : ℕ), M.Carries b d.1 →
      (b.range ∩ A.proj ⁻¹' N.graph).encard ≤ B →
      M.inter c d ≤ (2 * m + 1) * classLength c.1 * (T * B) := by
  classical
  obtain ⟨hU, hcov, hsph⟩ := necklace_discs N
  -- an arc over the first circle, joined to its translates by the letters
  obtain ⟨y₀, hy₀⟩ := hps (N.band 0 (0, 0))
  obtain ⟨f, ⟨-, hf⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun t : ℝ => N.band 0 (t, 0), (N.isAnnularBand 0).contMDiff.continuous.comp (by fun_prop)⟩
    0 y₀ hy₀
  set arc := f '' Icc (0 : ℝ) (1 / 2) with harc
  have h0 : f 0 ∈ arc := ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hC : ∀ s : Fin 2 × Fin 2, ∃ T : ℕ, ∀ {ι : Type} [Finite ι] [Subsingleton ι] {Y : Type}
      [TopologicalSpace Y] [T2Space Y] (W : TwoSidedFamily ι Y E) (π : Y → X),
      (∀ z, π (W.proj z) = p z) → (∀ (D : W.Wall) (K : Set E), IsCompact K → ¬ D.1.2 ⊆ K) →
      ∀ (h : Canon.deckTransformations p) (i : ι), ∀ u ∈ arc,
        ((sepWalls W (h • u) (h • ψ (PresentedGroup.of s) • u)).ncard : ℕ∞) ≤
          T * (W.set i ∩ π ⁻¹' ⋃ k, N.model k '' sphere 0 1).encard := by
    intro s
    set g := ψ (PresentedGroup.of s)
    obtain ⟨α⟩ := PathConnectedSpace.joined (f 0) (g • f 0)
    have harcC : IsPreconnected arc := isPreconnected_Icc.image _ f.continuous.continuousOn
    obtain ⟨T, hT⟩ := exists_ncard_sepWalls_le_encard (fun k => (N.isDiscModel k).continuousOn)
      (fun k => (N.isDiscModel k).injOn) hU hcov hp
      (((isCompact_Icc.image f.continuous).union (isCompact_range α.continuous)).union
        ((isCompact_Icc.image f.continuous).image g.1.continuous))
      (IsPreconnected.union (g • f 0) (s := arc ∪ range α) (Or.inr ⟨1, α.target⟩)
        ⟨f 0, h0, rfl⟩ (harcC.union (f 0) h0 ⟨0, α.source⟩ (isPreconnected_range α.continuous))
        (harcC.image _ g.1.continuous.continuousOn))
    exact ⟨T, fun W π hπ hunb h i u hu =>
      hT W π hπ hunb h i u (.inl (.inl hu)) _ (.inr ⟨u, hu, rfl⟩)⟩
  choose T hT using hC
  refine ⟨Finset.univ.sup T, fun {m M} A b c d B hb hB => ?_⟩
  obtain ⟨o⟩ := M.nonempty_orientation
  -- a point of the arc off the curve
  obtain ⟨t, ht, htb⟩ : ∃ t ∈ Icc (0 : ℝ) (1 / 2), A.cover (f t) ∉ b.range := by
    by_contra! hall
    have hfin := (finite_of_encard_le_coe hB).image A.proj
    refine (Icc_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).not_finite
      (Set.Finite.of_injOn (f := fun t => N.band 0 (t, 0)) (fun t ht => ?_) ?_ hfin)
    · refine ⟨A.cover (f t), ⟨hall t ht, ?_⟩, ?_⟩
      · show A.proj (A.cover (f t)) ∈ N.graph
        rw [A.proj_cover]
        exact mem_iUnion.2 ⟨0, t, (congrFun hf t).symm⟩
      · rw [A.proj_cover]
        exact congrFun hf t
    · intro u hu v hv huv
      obtain ⟨-, k, hk⟩ := (N.isAnnularBand 0).injective_mod _ _ huv
      simp only at hk
      have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
      rw [Int.abs_lt_one_iff.1 (show |k| < 1 by exact_mod_cast this)] at hk
      simpa using hk.symm
  -- a carrier in minimal position with the curve
  obtain ⟨γ₀, hγ₀⟩ := c.2
  obtain ⟨a, hat, hah, hamin⟩ := exists_homotopic_isMinimalWith o (d := fun _ : Unit => b)
    ⟨fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
      fun i j _ h => absurd (Subsingleton.elim i j) h⟩ hγ₀.not_null
  have ha := hγ₀.of_isHomotopicTo hah
  obtain ⟨W, hW, hset, hcross⟩ := exists_wallFamily_crossings_le o b hb.not_null
    A.isCoveringMap A.surjective
  obtain ⟨x, hxc, hxlen⟩ := classLength_le_iff.1 (le_refl (classLength c.1))
  obtain ⟨γ, y, hy, hγ, hper⟩ := A.exists_lift ha hxc
  have hylen : HasLengthLE y (classLength c.1) := by
    rcases hy with rfl | rfl
    exacts [hxlen, hxlen.inv]
  have hstep : ∀ u s, (sepWalls W (ψ u • f t) (ψ (u * PresentedGroup.of s) • f t)).ncard ≤
      Finset.univ.sup T * B := fun u s => by
    have h1 := hT s W A.proj (fun z => by rw [hW]; exact A.proj_cover z)
      (fun D K hK => A.not_subset_of_isCompact hb hW hset D hK) (ψ u) ()
      (f t) ⟨t, ht, rfl⟩
    rw [← mul_smul, ← map_mul, hset] at h1
    refine Nat.cast_le.1 (h1.trans ?_)
    push_cast
    exact mul_le_mul' (by exact_mod_cast Finset.le_sup (f := T) (Finset.mem_univ s))
      ((encard_le_encard (inter_subset_inter_right _ (preimage_mono (iUnion_subset hsph)))).trans
        hB)
  have hsep := ncard_sepWalls_le_of_hasLengthLE (act := fun u => ψ u • f t) hstep
    (hasLengthLE_toGenusTwo (m := m) hylen)
  rw [map_one, one_smul, ← A.deck_smul] at hsep
  exact ((MarkedSurface.inter_le_ncard ha hb (finite_inter_range o (hat.transverse ()))).trans
    (hcross a (hat.transverse ()).symm (hamin ()).1 γ (A.deck y) hγ hper (f t) htb)).trans hsep

/-- **Lengths against meetings.**  A curve which meets the preimage of the graph at most `B` times
meets it, and has a class no longer than a linear function of `B`. -/
theorem exists_classLength_le_meetings (N : Necklace X n) (hp : IsCoveringMap p)
    (hps : Surjective p) (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p) :
    ∃ K : ℕ, ∀ {m : ℕ} {M : MarkedSurface (m + 1)} (A : AdaptedCover p ψ M)
      (b : SimpleClosedCurve (𝓡 2) M.carrier) (d : M.Curve) (B : ℕ), M.Carries b d.1 →
      (b.range ∩ A.proj ⁻¹' N.graph).encard ≤ B →
      0 < B ∧ classLength d.1 ≤ (4 * m + 1) * (K * (B + 2) + 2 * m) := by
  obtain ⟨hU, hcov, hsph⟩ := necklace_discs N
  obtain ⟨K, hK⟩ := exists_length_le_crossings (fun k => (N.isDiscModel k).continuousOn)
    (fun k => (N.isDiscModel k).injOn) hU hcov hp hps ψ
  refine ⟨K, fun {m M} A b d B hb hB => ?_⟩
  have hm : 0 < m := by have := M.two_le; omega
  obtain ⟨x, hx1, hxd, -⟩ := id hb
  obtain ⟨γ, y, hy, hγ, hper⟩ := A.exists_lift hb hxd
  have hy1 : y ≠ 1 := by
    rcases hy with rfl | rfl
    exacts [hx1, inv_ne_one.2 hx1]
  have hyd : elementClass y = d.1 := by
    rcases hy with rfl | rfl
    exacts [hxd, by rw [elementClass_inv, hxd]]
  set S := Ico (0 : ℝ) 1 ∩ (fun t => p (γ t)) ⁻¹' ⋃ k, N.model k '' sphere 0 1
  have hS : S.encard ≤ B := by
    refine le_trans ?_ hB
    rw [← encard_times_eq b]
    refine encard_le_encard (inter_subset_inter_right _ fun t ht => ?_)
    show A.proj (b t) ∈ N.graph
    rw [← hγ, A.proj_cover]
    exact iUnion_subset hsph ht
  have hfin := finite_of_encard_le_coe hS
  have hcard : S.ncard ≤ B := by
    rw [← hfin.cast_ncard_eq] at hS
    exact_mod_cast hS
  obtain ⟨hne, z, hz⟩ := hK γ (toGenusTwo m y)
    ((map_ne_one_iff _ (toGenusTwo_injective hm)).2 hy1)
    (fun t => by rw [hper, A.deck_smul]) hfin
  refine ⟨((ncard_pos hfin).2 hne).trans_le hcard, ?_⟩
  rw [← hyd]
  exact classLength_le_iff_isSmallClass.2
    (exists_conj_hasLengthLE hm (hz.mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcard 2))))

end NormalSurfaces.Conjugacy

end
