import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatMatching
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeValue

/-!
# Flat links that differ in the square of a window

A flat link that outside the square of a window runs straight along a row consists over the window
of a flat tangle of a planar matching and of the straight tails. A connected part through two ends
joins partners of the matching. Two such links without crossing that agree outside the square and
have the same matching differ in the skein module by one loop value for each circle. No link
straight along the whole row is needed for this.

## Main results

* `Canon.Skein.IsPlanarTangle.partner_eq_of_isPreconnected`
* `Canon.Skein.BoxAlgebra.IsFlatOver.exists_matching`
* `Canon.Skein.BoxAlgebra.IsFlatOver.pow_smul_mk`
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.Skein

open BoxAlgebra (rowTails)

/-- A connected part of a tangle with straight tails through two different ends joins partners. -/
theorem IsPlanarTangle.partner_eq_of_isPreconnected {N : ℕ} {x : Fin N → ℝ} (hx : Injective x)
    {D : PlanarMatching N N} {c : ℕ} {T : Set (ℝ × ℝ)} (hT : IsPlanarTangle x x (-1) 1 T D c)
    {C : Set (ℝ × ℝ)} (hC : IsPreconnected C) (hCT : C ⊆ T ∪ rowTails x) {z w : Fin N ⊕ Fin N}
    (hz : stripEnd x x (-1) 1 z ∈ C) (hw : stripEnd x x (-1) 1 w ∈ C) (hne : w ≠ z) :
    w = D.partner z := by
  obtain ⟨K, O, rfl, hK, hO, hKK, hKO, -⟩ := hT.exists_pieces
  let tail : Fin N ⊕ Fin N → Set (ℝ × ℝ) :=
    Sum.elim (fun i => {v | v.1 = x i ∧ v.2 ≤ -1}) fun i => {v | v.1 = x i ∧ 1 ≤ v.2}
  have htc : ∀ u, IsClosed (tail u) := by
    rintro (i | i)
    exacts [(isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_snd continuous_const),
      (isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_const continuous_snd)]
  have htt : ∀ {u u' v}, v ∈ tail u → v ∈ tail u' → u = u' := by
    rintro (i | i) (i' | i') v ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exacts [congrArg _ (hx (h₁.symm.trans h₃)), absurd (h₂.trans' h₄) (by norm_num),
      absurd (h₄.trans' h₂) (by norm_num), congrArg _ (hx (h₁.symm.trans h₃))]
  have hte : ∀ u, stripEnd x x (-1) 1 u ∈ tail u := by
    rintro (i | i) <;> exact ⟨rfl, le_rfl⟩
  have hKt : ∀ {u u' v}, v ∈ K u → v ∈ tail u' → u' = u ∨ u' = D.partner u := by
    intro u u' v hv hv'
    obtain ⟨hb, hs⟩ := (hK u).2.2.2.2 v hv
    have hlev : v.2 = -1 ∨ v.2 = 1 := by
      rcases u' with i | i
      exacts [.inl (le_antisymm hv'.2 hb.1), .inr (le_antisymm hb.2 hv'.2)]
    rcases hs hlev with rfl | rfl
    exacts [.inl (htt hv' (hte _)), .inr (htt hv' (hte _))]
  set P := D.partner z
  set X := K z ∪ (tail z ∪ tail P)
  set Y := (⋃ u ∈ {u | u ≠ z ∧ u ≠ P}, K u ∪ tail u) ∪ ⋃ i, O i
  have hX : IsClosed X := (hK z).1.isClosed.union ((htc z).union (htc P))
  have hY : IsClosed Y := ((toFinite _).isClosed_biUnion fun u _ =>
    (hK u).1.isClosed.union (htc u)).union (isClosed_iUnion_of_finite fun i => (hO i).1.isClosed)
  have hpart : ∀ {u}, u ≠ z → u ≠ P → D.partner u ≠ z ∧ D.partner u ≠ P := fun h h' =>
    ⟨fun e => h' (by simpa [P] using congrArg D.partner e),
      fun e => h (by simpa [P] using congrArg D.partner e)⟩
  have htail : ∀ {u v}, v ∈ tail u → v.2 ∉ Ioo (-1 : ℝ) 1 := by
    rintro (i | i) v ⟨-, hv⟩ ⟨h₁, h₂⟩ <;> linarith
  have hd : Disjoint X Y := Set.disjoint_left.2 fun v hvX hvY => by
    rcases hvY with hv | hv
    · obtain ⟨u, ⟨h, h'⟩, hv⟩ := mem_iUnion₂.1 hv
      obtain ⟨hp, hp'⟩ := hpart h h'
      rcases hvX with hvz | hvz | hvz <;> rcases hv with hv | hv
      · exact (hKK z u h h').notMem_of_mem_left hvz hv
      · exact (hKt hvz hv).elim h h'
      · exact (hKt hv hvz).elim (fun e => h e.symm) fun e => hp e.symm
      · exact h (htt hv hvz)
      · exact (hKt hv hvz).elim (fun e => h' e.symm) fun e => hp' e.symm
      · exact h' (htt hv hvz)
    · obtain ⟨i, hv⟩ := mem_iUnion.1 hv
      have hlev := (hO i).2.2 v hv
      rcases hvX with hvz | hvz | hvz
      · exact (hKO z i).notMem_of_mem_left hvz hv
      · exact htail hvz hlev
      · exact htail hvz hlev
  have hcover : C ⊆ X ∪ Y := fun v hv => by
    rcases hCT hv with (hv' | hv') | ⟨h1, i, hi⟩
    · obtain ⟨u, hu⟩ := mem_iUnion.1 hv'
      by_cases h : u = z ∨ u = P
      · rcases h with rfl | rfl
        exacts [.inl (.inl hu), .inl (.inl ((hK z).2.2.2.1 ▸ hu))]
      · exact .inr (.inl (mem_iUnion₂.2 ⟨u, not_or.1 h, .inl hu⟩))
    · exact .inr (.inr hv')
    · obtain ⟨u, hu⟩ : ∃ u, v ∈ tail u := by
        rcases le_abs.1 h1 with e | e
        exacts [⟨.inr i, hi, e⟩, ⟨.inl i, hi, by linarith⟩]
      by_cases h : u = z ∨ u = P
      · rcases h with rfl | rfl
        exacts [.inl (.inr (.inl hu)), .inl (.inr (.inr hu))]
      · exact .inr (.inl (mem_iUnion₂.2 ⟨u, not_or.1 h, .inr hu⟩))
  have hwX : stripEnd x x (-1) 1 w ∈ X :=
    (isPreconnected_iff_subset_of_disjoint_closed.1 hC X Y hX hY hcover
      (by rw [hd.inter_eq, inter_empty])).elim (· hw)
      fun hCY => absurd (hCY hz) (hd.notMem_of_mem_left (.inl (hK z).2.2.1))
  rcases hwX with h | h | h
  · exact (hKt h (hte w)).resolve_left hne
  · exact absurd (htt (hte w) h) hne
  · exact htt (hte w) h

end Canon.Skein

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W : FibreWindow I o p} {L L' : FramedLink J M}
  {N : ℕ} {x : Fin N → ℝ} {S : Set (ℝ × ℝ)}

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] in
/-- Over a window outside whose square it is straight along a row, a flat link is a flat tangle of
a planar matching and the tails of the row. -/
theorem IsFlatOver.exists_matching (hp : Continuous p) (h : IsFlatOver W L S)
    (hreg : L.IsRegularShadow I p) (hx : ∀ i, |x i| < 1) (hm : StrictMono x)
    (hS : ∀ z : ℝ × ℝ, 1 ≤ |z.2| → (z ∈ S ↔ ∃ i, z.1 = x i)) (hS1 : ∀ z ∈ S, |z.1| < 1) :
    ∃ T D c, IsPlanarTangle x x (-1) 1 T D c ∧ (∀ z ∈ T, |z.1| < 1) ∧ S = T ∪ rowTails x := by
  obtain ⟨D, c, T, hT, hT1, hL⟩ := h.exists_realises hp hreg hx hm hS hS1
  refine ⟨T, D, c, hT, hT1, Set.ext fun z => ?_⟩
  rcases le_or_gt 1 |z.2| with h1 | h1
  · rw [hS z h1]
    exact ⟨fun e => .inr ⟨h1, e⟩, fun e =>
      e.elim (fun hz => (mem_rowTails_of_one_le hT hz h1).2) fun hz => hz.2⟩
  have key : ∀ {A B : Set (ℝ × ℝ)}, HoldsInBox W.space (outsideBox W L) (planarLift A) L →
      HoldsInBox W.space (outsideBox W L) (planarLift B) L → z ∈ square → z ∈ A → z ∈ B := by
    intro A B hA hB hsq hzA
    have hbox : flatPt z ∈ modelBox := flatPt_mem_modelBox.2 hsq
    rcases hB.2.subset (hA.2.superset (.inr (mem_image_of_mem _
        ⟨mem_planarLift_iff.2 ⟨z, hzA, rfl⟩, hbox⟩))) with hC | ⟨q, ⟨hq, -⟩, e⟩
    · exact absurd (mem_box_iff.2 hsq) hC.2
    · obtain ⟨z', hz', rfl⟩ := mem_planarLift_iff.1 hq
      have := congrArg Canon.planeProj
        (W.isPositiveEmbedding.1.injective (congrArg TotalSpace.proj e :))
      rw [planeProj_flatPt, planeProj_flatPt] at this
      exact this ▸ hz'
  constructor
  · exact fun hz => .inl (key h.holdsInBox hL ⟨hS1 z hz, h1⟩ hz)
  · rintro (hz | hz)
    exacts [key hL h.holdsInBox ⟨hT1 z hz, h1⟩ hz, absurd hz.1 h1.not_ge]

/-- **Tangles exchanged in a square.** Links without crossing that agree outside the square of a
window and are flat tangles of one matching with straight tails over it differ in the skein module
by one loop value for each circle. -/
theorem IsFlatOver.pow_smul_mk [SecondCountableTopology M] {s : F → M} {R : Type*} [CommRing R]
    {A : Rˣ} (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
    (hx : ∀ i, |x i| < 1) (hm : StrictMono x) {D : PlanarMatching N N} {T T' : Set (ℝ × ℝ)}
    {c c' : ℕ} (hT : IsPlanarTangle x x (-1) 1 T D c) (hT1 : ∀ z ∈ T, |z.1| < 1)
    (hT' : IsPlanarTangle x x (-1) 1 T' D c') (hT1' : ∀ z ∈ T', |z.1| < 1)
    (h : IsFlatOver W L (T ∪ rowTails x)) (h' : IsFlatOver W L' (T' ∪ rowTails x))
    (hr : L.IsRegularShadow I p) (hr' : L'.IsRegularShadow I p)
    (hc : L.shadowCrossings p = ∅) (hc' : L'.shadowCrossings p = ∅)
    (hout : p '' L.image \ W.base '' square = p '' L'.image \ W.base '' square) :
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ c' • SkeinModule.mk o R A L =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ c • SkeinModule.mk o R A L' := by
  obtain ⟨W', hrange, hspace, htube⟩ := exists_coarse W
  have key : ∀ {T : Set (ℝ × ℝ)} {c : ℕ} {L : FramedLink J M}, IsPlanarTangle x x (-1) 1 T D c →
      (∀ z ∈ T, |z.1| < 1) → IsFlatOver W L (T ∪ rowTails x) → L.IsRegularShadow I p →
      W'.IsTransverseToRim L ∧ W'.rim L = range (rimPoint W x x) ∧
      (∀ z w, W'.IsJoined L (rimPoint W x x z) (rimPoint W x x w) ↔ w = z ∨ w = D.partner z) ∧
      W'.discCircles L = c := by
    intro T c L hT hT1 h hr
    have hover : L.image ∩ p ⁻¹' range W.base = W.space '' (flatPt '' (T ∪ rowTails x)) := by
      rw [h.image_over_eq, image_image]
    refine ⟨(isCollared_of_lines hrange hspace htube hr (finite_range x) (forall_mem_range.2 hx)
      hover fun w hw => ?_).isTransverseToRim (by norm_num), pairing_of_isPlanarTangle hrange hspace
        htube hx hx hm.injective hm.injective hT hT1 hover fun w hle => or_congr_right ⟨?_, ?_⟩⟩
    · rcases hw with hw | ⟨h1, i, hi⟩
      exacts [.inl ⟨hT1 w hw, abs_le.2 (hT.level_mem hw)⟩, .inr ⟨h1, i, hi.symm⟩]
    · rintro ⟨h1, i, hi⟩
      have hb : |w.2| ≤ rimLevel (x i) := by
        rw [rimLevel]
        exact Real.abs_le_sqrt (by rw [hi] at hle; linarith)
      rcases le_abs.1 h1 with e | e
      · exact ⟨.inr i, mem_rimSeg_inr.2 ⟨⟨e, (abs_le.1 hb).2⟩, hi⟩⟩
      · exact ⟨.inl i, mem_rimSeg_inl.2 ⟨⟨(abs_le.1 hb).1, by linarith⟩, hi⟩⟩
    · rintro ⟨i | i, hw⟩
      · exact ⟨(one_le_abs_of_mem_rimSeg hw).1, i, (mem_rimSeg_inl.1 hw).2⟩
      · exact ⟨(one_le_abs_of_mem_rimSeg hw).1, i, (mem_rimSeg_inr.1 hw).2⟩
  obtain ⟨ht, hrim, hj, hcirc⟩ := key hT hT1 h hr
  obtain ⟨ht', hrim', hj', hcirc'⟩ := key hT' hT1' h' hr'
  have hsub : W.base '' square ⊆ W'.closedDisc (3 / 4) := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • z, ?_, ?_⟩
    · have := abs_lt.1 h1
      have := abs_lt.1 h2
      simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
    · have e := W'.proj_space (flatPt ((1 / 2 : ℝ) • z))
      rw [hspace, planeProj_flatPt, W.proj_space] at e
      refine e.symm.trans (congrArg W.base ?_)
      ext <;> simp [Canon.planeProj, flatPt, graphPt]
  have hsh : p '' L.image \ W'.closedDisc (3 / 4) = p '' L'.image \ W'.closedDisc (3 / 4) := by
    have := congrArg (· \ W'.closedDisc (3 / 4)) hout
    simpa only [sdiff_sdiff, union_eq_right.2 hsub] using this
  have := FramedLink.pow_smul_mk_eq_of_sameJoins (o := o) (R := R) (A := A) hps hE (W.base (0, 0))
    (k := 1) (W := fun _ => W') Subsingleton.pairwise (r := 3 / 4) (by norm_num)
    (by simpa only [iUnion_const] using hsh) hr hr' hc hc' h.fibred h'.fibred (fun _ => ht)
    (fun _ => ht') fun _ y hy z hz y' hy' z' hz' ey ez => by
      obtain ⟨a, rfl⟩ := hrim.subset hy
      obtain ⟨b, rfl⟩ := hrim.subset hz
      obtain ⟨a', rfl⟩ := hrim'.subset hy'
      obtain ⟨b', rfl⟩ := hrim'.subset hz'
      have hpt : ∀ {a a'}, p (rimPoint W x x a) = p (rimPoint W x x a') →
          rimPoint W x x a = rimPoint W x x a' := fun {a a'} e => by
        have e' := W.planeProj_eq (e.trans (W.proj_space _))
        simp only [rimPoint]
        rw [show rimEnd x x a = rimEnd x x a' by simpa using e']
      rw [← hpt ey, ← hpt ez, hj, hj']
  simpa only [Fin.sum_univ_one, hcirc, hcirc'] using this

end Canon.Skein.BoxAlgebra

end
