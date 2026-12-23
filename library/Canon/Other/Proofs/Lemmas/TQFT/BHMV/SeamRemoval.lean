import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTransition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FlatPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamFinger
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamGraph
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamSlide

/-!
# Removing the crossings with seams

Transversality to the seams only depends on the shadow near the axes. So a flat
link that has near the curves and the axes the shadow of a link straight in the bands and
transversal to the seams, minus one crossing with an axis, can be straightened to a link of the
same kind with fewer crossings with the seams.

Pushing a crossing to the last end of its seam and sliding it across the meridian disc of the curve
there produces such links, so in the state space every diagram transversal to a family of seams is
a combination of diagrams with the same signs and crossing numbers that miss all the axes.

## Main results

* `Canon.IsSeamTransverse.exists_fewer`
* `Canon.collarVector_mem_span_seamFree`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real

namespace Canon

open SeamSlide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {L L' L₁ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {δ : ℝ}

variable {P : SimpleDiagram I F} {b : Fin P.numComponents → ℝ × ℝ → F}
  {K : ℕ} {S : Fin K → Seam P b} {m : Fin P.numComponents → ℕ}
  {x : (i : Fin P.numComponents) → Fin (m i) → ℝ} [T2Space F]

/-- Transversality to the seams only depends on the shadow near the axes. -/
lemma IsSeamTransverse.congr_nhds (hT : IsSeamTransverse S L) (hL : L.IsFlat) (hL' : L'.IsFlat)
    (h : ∀ l, ∀ y ∈ L'.shadow, y ∈ (S l).axis →
      ∃ W, IsOpen W ∧ y ∈ W ∧ L'.shadow ∩ W = L.shadow ∩ W) :
    IsSeamTransverse S L' := by
  intro l i t X hit
  have hy : (S l).chart (X, 0) ∈ L'.shadow := FramedLink.mem_shadow.2 ⟨i, t, hit⟩
  obtain ⟨W, hW, hyW, hsh⟩ := h l _ hy ⟨(X, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨ε, η, f, hε, hη, hf, -, -, hgraph⟩ := hL.exists_graph (S l).contMDiff
    (S l).isOpenEmbedding.injective (S l).bijective_mfderiv
    ((Set.ext_iff.1 hsh _).1 ⟨hy, hyW⟩).1 (fun i' t' => hT l i' t' X)
  refine hL'.linearIndependent_of_graph (S l).contMDiff (S l).isOpenEmbedding.injective
    (S l).bijective_mfderiv (hf.differentiable (by simp))
    (U := (Icc (X - η) (X + η) ×ˢ Icc (-ε) ε) ∩ (S l).chart ⁻¹' W)
    (inter_mem (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) hε))
      ((hW.preimage (S l).contMDiff.continuous).mem_nhds hyW))
    (fun q ⟨⟨h1, h2⟩, hqW⟩ hq => ?_) hit
  exact (hgraph q.1 q.2 (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (abs_le.2 h2)).1
    ((Set.ext_iff.1 hsh _).1 ⟨hq, hqW⟩).1

omit [I.Boundaryless] [T2Space F] in
/-- A shadow that is straight near the curves in an open set around them is straight at some
height. -/
lemma exists_straight_of_inter_eq (hb : ∀ i, IsAnnularBand I (b i))
    (hcore : ∀ i t, b i (t, 0) = P.component i t) (hstr : ∀ i, L.IsStraightAt (b i) (x i))
    {W : Set F} (hW : IsOpen W) (hPW : P.support ⊆ W) (hsh : L'.shadow ∩ W = L.shadow ∩ W) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ i t s, |s| ≤ δ → (b i (t, s) ∈ L'.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n) := by
  choose r hr hrW using fun i => (hb i).exists_pos_forall_strip_mem hW fun t =>
    hPW (mem_iUnion.2 ⟨i, t, (hcore i t).symm⟩)
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ i, δ ≤ r i := by
    rcases isEmpty_or_nonempty (Fin P.numComponents) with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min r
      exact ⟨r j, hr j, hj⟩
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun i t s hs => ?_⟩
  have hw : b i (t, s) ∈ W := hrW i t s (hs.trans ((min_le_left _ _).trans (hδr i)))
  rw [← hstr i t s (hs.trans (min_le_right _ _))]
  exact ⟨fun h => ((Set.ext_iff.1 hsh _).1 ⟨h, hw⟩).1, fun h => ((Set.ext_iff.1 hsh _).2 ⟨h, hw⟩).1⟩

variable [FiniteDimensional ℝ E]

/-- **One crossing fewer.** A flat link whose shadow near the curves and the axes is, off a set in
which one crossing of an axis is replaced by a crossing that is cut out, that of a link straight in
the bands and transversal to the seams, is isotopic to such a link with fewer crossings with the
seams. -/
theorem IsSeamTransverse.exists_fewer (hT : IsSeamTransverse S L)
    (hb : ∀ i, IsAnnularBand I (b i)) (hcore : ∀ i t, b i (t, 0) = P.component i t)
    (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hx : ∀ i j, |x i j| < 1 / 8) (hL : L.IsFlat) (hstr : ∀ i, L.IsStraightAt (b i) (x i))
    {k : Fin K} {Z C N : Set F} (hZ : IsClosed Z) (hZP : Disjoint Z P.support)
    (hZS : ∀ l, l ≠ k → Disjoint Z (S l).axis) (hZk : (L.shadow ∩ (S k).axis ∩ Z).Nonempty)
    (hL₁ : L₁.shadow \ Z = L.shadow \ Z) (hL₁C : L₁.shadow ∩ (S k).axis ∩ Z ⊆ C)
    (hC : IsClosed C) (hCP : Disjoint C P.support) (hN : IsOpen N) (hPN : P.support ⊆ N)
    (hSN : ∀ l, (S l).axis ⊆ N) (hflat : L'.IsFlat)
    (hL' : L'.shadow ∩ N = (L₁.shadow \ C) ∩ N) :
    ∃ L'' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L'.IsIsotopic L'' ∧ L''.IsTransverseFlat P ∧ (∀ i, L''.IsStraightAt (b i) (x i)) ∧
      crossingNumbers P L'' = crossingNumbers P L ∧ IsSeamTransverse S L'' ∧
      seamCrossings S L'' < seamCrossings S L := by
  set W := N \ (Z ∪ C)
  have hW : IsOpen W := hN.sdiff (hZ.union hC)
  have hPW : P.support ⊆ W := fun y hy => ⟨hPN hy, fun h => h.elim
    (disjoint_left.1 hZP · hy) (disjoint_left.1 hCP · hy)⟩
  have hsh : L'.shadow ∩ W = L.shadow ∩ W := by
    ext y
    refine ⟨fun ⟨hy, hyW⟩ => ⟨?_, hyW⟩, fun ⟨hy, hyW⟩ => ⟨?_, hyW⟩⟩
    · exact ((Set.ext_iff.1 hL₁ y).1
        ⟨((Set.ext_iff.1 hL' y).1 ⟨hy, hyW.1⟩).1.1, fun h => hyW.2 (.inl h)⟩).1
    · exact ((Set.ext_iff.1 hL' y).2 ⟨⟨((Set.ext_iff.1 hL₁ y).2
        ⟨hy, fun h => hyW.2 (.inl h)⟩).1, fun h => hyW.2 (.inr h)⟩, hyW.1⟩).1
  have haxis : ∀ l, ∀ y ∈ L'.shadow, y ∈ (S l).axis → y ∈ W := fun l y hy hya => by
    obtain ⟨⟨hy₁, hyC⟩, -⟩ := (Set.ext_iff.1 hL' y).1 ⟨hy, hSN l hya⟩
    refine ⟨hSN l hya, fun h => h.elim (fun hyZ => ?_) hyC⟩
    rcases eq_or_ne l k with rfl | hlk
    · exact hyC (hL₁C ⟨⟨hy₁, hya⟩, hyZ⟩)
    · exact disjoint_left.1 (hZS l hlk) hyZ hya
  obtain ⟨δ, hδ, hδ1, hstr'⟩ := exists_straight_of_inter_eq hb hcore hstr hW hPW hsh
  have hT' : IsSeamTransverse S L' :=
    hT.congr_nhds hL hflat fun l y hy hya => ⟨W, hW, haxis l y hy hya, hsh⟩
  have hflat' : L'.IsTransverseFlat P := ⟨hflat, fun i =>
    hflat.isShadowTransverse_of_straight (hb i) (hcore i) hδ fun t s hs =>
      (hstr' i t s hs).1⟩
  have hn : crossingNumbers P L' = crossingNumbers P L := funext fun i => by
    have hi : (P.component i).range ⊆ W := (subset_iUnion _ i).trans hPW
    rw [crossingNumbers, crossingNumbers, ← inter_eq_right.2 hi, ← inter_assoc, ← inter_assoc, hsh]
  obtain ⟨L'', hiso, h₁, h₂, h₃, h₄, h₅⟩ :=
    hT'.exists_isStraightAt hb hcore hdisj hδ hδ1 hflat' hstr'
  refine ⟨L'', hiso, h₁, h₂, h₃.trans hn, h₄, h₅.trans_lt ?_⟩
  have hfin := fun l => hT.finite_shadow_inter_axis hx zero_le_one hstr l
  have hsub : ∀ l, L'.shadow ∩ (S l).axis ⊆ L.shadow ∩ (S l).axis := fun l y ⟨hy, hya⟩ =>
    ⟨((Set.ext_iff.1 hsh y).1 ⟨hy, haxis l y hy hya⟩).1, hya⟩
  refine Finset.sum_lt_sum (fun l _ => ncard_le_ncard (hsub l) (hfin l))
    ⟨k, Finset.mem_univ k, ncard_lt_ncard ⟨hsub k, fun h => ?_⟩ (hfin k)⟩
  obtain ⟨y, hy, hyZ⟩ := hZk
  exact (haxis k y (h hy).1 hy.2).2 (.inl hyZ)

variable [CompactSpace F] {genera : List ℕ} {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- **Removal of the seams.** If the curves of a diagram bound meridian discs, the vector of a link
straight in their bands and transversal to a family of seams is a combination of the vectors of
such links with the same signs and crossing numbers whose shadows miss the axes of all seams. -/
theorem collarVector_mem_span_seamFree (hE : Module.finrank ℝ E = 2)
    (hb : ∀ i, IsAnnularBand I (b i)) (hcore : ∀ i t, b i (t, 0) = P.component i t)
    (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i)) (hS : IsSeamFamily S)
    (hx : ∀ i j, |x i j| < 1 / 8) (hL : L.IsTransverseFlat P)
    (hstr : ∀ i, L.IsStraightAt (b i) (x i)) (hT : IsSeamTransverse S L) :
    collarVector hc R A (SkeinModule.mk _ R A L) ∈ Submodule.span R
      ((fun L => collarVector hc R A (SkeinModule.mk _ R A L)) '' {L' | L'.IsTransverseFlat P ∧
        collarSigns c L' = collarSigns c L ∧ crossingNumbers P L' = crossingNumbers P L ∧
        (∀ i, L'.IsStraightAt (b i) (x i)) ∧ ∀ k, Disjoint L'.shadow (S k).axis}) := by
  induction hN : seamCrossings S L using Nat.strong_induction_on generalizing L with
  | _ N ih =>
  by_cases hne : ∃ k, (L.shadow ∩ (S k).axis).Nonempty
  swap
  · simp only [not_exists, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
    exact Submodule.subset_span ⟨L, ⟨hL, rfl, rfl, hstr, hne⟩, rfl⟩
  obtain ⟨k, hk⟩ := hne
  obtain ⟨l, hl, hfinger⟩ := exists_seamFinger hb hcore hS hx hL.1 hstr hT k hk
  set i₀ := (S k).side
  set e : ℝ × ℝ → F := fun q => b i₀ (q.1, (S k).sign * (l * q.2))
  have hsign : (S k).sign * l ≠ 0 := mul_ne_zero
    (by rcases (S k).sign_eq with h | h <;> rw [h] <;> norm_num) hl.1.ne'
  have heband : IsAnnularBand I e :=
    (hb i₀).comp_height (φ := fun s => (S k).sign * (l * s))
      (contDiff_const.mul (contDiff_const.mul contDiff_id))
      (fun s s' h => mul_left_cancel₀ hsign (by simpa [mul_assoc] using h))
      fun s => by
        rw [show deriv (fun s => (S k).sign * (l * s)) s = (S k).sign * (l * 1) from
          (((hasDerivAt_id s).const_mul l).const_mul _).deriv, mul_one]
        exact hsign
  obtain ⟨D⟩ := (hd i₀).nonempty_discPlane
  obtain ⟨ρ, hρ0, hρ1, hslide⟩ := D.exists_seamSlide hE R A heband fun t => by simp [e, hcore, i₀]
  obtain ⟨L₁, Z, hiso, hflat₁, hZ, hZP, hZS, hL₁, hone, hone₁, hzone⟩ := hfinger ρ hρ0 hρ1
  set C := chordPoint e ρ '' Icc (-(6 / 5)) (6 / 5)
  have hoff : ∀ {i t s}, s ≠ 0 → b i (t, s) ∉ P.support := fun {i t s} hs h => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    rw [← hcore] at hu
    obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (hdisj hne) ⟨_, hu⟩ ⟨_, rfl⟩
    exact hs ((hb j).injective_mod _ _ hu).1.symm
  have hC : IsClosed C := (isCompact_Icc.image (heband.contMDiff.continuous.comp
    (by fun_prop))).isClosed
  have hCP : Disjoint C P.support := disjoint_left.2 fun y ⟨Y, _, hY⟩ =>
    hY ▸ hoff (mul_ne_zero (by rcases (S k).sign_eq with h | h <;> rw [h] <;> norm_num)
      (mul_ne_zero hl.1.ne' (by positivity)))
  set O := P.support ∪ ⋃ j, closure (S j).axis
  have hO : IsClosed O := (isClosed_iUnion_of_finite fun i => (((P.component i).periodic
    |>.compact_of_continuous one_ne_zero (P.component i).contMDiff_toFun.continuous)).isClosed
      ).union (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hOe : ∀ t s, 0 < s → s ≤ 1 → e (t, s) ∈ O → Int.fract t = 1 / 2 := by
    intro t s hs0 hs1 h
    have hls : l * s ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hl.1 hs0,
      (mul_le_of_le_one_left hs0.le hl.2).trans hs1⟩
    have hne : (S k).sign * (l * s) ≠ 0 := mul_ne_zero
      (by rcases (S k).sign_eq with h | h <;> rw [h] <;> norm_num) hls.1.ne'
    rcases h.resolve_left (hoff hne) |> mem_iUnion.1 with ⟨j, hj⟩
    rcases (S j).closure_axis hj with hj | hj
    · rcases eq_or_ne j k with rfl | hjk
      · exact (S j).axis_end t _ hls hj
      · exact absurd (image_subset_range _ _ hj) (hS.alone k j hjk t _ hls)
    · obtain ⟨i, ⟨u, v⟩, ⟨-, rfl : v = 0⟩, hq⟩ := mem_iUnion.1 hj
      exact absurd (show _ ∈ P.support from mem_iUnion.2 ⟨i, u, (hcore i u).symm.trans hq⟩)
        (hoff hne)
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  refine Submodule.span_le.2 ?_ (hslide L₁ hflat₁ _ (x i₀) (hx i₀) hzone O hO hOe)
  rintro _ ⟨L', ⟨hflat, hσ, N', hN', hON, hsh⟩, rfl⟩
  obtain ⟨L'', hiso', h₁, h₂, h₃, h₄, h₅⟩ := hT.exists_fewer hb hcore hdisj hx hL.1 hstr
    hZ hZP hZS (nonempty_of_ncard_ne_zero (by rw [hone]; norm_num)) hL₁ (hone₁.trans_subset
      (singleton_subset_iff.2 (show b i₀ _ ∈ C from
        ⟨0, by norm_num, by simp [e, chordPoint, mul_comm ρ]⟩)))
    hC hCP hN'
    (subset_union_left.trans hON)
    (fun j => (subset_closure.trans (subset_iUnion (fun j => closure (S j).axis) j)).trans
      (subset_union_right.trans hON))
    hflat hsh
  have hσ'' : collarSigns c L'' = collarSigns c L := by
    rw [← collarSigns_eq_of_isIsotopic hc hiso', hσ, ← collarSigns_eq_of_isIsotopic hc hiso]
  simp only [SetLike.mem_coe]
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso']
  have := ih _ (hN ▸ h₅) h₁ h₂ h₄ rfl
  rwa [hσ'', h₃] at this

end Canon

end
