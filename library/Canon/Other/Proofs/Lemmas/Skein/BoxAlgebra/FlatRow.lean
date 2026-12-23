import Canon.Other.Proofs.Lemmas.Skein.Encircling.GraphPath
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Window
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.WindowTangle
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscResolution
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnTransport

/-!
# Rows of strands in a window of an interval bundle

A link is flat at a row in a window when it is framed along the fibres and runs over the window
only in straight lines outside the box of the window, which go on inside it to a row of straight
strands. A flat tangle of a matching may replace the strands; such links have regular shadows and
no crossing over the window, so they are states over a disc round the box.

## Main definitions

* `Canon.Skein.BoxAlgebra.IsFlatRow`
* `Canon.Skein.BoxAlgebra.Realises`

## Main results

* `Canon.Skein.BoxAlgebra.Realises.isRegularShadow`
* `Canon.Skein.BoxAlgebra.Realises.isState`
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

/-- The straight lines through the positions `x` outside the levels of the box. -/
def rowTails {N : ℕ} (x : Fin N → ℝ) : Set (ℝ × ℝ) := {z | 1 ≤ |z.2| ∧ ∃ i, z.1 = x i}

/-- The point of space at height zero over a point of the plane. -/
def flatPt (z : ℝ × ℝ) : Space := graphPt (z.1, 0) z.2

@[simp] lemma planeProj_flatPt (z : ℝ × ℝ) : planeProj (flatPt z) = z := rfl

lemma continuous_flatPt : Continuous flatPt := by
  unfold flatPt graphPt; fun_prop

/-- A point of space at height zero is the flat point over its shadow. -/
lemma flatPt_planeProj {q : Space} (h : q 2 = 0) : flatPt (planeProj q) = q := by
  ext i; fin_cases i <;> simp [flatPt, planeProj, graphPt, h]

lemma mem_planarLift_iff {S : Set (ℝ × ℝ)} {q : Space × Space} :
    q ∈ planarLift S ↔ ∃ z ∈ S, q = (flatPt z, vertical) :=
  ⟨fun ⟨hS, h2, hv⟩ => ⟨_, hS, Prod.ext (flatPt_planeProj h2).symm hv⟩,
    fun ⟨_, hz, e⟩ => e ▸ ⟨hz, rfl, rfl⟩⟩

lemma flatPt_mem_modelBox_iff {z : ℝ × ℝ} : flatPt z ∈ modelBox ↔ |z.1| < 1 ∧ |z.2| < 1 := by
  rw [flatPt, graphPt_mem_modelBox]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- A row of strands in a window: the framed points `C` lie along the fibres, over the window
they are the straight lines of the row outside the box, and the straight strands in the box
complete them to a link with regular shadow. -/
structure IsFlatRow (W : FibreWindow I o p) (C : Set (TangentBundle J M)) {N : ℕ}
    (x : Fin N → ℝ) : Prop where
  abs_lt : ∀ i, |x i| < 1
  strictMono : StrictMono x
  vertical : ∀ z ∈ C, differential J I p z.proj z.2 = 0
  over : {z ∈ C | p z.proj ∈ range W.base} = framed J W.space '' planarLift (rowTails x)
  exists_link : ∃ L, L.IsRegularShadow I p ∧
    HoldsInBox W.space C (lineSet (Finset.univ.image x)) L

/-- The link has the rest `C` outside the box and in it a flat tangle of the matching with `c`
circles. -/
def Realises (W : FibreWindow I o p) (C : Set (TangentBundle J M)) {N : ℕ} (x : Fin N → ℝ)
    (D : PlanarMatching N N) (c : ℕ) (L : FramedLink J M) : Prop :=
  ∃ T, IsPlanarTangle x x (-1) 1 T D c ∧ (∀ z ∈ T, |z.1| < 1) ∧
    HoldsInBox W.space C (planarLift T) L

variable {W : FibreWindow I o p} {C : Set (TangentBundle J M)} {N : ℕ} {x : Fin N → ℝ}
  {D : PlanarMatching N N} {c : ℕ} {L : FramedLink J M} {T : Set (ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The vertical framing of the window lies along the fibres. -/
lemma differential_framed_vertical (hp : IsLineFibred I J p) (q : Space) :
    differential J I p (framed J W.space (q, vertical)).proj
      (framed J W.space (q, vertical)).2 = 0 := by
  let P : Space →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have hP : differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q (vertical : Space) = (0 : ℝ × ℝ) := by
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q vertical = 0
    rw [mfderiv_eq_fderiv, show planeProj = ⇑P from rfl, P.fderiv]
    exact (show P vertical = 0 from Prod.ext (by simp [P, vertical]) (by simp [P, vertical]))
  exact (W.differential_space hp q vertical).trans
    ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _) hP).trans (_root_.map_zero _))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The straight strands are a flat tangle of the identity. -/
theorem IsFlatRow.exists_realises_id (h : IsFlatRow W C x) :
    ∃ L, L.IsRegularShadow I p ∧ Realises W C x (PlanarMatching.id N) 0 L := by
  obtain ⟨L, hr, hL⟩ := h.exists_link
  refine ⟨L, hr, ⋃ i, graphPiece (fun _ => x i) (-1) 1,
    isPlanarTangle_graphs (by norm_num) (fun _ => continuousOn_const)
      fun _ _ => h.strictMono.injective, fun z hz => ?_, hL.congr ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [(mem_graphPiece.1 hi).2]
    exact h.abs_lt i
  · rw [show lineSet (Finset.univ.image x) = planarLift {z | ∃ i, z.1 = x i} by
      ext q; simp [lineSet, planarLift, eq_comm]]
    refine inBox_planarLift_congr fun z _ hz => ?_
    simp only [mem_iUnion, mem_graphPiece, mem_Icc, mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, abs_le.1 hz.le, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A tangle in the box meets the two sides of its strip only on the lines of the row. -/
lemma mem_rowTails_of_one_le (hT : IsPlanarTangle x x (-1) 1 T D c) {z : ℝ × ℝ} (hz : z ∈ T)
    (h : 1 ≤ |z.2|) : z ∈ rowTails x := by
  obtain ⟨h0, h1⟩ := hT.level_mem hz
  rcases le_abs.1 h with e | e
  · obtain ⟨i, rfl⟩ := hT.eq_high (by norm_num) hz (le_antisymm h1 e)
    exact ⟨h, i, rfl⟩
  · obtain ⟨i, rfl⟩ := hT.eq_low (by norm_num) hz (le_antisymm (by linarith) h0)
    exact ⟨h, i, rfl⟩

namespace Realises

section

variable (hT : IsPlanarTangle x x (-1) 1 T D c) (hT1 : ∀ z ∈ T, |z.1| < 1)
  (hL : HoldsInBox W.space C (planarLift T) L)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
include hT hT1 hL in
/-- Over the window the link consists of the tangle and the straight lines. -/
lemma over_eq (hC : IsFlatRow W C x) :
    {z ∈ L.support | p z.proj ∈ range W.base} =
      framed J W.space '' planarLift (T ∪ rowTails x) := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hr⟩
    rcases hL.2.subset hz with hz | ⟨q, hq, rfl⟩
    · exact image_mono (fun q hq => (⟨.inr hq.1, hq.2⟩ : q ∈ planarLift (T ∪ rowTails x)))
        (hC.over.subset ⟨hz, hr⟩)
    · exact mem_image_of_mem _
        (show q ∈ planarLift (T ∪ rowTails x) from ⟨.inl hq.1.1, hq.1.2⟩)
  · rintro _ ⟨q, hq, rfl⟩
    have hr : p (framed J W.space q).proj ∈ range W.base := ⟨_, (W.proj_space q.1).symm⟩
    obtain ⟨z, hz, rfl⟩ := mem_planarLift_iff.1 hq
    by_cases h1 : 1 ≤ |z.2|
    · have ht : z ∈ rowTails x := hz.elim (fun h => mem_rowTails_of_one_le hT h h1) id
      exact ⟨hL.2.symm.subset (.inl (hC.over.symm.subset
        (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨z, ht, rfl⟩))).1), hr⟩
    · have hzT : z ∈ T := hz.resolve_right fun h => h1 h.1
      exact ⟨hL.framed_mem (mem_planarLift_iff.2 ⟨z, hzT, rfl⟩)
        (flatPt_mem_modelBox_iff.2 ⟨hT1 z hzT, not_le.1 h1⟩), hr⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
include hT hT1 hL in
/-- Over the window the points of the link are flat. -/
lemma image_over_eq (hC : IsFlatRow W C x) :
    L.image ∩ p ⁻¹' range W.base = W.space '' (flatPt '' (T ∪ rowTails x)) := by
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hr⟩
    obtain ⟨q, hq, rfl⟩ := (over_eq hT hT1 hL hC).subset ⟨hz, hr⟩
    obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
    exact ⟨_, mem_image_of_mem _ hw, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (over_eq hT hT1 hL hC).symm.subset
      (mem_image_of_mem (framed J W.space) (mem_planarLift_iff.2 ⟨w, hw, rfl⟩))
    exact ⟨mem_image_of_mem _ h1, h2⟩

end

variable (hC : IsFlatRow W C x) (h : Realises W C x D c L)
include hC h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Two points of the link over one point of the window are equal. -/
lemma eq_of_proj_eq {y z : M} (hy : y ∈ L.image) (hz : z ∈ L.image) (e : p y = p z)
    (hr : p y ∈ range W.base) : y = z := by
  obtain ⟨T, hT, hT1, hL⟩ := h
  obtain ⟨_, ⟨a, -, rfl⟩, rfl⟩ := (image_over_eq hT hT1 hL hC).subset ⟨hy, hr⟩
  obtain ⟨_, ⟨b, -, rfl⟩, rfl⟩ :=
    (image_over_eq hT hT1 hL hC).subset ⟨hz, show p z ∈ range W.base from e ▸ hr⟩
  have hab : planeProj (flatPt a) = planeProj (flatPt b) :=
    W.planeProj_eq (e.trans (W.proj_space _))
  rw [planeProj_flatPt, planeProj_flatPt] at hab
  rw [hab]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The link is framed along the fibres. -/
lemma differential_support (hp : IsLineFibred I J p) :
    ∀ z ∈ L.support, differential J I p z.proj z.2 = 0 := by
  obtain ⟨T, -, -, hL⟩ := h
  intro z hz
  rcases hL.2.subset hz with hz | ⟨q, hq, rfl⟩
  · exact hC.vertical z hz
  · obtain ⟨w, -, rfl⟩ := mem_planarLift_iff.1 hq.1
    exact differential_framed_vertical hp _

variable [T2Space F] [T2Space M]

omit [T2Space F] [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link that realises a matching at a flat row has regular shadow. -/
theorem isRegularShadow (hp : IsLineFibred I J p) : L.IsRegularShadow I p := by
  obtain ⟨L₀, hr₀, hL₀⟩ := hC.exists_link
  have hC₀ : TotalSpace.proj '' C ⊆ L₀.image := image_mono fun z hz => hL₀.2.symm.subset (.inl hz)
  have hout : ∀ y ∈ L.image, p y ∉ range W.base → y ∈ L₀.image := by
    obtain ⟨T, -, -, hL⟩ := h
    rintro _ ⟨z, hz, rfl⟩ hr
    rcases hL.2.subset hz with hz | ⟨q, -, rfl⟩
    · exact hC₀ (mem_image_of_mem _ hz)
    · exact absurd ⟨_, (W.proj_space q.1).symm⟩ hr
  have hnear : ∀ i t, p (L.curve i t) ∉ range W.base →
      ∀ᶠ u in 𝓝 t, L.curve i u ∈ L₀.image := by
    intro i t ht
    obtain ⟨T, -, -, hL⟩ := h
    set K := W.space '' (flatPt '' (Icc (-1) 1 ×ˢ Icc (-1) 1))
    have hK : IsClosed K := (((isCompact_Icc.prod isCompact_Icc).image continuous_flatPt).image
      W.isPositiveEmbedding.1.continuous).isClosed
    have hn : L.curve i t ∉ K := fun ⟨q, _, e⟩ => ht ⟨_, e ▸ (W.proj_space q).symm⟩
    filter_upwards [(L.continuous_curve i).continuousAt.eventually_mem
      (hK.isOpen_compl.mem_nhds hn)] with u hu
    obtain ⟨z, hz, e⟩ := FramedLink.mem_image_iff.2 ⟨i, u, rfl⟩
    rcases hL.2.subset hz with hz | ⟨q, ⟨hq, hb⟩, rfl⟩
    · exact hC₀ ⟨z, hz, e⟩
    · obtain ⟨w, -, rfl⟩ := mem_planarLift_iff.1 hq
      obtain ⟨h0, h1⟩ := flatPt_mem_modelBox_iff.1 hb
      exact absurd ⟨_, mem_image_of_mem _ ⟨abs_le.1 h0.le, abs_le.1 h1.le⟩, e⟩ hu
  refine ⟨fun i t => ?_, fun i t hv => ?_, fun i j a b e hne => ?_,
    fun y hy z hz w hw hyz hyw => ?_⟩
  · by_cases hr : p (L.curve i t) ∈ range W.base
    · obtain ⟨z, hz⟩ := hr
      exact hz ▸ (W.isSurfaceWindow.2.2 z).1
    · obtain ⟨j, u, e⟩ := FramedLink.mem_image_iff.1
        (hout _ (FramedLink.mem_image_iff.2 ⟨i, t, rfl⟩) hr)
      exact e ▸ hr₀.isInteriorPoint j u
  · have hli := L.isFramedLinkBand.independent i t
    obtain ⟨k, hk⟩ := hp.exists_smul_eq (hli.ne_zero (1 : Fin 2))
      (h.differential_support hC hp _ (mem_iUnion.2 ⟨i, t, rfl⟩))
      ((shadowVelocity_eq_differential hp.contMDiff i t).symm.trans hv)
    obtain ⟨h1, -⟩ := LinearIndependent.pair_iff.1 hli 1 (-k)
      (by rw [one_smul, neg_smul]; exact (add_neg_eq_zero).2 hk.symm)
    exact one_ne_zero h1
  · have hr : p (L.curve i a) ∉ range W.base := fun hr => hne (h.eq_of_proj_eq hC
      (FramedLink.mem_image_iff.2 ⟨i, a, rfl⟩) (FramedLink.mem_image_iff.2 ⟨j, b, rfl⟩) e hr)
    obtain ⟨i', a', ea, k, hk, hva⟩ :=
      FramedLink.exists_shadowVelocity_smul hp.contMDiff (hnear i a hr)
    obtain ⟨j', b', eb, d, hd, hvb⟩ :=
      FramedLink.exists_shadowVelocity_smul hp.contMDiff (hnear j b (e ▸ hr))
    rw [hva, hvb]
    have hli := hr₀.transverse i' j' a' b' (by rw [ea, eb, e]) (by rwa [ea, eb])
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro u v huv
    obtain ⟨hu, hv⟩ := hli (u * k) (v * d) (by simpa [smul_smul] using huv)
    exact ⟨(mul_eq_zero.1 hu).resolve_right hk, (mul_eq_zero.1 hv).resolve_right hd⟩
  · by_cases hr : p y ∈ range W.base
    · exact .inl (h.eq_of_proj_eq hC hy hz hyz hr)
    · exact hr₀.noTriple y (hout y hy hr) z (hout z hz (hyz ▸ hr)) w (hout w hw (hyw ▸ hr)) hyz hyw

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The link has no crossing over the window. -/
lemma notMem_range_of_mem_shadowCrossings {a : F} (ha : a ∈ L.shadowCrossings p) :
    a ∉ range W.base := by
  obtain ⟨y, hy, z, hz, hne, rfl, e⟩ := ha
  exact fun hr => hne (h.eq_of_proj_eq hC hy hz e.symm hr)

end Realises

/-! ### The disc round the box -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The window read in coordinates twice as fine. -/
theorem exists_coarse (W : FibreWindow I o p) :
    ∃ W' : FibreWindow I o p, range W'.base = range W.base ∧
      (∀ q, W'.space q = W.space ((2 : ℝ) • q)) ∧
      ∀ a q, W.space q ∈ W'.tube a ↔ axisDistSq q ≤ 4 * a ^ 2 := by
  let P : ℝ × ℝ →L[ℝ] ℝ × ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ _
  have hP : ∀ z, fderiv ℝ (⇑P) z = P := fun z => P.fderiv
  obtain ⟨W', hb, hs⟩ := W.exists_reparam (P := P) (h := fun _ => 0) (κ := 2) P.contDiff
    (fun a b e => smul_right_injective (ℝ × ℝ) (two_ne_zero : (2 : ℝ) ≠ 0) e)
    (fun z a b e => by
      rw [hP] at e; exact smul_right_injective (ℝ × ℝ) (two_ne_zero : (2 : ℝ) ≠ 0) e)
    (by rw [hP]; simp [P])
    contDiff_const two_pos
  have hspace : ∀ q, W'.space q = W.space ((2 : ℝ) • q) := fun q => by
    rw [hs, comp_apply]
    congr 1
    ext i; fin_cases i <;> simp [verticalShear, P, planeProj]
  refine ⟨W', ?_, hspace, fun a q => ?_⟩
  · rw [hb]
    refine Surjective.range_comp (fun z => ⟨(1 / 2 : ℝ) • z, ?_⟩) _
    simp [P, smul_smul]
  · constructor
    · rintro ⟨q', hq', e⟩
      obtain rfl : (2 : ℝ) • q' = q := W.isPositiveEmbedding.1.injective (hspace q' ▸ e)
      have e4 : axisDistSq ((2 : ℝ) • q') = 4 * axisDistSq q' := by
        simp [axisDistSq]; ring
      rw [e4]
      exact mul_le_mul_of_nonneg_left hq' (by norm_num)
    · intro hq
      refine ⟨(1 / 2 : ℝ) • q, ?_, by rw [hspace, smul_smul]; norm_num⟩
      show axisDistSq ((1 / 2 : ℝ) • q) ≤ a ^ 2
      have e4 : axisDistSq ((1 / 2 : ℝ) • q) = axisDistSq q / 4 := by
        simp [axisDistSq]; ring
      rw [e4]
      linarith

variable [T2Space F] [T2Space M] {W' : FibreWindow I o p} {L₀ : FramedLink J M}
  (hrange : range W'.base = range W.base) (hspace : ∀ q, W'.space q = W.space ((2 : ℝ) • q))
  (htube : ∀ a q, W.space q ∈ W'.tube a ↔ axisDistSq q ≤ 4 * a ^ 2)
include hrange htube

omit [T2Space F] [T2Space M] [IsManifold I ∞ F] [FiniteDimensional ℝ E] in
include hspace in
/-- A link with regular shadow that over the window lies in the box and on finitely many straight
lines beyond it crosses the annulus round the box monotonely. -/
theorem isCollared_of_lines (hreg : L.IsRegularShadow I p) {X : Set ℝ} (hX : X.Finite)
    (hX1 : ∀ a ∈ X, |a| < 1) {S : Set (ℝ × ℝ)}
    (hover : L.image ∩ p ⁻¹' range W.base = W.space '' (flatPt '' S))
    (hS : ∀ w ∈ S, |w.1| < 1 ∧ |w.2| ≤ 1 ∨ 1 ≤ |w.2| ∧ w.1 ∈ X) :
    W'.IsCollared (3 / 4) L := by
  intro i t ht htr
  have hr : p (L.curve i t) ∈ range W.base := hrange ▸ W'.proj_mem_range_of_mem_tube ht
  set g := W.coord L i
  have hg : W.space (g t) = L.curve i t := W.space_coord L hr
  have hflat : ∀ u, p (L.curve i u) ∈ range W.base → planeProj (g u) ∈ S := fun u hu => by
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hover.subset
      ⟨FramedLink.mem_image_iff.2 ⟨i, u, rfl⟩, hu⟩
    rwa [show g u = flatPt w from W.isPositiveEmbedding.1.injective
      ((W.space_coord L hu).trans e.symm), planeProj_flatPt]
  have hbig : 9 / 4 < g t 0 ^ 2 + g t 1 ^ 2 := by
    by_contra hle
    refine htr (hg ▸ (htube _ _).2 ?_)
    show g t 0 ^ 2 + g t 1 ^ 2 ≤ _
    linarith
  have hlev : 1 < |g t 1| := by
    rcases hS _ (hflat t hr) with ⟨a1, a2⟩ | ⟨-, hj⟩
    · obtain ⟨a1, a1'⟩ := abs_lt.1 a1
      obtain ⟨b1, b2⟩ := abs_le.1 a2
      simp only [planeProj] at a1 a1' b1 b2
      nlinarith
    · simp only [planeProj] at hj
      obtain ⟨a1, a2⟩ := abs_lt.1 (hX1 _ hj)
      by_contra hle
      obtain ⟨b1, b2⟩ := abs_le.1 (not_lt.1 hle)
      nlinarith
  have hgc : ContDiffAt ℝ ∞ g t := W.contDiffAt_coord L hr
  have hev : ∀ᶠ u in 𝓝 t, p (L.curve i u) ∈ range W.base ∧ g u 0 = g t 0 := by
    have hb : ∀ᶠ u in 𝓝 t, p (L.curve i u) ∈ range W.base :=
      ((L.continuous_curve i).continuousAt.eventually_mem
        (W.isPositiveEmbedding.1.isOpen_range.mem_nhds ⟨_, hg⟩)).mono fun u hu => by
          rwa [W.range_space] at hu
    have hc0 : ContinuousAt (fun u => g u 0) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp hgc.continuousAt
    have hc1 : ContinuousAt (fun u => |g u 1|) t :=
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).continuousAt.comp
        hgc.continuousAt
    filter_upwards [hb, hc1.eventually (lt_mem_nhds hlev),
      hc0.eventually_mem ((hX.sdiff).isClosed.isOpen_compl.mem_nhds
        (show g t 0 ∉ X \ {g t 0} from fun h => h.2 rfl))] with u hu h1 h0
    refine ⟨hu, ?_⟩
    rcases hS _ (hflat u hu) with ⟨-, hm⟩ | ⟨-, hj⟩
    · exact absurd hm (not_le.2 h1)
    · by_contra hne
      exact h0 ⟨hj, hne⟩
  have hd1 : HasDerivAt (fun u => g u 1) (deriv (fun u => g u 1) t) t :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp t hgc).differentiableAt
      (by simp)).hasDerivAt
  have hne : deriv (fun u => g u 1) t ≠ 0 := fun h0 => by
    refine hreg.immersed i t ?_
    rw [W.shadowVelocity_eq L (hev.mono fun u hu => hu.1)]
    have hpl : deriv (fun u => planeProj (g u)) t = 0 := by
      have he : (fun u => planeProj (g u)) =ᶠ[𝓝 t] fun u => ((g t 0, g u 1) : ℝ × ℝ) :=
        hev.mono fun u hu => Prod.ext hu.2 rfl
      rw [he.deriv_eq, ((hasDerivAt_const t (g t 0)).prodMk hd1).deriv, h0]
      rfl
    exact (congrArg _ hpl).trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _))
  have heq : (fun u => axisDistSq (W'.coord L i u)) =ᶠ[𝓝 t]
      fun u => (g t 0 ^ 2 + g u 1 ^ 2) / 4 := hev.mono fun u ⟨hu, hu0⟩ => by
    have hc : W'.coord L i u = (1 / 2 : ℝ) • g u := W'.isPositiveEmbedding.1.injective (by
      rw [W'.space_coord L (hrange ▸ hu), hspace, smul_smul]
      norm_num
      exact (W.space_coord L hu).symm)
    simp only [hc, axisDistSq, PiLp.smul_apply, smul_eq_mul, hu0]
    ring
  have hd2 : HasDerivAt (fun u => (g t 0 ^ 2 + g u 1 ^ 2) / 4) _ t :=
    ((hd1.pow 2).const_add (g t 0 ^ 2)).div_const 4
  rw [heq.deriv_eq, hd2.deriv]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ne_eq, div_eq_zero_iff, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, or_false]
  exact not_or.2 ⟨fun e => by rw [e] at hlev; norm_num at hlev, hne⟩

namespace Realises

omit [T2Space F] [IsManifold I ∞ F] [FiniteDimensional ℝ E] in
/-- The link is a state over the disc round the box. -/
theorem isState (hp : IsLineFibred I J p) (hC : IsFlatRow W C x) (h₀ : Realises W C x
    (PlanarMatching.id N) 0 L₀) (h : Realises W C x D c L) :
    W'.IsState (3 / 4) L₀ L ∧ W'.IsSimpleOverDisc L := by
  have key : ∀ {D : PlanarMatching N N} {c : ℕ} {L : FramedLink J M}, Realises W C x D c L →
      L.support \ TotalSpace.proj ⁻¹' W'.tube (3 / 4) =
        C \ TotalSpace.proj ⁻¹' W'.tube (3 / 4) := by
    rintro D c L ⟨T, -, -, hL⟩
    rw [hL.2, union_sdiff_distrib, (sdiff_eq_empty (s := framed J W.space '' _)).2 ?_, union_empty]
    rintro _ ⟨q, ⟨hq, hb⟩, rfl⟩
    refine (htube (3 / 4) q.1).2 ?_
    show q.1 0 ^ 2 + q.1 1 ^ 2 ≤ _
    nlinarith [abs_lt.1 (hb 0), abs_lt.1 (hb 1)]
  refine ⟨⟨h.isRegularShadow hC hp, (key h₀).trans (key h).symm, fun a ha hd => ?_⟩,
    fun y hy z hz e => h.eq_of_proj_eq hC hy.1 hz.1 e ?_⟩
  · exact absurd (hrange ▸ image_subset_range _ _ hd) (h.notMem_range_of_mem_shadowCrossings hC ha)
  · exact hrange ▸ W'.proj_mem_range_of_mem_tube hy.2

omit [T2Space F] [IsManifold I ∞ F] [FiniteDimensional ℝ E] in
include hspace in
/-- The straight lines cross the annulus round the box monotonely. -/
theorem isCollared (hp : IsLineFibred I J p) (hC : IsFlatRow W C x) (h : Realises W C x D c L) :
    W'.IsCollared (3 / 4) L := by
  have hreg := h.isRegularShadow hC hp
  obtain ⟨T, hT, hT1, hL⟩ := h
  refine isCollared_of_lines hrange hspace htube hreg (finite_range x)
    (forall_mem_range.2 hC.abs_lt) (image_over_eq hT hT1 hL hC) ?_
  rintro w (hw | ⟨h1, j, hj⟩)
  exacts [.inl ⟨hT1 w hw, abs_le.2 (hT.level_mem hw)⟩, .inr ⟨h1, j, hj.symm⟩]

end Realises

end Canon.Skein.BoxAlgebra
