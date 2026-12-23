import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CrossingTransition
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Resolution
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.WindowMove

/-!
# Resolutions of crossings in windows

A window resolves a crossing of a link when, up to a change of framing that keeps the half turns,
the link is the crossing there and two further links are its smoothings. The three links have the
same points outside the core square, the smoothings have all crossings of the link but one, and a
smaller window is a crossing window of the link whose disc contains the core square.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The reflection in the second coordinate exchanges the two smoothings and keeps the crossing. -/
lemma flipSecond_mem_iff (q : EuclideanSpace ℝ (Fin 3)) :
    (flipSecond q ∈ smoothingModelA ↔ q ∈ smoothingModelB) ∧
      (flipSecond q ∈ crossingModel ↔ q ∈ crossingModel) ∧
      (flipSecond q ∈ modelBox ↔ q ∈ modelBox) ∧
      (flipSecond q ∈ smoothingCore ↔ q ∈ smoothingCore) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [flipSecond, smoothingModelA, smoothingModelB, ← sub_eq_add_neg]
  · simp [flipSecond, crossingModel]
  · simp [flipSecond, modelBox, Fin.forall_fin_succ]
  · simp [flipSecond, smoothingCore]

/-- Outside the middle both smoothings run along the crossing. -/
lemma mem_smoothing_iff_of_notMem_core {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ modelBox)
    (hc : q ∉ smoothingCore) :
    (q ∈ smoothingModelA ↔ q ∈ crossingModel) ∧ (q ∈ smoothingModelB ↔ q ∈ crossingModel) := by
  have key : ∀ {q}, q ∈ modelBox → q ∉ smoothingCore →
      (q ∈ smoothingModelA ↔ q ∈ crossingModel) := fun {q} hq hc => by
    have h := Set.ext_iff.1 crossingModel_diff_core q
    simp only [Set.mem_sdiff, mem_inter_iff, hq, hc, and_true, not_false_eq_true] at h
    exact h.symm
  obtain ⟨hB, hX, hb, hcc⟩ := flipSecond_mem_iff q
  exact ⟨key hq hc, by rw [← hB, ← hX]; exact key (hb.2 hq) (hcc.not.2 hc)⟩

/-- A point of the crossing over the cube's square lies in the cube. -/
lemma mem_modelBox_of_mem_crossingModel {q : EuclideanSpace ℝ (Fin 3)} (h : q ∈ crossingModel)
    (h0 : |q 0| < 1) (h1 : |q 1| < 1) : q ∈ modelBox := fun i => by
  fin_cases i
  · exact h0
  · exact h1
  · show |q 2| < 1
    rcases h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le (q 0 ^ 2)]
    · norm_num

end Canon.Skein

namespace Canon.FibreWindow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- The window resolves a crossing: over it the link has the points of the crossing and, up to a
change of framing keeping the half turns, it agrees there with the crossing, and the other two
links with its smoothings. -/
structure IsResolution (W : FibreWindow I o p) (w : TurnForms o) (L LA LB : FramedLink J M) :
    Prop where
  agrees : ∃ (K : Set (TangentBundle J M)) (L₁ : FramedLink J M), L₁.image = L.image ∧
    halfTurns I w p L₁ = halfTurns I w p L ∧ AgreesWith W.space K crossingModel L₁ ∧
    AgreesWith W.space K smoothingModelA LA ∧ AgreesWith W.space K smoothingModelB LB
  over : ∀ y ∈ L.image, p y ∈ range W.base → y ∈ W.space '' crossingModel

variable {W : FibreWindow I o p} {w : TurnForms o} {L L₁ LA LB L' : FramedLink J M}
  {K : Set (TangentBundle J M)} {S : Set (EuclideanSpace ℝ (Fin 3))}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A model that runs along the crossing outside the middle leaves the link as it is outside the
core square. -/
lemma image_diff_eq_of_agreesWith
    (hS : ∀ q ∈ modelBox, q ∉ smoothingCore → (q ∈ S ↔ q ∈ crossingModel))
    (h₁ : AgreesWith W.space K crossingModel L) (h' : AgreesWith W.space K S L') :
    L.image \ p ⁻¹' (W.base '' coreSquare) = L'.image \ p ⁻¹' (W.base '' coreSquare) := by
  have hcore : ∀ q, W.space q ∉ p ⁻¹' (W.base '' coreSquare) → q ∉ smoothingCore :=
    fun q hq hc => hq ⟨planeProj q, ⟨hc.1, hc.2.1⟩, (W.proj_space q).symm⟩
  rw [image_of_agreesWith h₁, image_of_agreesWith h', union_sdiff_distrib, union_sdiff_distrib]
  congr 1
  ext y
  constructor <;> rintro ⟨⟨q, ⟨hq, hb⟩, rfl⟩, hy⟩
  exacts [⟨⟨q, ⟨(hS q hb (hcore q hy)).2 hq, hb⟩, rfl⟩, hy⟩,
    ⟨⟨q, ⟨(hS q hb (hcore q hy)).1 hq, hb⟩, rfl⟩, hy⟩]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Outside the core square both smoothings have the points of the link. -/
theorem IsResolution.image_diff_eq (h : W.IsResolution w L LA LB) :
    L.image \ p ⁻¹' (W.base '' coreSquare) = LA.image \ p ⁻¹' (W.base '' coreSquare) ∧
      L.image \ p ⁻¹' (W.base '' coreSquare) = LB.image \ p ⁻¹' (W.base '' coreSquare) := by
  obtain ⟨K, L₁, himg, -, h₁, hA, hB⟩ := h.agrees
  rw [← himg]
  exact ⟨image_diff_eq_of_agreesWith (fun q hb hc => (mem_smoothing_iff_of_notMem_core hb hc).1)
      h₁ hA,
    image_diff_eq_of_agreesWith (fun q hb hc => (mem_smoothing_iff_of_notMem_core hb hc).2) h₁ hB⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The link has a crossing at the centre. -/
theorem IsResolution.centre_mem (h : W.IsResolution w L LA LB) :
    W.base 0 ∈ L.shadowCrossings p := by
  obtain ⟨K, L₁, himg, -, h₁, -, -⟩ := h.agrees
  have hmem : ∀ q ∈ crossingModel, |q 0| < 1 → |q 1| < 1 → W.space q ∈ L.image :=
    fun q hq h0 h1 => by
      rw [← himg, image_of_agreesWith h₁]
      exact .inr ⟨q, ⟨hq, mem_modelBox_of_mem_crossingModel hq h0 h1⟩, rfl⟩
  refine ⟨_, hmem !₂[0, 0, bend ((0 : ℝ) ^ 2)] (.inl ⟨by simp, by simp⟩) (by simp) (by simp),
    _, hmem !₂[0, 0, 0] (.inr ⟨by simp, by simp⟩) (by simp) (by simp), fun e => ?_, ?_, ?_⟩
  · have := congrArg (· 2) (W.isPositiveEmbedding.1.injective e)
    simp only [Matrix.cons_val] at this
    exact (bend_pos (s := (0 : ℝ) ^ 2) (by norm_num)).ne' this
  all_goals rw [W.proj_space]; exact congrArg W.base (by simp [planeProj, Prod.mk_zero_zero])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Over the window the link crosses itself at the centre only. -/
theorem IsResolution.eq_of_mem_shadowCrossings (h : W.IsResolution w L LA LB) {x : F}
    (hx : x ∈ L.shadowCrossings p) (hW : x ∈ range W.base) : x = W.base 0 := by
  obtain ⟨y, hy, z, hz, hne, rfl, e⟩ := hx
  obtain ⟨a, ha, rfl⟩ := h.over y hy hW
  obtain ⟨b, hb, rfl⟩ := h.over z hz (by rw [e]; exact hW)
  have hab : planeProj b = planeProj a := W.planeProj_eq (by rw [e, W.proj_space])
  simp only [planeProj, Prod.ext_iff] at hab
  rw [W.proj_space]
  refine congrArg W.base ?_
  have hsame : ¬(a 2 = b 2) := fun h2 => hne <| congrArg W.space <| by
    ext i; fin_cases i
    exacts [hab.1.symm, hab.2.symm, h2]
  rcases ha, hb with ⟨⟨ha1, ha2⟩ | ⟨ha0, ha2⟩, ⟨hb1, hb2⟩ | ⟨hb0, hb2⟩⟩
  · exact absurd (by rw [ha2, hb2, hab.1]) hsame
  · exact Prod.ext (hab.1.symm.trans hb0) ha1
  · exact Prod.ext ha0 (hab.2.symm.trans hb1)
  · exact absurd (ha2.trans hb2.symm) hsame

variable [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Both smoothings have regular shadows, with the crossings of the link other than the centre. -/
theorem IsResolution.isRegularShadow (h : W.IsResolution w L LA LB) (hp : ContMDiff J I ∞ p)
    (hr : L.IsRegularShadow I p) :
    (LA.IsRegularShadow I p ∧ LA.shadowCrossings p = L.shadowCrossings p \ {W.base 0}) ∧
      LB.IsRegularShadow I p ∧ LB.shadowCrossings p = L.shadowCrossings p \ {W.base 0} := by
  obtain ⟨hA', hB'⟩ := h.image_diff_eq
  obtain ⟨K, L₁, himg, -, h₁, hA, hB⟩ := h.agrees
  have hr₁ := hr.of_image_eq hp himg
  have hc₁ : L₁.shadowCrossings p = L.shadowCrossings p := by
    simp only [FramedLink.shadowCrossings, himg]
  have hge : ∀ {T : FramedLink J M},
      L.image \ p ⁻¹' (W.base '' coreSquare) = T.image \ p ⁻¹' (W.base '' coreSquare) →
      L.shadowCrossings p \ {W.base 0} ⊆ T.shadowCrossings p := by
    rintro T e x ⟨hx, hx0⟩
    have hnW : x ∉ range W.base := fun hW => hx0 (h.eq_of_mem_shadowCrossings hx hW)
    obtain ⟨y, hy, z, hz, hne, hyx, hzx⟩ := hx
    have hout : ∀ {v}, p v = x → v ∉ p ⁻¹' (W.base '' coreSquare) := fun hv hm =>
      hnW (hv ▸ image_subset_range _ _ hm)
    exact ⟨y, (e.subset ⟨hy, hout hyx⟩).1, z, (e.subset ⟨hz, hout hzx⟩).1, hne, hyx, hzx⟩
  obtain ⟨rA, cA⟩ := FramedLink.isRegularShadow_of_agreesWith hp (fun q hq => hq.2)
    (fun q hq hc => (mem_smoothing_iff_of_notMem_core hq.2 hc).1.1 hq.1) hr₁ h₁
    (fun y hy => h.over y (himg ▸ hy)) hA
  obtain ⟨rB, cB⟩ := FramedLink.isRegularShadow_of_agreesWith hp (fun q hq => hq.2)
    (fun q hq hc => (mem_smoothing_iff_of_notMem_core hq.2 hc).2.1 hq.1) hr₁ h₁
    (fun y hy => h.over y (himg ▸ hy)) hB
  rw [hc₁] at cA cB
  exact ⟨⟨rA, cA.antisymm (hge hA')⟩, rB, cB.antisymm (hge hB')⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space M] in
/-- A smaller window is a crossing window of the link with the core square inside its disc. -/
theorem IsResolution.exists_crossingWindow (h : W.IsResolution w L LA LB) :
    ∃ V : FibreWindow I o p, V.base 0 = W.base 0 ∧ range V.base ⊆ range W.base ∧
      V.IsCrossingWindow L ∧ W.base '' coreSquare ⊆ V.closedDisc (3 / 4) := by
  obtain ⟨K, L₁, himg, -, h₁, -, -⟩ := h.agrees
  obtain ⟨k, hk, hsteep⟩ := exists_intervalSqueeze_steep
  have hS := isCoordChange_intervalSqueeze one_pos hk
  set s := intervalSqueeze 1 k
  have hsc : Continuous s := (contDiff_intervalSqueeze 1 k).continuous
  have hs0 : ∀ x, s x = 0 ↔ x = 0 := fun x =>
    ⟨fun e => (strictMono_of_deriv_pos (deriv_intervalSqueeze_pos one_pos hk)).injective
      (e.trans (intervalSqueeze_zero 1 k).symm), fun e => by simp [s, e]⟩
  have hz : s 0 = 0 := intervalSqueeze_zero 1 k
  refine ⟨W.reparam hS, by simp [reparam_base, hz, Prod.mk_zero_zero], ?_,
    ⟨fun x => bend (s x ^ 2), fun _ => 0, by fun_prop, continuous_const,
      by simpa [hz] using bend_pos (s := (0 : ℝ)) (by norm_num), Subset.antisymm ?_ ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact mem_range_self _
  · rintro y ⟨hy, hyr⟩
    obtain ⟨q, rfl, -⟩ := (W.reparam hS).exists_space_eq hyr
    obtain ⟨q', hq', e⟩ := h.over _ hy ⟨planeProj (coordMap _ q), (W.proj_space _).symm⟩
    obtain rfl := W.isPositiveEmbedding.1.injective e
    refine ⟨q, ?_, rfl⟩
    simpa [crossingModel, hs0, coordMap_apply, s] using hq'
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, planeProj q, ((W.reparam hS).proj_space q).symm⟩
    rw [← himg, image_of_agreesWith h₁]
    have hm : coordMap ![s, s, id] q ∈ crossingModel := by
      simpa [crossingModel, hs0, coordMap_apply, s] using hq
    exact .inr ⟨_, ⟨hm, mem_modelBox_of_mem_crossingModel hm
      (by simpa [coordMap_apply] using abs_intervalSqueeze_lt one_pos k (q 0))
      (by simpa [coordMap_apply] using abs_intervalSqueeze_lt one_pos k (q 1))⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hinv : ∀ a : ℝ, |a| ≤ 3 / 4 → ∃ x, s x = a ∧ |x| ≤ 1 / 2 := fun a ha => by
      obtain ⟨y, hy⟩ : (a + 1) / 2 ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        constructor <;> linarith [(abs_le.1 ha).1, (abs_le.1 ha).2]
      have e : s (y / k) = a := by
        rw [show s (y / k) = 1 * (2 * Real.sigmoid (k * (y / k)) - 1) from rfl,
          mul_div_cancel₀ y hk.ne', hy]
        ring
      exact ⟨_, e, hsteep _ (show |s (y / k)| ≤ 3 / 4 by rwa [e])⟩
    obtain ⟨x₁, e₁, b₁⟩ := hinv z.1 hz.1
    obtain ⟨x₂, e₂, b₂⟩ := hinv z.2 hz.2
    refine ⟨(x₁, x₂), ?_, by simp [reparam_base, e₁, e₂]⟩
    show x₁ ^ 2 + x₂ ^ 2 ≤ (3 / 4 : ℝ) ^ 2
    nlinarith [sq_abs x₁, sq_abs x₂, abs_nonneg x₁, abs_nonneg x₂]

/-- Every crossing of a regular shadow has a resolution in an arbitrarily small window. -/
theorem exists_isResolution [T2Space F] (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) (w : TurnForms o)
    (hr : L.IsRegularShadow I p) {x : F} (hx : x ∈ L.shadowCrossings p) {N : Set F}
    (hN : N ∈ 𝓝 x) :
    ∃ (W : FibreWindow I o p) (LA LB : FramedLink J M),
      W.base 0 = x ∧ range W.base ⊆ N ∧ W.IsResolution w L LA LB := by
  obtain ⟨W, Ψ, hΨ, K, hW0, hWN, -, hproj, hzero, -, hbox, hiso⟩ :=
    FramedLink.exists_crossing_box hE o hps hr hx hN
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple W.isPositiveEmbedding hbox
  refine ⟨W, LA, LB, hW0, hWN, ⟨⟨K, hΨ.member 1, ?_, ?_, hbox, hA, hB⟩, hiso⟩⟩
  · ext y
    simp only [FramedLink.mem_image_iff]
    exact exists_congr fun i => exists_congr fun t =>
      by rw [show (hΨ.member 1).curve i t = L.curve i t from hproj i (1, t)]
  · symm
    refine halfTurns_eq_of_family hps.isLineFibred (Equiv.refl _) (fun _ => false) hΨ.1 hΨ.2
      (fun u _ i t => ?_) hzero fun i t => rfl
    have he : (hΨ.member u).image ⊆ L.image := by
      intro y hy
      obtain ⟨k, v, rfl⟩ := FramedLink.mem_image_iff.1 hy
      exact FramedLink.mem_image_iff.2 ⟨k, v, (hproj k (u, v)).symm⟩
    exact (hr.of_image_subset hps.1 he).immersed i t

end Canon.FibreWindow

end
