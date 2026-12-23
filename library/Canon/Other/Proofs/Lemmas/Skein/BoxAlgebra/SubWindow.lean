import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatRow

/-!
# Flat links over a window and smaller windows

A link is flat over a window along a set of the plane when it is framed along the fibres and runs
over the window in the lift of the set. A smaller window, cut out by a product of two increasing
maps of the line, sees the preimage of the set; what is exchanged in the box of the smaller window
changes the set only there. A link that is straight over a window makes a flat row there.

## Main definitions

* `Canon.Skein.BoxAlgebra.IsFlatOver`
* `Canon.Skein.BoxAlgebra.outsideBox`
* `Canon.Skein.BoxAlgebra.IsSubWindow`

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatOver.glue`
* `Canon.Skein.BoxAlgebra.IsFlatOver.isFlatRow`
* `Canon.Skein.BoxAlgebra.exists_isSubWindow`
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

/-- The open square under the box. -/
def square : Set (ℝ × ℝ) := {z | |z.1| < 1 ∧ |z.2| < 1}

lemma flatPt_mem_modelBox {z : ℝ × ℝ} : flatPt z ∈ modelBox ↔ z ∈ square :=
  flatPt_mem_modelBox_iff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- The link is framed along the fibres and over the window it is the lift of `S`. -/
structure IsFlatOver (W : FibreWindow I o p) (L : FramedLink J M) (S : Set (ℝ × ℝ)) : Prop where
  fibred : ∀ z ∈ L.support, differential J I p z.proj z.2 = 0
  over : {z ∈ L.support | p z.proj ∈ range W.base} = framed J W.space '' planarLift S

/-- The framed points of the link outside the box of the window. -/
def outsideBox (W : FibreWindow I o p) (L : FramedLink J M) : Set (TangentBundle J M) :=
  {z ∈ L.support | z.proj ∉ W.space '' modelBox}

/-- The second window is the first one read in the coordinates of an injective map of the plane,
with the same heights. -/
structure IsSubWindow (W W' : FibreWindow I o p) (P : ℝ × ℝ → ℝ × ℝ) : Prop where
  injective : Injective P
  contDiff : ContDiff ℝ ∞ P
  base : W'.base = W.base ∘ P
  space : W'.space = W.space ∘ verticalShear P (fun _ => 0) 1

variable {W W' : FibreWindow I o p} {L L' : FramedLink J M} {S S' : Set (ℝ × ℝ)}
  {P : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {x : Fin N → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A point over the window lies in the box only over the square. -/
lemma mem_box_iff {z : ℝ × ℝ} :
    (framed J W.space (flatPt z, vertical)).proj ∈ W.space '' modelBox ↔ z ∈ square :=
  ⟨fun ⟨q, hq, e⟩ => by
    obtain rfl : q = flatPt z := W.isPositiveEmbedding.1.injective e
    exact flatPt_mem_modelBox.1 hq,
    fun h => ⟨_, flatPt_mem_modelBox.2 h, rfl⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A window inside a smaller window is a smaller window. -/
lemma IsSubWindow.trans {W'' : FibreWindow I o p} {Q : ℝ × ℝ → ℝ × ℝ} (h : IsSubWindow W W' P)
    (h' : IsSubWindow W' W'' Q) : IsSubWindow W W'' (P ∘ Q) := by
  refine ⟨h.injective.comp h'.injective, h.contDiff.comp h'.contDiff, ?_, ?_⟩
  · rw [h'.base, h.base]; rfl
  · rw [h'.space, h.space, comp_assoc]
    congr 1
    funext q
    ext i
    fin_cases i <;> simp [verticalShear, Canon.planeProj]

namespace IsSubWindow

variable (hW : IsSubWindow W W' P)
include hW

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
lemma space_flatPt (u : ℝ × ℝ) : W'.space (flatPt u) = W.space (flatPt (P u)) := by
  rw [hW.space, comp_apply]
  congr 1
  ext i; fin_cases i <;> simp [verticalShear, flatPt, graphPt, Canon.planeProj]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The two windows frame a flat point alike. -/
lemma framed_flatPt (u : ℝ × ℝ) :
    framed J W'.space (flatPt u, vertical) = framed J W.space (flatPt (P u), vertical) := by
  have hsm : ContDiff ℝ ∞ (verticalShear P (fun _ => 0) 1) :=
    contDiff_verticalShear hW.contDiff contDiff_const
  have hpt : verticalShear P (fun _ => 0) 1 (flatPt u) = flatPt (P u) := by
    ext i; fin_cases i <;> simp [verticalShear, flatPt, graphPt, Canon.planeProj]
  have hvec : fderiv ℝ (verticalShear P (fun _ => 0) 1) (flatPt u) vertical = vertical := by
    rw [fderiv_verticalShear_apply hW.contDiff contDiff_const,
      show Canon.planeProj (vertical : Space) = 0 by simp [Canon.planeProj, vertical, Prod.ext_iff]]
    ext i; fin_cases i <;> simp [vertical]
  rw [framed, hW.space, tangentMap_comp_at _ (W.isPositiveEmbedding.2.1.mdifferentiableAt (by simp))
    (hsm.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  refine congrArg (tangentMap (𝓡 3) J W.space) (TotalSpace.ext hpt (heq_of_eq ?_))
  exact (DFunLike.congr_fun (Closure.differential_eq_fderiv _ _) _).trans hvec

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
lemma image_box_subset (hP : P '' square ⊆ square) :
    W'.space '' modelBox ⊆ W.space '' modelBox := by
  rintro _ ⟨q, hq, rfl⟩
  rw [hW.space]
  refine mem_image_of_mem _ fun i => ?_
  obtain ⟨h0, h1⟩ := hP ⟨Canon.planeProj q, ⟨hq 0, hq 1⟩, rfl⟩
  fin_cases i
  · simpa [verticalShear] using h0
  · simpa [verticalShear] using h1
  · simpa [verticalShear] using hq 2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A flat point of the first window lies in the box of the second over the image of the square. -/
lemma mem_box_iff {w : ℝ × ℝ} :
    (framed J W.space (flatPt w, vertical)).proj ∈ W'.space '' modelBox ↔ w ∈ P '' square := by
  constructor
  · rintro ⟨q, hq, e⟩
    rw [hW.space] at e
    refine ⟨Canon.planeProj q, ⟨hq 0, hq 1⟩, ?_⟩
    have hab := congrArg Canon.planeProj (W.isPositiveEmbedding.1.injective e)
    rwa [planeProj_verticalShear, planeProj_flatPt] at hab
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, flatPt_mem_modelBox.2 hu, hW.space_flatPt u⟩

end IsSubWindow

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A smaller window sees the preimage. -/
lemma IsFlatOver.sub (h : IsFlatOver W L S) (hW : IsSubWindow W W' P) :
    IsFlatOver W' L (P ⁻¹' S) := by
  refine ⟨h.fibred, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, u, hu⟩
    rw [hW.base] at hu
    obtain ⟨q, hq, rfl⟩ := h.over.subset ⟨hz, _, hu⟩
    obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
    have hw' : Canon.planeProj (flatPt w) = P u := W.planeProj_eq hu.symm
    rw [planeProj_flatPt] at hw'
    subst hw'
    exact ⟨_, mem_planarLift_iff.2 ⟨u, hw, rfl⟩, hW.framed_flatPt u⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_planarLift_iff.1 hq
    exact ⟨hW.framed_flatPt u ▸ (h.over.symm.subset
      (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨_, hu, rfl⟩))).1,
      _, (W'.proj_space _).symm⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link flat over the window holds the lift in the box. -/
lemma IsFlatOver.holdsInBox (h : IsFlatOver W L S) :
    HoldsInBox W.space (outsideBox W L) (planarLift S) L := by
  refine ⟨disjoint_left.2 fun y hy hb => ?_, Subset.antisymm (fun z hz => ?_) ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    exact hz.2 hb
  · by_cases hb : z.proj ∈ W.space '' modelBox
    · obtain ⟨q', hq', e⟩ := id hb
      obtain ⟨q, hq, rfl⟩ := h.over.subset ⟨hz, _, e ▸ (W.proj_space q').symm⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      exact .inr ⟨_, ⟨hq, flatPt_mem_modelBox.2 (mem_box_iff.1 hb)⟩, rfl⟩
    · exact .inl ⟨hz, hb⟩
  · rintro z (hz | ⟨q, hq, rfl⟩)
    · exact hz.1
    · exact (h.over.symm.subset (mem_image_of_mem _ hq.1)).1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link straight over the window makes a flat row. -/
theorem IsFlatOver.isFlatRow (h : IsFlatOver W L (rowLines x)) (hr : L.IsRegularShadow I p)
    (hx : ∀ i, |x i| < 1) (hx' : StrictMono x) : IsFlatRow W (outsideBox W L) x := by
  refine ⟨hx, hx', fun z hz => h.fibred z hz.1, Subset.antisymm ?_ ?_, L, hr, ?_⟩
  · rintro z ⟨⟨hz, hb⟩, hp⟩
    obtain ⟨q, hq, rfl⟩ := h.over.subset ⟨hz, hp⟩
    obtain ⟨w, ⟨i, hi⟩, rfl⟩ := mem_planarLift_iff.1 hq
    exact mem_image_of_mem _ (mem_planarLift_iff.2 ⟨w,
      ⟨not_lt.1 fun h1 => hb (mem_box_iff.2 ⟨hi ▸ hx i, h1⟩), i, hi⟩, rfl⟩)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, ⟨hw, i, hi⟩, rfl⟩ := mem_planarLift_iff.1 hq
    have hm := h.over.symm.subset
      (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨w, ⟨i, hi⟩, rfl⟩))
    exact ⟨⟨hm.1, fun hb => (mem_box_iff.1 hb).2.not_ge hw⟩, hm.2⟩
  · refine h.holdsInBox.congr ?_
    congr 1
    ext q
    simp [lineSet, planarLift, rowLines, eq_comm]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A tangle exchanged in the box of a smaller window changes the set only there. -/
theorem IsFlatOver.glue (h : IsFlatOver W L S) (hW : IsSubWindow W W' P)
    (h' : IsFlatOver W' L' S') (hout : outsideBox W' L' = outsideBox W' L) :
    IsFlatOver W L' ((S \ P '' square) ∪ P '' (S' ∩ square)) := by
  have hin : ∀ z ∈ L'.support, z.proj ∈ W'.space '' modelBox →
      ∃ u ∈ S' ∩ square, z = framed J W.space (flatPt (P u), vertical) := by
    intro z hz hb
    obtain ⟨q, -, e⟩ := id hb
    obtain ⟨q', hq', rfl⟩ := h'.over.subset ⟨hz, _, e ▸ (W'.proj_space q).symm⟩
    obtain ⟨u, hu, rfl⟩ := mem_planarLift_iff.1 hq'
    exact ⟨u, ⟨hu, BoxAlgebra.mem_box_iff.1 hb⟩, hW.framed_flatPt u⟩
  refine ⟨fun z hz => ?_, Subset.antisymm ?_ ?_⟩
  · by_cases hb : z.proj ∈ W'.space '' modelBox
    · exact h'.fibred z hz
    · exact h.fibred z (hout.subset ⟨hz, hb⟩).1
  · rintro z ⟨hz, hp⟩
    by_cases hb : z.proj ∈ W'.space '' modelBox
    · obtain ⟨u, hu, rfl⟩ := hin z hz hb
      exact mem_image_of_mem _ (mem_planarLift_iff.2 ⟨_, .inr ⟨u, hu, rfl⟩, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := h.over.subset ⟨(hout.subset ⟨hz, hb⟩).1, hp⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      exact mem_image_of_mem _
        (mem_planarLift_iff.2 ⟨w, .inl ⟨hw, fun hm => hb (hW.mem_box_iff.2 hm)⟩, rfl⟩)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
    refine ⟨?_, _, (W.proj_space _).symm⟩
    rcases hw with ⟨hw, hn⟩ | ⟨u, ⟨hu, -⟩, rfl⟩
    · exact (hout.symm.subset ⟨(h.over.symm.subset
        (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨w, hw, rfl⟩))).1,
        fun hb => hn (hW.mem_box_iff.1 hb)⟩).1
    · rw [← hW.framed_flatPt]
      exact (h'.over.symm.subset (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨u, hu, rfl⟩))).1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- What is exchanged in a smaller box is unseen outside the box. -/
lemma outsideBox_eq_of_sub (hW : IsSubWindow W W' P) (hP : P '' square ⊆ square)
    (hout : outsideBox W' L' = outsideBox W' L) : outsideBox W L' = outsideBox W L := by
  have key : ∀ K : FramedLink J M, outsideBox W K =
      {z ∈ outsideBox W' K | z.proj ∉ W.space '' modelBox} := fun K => by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, fun hb => hz.2 (hW.image_box_subset hP hb)⟩, hz.2⟩,
      fun hz => ⟨hz.1.1, hz.2⟩⟩
  rw [key, key, hout]

variable {C : Set (TangentBundle J M)} {D : PlanarMatching N N} {c : ℕ} {T : Set (ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link that realises a matching is flat over the window along the tangle and the lines. -/
theorem Realises.exists_isFlatOver (hp : IsLineFibred I J p) (hC : IsFlatRow W C x)
    (h : Realises W C x D c L) :
    ∃ T, IsPlanarTangle x x (-1) 1 T D c ∧ (∀ z ∈ T, |z.1| < 1) ∧
      IsFlatOver W L (T ∪ rowTails x) ∧ outsideBox W L = C := by
  obtain ⟨T, hT, hT1, hL⟩ := id h
  refine ⟨T, hT, hT1, ⟨h.differential_support hC hp, Realises.over_eq hT hT1 hL hC⟩,
    Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hb⟩
    rcases hL.2.subset hz with hz | ⟨q, hq, rfl⟩
    · exact hz
    · exact absurd (mem_image_of_mem W.space hq.2) hb
  · exact fun z hz => ⟨hL.2.symm.subset (.inl hz),
      fun hb => hL.1.notMem_of_mem_left (mem_image_of_mem _ hz) hb⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link flat along a tangle in the box realises its matching. -/
theorem IsFlatOver.realises (h : IsFlatOver W L S) (hT : IsPlanarTangle x x (-1) 1 T D c)
    (hT1 : ∀ z ∈ T, |z.1| < 1) (hS : ∀ z ∈ square, z ∈ S ↔ z ∈ T)
    (hC : outsideBox W L = C) : Realises W C x D c L :=
  ⟨T, hT, hT1, hC ▸ h.holdsInBox.congr (inBox_planarLift_congr fun z h0 h1 => hS z ⟨h0, h1⟩)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A product of two smooth maps of the line with positive derivatives cuts out a smaller
window. -/
theorem exists_isSubWindow (W : FibreWindow I o p) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf' : ∀ t, 0 < deriv f t) (hg' : ∀ t, 0 < deriv g t) :
    ∃ W', IsSubWindow W W' (Prod.map f g) := by
  have hP : ContDiff ℝ ∞ (Prod.map f g) := hf.prodMap hg
  have hd : ∀ z v, fderiv ℝ (Prod.map f g) z v = (deriv f z.1 * v.1, deriv g z.2 * v.2) := by
    intro z v
    rw [(((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMap z
      ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv]
    simp [Prod.map, fderiv_eq_smul_deriv, mul_comm]
  have hinj : Injective (Prod.map f g) :=
    (strictMono_of_deriv_pos hf').injective.prodMap (strictMono_of_deriv_pos hg').injective
  obtain ⟨W', hb, hs⟩ := W.exists_reparam (h := fun _ => 0) (κ := 1) hP hinj
    (fun z a b e => by
      simp only [hd, Prod.ext_iff, mul_eq_mul_left_iff, (hf' z.1).ne', (hg' z.2).ne', or_false] at e
      exact Prod.ext e.1 e.2)
    (by simp [hd, hf' 0, hg' 0]) contDiff_const one_pos
  exact ⟨W', hinj, hP, hb, hs⟩

end Canon.Skein.BoxAlgebra
