import Canon.Other.Proofs.Lemmas.Manifold.Glue
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyExtension
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# First cohomology classes on a glued manifold

Homomorphisms on the first homology of two collared manifolds that agree on the glued piece of
boundary come from one on the first homology of the glued manifold: the two pieces, each thickened
a little past the seam, retract to the pieces and meet in a band round the seam. This one is
unique when the points of the seam inject into the components of one of the pieces, and on each
thickened piece it is the homomorphism of the piece.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.Manifold.CollarGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
  {W₁ : Type} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  {W₂ : Type} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold J ∞ Y] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  (G : CollarGluing J Y W₁ W₂)

/-- The first manifold thickened a little past the seam. -/
def thick₁ : Set G.Space := (fun w : G.away₁ ↦ G.inl w) '' univ ∪ G.seam '' (univ ×ˢ Iio 1)

/-- The second manifold thickened a little past the seam. -/
def thick₂ : Set G.Space := (fun w : G.away₂ ↦ G.inr w) '' univ ∪ G.seam '' (univ ×ˢ Ioi (-1))

theorem isOpen_thick₁ : IsOpen G.thick₁ :=
  (G.isOpenEmbedding_inl.isOpenMap _ isOpen_univ).union
    (G.isOpenMap_seam _ (isOpen_univ.prod isOpen_Iio))

theorem isOpen_thick₂ : IsOpen G.thick₂ :=
  (G.isOpenEmbedding_inr.isOpenMap _ isOpen_univ).union
    (G.isOpenMap_seam _ (isOpen_univ.prod isOpen_Ioi))

theorem inl_mem_thick₁ (w : W₁) : G.inl w ∈ G.thick₁ := by
  by_cases h : w ∈ G.away₁
  · exact .inl ⟨⟨w, h⟩, trivial, rfl⟩
  · obtain ⟨y, rfl⟩ := not_not.1 h
    refine .inr ⟨(y, 0), ⟨trivial, zero_lt_one (α := ℝ)⟩, ?_⟩
    rw [G.inl_collar₁]; simp

theorem inr_mem_thick₂ (w : W₂) : G.inr w ∈ G.thick₂ := by
  by_cases h : w ∈ G.away₂
  · exact .inl ⟨⟨w, h⟩, trivial, rfl⟩
  · obtain ⟨y, rfl⟩ := not_not.1 h
    refine .inr ⟨(y, 0), ⟨trivial, show (-1 : ℝ) < 0 by norm_num⟩, ?_⟩
    rw [G.inr_collar₂]; simp

theorem thick₁_union_thick₂ : G.thick₁ ∪ G.thick₂ = univ :=
  eq_univ_of_forall fun p ↦ by
    rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [.inl (G.inl_mem_thick₁ w), .inr (G.inr_mem_thick₂ w)]

/-- A point in both thickened pieces lies in the band round the seam. -/
theorem mem_seam_of_mem_inter {p : G.Space} (h₁ : p ∈ G.thick₁) (h₂ : p ∈ G.thick₂) :
    p ∈ range G.seam := by
  rcases h₁ with ⟨a, -, rfl⟩ | ⟨q, -, rfl⟩
  · rcases h₂ with ⟨b, -, h⟩ | ⟨q, -, h⟩
    · exact absurd h.symm (G.inl_ne_inr a.2)
    · exact ⟨q, h⟩
  · exact ⟨q, rfl⟩

open Classical in
/-- The retraction of the thickened first piece to the piece. -/
def retract₁ (p : G.thick₁) : W₁ :=
  if h : ∃ w, G.inl w = p.1 then h.choose else
    G.collar₁ ((show ∃ q, G.seam q = p.1 from p.2.elim
      (fun ⟨_, _, ha⟩ ↦ absurd ⟨_, ha⟩ h) fun ⟨q, _, hq⟩ ↦ ⟨q, hq⟩).choose.1, 0)

open Classical in
/-- The retraction of the thickened second piece to the piece. -/
def retract₂ (p : G.thick₂) : W₂ :=
  if h : ∃ w, G.inr w = p.1 then h.choose else
    G.collar₂ ((show ∃ q, G.seam q = p.1 from p.2.elim
      (fun ⟨_, _, ha⟩ ↦ absurd ⟨_, ha⟩ h) fun ⟨q, _, hq⟩ ↦ ⟨q, hq⟩).choose.1, 0)

theorem retract₁_inl (w : W₁) (h : G.inl w ∈ G.thick₁) : G.retract₁ ⟨G.inl w, h⟩ = w := by
  have he : ∃ v, G.inl v = G.inl w := ⟨w, rfl⟩
  rw [retract₁, dif_pos he]
  exact G.inl_injective he.choose_spec

theorem retract₂_inr (w : W₂) (h : G.inr w ∈ G.thick₂) : G.retract₂ ⟨G.inr w, h⟩ = w := by
  have he : ∃ v, G.inr v = G.inr w := ⟨w, rfl⟩
  rw [retract₂, dif_pos he]
  exact G.inr_injective he.choose_spec

theorem retract₁_seam (q : Y × ℝ) (h : G.seam q ∈ G.thick₁) :
    G.retract₁ ⟨G.seam q, h⟩ = G.collar₁ (q.1, halfLineMk (-q.2)) := by
  rw [retract₁]
  split_ifs with he
  · exact (G.seam_eq_inl he.choose_spec.symm).2.symm
  · generalize_proofs hq
    rw [G.seam_injective hq.choose_spec]
    refine congrArg (fun t ↦ G.collar₁ (q.1, t)) (halfLineMk_of_nonpos ?_).symm
    by_contra hlt
    exact he ⟨_, (G.seam_of_nonpos (by linarith)).symm⟩

theorem retract₂_seam (q : Y × ℝ) (h : G.seam q ∈ G.thick₂) :
    G.retract₂ ⟨G.seam q, h⟩ = G.collar₂ (q.1, halfLineMk q.2) := by
  rw [retract₂]
  split_ifs with he
  · exact (G.seam_eq_inr he.choose_spec.symm).2.symm
  · generalize_proofs hq
    rw [G.seam_injective hq.choose_spec]
    refine congrArg (fun t ↦ G.collar₂ (q.1, t)) (halfLineMk_of_nonpos ?_).symm
    by_contra hlt
    exact he ⟨_, (G.seam_of_nonneg (by linarith)).symm⟩

theorem continuous_retract₁ : Continuous G.retract₁ := by
  rw [← continuousOn_univ]
  intro ⟨p, hp⟩ _
  refine ContinuousAt.continuousWithinAt ?_
  rcases hp with ⟨a, -, rfl⟩ | ⟨q, hq, rfl⟩
  · let e : G.away₁ → G.thick₁ := fun w ↦ ⟨G.inl w, G.inl_mem_thick₁ w⟩
    have he : Topology.IsOpenEmbedding e :=
      Topology.IsOpenEmbedding.of_comp e G.isOpen_thick₁.isOpenEmbedding_subtypeVal
        G.isOpenEmbedding_inl
    refine (he.continuousAt_iff (g := G.retract₁) (x := a)).1 ?_
    exact continuous_subtype_val.continuousAt.congr
      (.of_forall fun w ↦ (G.retract₁_inl w _).symm)
  · let e : (univ ×ˢ Iio 1 : Set (Y × ℝ)) → G.thick₁ := fun r ↦ ⟨G.seam r, .inr ⟨r, r.2, rfl⟩⟩
    have he : Topology.IsOpenEmbedding e :=
      Topology.IsOpenEmbedding.of_comp e G.isOpen_thick₁.isOpenEmbedding_subtypeVal
        (G.isOpenEmbedding_seam.comp (isOpen_univ.prod isOpen_Iio).isOpenEmbedding_subtypeVal)
    refine (he.continuousAt_iff (g := G.retract₁) (x := ⟨q, hq⟩)).1 ?_
    refine (Continuous.continuousAt ?_).congr (.of_forall fun r ↦ (G.retract₁_seam r _).symm)
    exact G.isLocalDiffeomorph₁.contMDiff.continuous.comp ((continuous_fst.comp
      continuous_subtype_val).prodMk (continuous_halfLineMk.comp
        (continuous_snd.comp continuous_subtype_val).neg))

theorem continuous_retract₂ : Continuous G.retract₂ := by
  rw [← continuousOn_univ]
  intro ⟨p, hp⟩ _
  refine ContinuousAt.continuousWithinAt ?_
  rcases hp with ⟨a, -, rfl⟩ | ⟨q, hq, rfl⟩
  · let e : G.away₂ → G.thick₂ := fun w ↦ ⟨G.inr w, G.inr_mem_thick₂ w⟩
    have he : Topology.IsOpenEmbedding e :=
      Topology.IsOpenEmbedding.of_comp e G.isOpen_thick₂.isOpenEmbedding_subtypeVal
        G.isOpenEmbedding_inr
    refine (he.continuousAt_iff (g := G.retract₂) (x := a)).1 ?_
    exact continuous_subtype_val.continuousAt.congr
      (.of_forall fun w ↦ (G.retract₂_inr w _).symm)
  · let e : (univ ×ˢ Ioi (-1) : Set (Y × ℝ)) → G.thick₂ :=
      fun r ↦ ⟨G.seam r, .inr ⟨r, r.2, rfl⟩⟩
    have he : Topology.IsOpenEmbedding e :=
      Topology.IsOpenEmbedding.of_comp e G.isOpen_thick₂.isOpenEmbedding_subtypeVal
        (G.isOpenEmbedding_seam.comp (isOpen_univ.prod isOpen_Ioi).isOpenEmbedding_subtypeVal)
    refine (he.continuousAt_iff (g := G.retract₂) (x := ⟨q, hq⟩)).1 ?_
    refine (Continuous.continuousAt ?_).congr (.of_forall fun r ↦ (G.retract₂_seam r _).symm)
    exact G.isLocalDiffeomorph₂.contMDiff.continuous.comp ((continuous_fst.comp
      continuous_subtype_val).prodMk (continuous_halfLineMk.comp
        (continuous_snd.comp continuous_subtype_val)))

/-- Homotopic maps agree on singular homology. -/
theorem singularHomologyMap_eq_of_homotopic {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f g : C(X, Z)} (h : f.Homotopic g) (x : singularHomology 1 X) :
    singularHomologyMap 1 f x = singularHomologyMap 1 g x := by
  obtain ⟨H⟩ := h
  have e := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℤ ℤ) 1
  exact DFunLike.congr_fun
    (congrArg (fun m ↦ m.hom.toAddMonoidHom) e :
      singularHomologyMap 1 f = singularHomologyMap 1 g) x

/-! ### The band where the thickened pieces meet -/

/-- The coordinates of the band where the two thickened pieces meet. -/
def bandCoord : C(↥(G.thick₁ ∩ G.thick₂), Y × ℝ) :=
  ⟨fun p ↦ G.isOpenEmbedding_seam.isEmbedding.toHomeomorph.symm
      ⟨p, G.mem_seam_of_mem_inter p.2.1 p.2.2⟩,
    G.isOpenEmbedding_seam.isEmbedding.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩

theorem seam_bandCoord (p : ↥(G.thick₁ ∩ G.thick₂)) : G.seam (G.bandCoord p) = p :=
  congrArg Subtype.val
    (G.isOpenEmbedding_seam.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨(p : G.Space), G.mem_seam_of_mem_inter p.2.1 p.2.2⟩)

/-- The projection of the band to the seam. -/
def bandProj : C(↥(G.thick₁ ∩ G.thick₂), Y) :=
  ⟨fun p ↦ (G.bandCoord p).1, G.bandCoord.continuous.fst⟩

theorem retract₁_band_homotopic (i₁ : C(Y, W₁)) (hi₁ : ∀ y, i₁ y = G.collar₁ (y, 0)) :
    ((⟨G.retract₁, G.continuous_retract₁⟩ : C(G.thick₁, W₁)).comp
      (ContinuousMap.inclusion inter_subset_left)).Homotopic (i₁.comp G.bandProj) := by
  refine ⟨{ toFun := fun z ↦ G.collar₁ ((G.bandCoord z.2).1,
              halfLineMk (-((1 - (z.1 : ℝ)) * (G.bandCoord z.2).2)))
            continuous_toFun := G.isLocalDiffeomorph₁.contMDiff.continuous.comp
              ((G.bandCoord.continuous.fst.comp continuous_snd).prodMk
                (continuous_halfLineMk.comp (by fun_prop)))
            map_zero_left := fun p ↦ ?_
            map_one_left := fun p ↦ ?_ }⟩
  · have e := G.seam_bandCoord p
    show _ = G.retract₁ ⟨p.1, p.2.1⟩
    rw [show G.retract₁ ⟨p.1, p.2.1⟩ = G.retract₁ ⟨G.seam (G.bandCoord p), e ▸ p.2.1⟩ from
      congrArg G.retract₁ (Subtype.ext e.symm), G.retract₁_seam]
    simp
  · show _ = i₁ (G.bandCoord p).1
    rw [hi₁]
    simp [halfLineMk_of_nonpos le_rfl]

theorem retract₂_band_homotopic (i₂ : C(Y, W₂)) (hi₂ : ∀ y, i₂ y = G.collar₂ (y, 0)) :
    ((⟨G.retract₂, G.continuous_retract₂⟩ : C(G.thick₂, W₂)).comp
      (ContinuousMap.inclusion inter_subset_right)).Homotopic (i₂.comp G.bandProj) := by
  refine ⟨{ toFun := fun z ↦ G.collar₂ ((G.bandCoord z.2).1,
              halfLineMk ((1 - (z.1 : ℝ)) * (G.bandCoord z.2).2))
            continuous_toFun := G.isLocalDiffeomorph₂.contMDiff.continuous.comp
              ((G.bandCoord.continuous.fst.comp continuous_snd).prodMk
                (continuous_halfLineMk.comp (by fun_prop)))
            map_zero_left := fun p ↦ ?_
            map_one_left := fun p ↦ ?_ }⟩
  · have e := G.seam_bandCoord p
    show _ = G.retract₂ ⟨p.1, p.2.2⟩
    rw [show G.retract₂ ⟨p.1, p.2.2⟩ = G.retract₂ ⟨G.seam (G.bandCoord p), e ▸ p.2.2⟩ from
      congrArg G.retract₂ (Subtype.ext e.symm), G.retract₂_seam]
    simp
  · show _ = i₂ (G.bandCoord p).1
    rw [hi₂]
    simp [halfLineMk_of_nonpos le_rfl]

theorem seam_mem_inter (y : Y) {s : ℝ} (h₁ : -1 < s) (h₂ : s < 1) :
    G.seam (y, s) ∈ G.thick₁ ∩ G.thick₂ :=
  ⟨.inr ⟨(y, s), ⟨trivial, h₂⟩, rfl⟩, .inr ⟨(y, s), ⟨trivial, h₁⟩, rfl⟩⟩

/-- The seam coordinate of the band stays strictly between `-1` and `1`. -/
theorem bandCoord_mem (p : ↥(G.thick₁ ∩ G.thick₂)) :
    -1 < (G.bandCoord p).2 ∧ (G.bandCoord p).2 < 1 := by
  have e := G.seam_bandCoord p
  constructor
  · rcases p.2.2 with ⟨b, -, hb⟩ | ⟨q, hq, hb⟩
    · have := (G.seam_eq_inr (e.trans hb.symm)).1
      linarith
    · rw [G.seam_injective (e.trans hb.symm)]
      exact hq.2
  · rcases p.2.1 with ⟨a, -, ha⟩ | ⟨q, hq, ha⟩
    · have := (G.seam_eq_inl (e.trans ha.symm)).1
      linarith
    · rw [G.seam_injective (e.trans ha.symm)]
      exact hq.2

/-- The band deforms onto the seam, so its projection is injective on classes of points. -/
theorem reducedMap_bandProj_injective : Function.Injective (reducedMap G.bandProj 0) := by
  let s : C(Y, ↥(G.thick₁ ∩ G.thick₂)) :=
    ⟨fun y ↦ ⟨G.seam (y, 0), G.seam_mem_inter y (by norm_num) (by norm_num)⟩,
      (G.continuous_seam.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have h : (s.comp G.bandProj).Homotopic (ContinuousMap.id _) := by
    have hm : ∀ (t : unitInterval) p,
        -1 < (t : ℝ) * (G.bandCoord p).2 ∧ (t : ℝ) * (G.bandCoord p).2 < 1 := fun t p ↦ by
      obtain ⟨h₁, h₂⟩ := G.bandCoord_mem p
      constructor <;> nlinarith [t.2.1, t.2.2]
    refine ⟨{ toFun := fun z ↦ ⟨G.seam ((G.bandCoord z.2).1, (z.1 : ℝ) * (G.bandCoord z.2).2),
                G.seam_mem_inter _ (hm _ _).1 (hm _ _).2⟩
              continuous_toFun := (G.continuous_seam.comp (by fun_prop)).subtype_mk _
              map_zero_left := fun p ↦ Subtype.ext ?_
              map_one_left := fun p ↦ Subtype.ext ?_ }⟩
    · simp [s, bandProj]
    · simp [G.seam_bandCoord]
  refine Function.LeftInverse.injective (g := reducedMap s 0) fun a ↦ ?_
  rw [← reducedMap_comp, reducedMap_eq_of_homotopic h, reducedMap_id]

/-! ### The thickened pieces -/

/-- A map of the seam coordinate applied on the band round the seam and nothing elsewhere. -/
def slide (F : C(unitInterval × ℝ, ℝ)) (t : unitInterval) (p : G.Space) : G.Space :=
  open Classical in
  if h : ∃ q, G.seam q = p then G.seam (h.choose.1, F (t, h.choose.2)) else p

theorem slide_seam (F : C(unitInterval × ℝ, ℝ)) (t : unitInterval) (q : Y × ℝ) :
    G.slide F t (G.seam q) = G.seam (q.1, F (t, q.2)) := by
  rw [slide, dif_pos ⟨q, rfl⟩]
  generalize_proofs h
  rw [G.seam_injective h.choose_spec]

theorem slide_inl {F : C(unitInterval × ℝ, ℝ)} (hF : ∀ t, ∀ s ≤ 0, F (t, s) = s)
    (t : unitInterval) (w : W₁) : G.slide F t (G.inl w) = G.inl w := by
  by_cases h : ∃ q, G.seam q = G.inl w
  · obtain ⟨q, hq⟩ := h
    rw [← hq, slide_seam, hF t _ (G.seam_eq_inl hq).1]
  · rw [slide, dif_neg h]

theorem slide_inr {F : C(unitInterval × ℝ, ℝ)} (hF : ∀ t, ∀ s, 0 ≤ s → F (t, s) = s)
    (t : unitInterval) (w : W₂) : G.slide F t (G.inr w) = G.inr w := by
  by_cases h : ∃ q, G.seam q = G.inr w
  · obtain ⟨q, hq⟩ := h
    rw [← hq, slide_seam, hF t _ (G.seam_eq_inr hq).1]
  · rw [slide, dif_neg h]

/-- The slide is continuous at the points of the band. -/
theorem continuousAt_slide_seam (F : C(unitInterval × ℝ, ℝ)) (t : unitInterval) (q : Y × ℝ) :
    ContinuousAt (fun z : unitInterval × G.Space ↦ G.slide F z.1 z.2) (t, G.seam q) :=
  ((Topology.IsOpenEmbedding.id.prodMap G.isOpenEmbedding_seam).continuousAt_iff
      (g := fun z : unitInterval × G.Space ↦ G.slide F z.1 z.2) (x := (t, q))).1
    (Continuous.continuousAt (f := fun z : unitInterval × (Y × ℝ) ↦ G.seam (z.2.1, F (z.1, z.2.2)))
      (G.continuous_seam.comp (by fun_prop)) |>.congr
        (.of_forall fun z ↦ (G.slide_seam F z.1 z.2).symm))

/-- The thickened first piece deforms in the glued space to the first piece. -/
theorem subtypeInclusion_thick₁_homotopic :
    (subtypeInclusion G.thick₁).Homotopic
      ((⟨G.inl, G.continuous_inl⟩ : C(W₁, G.Space)).comp
        ⟨G.retract₁, G.continuous_retract₁⟩) := by
  let F : C(unitInterval × ℝ, ℝ) :=
    ⟨fun z ↦ min z.2 0 + (1 - (z.1 : ℝ)) * max z.2 0, by fun_prop⟩
  have hF : ∀ t, ∀ s ≤ 0, F (t, s) = s := fun t s hs ↦ by simp [F, hs]
  refine ⟨{ toFun := fun z ↦ G.slide F z.1 z.2
            continuous_toFun := ?_
            map_zero_left := fun p ↦ ?_
            map_one_left := fun p ↦ ?_ }⟩
  · refine continuous_iff_continuousAt.2 fun z ↦ ?_
    refine ContinuousAt.comp (g := fun z : unitInterval × G.Space ↦ G.slide F z.1 z.2)
      (f := fun z : unitInterval × G.thick₁ ↦ (z.1, (z.2 : G.Space))) ?_ (by fun_prop)
    rcases z.2.2 with ⟨a, -, ha⟩ | ⟨q, -, hq⟩
    · rw [← ha]
      refine ((Topology.IsOpenEmbedding.id.prodMap G.isOpenEmbedding_inl).continuousAt_iff
        (g := fun z : unitInterval × G.Space ↦ G.slide F z.1 z.2) (x := (z.1, a))).1 ?_
      exact (G.continuous_inl.comp
        (continuous_subtype_val.comp continuous_snd)).continuousAt.congr
          (.of_forall fun w : unitInterval × G.away₁ ↦ (G.slide_inl hF w.1 w.2).symm)
    · rw [← hq]
      exact G.continuousAt_slide_seam F z.1 q
  · rcases p.2 with ⟨a, -, ha⟩ | ⟨q, -, hq⟩
    · show G.slide F 0 p.1 = p.1
      rw [← ha, G.slide_inl hF]
    · show G.slide F 0 p.1 = p.1
      rw [← hq, G.slide_seam]
      simp [F, min_add_max]
  · show G.slide F 1 p.1 = G.inl (G.retract₁ p)
    rcases p.2 with ⟨a, -, ha⟩ | ⟨q, -, hq⟩
    · rw [show p = ⟨G.inl a, G.inl_mem_thick₁ a⟩ from Subtype.ext ha.symm, G.retract₁_inl,
        G.slide_inl hF]
    · rw [show p = ⟨G.seam q, hq ▸ p.2⟩ from Subtype.ext hq.symm, G.retract₁_seam,
        G.slide_seam, G.inl_collar₁]
      congr 2
      rcases le_total q.2 0 with h | h <;> simp [F, h]

/-- The thickened second piece deforms in the glued space to the second piece. -/
theorem subtypeInclusion_thick₂_homotopic :
    (subtypeInclusion G.thick₂).Homotopic
      ((⟨G.inr, G.continuous_inr⟩ : C(W₂, G.Space)).comp
        ⟨G.retract₂, G.continuous_retract₂⟩) := by
  let F : C(unitInterval × ℝ, ℝ) :=
    ⟨fun z ↦ max z.2 0 + (1 - (z.1 : ℝ)) * min z.2 0, by fun_prop⟩
  have hF : ∀ t, ∀ s, 0 ≤ s → F (t, s) = s := fun t s hs ↦ by simp [F, hs]
  refine ⟨{ toFun := fun z ↦ G.slide F z.1 z.2
            continuous_toFun := ?_
            map_zero_left := fun p ↦ ?_
            map_one_left := fun p ↦ ?_ }⟩
  · refine continuous_iff_continuousAt.2 fun z ↦ ?_
    refine ContinuousAt.comp (g := fun z : unitInterval × G.Space ↦ G.slide F z.1 z.2)
      (f := fun z : unitInterval × G.thick₂ ↦ (z.1, (z.2 : G.Space))) ?_ (by fun_prop)
    rcases z.2.2 with ⟨a, -, ha⟩ | ⟨q, -, hq⟩
    · rw [← ha]
      refine ((Topology.IsOpenEmbedding.id.prodMap G.isOpenEmbedding_inr).continuousAt_iff
        (g := fun z : unitInterval × G.Space ↦ G.slide F z.1 z.2) (x := (z.1, a))).1 ?_
      exact (G.continuous_inr.comp
        (continuous_subtype_val.comp continuous_snd)).continuousAt.congr
          (.of_forall fun w : unitInterval × G.away₂ ↦ (G.slide_inr hF w.1 w.2).symm)
    · rw [← hq]
      exact G.continuousAt_slide_seam F z.1 q
  · rcases p.2 with ⟨a, -, ha⟩ | ⟨q, -, hq⟩
    · show G.slide F 0 p.1 = p.1
      rw [← ha, G.slide_inr hF]
    · show G.slide F 0 p.1 = p.1
      rw [← hq, G.slide_seam]
      simp [F, max_add_min]
  · show G.slide F 1 p.1 = G.inr (G.retract₂ p)
    rcases p.2 with ⟨a, -, ha⟩ | ⟨q, -, hq⟩
    · rw [show p = ⟨G.inr a, G.inr_mem_thick₂ a⟩ from Subtype.ext ha.symm, G.retract₂_inr,
        G.slide_inr hF]
    · rw [show p = ⟨G.seam q, hq ▸ p.2⟩ from Subtype.ext hq.symm, G.retract₂_seam,
        G.slide_seam, G.inr_collar₂]
      congr 2
      rcases le_total q.2 0 with h | h <;> simp [F, h]

/-- A homomorphism on the first homology of the glued manifold that vanishes on the first piece
vanishes on the thickened first piece. -/
theorem map_thick₁_eq_zero {A : Type} [AddCommGroup A] (w : singularHomology 1 G.Space →+ A)
    (h : ∀ x, w (singularHomologyMap 1 ⟨G.inl, G.continuous_inl⟩ x) = 0)
    (x : singularHomology 1 G.thick₁) :
    w (singularHomologyMap 1 (subtypeInclusion G.thick₁) x) = 0 := by
  rw [singularHomologyMap_eq_of_homotopic G.subtypeInclusion_thick₁_homotopic,
    singularHomologyMap_comp, h]

/-- A homomorphism on the first homology of the glued manifold that vanishes on the second piece
vanishes on the thickened second piece. -/
theorem map_thick₂_eq_zero {A : Type} [AddCommGroup A] (w : singularHomology 1 G.Space →+ A)
    (h : ∀ x, w (singularHomologyMap 1 ⟨G.inr, G.continuous_inr⟩ x) = 0)
    (x : singularHomology 1 G.thick₂) :
    w (singularHomologyMap 1 (subtypeInclusion G.thick₂) x) = 0 := by
  rw [singularHomologyMap_eq_of_homotopic G.subtypeInclusion_thick₂_homotopic,
    singularHomologyMap_comp, h]

/-- If no class of points of the seam dies in both pieces, a homomorphism on the first homology of
the glued manifold is determined by its restrictions to the two pieces. -/
theorem hom_ext {A : Type} [AddCommGroup A] (i₁ : C(Y, W₁)) (i₂ : C(Y, W₂))
    (hi₁ : ∀ y, i₁ y = G.collar₁ (y, 0)) (hi₂ : ∀ y, i₂ y = G.collar₂ (y, 0))
    (hinj : ∀ y, reducedMap i₁ 0 y = 0 → reducedMap i₂ 0 y = 0 → y = 0)
    {w w' : singularHomology 1 G.Space →+ A}
    (h₁ : ∀ x, w (singularHomologyMap 1 ⟨G.inl, G.continuous_inl⟩ x) =
      w' (singularHomologyMap 1 ⟨G.inl, G.continuous_inl⟩ x))
    (h₂ : ∀ x, w (singularHomologyMap 1 ⟨G.inr, G.continuous_inr⟩ x) =
      w' (singularHomologyMap 1 ⟨G.inr, G.continuous_inr⟩ x)) : w = w' := by
  refine singularHomology_hom_ext G.isOpen_thick₁ G.isOpen_thick₂ G.thick₁_union_thick₂
    (fun y hy₁ hy₂ ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · refine G.reducedMap_bandProj_injective
      ((hinj _ ?_ ?_).trans (map_zero (reducedMap G.bandProj 0)).symm)
    · rw [← reducedMap_comp, ← reducedMap_eq_of_homotopic (G.retract₁_band_homotopic i₁ hi₁),
        reducedMap_comp, hy₁, map_zero]
    · rw [← reducedMap_comp, ← reducedMap_eq_of_homotopic (G.retract₂_band_homotopic i₂ hi₂),
        reducedMap_comp, hy₂, map_zero]
  · rw [singularHomologyMap_eq_of_homotopic G.subtypeInclusion_thick₁_homotopic,
      singularHomologyMap_comp, h₁]
  · rw [singularHomologyMap_eq_of_homotopic G.subtypeInclusion_thick₂_homotopic,
      singularHomologyMap_comp, h₂]

/-- Homomorphisms on the first homology of the two manifolds that agree on the glued boundary come
from one on that of the glued manifold. -/
theorem exists_hom_extension {A : Type} [AddCommGroup A] [DivisibleBy A ℤ]
    (u : singularHomology 1 W₁ →+ A) (v : singularHomology 1 W₂ →+ A)
    (i₁ : C(Y, W₁)) (i₂ : C(Y, W₂)) (hi₁ : ∀ y, i₁ y = G.collar₁ (y, 0))
    (hi₂ : ∀ y, i₂ y = G.collar₂ (y, 0))
    (h : ∀ y, u (singularHomologyMap 1 i₁ y) = v (singularHomologyMap 1 i₂ y)) :
    ∃ w : singularHomology 1 G.Space →+ A,
      (∀ x, w (singularHomologyMap 1 ⟨G.inl, G.continuous_inl⟩ x) = u x) ∧
        ∀ x, w (singularHomologyMap 1 ⟨G.inr, G.continuous_inr⟩ x) = v x := by
  let r₁ : C(G.thick₁, W₁) := ⟨G.retract₁, G.continuous_retract₁⟩
  let r₂ : C(G.thick₂, W₂) := ⟨G.retract₂, G.continuous_retract₂⟩
  obtain ⟨w, hw₁, hw₂⟩ := exists_singularHomology_hom_extension G.isOpen_thick₁ G.isOpen_thick₂
    G.thick₁_union_thick₂ (u.comp (singularHomologyMap 1 r₁))
    (v.comp (singularHomologyMap 1 r₂)) fun x ↦ by
      simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
      rw [singularHomologyMap_eq_of_homotopic (G.retract₁_band_homotopic i₁ hi₁),
        singularHomologyMap_eq_of_homotopic (G.retract₂_band_homotopic i₂ hi₂),
        singularHomologyMap_comp, singularHomologyMap_comp, h]
  refine ⟨w, fun x ↦ ?_, fun x ↦ ?_⟩
  · let j : C(W₁, G.thick₁) := ⟨fun a ↦ ⟨G.inl a, G.inl_mem_thick₁ a⟩,
      G.continuous_inl.subtype_mk _⟩
    have e : r₁.comp j = ContinuousMap.id W₁ := ContinuousMap.ext fun a ↦ G.retract₁_inl a _
    rw [show (⟨G.inl, G.continuous_inl⟩ : C(W₁, G.Space)) = (subtypeInclusion G.thick₁).comp j
      from rfl, singularHomologyMap_comp, hw₁, AddMonoidHom.comp_apply,
      ← singularHomologyMap_comp, e, singularHomologyMap_id]
  · let j : C(W₂, G.thick₂) := ⟨fun a ↦ ⟨G.inr a, G.inr_mem_thick₂ a⟩,
      G.continuous_inr.subtype_mk _⟩
    have e : r₂.comp j = ContinuousMap.id W₂ := ContinuousMap.ext fun a ↦ G.retract₂_inr a _
    rw [show (⟨G.inr, G.continuous_inr⟩ : C(W₂, G.Space)) = (subtypeInclusion G.thick₂).comp j
      from rfl, singularHomologyMap_comp, hw₂, AddMonoidHom.comp_apply,
      ← singularHomologyMap_comp, e, singularHomologyMap_id]

end Canon.Manifold.CollarGluing

end
