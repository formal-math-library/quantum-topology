/-
Moving finitely many disjoint curves of an open part of a closed surface.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers

/-!
# Ambient isotopies of families of disjoint curves

* `Surface.exists_smooth_family`: disjoint simple closed curves of an open part of a closed smooth
  surface are carried to smooth ones by an ambient isotopy of the part.
* `Canon.SimpleClosedCurve.ambientIsotopic_iUnion_of_isHomotopicTo`: disjoint smooth curves, none
  null-homotopic, are ambient isotopic to disjoint curves freely homotopic to them.
* `Canon.SimpleClosedCurve.IsMinimalFamily.disjoint_range_of_loop`: two curves of a minimal
  family are disjoint when a loop homotopic to one misses a curve homotopic to the other.

No compactness is asked of the part.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Surface

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
  (U : TopologicalSpace.Opens N)

/-- A curve of an open part of a closed surface is moved to a smooth one by an isotopy of the part
which fixes a given closed set missing it. -/
theorem exists_smooth_curve_of_opens {C P : Set U} (hC : IsSimpleClosedCurve C) (hP : IsClosed P)
    (hCP : Disjoint C P) :
    ∃ (x : Canon.SimpleClosedCurve (𝓡 2) U) (G : I → U ≃ₜ U),
      Continuous (fun p : I × U => G p.1 p.2) ∧ G 0 = Homeomorph.refl U ∧
        (∀ t, ∀ y ∈ P, G t y = y) ∧ G 1 '' C = x.range := by
  have hQ : IsClosed (Subtype.val '' P ∪ (U : Set N)ᶜ) := by
    rw [← isOpen_compl_iff, show (Subtype.val '' P ∪ (U : Set N)ᶜ)ᶜ = Subtype.val '' Pᶜ by
      ext y
      constructor
      · intro h
        simp only [compl_union, compl_compl, mem_inter_iff, mem_compl_iff] at h
        exact ⟨⟨y, h.2⟩, fun hy => h.1 ⟨_, hy, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩ (⟨z, hz, e⟩ | h)
        exacts [hy (Subtype.ext e ▸ hz), h y.2]]
    exact U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hP.isOpen_compl
  have hdis : Disjoint (Subtype.val '' C) (Subtype.val '' P ∪ (U : Set N)ᶜ) := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ (⟨z, hz, e⟩ | h)
    exacts [disjoint_left.1 hCP hy (Subtype.ext e ▸ hz), h y.2]
  have hC' : IsSimpleClosedCurve ((Subtype.val : U → N) '' C) := by
    obtain ⟨η, hη, rfl⟩ := hC
    exact ⟨Subtype.val ∘ η, IsEmbedding.subtypeVal.comp hη, range_comp _ _⟩
  obtain ⟨x, F, hF, h0, hfix, h1⟩ := exists_isotopy_image_eq_smooth hQ hC' hdis
  have hmem : ∀ t, ∀ y : N, y ∈ U ↔ F t y ∈ U := fun t y => by
    constructor
    · intro hy
      by_contra h
      have := (F t).injective (hfix t _ (Or.inr h))
      exact h (this.symm ▸ hy)
    · intro h
      by_contra hy
      exact hy (hfix t y (Or.inr hy) ▸ h)
  have hxU : ∀ t, x.toFun t ∈ U := fun t => by
    obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ := h1.symm.subset (show x.toFun t ∈ x.range from ⟨t, rfl⟩)
    exact hy ▸ (hmem 1 y).1 y.2
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => (⟨x.toFun t, hxU t⟩ : U) := fun t =>
    (ContMDiffAt.subtypeVal_comp_iff U _ t).1 (x.contMDiff_toFun t)
  refine ⟨⟨fun t => ⟨x.toFun t, hxU t⟩, hcs, fun t => Subtype.ext (x.periodic t),
    fun s t h => x.injective_mod s t (congrArg Subtype.val h), fun t hz => x.immersion t ?_⟩,
    fun t => (F t).subtype (hmem t), ?_, ?_,
    fun t y hy => Subtype.ext (hfix t _ (Or.inl ⟨y, hy, rfl⟩)),
    ?_⟩
  · rw [show x.toFun = Subtype.val ∘ fun t => (⟨x.toFun t, hxU t⟩ : U) from rfl,
      mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hcs.mdifferentiableAt (n := ∞) (by simp))]
    exact (congrArg (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → N) ⟨x.toFun t, hxU t⟩) hz).trans
      (ContinuousLinearMap.map_zero _)
  · exact
      (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact Homeomorph.ext fun y => Subtype.ext (DFunLike.congr_fun h0 (y : N))
  · refine Subtype.val_injective.image_injective ?_
    rw [← image_comp, Canon.SimpleClosedCurve.range, ← range_comp]
    exact (image_comp (F 1) Subtype.val C).trans h1

/-- Disjoint curves of an open part of a closed surface are carried to smooth ones by one isotopy
of the part. -/
theorem exists_smooth_family {n : ℕ} {C : Fin n → Set U} (hC : ∀ i, IsSimpleClosedCurve (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ (x : Fin n → Canon.SimpleClosedCurve (𝓡 2) U) (G : I → U ≃ₜ U),
      Continuous (fun p : I × U => G p.1 p.2) ∧ G 0 = Homeomorph.refl U ∧
        ∀ i, G 1 '' C i = (x i).range := by
  suffices h : ∀ k ≤ n, ∃ G : I → U ≃ₜ U, Continuous (fun p : I × U => G p.1 p.2) ∧
      G 0 = Homeomorph.refl U ∧ ∀ i : Fin n, (i : ℕ) < k →
        ∃ x : Canon.SimpleClosedCurve (𝓡 2) U, G 1 '' C i = x.range by
    obtain ⟨G, hG, h0, hx⟩ := h n le_rfl
    choose x hx using fun i => hx i i.2
    exact ⟨x, G, hG, h0, hx⟩
  intro k hk
  induction k with
  | zero => exact ⟨fun _ => Homeomorph.refl U, continuous_snd, rfl, fun i hi => absurd hi (by simp)⟩
  | succ k ih =>
    obtain ⟨G, hG, h0, hx⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨x, K, hK, k0, kfix, k1⟩ := exists_smooth_curve_of_opens U
      (P := ⋃ i ∈ ({⟨k, hk⟩}ᶜ : Set (Fin n)), G 1 '' C i)
      ((isSimpleClosedCurve_image_homeomorph (G 1) _).2 (hC ⟨k, hk⟩))
      ((toFinite _).isClosed_biUnion fun i _ =>
        (G 1).isClosedMap _ (hC i).isCompact.isClosed)
      (disjoint_iUnion₂_right.2 fun i hi => (disjoint_image_iff (G 1).injective).2
        (hdis (Ne.symm hi)))
    refine ⟨fun t => (G t).trans (K t), hK.comp (continuous_fst.prodMk hG),
      Homeomorph.ext fun y => by simp [h0, k0], fun i hi => ?_⟩
    have hco : (((G 1).trans (K 1) : U ≃ₜ U) : U → U) = K 1 ∘ G 1 := rfl
    rcases eq_or_ne i ⟨k, hk⟩ with rfl | hne
    · exact ⟨x, by rw [hco, image_comp, k1]⟩
    · have hne' : (i : ℕ) ≠ k := fun e => hne (Fin.ext e)
      obtain ⟨y, hy⟩ := hx i (by omega)
      refine ⟨y, ?_⟩
      rw [hco, image_comp, ← hy]
      exact EqOn.image_eq_self fun z hz => kfix 1 z (mem_biUnion hne hz)

/-- Loops freely homotopic up to direction: symmetry. -/
theorem exists_sign_loopHomotopic_symm {X : Type*} [TopologicalSpace X] {a b : ℝ → X}
    (h : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic a fun t => b (ε * t)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic b fun t => a (ε * t) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, ?_⟩
  have := h.symm.comp_mul hε
  rcases hε with rfl | rfl <;> simpa using this

/-- Loops freely homotopic up to direction: transitivity. -/
theorem exists_sign_loopHomotopic_trans {X : Type*} [TopologicalSpace X] {a b c : ℝ → X}
    (h : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic a fun t => b (ε * t))
    (h' : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic b fun t => c (ε * t)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic a fun t => c (ε * t) := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨δ, hδ, h'⟩ := h'
  refine ⟨δ * ε, ?_, h.trans ?_⟩
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  · simpa [mul_assoc] using h'.comp_mul hε

end Surface

namespace Canon.SimpleClosedCurve

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Disjoint curves, none null-homotopic, are ambient isotopic to disjoint curves to which they
are freely homotopic up to direction. -/
theorem ambientIsotopic_iUnion_of_isHomotopicTo (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hne : ∀ i z, ¬ Surface.LoopHomotopic (x i).toFun fun _ => z)
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range)
    (h : ∀ i, (x i).IsHomotopicTo (y i)) :
    Knot.AmbientIsotopic (⋃ i, (x i).range) (⋃ i, (y i).range) := by
  choose ε hε hH using h
  obtain ⟨M, _, _, _, _, _, o', ⟨Φ⟩⟩ := exists_overHalfSpace_two o
  have hγ := isCurveSystem_comp Φ hx (δ := fun _ => 1) fun _ => .inl rfl
  have hγ' := isCurveSystem_comp Φ hy hε
  obtain ⟨-, Ψ, h1, h0, him⟩ :=
    FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o' hγ hγ'
      (fun i z hz => hne i (Φ.symm z) (by
        simpa [Function.comp_def] using hz.comp Φ.symm.continuous)) fun i => by
      have := (hH i).comp Φ.contMDiff.continuous
      simpa [Function.comp_def] using this
  simp only [fun i => (x i).range_comp_mul Φ (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1),
    fun i => (y i).range_comp_mul Φ (hε i), ← image_iUnion] at him
  have hM : Knot.AmbientIsotopic (Φ '' ⋃ i, (x i).range) (Φ '' ⋃ i, (y i).range) :=
    ⟨fun t => Skein.SurfaceDiagram.timeMap Ψ.toHomeomorph h1 t, by
      exact continuous_snd.comp (Ψ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)),
      Homeomorph.ext fun p => by
        show (Ψ ((0 : ℝ), p)).2 = p
        rw [h0],
      by
        rw [← him]
        rfl⟩
  have := hM.image Φ.symm.toHomeomorph
  simpa [← image_comp] using this

/-- **Disjointness in a minimal family.**  Two curves of a minimal family are disjoint if some
loop homotopic to the second misses some curve homotopic to the first. -/
theorem IsMinimalFamily.disjoint_range_of_loop (o : ManifoldOrientation (𝓡 2) F) {ι : Type*}
    {d : ι → SimpleClosedCurve (𝓡 2) F} (hd : IsMinimalFamily d) {i j : ι} (hij : i ≠ j)
    (hne : ∀ z, ¬ Surface.LoopHomotopic (d i).toFun fun _ => z)
    {x : SimpleClosedCurve (𝓡 2) F} (hx : (d i).IsHomotopicTo x) {ψ : ℝ → F}
    (hψ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic (d j).toFun fun t => ψ (ε * t))
    (hdis : Disjoint x.range (Set.range ψ)) : Disjoint (d i).range (d j).range := by
  obtain ⟨G, hG, h0, h1⟩ := ambientIsotopic_iUnion_of_isHomotopicTo o
    (x := fun _ : Fin 1 => x) (y := fun _ => d i)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun _ => hx.symm.not_null hne)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hx.symm
  simp only [iUnion_const] at h1
  obtain ⟨ε, hε, H, hHc, hH0, hH1, hHp⟩ := hψ
  have hper : ∀ t, ψ (ε * (t + 1)) = ψ (ε * t) := fun t => by
    exact (hH1 _).symm.trans ((hHp 1 t).trans (hH1 t))
  have hψc : Continuous fun t => ψ (ε * t) :=
    (hHc.comp (continuous_const.prodMk continuous_id)).congr hH1
  have hmove : Surface.LoopHomotopic (d j).toFun fun t => G 1 (ψ (ε * t)) :=
    Surface.LoopHomotopic.trans ⟨H, hHc, hH0, hH1, hHp⟩
      ⟨fun q => G (projIcc (0 : ℝ) 1 zero_le_one q.1) (ψ (ε * q.2)),
        hG.comp (((continuous_projIcc (h := (zero_le_one' ℝ))).comp continuous_fst).prodMk
          (hψc.comp continuous_snd)),
        fun t => by simp [projIcc_left, h0], fun t => by simp [projIcc_right],
        fun u t => by simp only [hper t]⟩
  have hempty : Ico (0 : ℝ) 1 ∩ (fun t => G 1 (ψ (ε * t))) ⁻¹' (d i).range = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨z, hzx, hz⟩ := h1.symm.subset ht.2
    exact disjoint_left.1 hdis hzx ⟨ε * t, ((G 1).injective hz).symm⟩
  have := hd.minimal hij _ hmove
  rw [hempty, encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero,
    ncard_eq_zero (finite_inter_range o (hd.transverse hij))] at this
  exact disjoint_iff_inter_eq_empty.2 this

end Canon.SimpleClosedCurve
