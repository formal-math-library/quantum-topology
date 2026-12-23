import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.Plane.ChordParts
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Circle

/-!
# The halves of a disc at a crosscut and half discs glued on

A crosscut divides an embedded disc into two embedded discs with the crosscut as common half
circle, each contractible and connected and dense off the crosscut. A half disc glued to a
contractible set along its upper arc leaves it contractible.

## Main results

* `Canon.IsDiscMap.exists_crosscut_halves`
* `Canon.IsDiscMap.contractibleSpace_union_upper`
-/

noncomputable section

open Complex Set Metric Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℂ → X}

/-- An embedded disc keeps contractibility of a compact part. -/
theorem IsDiscMap.contractibleSpace_image (hg : IsDiscMap g) {T : Set ℂ} (hT : IsCompact T)
    (hTb : T ⊆ closedBall 0 1) [ContractibleSpace T] : ContractibleSpace (g '' T) := by
  have := isCompact_iff_compactSpace.1 hT
  let e : T ≃ₜ g '' T := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn g _ (hg.injOn.mono hTb))
    ((continuousOn_iff_continuous_domRestrict.1 (hg.continuousOn.mono hTb)).subtype_mk _)
  exact e.symm.toHomotopyEquiv.contractibleSpace

/-- A crosscut divides an embedded disc into two halves, discs with the crosscut as upper half
circle and the rest of their rims on that of the disc. -/
theorem IsDiscMap.exists_crosscut_halves (hg : IsDiscMap g) {e : ℝ → ℂ} (he : IsCrosscut e) :
    ∃ H : Bool → Set X, (∀ j, IsCompact (H j) ∧ ContractibleSpace (H j) ∧
        IsPreconnected (H j \ g '' (e '' Icc 0 1)) ∧
        H j ⊆ closure (H j \ g '' (e '' Icc 0 1)) ∧
        ∃ q : ℂ → X, IsDiscMap q ∧ q '' closedBall 0 1 = H j ∧
          q '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = g '' (e '' Icc 0 1) ∧
          q '' sphere 0 1 = H j ∩ g '' sphere 0 1 ∪ g '' (e '' Icc 0 1)) ∧
      H true ∪ H false = g '' closedBall 0 1 ∧ H true ∩ H false = g '' (e '' Icc 0 1) := by
  obtain ⟨G, hGc, hGi, hGim, hGfix, hGe⟩ := he.exists_straighten
  have hmaps : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    hGim ▸ mem_image_of_mem G hz
  have hgG : IsDiscMap (g ∘ G) :=
    ⟨hg.continuousOn.comp hGc hmaps, hg.injOn.comp hGi hmaps⟩
  set u := e 0
  set v := e 1
  have hu : ‖u‖ = 1 := he.norm_zero
  have hv : ‖v‖ = 1 := he.norm_one
  have huv : u ≠ v := he.ne
  -- the crosscut is the image of the chord
  have hA : g '' (e '' Icc 0 1) = (g ∘ G) '' segment ℝ u v := by
    rw [segment_eq_image, image_comp g G, image_image G]
    exact congrArg _ (image_congr fun t ht => (hGe t ht).symm)
  have hseg : segment ℝ u v ⊆ closedBall (0 : ℂ) 1 := (convex_closedBall _ _).segment_subset
    (mem_closedBall_zero_iff.2 hu.le) (mem_closedBall_zero_iff.2 hv.le)
  have hzero : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → (sideLine u v z = 0 ↔ z ∈ segment ℝ u v) :=
    fun hz => ⟨fun h => (mem_segment_of_sideLine_eq_zero hu hv huv h
      (mem_closedBall_zero_iff.1 hz)).2, sideLine_eq_zero_of_mem_segment⟩
  have hhalf : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → a ≠ b → segment ℝ a b = segment ℝ u v →
      IsCompact ((g ∘ G) '' chordHalfDisc a b) ∧
      ContractibleSpace ((g ∘ G) '' chordHalfDisc a b) ∧
      IsPreconnected ((g ∘ G) '' chordHalfDisc a b \ g '' (e '' Icc 0 1)) ∧
      (g ∘ G) '' chordHalfDisc a b ⊆
        closure ((g ∘ G) '' chordHalfDisc a b \ g '' (e '' Icc 0 1)) ∧
      ∃ q : ℂ → X, IsDiscMap q ∧ q '' closedBall 0 1 = (g ∘ G) '' chordHalfDisc a b ∧
        q '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = g '' (e '' Icc 0 1) ∧
        q '' sphere 0 1 =
          (g ∘ G) '' chordHalfDisc a b ∩ g '' sphere 0 1 ∪ g '' (e '' Icc 0 1) := by
    intro a b ha hb hab hs
    have hsub : chordHalfDisc a b ⊆ closedBall 0 1 := inter_subset_left
    have hint := interior_chordHalfDisc hab ▸ nonempty_openHalfDisc ha hb hab
    have := (convex_chordHalfDisc a b).contractibleSpace (hint.mono interior_subset)
    set T := closedBall (0 : ℂ) 1 ∩ {z | 0 < sideLine a b z}
    have hT : (g ∘ G) '' T = (g ∘ G) '' chordHalfDisc a b \ g '' (e '' Icc 0 1) := by
      rw [hA, ← hs, ← (hgG.injOn.mono hsub).image_sdiff_subset
        fun z hz => ⟨(convex_closedBall _ _).segment_subset (mem_closedBall_zero_iff.2 ha.le)
          (mem_closedBall_zero_iff.2 hb.le) hz, (sideLine_eq_zero_of_mem_segment hz).ge⟩]
      refine congrArg _ (Set.ext fun z => ⟨fun hz => ⟨⟨hz.1,
        show 0 ≤ sideLine a b z from (show 0 < sideLine a b z from hz.2).le⟩, fun h =>
        (show 0 < sideLine a b z from hz.2).ne' (sideLine_eq_zero_of_mem_segment h)⟩, fun hz =>
        ⟨hz.1.1, (show 0 ≤ sideLine a b z from hz.1.2).lt_of_ne fun h => hz.2
          (mem_segment_of_sideLine_eq_zero ha hb hab h.symm
            (mem_closedBall_zero_iff.1 hz.1.1)).2⟩⟩)
    refine ⟨(isCompact_chordHalfDisc a b).image_of_continuousOn (hgG.continuousOn.mono hsub),
      hgG.contractibleSpace_image (isCompact_chordHalfDisc a b) hsub, ?_, ?_, ?_⟩
    · rw [← hT]
      refine Convex.isPreconnected ?_ |>.image _ (hgG.continuousOn.mono inter_subset_left)
      refine (convex_closedBall _ _).inter fun x hx y hy r s hr hs' hrs => ?_
      simp only [mem_ofPred_eq] at *
      rw [sideLine_combo hrs]
      rcases hr.eq_or_lt with rfl | hr'
      · obtain rfl : s = 1 := by linarith
        simpa using hy
      · nlinarith [mul_pos hr' hx, mul_nonneg hs' hy.le]
    · rw [← hT]
      rintro _ ⟨z, hz, rfl⟩
      have hzc : z ∈ closure (interior (chordHalfDisc a b)) := by
        rw [(convex_chordHalfDisc a b).closure_interior_eq_closure_of_nonempty_interior hint]
        exact subset_closure hz
      refine closure_mono (image_mono fun w hw => ?_)
        (((hgG.continuousOn z (hsub hz)).mono (interior_subset.trans hsub)).mem_closure_image hzc)
      rw [interior_chordHalfDisc hab] at hw
      exact ⟨ball_subset_closedBall hw.1, hw.2⟩
    · obtain ⟨h, hh, hcb, hup, hsph⟩ := exists_chordHalfDisc_map ha hb hab
      have hmap : MapsTo h (closedBall 0 1) (closedBall 0 1) := fun w hw =>
        hsub (hcb.subset (mem_image_of_mem h hw))
      refine ⟨(g ∘ G) ∘ h, hgG.comp hh hmap, by rw [image_comp, hcb], by
        rw [image_comp, hup, hs, hA], ?_⟩
      rw [image_comp, hsph, image_union, hs, ← hA,
        hgG.injOn.image_inter hsub sphere_subset_closedBall, image_comp g G (sphere 0 1),
        (image_congr fun z hz => hGfix z (mem_sphere_zero_iff_norm.1 hz)).trans (image_id _)]
  refine ⟨fun j => bif j then (g ∘ G) '' chordHalfDisc u v else (g ∘ G) '' chordHalfDisc v u,
    ?_, ?_, ?_⟩
  · rintro (_ | _)
    exacts [hhalf v u hv hu huv.symm (segment_symm ℝ v u), hhalf u v hu hv huv rfl]
  · show (g ∘ G) '' chordHalfDisc u v ∪ (g ∘ G) '' chordHalfDisc v u = _
    conv_rhs => rw [← hGim, ← image_comp]
    rw [← image_union]
    refine congrArg _ (Subset.antisymm (union_subset inter_subset_left inter_subset_left)
      fun z hz => ?_)
    rcases le_total 0 (sideLine u v z) with h | h
    exacts [.inl ⟨hz, h⟩, .inr ⟨hz, by rw [mem_ofPred_eq, sideLine_swap u v]; linarith⟩]
  · show (g ∘ G) '' chordHalfDisc u v ∩ (g ∘ G) '' chordHalfDisc v u = _
    rw [← hgG.injOn.image_inter (s := chordHalfDisc u v) (t := chordHalfDisc v u)
      inter_subset_left inter_subset_left, hA]
    refine congrArg _ (Subset.antisymm (fun z hz => ?_) fun z hz => ?_)
    · obtain ⟨⟨hzb, h1⟩, -, h2⟩ := hz
      rw [mem_ofPred_eq, sideLine_swap u v] at h2
      exact (hzero hzb).1 (le_antisymm (by linarith) h1)
    · have h := (hzero (hseg hz)).2 hz
      exact ⟨⟨hseg hz, h.ge⟩, hseg hz, by rw [mem_ofPred_eq, sideLine_swap u v, h, neg_zero]⟩

/-- A half disc glued to a contractible closed set along its upper arc leaves it contractible. -/
theorem IsDiscMap.contractibleSpace_union_upper (hg : IsDiscMap g) {B : Set X} (hB : IsClosed B)
    [ContractibleSpace B] (h : g '' closedBall 0 1 ∩ B = g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) :
    ContractibleSpace ↥(B ∪ g '' closedBall 0 1) := by
  classical
  set b := closedBall (0 : ℂ) 1
  set K := g '' b
  set Y : Set X := B ∪ K
  let P : ℂ → ℂ := fun w => (w.re : ℂ) + (Real.sqrt (1 - w.re ^ 2) : ℂ) * I
  have hP : ∀ w ∈ b, ‖P w‖ = 1 ∧ 0 ≤ (P w).im := fun w hw => by
    have hre : w.re ^ 2 ≤ 1 := by
      have := (abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw)
      nlinarith [abs_nonneg w.re, sq_abs w.re]
    refine ⟨?_, by simp [P, Real.sqrt_nonneg]⟩
    rw [Complex.norm_def, Real.sqrt_eq_one]
    simp [P, normSq_apply, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 - w.re ^ 2)]
    ring
  have hPfix : ∀ w, ‖w‖ = 1 → 0 ≤ w.im → P w = w := fun w hw him => by
    have h1 : w.re * w.re + w.im * w.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hw, one_pow]
    have : Real.sqrt (1 - w.re ^ 2) = w.im := by
      rw [show 1 - w.re ^ 2 = w.im ^ 2 by nlinarith, Real.sqrt_sq him]
    exact Complex.ext (by simp [P]) (by simp [P, this])
  set K' := invFunOn g b
  have hK'c : ContinuousOn K' K :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn
  have hK'm : ∀ y ∈ K, K' y ∈ b ∧ g (K' y) = y := fun y hy => ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  -- slide the half disc onto its arc
  let path : unitInterval × X → X := fun p => if p.2 ∈ K then
    g ((1 - (p.1 : ℝ)) • K' p.2 + (p.1 : ℝ) • P (K' p.2)) else p.2
  have hbm : ∀ (t : unitInterval), ∀ y ∈ K, (1 - (t : ℝ)) • K' y + (t : ℝ) • P (K' y) ∈ b :=
    fun t y hy => convex_closedBall _ _ (hK'm y hy).1
      (mem_closedBall_zero_iff.2 (hP _ (hK'm y hy).1).1.le) (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  have hfix : ∀ (t : unitInterval), ∀ y ∈ B, path (t, y) = y := fun t y hy => by
    by_cases hyK : y ∈ K
    · obtain ⟨w, hw, rfl⟩ := h.le ⟨hyK, hy⟩
      simp only [path, if_pos hyK]
      rw [show K' (g w) = w from hg.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hw.1.le),
        hPfix w hw.1 hw.2, ← add_smul, sub_add_cancel, one_smul]
    · simp [path, hyK]
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn hg.continuousOn).isClosed
  have hcont : ContinuousOn path ((univ ×ˢ B) ∪ (univ ×ˢ K)) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hB) (isClosed_univ.prod hKc)
    · exact continuous_snd.continuousOn.congr fun p hp => hfix p.1 p.2 hp.2
    · have h2 : ContinuousOn (fun p : unitInterval × X => K' p.2) (univ ×ˢ K) :=
        hK'c.comp continuous_snd.continuousOn fun p hp => hp.2
      refine ContinuousOn.congr (hg.continuousOn.comp (f := fun p : unitInterval × X =>
        (1 - (p.1 : ℝ)) • K' p.2 + (p.1 : ℝ) • P (K' p.2)) ?_ fun p hp => hbm p.1 p.2 hp.2)
        fun p hp => by simp [path, show p.2 ∈ K from hp.2]
      have hPc : Continuous P := by fun_prop
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
        h2).add ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
          (hPc.comp_continuousOn h2))
  have hY : ∀ (t : unitInterval), ∀ y ∈ Y, path (t, y) ∈ Y := fun t y hy => by
    by_cases hyK : y ∈ K
    · exact .inr (by simp only [path, if_pos hyK]; exact mem_image_of_mem g (hbm t y hyK))
    · exact .inl ((hfix t y (hy.resolve_right hyK)).symm ▸ hy.resolve_right hyK)
  have hend : ∀ y ∈ Y, path (1, y) ∈ B := fun y hy => by
    by_cases hyK : y ∈ K
    · have := h.ge ⟨_, hP _ (hK'm y hyK).1, rfl⟩
      simpa [path, hyK] using this.2
    · exact (hfix 1 y (hy.resolve_right hyK)).symm ▸ hy.resolve_right hyK
  have hstart : ∀ y, path (0, y) = y := fun y => by
    by_cases hyK : y ∈ K
    · simp [path, hyK, (hK'm y hyK).2]
    · simp [path, hyK]
  have hjoint : Continuous fun p : unitInterval × Y => path (p.1, p.2) :=
    hcont.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => p.2.2.imp (fun h => ⟨trivial, h⟩) fun h => ⟨trivial, h⟩
  let r : C(Y, B) := ⟨fun y => ⟨path (1, y), hend y y.2⟩,
    (hjoint.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let i : C(B, Y) := ⟨fun y => ⟨y, .inl y.2⟩, continuous_subtype_val.subtype_mk _⟩
  let e : ContinuousMap.HomotopyEquiv Y B :=
    { toFun := r
      invFun := i
      left_inv := ⟨ContinuousMap.Homotopy.symm {
        toFun := fun p => ⟨path (p.1, p.2), hY p.1 p.2 p.2.2⟩
        continuous_toFun := hjoint.subtype_mk _
        map_zero_left := fun y => Subtype.ext (hstart y)
        map_one_left := fun y => Subtype.ext rfl }⟩
      right_inv := by
        rw [show r.comp i = ContinuousMap.id B from
          ContinuousMap.ext fun y => Subtype.ext (hfix 1 y y.2)] }
  exact e.contractibleSpace

end Canon

end
