import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightPath
import Canon.Other.Proofs.Lemmas.Skein.SkeinStack

/-!
# Diagrams with changed heights

An increasing change of height that fixes the two faces carries a diagram to an isotopic one. So
a diagram is isotopic to one that stacks it with vertical lines, below or above it.

## Main definitions

* `Canon.SkeinDiagram.changeHeight`: the image of a diagram under a change of height.

## Main results

* `Canon.SkeinDiagram.isIsotopic_changeHeight`: it is isotopic to the diagram.
* `Canon.SkeinDiagram.exists_isIsotopic_isStack_lines`,
  `Canon.SkeinDiagram.exists_isIsotopic_lines_isStack`: a diagram with lines stacked on it or
  under it.
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type w} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S}

namespace SkeinDiagram

/-- The image of a diagram under an increasing change of height that fixes the two faces. -/
def changeHeight (T : SkeinDiagram X Y) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t, 0 < deriv f t) (h0 : f 0 = 0) (h1 : f 1 = 1) : SkeinDiagram X Y where
  graph := T.graph.map (contMDiff_id.prodMap hf.contMDiff)
    (injective_id.prodMap (strictMono_of_deriv_pos hd).injective)
    (injective_mfderiv_changeHeight (hf.differentiable (by simp)) fun t => (hd t).ne')
  free_end i b e h := by
    show f (T.graph.edge i ((b : ℕ) : ℝ)).proj.2 = 0 ∨ f (T.graph.edge i ((b : ℕ) : ℝ)).proj.2 = 1
    rcases T.free_end i b e h with h' | h' <;> rw [h']
    exacts [.inl h0, .inr h1]
  collar := by
    obtain ⟨η, hη, hη2, M, hM, -, hT⟩ := T.exists_picture_eq
    have hm : StrictMono f := strictMono_of_deriv_pos hd
    have hlo : 0 < f η := h0 ▸ hm hη
    have hhi : f (1 - η) < 1 := lt_of_lt_of_eq (hm (sub_lt_self 1 hη)) h1
    set δ := min (min (f η) (1 - f (1 - η))) (1 / 4) with hδdef
    have hd1 : δ ≤ f η := (min_le_left _ _).trans (min_le_left _ _)
    have hd2 : δ ≤ 1 - f (1 - η) := (min_le_left _ _).trans (min_le_right _ _)
    have hd3 : δ ≤ 1 / 4 := min_le_right _ _
    refine ⟨δ, lt_min (lt_min hlo (by linarith)) (by norm_num), by linarith, ?_⟩
    rw [EmbeddedRibbonGraph.ofGraph_map,
      show RibbonPicture.ofGraph T.graph = T.picture from rfl, hT,
      RibbonPicture.map_union, RibbonPicture.map_union, RibbonPicture.restrict_union,
      RibbonPicture.restrict_union,
      SkeinObject.column_map X (hf.differentiable (by simp)) hd,
      SkeinObject.column_map Y (hf.differentiable (by simp)) hd,
      image_Icc_eq hf.continuous hm.monotone hη.le,
      image_Icc_eq hf.continuous hm.monotone (sub_le_self 1 hη.le), h0, h1]
    have hnone : ((M.map (Prod.map id f) :
        RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)).restrict
          {z | z.2 ∉ Ioo δ (1 - δ)}) = (∅, ∅) := by
      refine RibbonPicture.restrict_eq_empty (Set.disjoint_left.2 fun z hz hn => hn ?_)
      rw [RibbonPicture.points_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨hd1.trans_lt (hm (hM w hw).1),
        (hm (hM w hw).2).trans_le (by linarith : f (1 - η) ≤ 1 - δ)⟩
    have hJ : ∀ (Z : SkeinObject V I S) (J K : Set ℝ),
        J ∩ {t | t ∉ Ioo δ (1 - δ)} = K → (Z.column (CouponColour V) J).restrict
          {z | z.2 ∉ Ioo δ (1 - δ)} = Z.column (CouponColour V) K := fun Z J K h =>
      h ▸ Z.restrict_column J {t | t ∉ Ioo δ (1 - δ)}
    rw [hnone, (RibbonPicture.union_empty _).1, hJ X _ (Icc 0 δ), hJ Y _ (Icc (1 - δ) 1)]
    · refine Set.ext fun t => ⟨fun ⟨ht, hn⟩ => ⟨not_lt.1 fun hlt => hn ⟨?_, hlt⟩, ht.2⟩,
        fun ht => ⟨⟨by linarith [ht.1], ht.2⟩, fun hm' => not_lt.2 ht.1 hm'.2⟩⟩
      have hhalf : (1 : ℝ) / 2 < 1 - δ := by linarith
      rcases le_or_gt t δ with h | h
      · have := hm (show η < 1 - η by linarith)
        linarith [ht.1]
      · exact h
    · refine Set.ext fun t => ⟨fun ⟨ht, hn⟩ => ⟨ht.1, not_lt.1 fun hlt => hn ⟨hlt, ?_⟩⟩,
        fun ht => ⟨⟨ht.1, ht.2.trans hd1⟩, fun hm' => not_lt.2 ht.2 hm'.1⟩⟩
      have := hm (show η < 1 - η by linarith)
      linarith [ht.2]

variable (T : SkeinDiagram X Y) {f : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The picture of the image. -/
lemma picture_changeHeight (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t) (h0 : f 0 = 0)
    (h1 : f 1 = 1) : (T.changeHeight hf hd h0 h1).picture = T.picture.map (Prod.map id f) :=
  T.graph.ofGraph_map (contMDiff_id.prodMap hf.contMDiff)
    (injective_id.prodMap (strictMono_of_deriv_pos hd).injective)
    (injective_mfderiv_changeHeight (hf.differentiable (by simp)) fun t => (hd t).ne')

omit [FiniteDimensional ℝ E] in
/-- A diagram is isotopic to its image. -/
theorem isIsotopic_changeHeight (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t) (h0 : f 0 = 0)
    (h1 : f 1 = 1) : T.IsIsotopic (T.changeHeight hf hd h0 h1) := by
  set g : ℝ → ℝ → ℝ := fun s t => t + Real.smoothTransition s * (f t - t) with hg
  have hgs : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hf.comp contDiff_snd).sub contDiff_snd))
  have hgd : ∀ s t, 0 < deriv (g s) t := fun s t => by
    have h : HasDerivAt (g s) (1 + Real.smoothTransition s * (deriv f t - 1)) t :=
      (hasDerivAt_id' t).add ((((hf.differentiable (by simp) t).hasDerivAt).sub
        (hasDerivAt_id' t)).const_mul _)
    rw [h.deriv]
    rcases (Real.smoothTransition.nonneg s).lt_or_eq with h' | h'
    · nlinarith [mul_pos h' (hd t), Real.smoothTransition.le_one s]
    · rw [← h']
      norm_num
  have hgt : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hgs.comp (contDiff_const.prodMk contDiff_id)
  have hid : Prod.map id (g 0) = (id : S × ℝ → S × ℝ) := funext fun z =>
    Prod.ext rfl (by simp [g, Real.smoothTransition.zero_of_nonpos])
  have hone : Prod.map id (g 1) = (Prod.map id f : S × ℝ → S × ℝ) := funext fun z =>
    Prod.ext rfl (by simp [g, Real.smoothTransition.one_of_one_le])
  have hsm : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun p : ℝ × (S × ℝ) => Prod.map id (g p.1) p.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (hgs.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  have hF := contMDiff_tangentMap_family
    (g := fun (s : ℝ) (z : S × ℝ) => Prod.map id (g s) z) hsm
  refine .rel _ _ ⟨fun i p => tangentMap _ _ (Prod.map id (g p.1)) (T.graph.loop i p.2),
    fun i p => tangentMap _ _ (Prod.map id (g p.1)) (T.graph.edge i p.2),
    fun c p => Prod.map id (g p.1) (T.graph.coupon c p.2),
    fun i => hF.comp (contDiff_fst.contMDiff.prodMk
      ((T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)),
    fun i => hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)),
    fun c => hsm.comp (contDiff_fst.contMDiff.prodMk
      ((T.graph.smooth_coupon c).comp contDiff_snd.contMDiff)),
    fun s => ⟨T.changeHeight (hgt s) (hgd s) (by simp [g, h0]) (by simp [g, h1]), Equiv.refl _,
      Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun i t => ?_, fun i t _ => ?_, fun c p _ => ?_,
    Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => ?_, fun i t _ => ?_, fun c p _ => ?_⟩
  · show tangentMap _ _ (Prod.map id (g 0)) _ = _
    rw [hid, tangentMap_id]; rfl
  · show tangentMap _ _ (Prod.map id (g 0)) _ = _
    rw [hid, tangentMap_id]; rfl
  · exact congrFun hid _
  · show _ = tangentMap _ _ (Prod.map id (g 1)) _
    rw [hone]; rfl
  · show _ = tangentMap _ _ (Prod.map id (g 1)) _
    rw [hone]; rfl
  · exact (congrFun hone _).symm

omit [FiniteDimensional ℝ E] in
/-- A change of height that halves the heights up to `c` and fixes `1`. -/
lemma exists_halving {c : ℝ} (hc : c < 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ≤ c, f t = t / 2) ∧ f 1 = 1 := by
  have hg : 0 < expNegInvGlue (1 - c) := expNegInvGlue.pos_of_pos (by linarith)
  set K : ℝ := (1 / 2) / expNegInvGlue (1 - c) with hK
  have hd : Differentiable ℝ fun t => expNegInvGlue (t - c) :=
    (expNegInvGlue.contDiff (n := 1).differentiable (by simp)).comp
      (differentiable_id.sub_const c)
  refine ⟨fun t => t / 2 + K * expNegInvGlue (t - c), (contDiff_id.div_const _).add
      (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))),
    fun t => ?_, fun t ht => by simp [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)], ?_⟩
  · have hm : 0 ≤ deriv (fun t => expNegInvGlue (t - c)) t :=
      (expNegInvGlue.monotone.comp fun a b h => sub_le_sub_right h c).deriv_nonneg
    have hdd : HasDerivAt (fun t => t / 2 + K * expNegInvGlue (t - c))
        (1 / 2 + K * deriv (fun t => expNegInvGlue (t - c)) t) t :=
      ((hasDerivAt_id' t).div_const 2).fun_add ((hd t).hasDerivAt.const_mul K)
    rw [hdd.deriv]
    have : 0 ≤ K * deriv (fun t => expNegInvGlue (t - c)) t := mul_nonneg (by positivity) hm
    linarith
  · show (1 : ℝ) / 2 + K * expNegInvGlue (1 - c) = 1
    rw [hK, div_mul_cancel₀ _ hg.ne']
    norm_num

omit [FiniteDimensional ℝ E] in
/-- A diagram is isotopic to one that stacks vertical lines on it. -/
theorem exists_isIsotopic_isStack_lines :
    ∃ U : SkeinDiagram X Y, T.IsIsotopic U ∧ T.IsStack (lines Y) U := by
  obtain ⟨η, hη, hη2, M, hM, hdir, hT⟩ := T.exists_picture_eq
  obtain ⟨f, hf, hfd, hlow, h1⟩ := exists_halving (c := 1 - η / 2) (by linarith)
  have h0 : f 0 = 0 := by rw [hlow 0 (by linarith)]; norm_num
  refine ⟨_, T.isIsotopic_changeHeight hf hfd h0 h1, ?_⟩
  set half : ℝ → ℝ := fun t => t / 2 with hhalf
  set up : ℝ → ℝ := fun t => (t + 1) / 2 with hup
  have hh : Differentiable ℝ half := differentiable_id.div_const 2
  have hu : Differentiable ℝ up := (differentiable_id.add_const 1).div_const 2
  have hhd : ∀ t, 0 < deriv half t := fun t => by
    rw [show deriv half t = 1 / 2 from ((hasDerivAt_id' t).div_const 2).deriv]; norm_num
  have hud : ∀ t, 0 < deriv up t := fun t => by
    rw [show deriv up t = 1 / 2 from (((hasDerivAt_id' t).add_const (1 : ℝ)).div_const 2).deriv]
    norm_num
  have hmh : Monotone half := (strictMono_of_deriv_pos hhd).monotone
  have hmu : Monotone up := (strictMono_of_deriv_pos hud).monotone
  have hmf : Monotone f := (strictMono_of_deriv_pos hfd).monotone
  show (T.changeHeight hf hfd h0 h1).picture =
    (T.picture.map (Prod.map id half)).union ((lines Y).picture.map (Prod.map id up))
  rw [picture_changeHeight, show (lines Y).picture = _ from isVerticalLines_lines Y, hT,
    RibbonPicture.map_union, RibbonPicture.map_union, RibbonPicture.map_union,
    RibbonPicture.map_union,
    SkeinObject.column_map X (hf.differentiable (by simp)) hfd,
    SkeinObject.column_map Y (hf.differentiable (by simp)) hfd,
    SkeinObject.column_map X hh hhd, SkeinObject.column_map Y hh hhd,
    SkeinObject.column_map Y hu hud,
    image_Icc_eq hf.continuous hmf hη.le, image_Icc_eq hf.continuous hmf (sub_le_self 1 hη.le),
    image_Icc_eq hh.continuous hmh hη.le, image_Icc_eq hh.continuous hmh (sub_le_self 1 hη.le),
    image_Icc_eq hu.continuous hmu zero_le_one,
    map_congr (U := Iio (1 - η / 2)) isOpen_Iio
      (fun z hz => show z.2 < 1 - η / 2 by linarith [(hM z hz).2]) hdir
      (g := half) fun t ht => hlow t (le_of_lt ht)]
  rw [hlow 0 (by linarith), hlow η (by linarith), hlow (1 - η) (by linarith), h1]
  simp only [half, up, zero_div, zero_add, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
  rw [show Icc ((1 - η) / 2) (1 : ℝ) = Icc ((1 - η) / 2) (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by linarith) (by norm_num)).symm, ← SkeinObject.column_union]
  simp only [RibbonPicture.union, RibbonPicture.ribbons, RibbonPicture.coupons]
  refine Prod.ext ?_ ?_ <;> ac_rfl

omit [FiniteDimensional ℝ E] in
/-- A diagram is isotopic to one that stacks it on vertical lines. -/
theorem exists_isIsotopic_lines_isStack :
    ∃ U : SkeinDiagram X Y, T.IsIsotopic U ∧ (lines X).IsStack T U := by
  obtain ⟨η, hη, hη2, M, hM, hdir, hT⟩ := T.exists_picture_eq
  obtain ⟨g, hg, hgd, hlow, hg1⟩ := exists_halving (c := 1 - η / 2) (by linarith)
  set f : ℝ → ℝ := fun t => 1 - g (1 - t) with hfdef
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub (hg.comp (contDiff_const.sub contDiff_id))
  have hfd : ∀ t, 0 < deriv f t := fun t => by
    have hdd : HasDerivAt f (-(deriv g (1 - t) * -1)) t :=
      ((hg.differentiable (by simp) (1 - t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_sub 1)).const_sub 1
    rw [hdd.deriv]
    simpa using hgd (1 - t)
  have hhigh : ∀ t, η / 2 ≤ t → f t = (t + 1) / 2 := fun t ht => by
    rw [hfdef]
    simp only
    rw [hlow (1 - t) (by linarith)]
    ring
  have h0 : f 0 = 0 := by simp [f, hg1]
  have h1 : f 1 = 1 := by rw [hhigh 1 (by linarith)]; norm_num
  refine ⟨_, T.isIsotopic_changeHeight hf hfd h0 h1, ?_⟩
  set half : ℝ → ℝ := fun t => t / 2 with hhalf
  set up : ℝ → ℝ := fun t => (t + 1) / 2 with hup
  have hh : Differentiable ℝ half := differentiable_id.div_const 2
  have hu : Differentiable ℝ up := (differentiable_id.add_const 1).div_const 2
  have hhd : ∀ t, 0 < deriv half t := fun t => by
    rw [show deriv half t = 1 / 2 from ((hasDerivAt_id' t).div_const 2).deriv]; norm_num
  have hud : ∀ t, 0 < deriv up t := fun t => by
    rw [show deriv up t = 1 / 2 from (((hasDerivAt_id' t).add_const (1 : ℝ)).div_const 2).deriv]
    norm_num
  have hmh : Monotone half := (strictMono_of_deriv_pos hhd).monotone
  have hmu : Monotone up := (strictMono_of_deriv_pos hud).monotone
  have hmf : Monotone f := (strictMono_of_deriv_pos hfd).monotone
  show (T.changeHeight hf hfd h0 h1).picture =
    ((lines X).picture.map (Prod.map id half)).union (T.picture.map (Prod.map id up))
  rw [picture_changeHeight, show (lines X).picture = _ from isVerticalLines_lines X, hT,
    RibbonPicture.map_union, RibbonPicture.map_union, RibbonPicture.map_union,
    RibbonPicture.map_union,
    SkeinObject.column_map X (hf.differentiable (by simp)) hfd,
    SkeinObject.column_map Y (hf.differentiable (by simp)) hfd,
    SkeinObject.column_map X hh hhd, SkeinObject.column_map X hu hud,
    SkeinObject.column_map Y hu hud,
    image_Icc_eq hf.continuous hmf hη.le, image_Icc_eq hf.continuous hmf (sub_le_self 1 hη.le),
    image_Icc_eq hu.continuous hmu hη.le, image_Icc_eq hu.continuous hmu (sub_le_self 1 hη.le),
    image_Icc_eq hh.continuous hmh zero_le_one,
    map_congr (U := Ioi (η / 2)) isOpen_Ioi
      (fun z hz => show η / 2 < z.2 by linarith [(hM z hz).1]) hdir
      (g := up) fun t ht => hhigh t (le_of_lt ht)]
  rw [h0, hhigh η (by linarith), hhigh (1 - η) (by linarith), h1]
  simp only [half, up, zero_div, zero_add, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
  rw [show Icc (0 : ℝ) ((η + 1) / 2) = Icc 0 (1 / 2) ∪ Icc (1 / 2) ((η + 1) / 2) from
      (Icc_union_Icc_eq_Icc (by norm_num) (by linarith)).symm, ← SkeinObject.column_union]
  simp only [RibbonPicture.union, RibbonPicture.ribbons, RibbonPicture.coupons]
  refine Prod.ext ?_ ?_ <;> ac_rfl

end SkeinDiagram

end Canon

end
