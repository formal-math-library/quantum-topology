import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Content
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CubeCircle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus

/-!
# The encircled cube

Graphs that differ only in a cube of a column, straight in the rest of it, have values that are
one linear function of the evaluation of the drawing in the cube. With a flat circle of framing
number zero round the column below the cube the values are that function of the evaluation of
the encircling followed by that of the drawing.

## Main results

* `Canon.SpaceRibbonGraph.exists_linearMap_encircledCube`
-/

noncomputable section

open CategoryTheory Set Function Real
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule Skein Skein.Encircled Skein.RibbonTangle

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A straight row of arcs through the cube draws there the diagram of vertical strands. -/
theorem Skein.IsStraightRow.isDrawing_id {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {P : SpacePicture κ Coupon}
    {s : List (TangleEnd κ)} {x : Fin s.length → ℝ} (h : IsStraightRow P s x (-1) 1)
    (harcs : (P.restrict closedBox).IsOfArcs) :
    IsDrawing (P.restrict closedBox) (SlicedTangle.id s) := by
  rw [closedBox_eq_columnBox] at harcs ⊢
  refine ⟨?_, ?_, harcs⟩
  · rintro z (⟨d, ⟨hd, hU⟩, rfl⟩ | hz)
    · obtain ⟨j, h0, h2, -⟩ := h.straight d hd hU
      exact ⟨by rw [h0]; exact h.abs_lt j, abs_le.2 hU.2.2, by rw [h2]; norm_num⟩
    · obtain ⟨c, ⟨hc, p, hp⟩, -⟩ := mem_iUnion₂.1 hz
      exact (h.coupons.subset ⟨hc, p, hp⟩).elim
  · show IsVertical _ _ _ _
    rw [show (P.restrict (columnBox (-1) 1)).restrict {z | z 1 ∈ Icc (-1) 1} =
      P.restrict (columnBox (-1) 1) from
      Prod.ext (Set.ext fun e => ⟨fun he => he.1, fun he => ⟨he, he.2.2.2⟩⟩)
        (Set.ext fun c => ⟨fun hc => hc.1, fun hc => ⟨hc, hc.2.imp fun _ hp => hp.2.2⟩⟩)]
    exact h.isVertical le_rfl le_rfl

namespace SpaceRibbonGraph

/-- A graph is isotopic to its image under the squeeze of two stacked cubes. -/
lemma exists_isIsotopic_squeezed (S : SpaceRibbonGraph r) :
    ∃ T : SpaceRibbonGraph r, S.IsIsotopic T ∧
      RibbonPicture.ofGraph T.1 = (RibbonPicture.ofGraph S.1).map stackSqueeze := by
  set σ := smoothTransition
  let g : ℝ → E3 → E3 := fun s z =>
    axisScale ![1, 1 - 2 / 3 * σ s, 1] z + !₂[0, -(σ s / 2), 0]
  have hk : ∀ s, 0 < 1 - 2 / 3 * σ s := fun s => by linarith [smoothTransition.le_one s]
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E3 => g p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    have : ContDiff ℝ ∞ fun p : ℝ × E3 => σ p.1 := smoothTransition.contDiff.comp contDiff_fst
    fin_cases i <;> simp [g] <;> fun_prop
  have hinj : ∀ s, Injective (g s) := fun s v w e => PiLp.ext fun i => by
    have := congrArg (fun z : E3 => z i) e
    fin_cases i <;> simpa [g, (hk s).ne'] using this
  have himm : ∀ s z, Injective (mfderiv (𝓡 3) (𝓡 3) (g s) z) := fun s z => by
    rw [mfderiv_eq_fderiv]
    show Injective (fderiv ℝ (fun z => axisScale ![1, 1 - 2 / 3 * σ s, 1] z +
      !₂[0, -(σ s / 2), 0]) z : E3 → E3)
    rw [fderiv_add_const, ContinuousLinearMap.fderiv]
    intro v w e
    refine PiLp.ext fun i => ?_
    have := congrArg (fun z : E3 => z i) e
    fin_cases i <;> simpa [(hk s).ne'] using this
  refine ⟨_, ClosedEmbeddedRibbonGraph.isIsotopic_map S hg hinj himm (fun z => PiLp.ext fun i => by
    fin_cases i <;> simp [g, σ]), ?_⟩
  refine (EmbeddedRibbonGraph.ofGraph_map S.1
    (hg.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1)).trans ?_
  congr 1
  funext z
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [g, σ, stackSqueeze]
  norm_num

/-- Whether a link off a region meets a graph depends only on what the graph shows off it. -/
lemma disjoint_image_iff_of_restrict_eq {G G' : SpaceRibbonGraph r} {L : FramedLink (𝓡 3) E3}
    {K : Set E3} (hK : Disjoint L.image K)
    (h : (RibbonPicture.ofGraph G.1).restrict Kᶜ = (RibbonPicture.ofGraph G'.1).restrict Kᶜ) :
    Disjoint L.image G.1.image ↔ Disjoint L.image G'.1.image := by
  refine ⟨fun hd => disjoint_left.2 fun z hz hz' => ?_,
    fun hd => disjoint_left.2 fun z hz hz' => ?_⟩
  · exact disjoint_left.1 hd hz
      (mem_image_of_restrict_eq h.symm hz' (disjoint_left.1 hK hz))
  · exact disjoint_left.1 hd hz
      (mem_image_of_restrict_eq h hz' (disjoint_left.1 hK hz))

/-- **The encircled cube.** Graphs equal off the upper cube of a column, straight in the rest of
the column: the values with loops off the column are one linear function of the drawing in the
cube and, with a flat circle of framing number zero round the lower part, this function of the
encircling followed by the drawing. -/
theorem exists_linearMap_encircledCube {t : List (TangleEnd (UnrolledWeightModule r))}
    {x : Fin t.length → ℝ} (hx : ∀ j, |x j| < 3 / 4)
    (hP : ∃ e ∈ t, Projective e.1) (G₀ : SpaceRibbonGraph r) (C : SpatialFramedLink)
    (hC : C.numComponents = 1)
    (hcurve : ∀ i u, C.curve i u =
      !₂[3 / 4 * cos (2 * π * u), 0, -(3 / 4 * sin (2 * π * u))])
    (hf : ∀ i, C.framingNumber i = 0) (L : FramedLink (𝓡 3) E3)
    (hL : Disjoint L.image (columnBox (-2) 5))
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    ∃ W : (endsObject id t ⟶ endsObject id t) →ₗ[ℂ] ℂ, ∀ (G : SpaceRibbonGraph r)
      (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t),
      (RibbonPicture.ofGraph G.1).restrict (columnBox 2 4)ᶜ =
        (RibbonPicture.ofGraph G₀.1).restrict (columnBox 2 4)ᶜ →
      IsDrawing (((RibbonPicture.ofGraph G.1).restrict (columnBox 2 4)).map
        (axisAffine (fun _ => 1) !₂[0, -3, 0])) d →
      IsStraightRow (RibbonPicture.ofGraph G.1) t x (-2) 2 →
      IsStraightRow (RibbonPicture.ofGraph G.1) t x 4 5 →
      G.valueWithLoops L Ω = W (d.eval id fun _ _ f => f) ∧
      ∀ (U : UnrolledWeightModule r) (hd : Disjoint C.toFramedLink.image G.1.image),
        (G.withLoops C.toFramedLink (fun _ => U) hd).valueWithLoops L Ω =
          W ((SlicedTangle.encircling true t U).eval id (fun _ _ f => f) ≫
            d.eval id fun _ _ f => f) := by
  classical
  set V := columnBox 2 4
  let 𝒢₀ := {p : SpaceRibbonGraph r ×
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t //
    (RibbonPicture.ofGraph p.1.1).restrict Vᶜ = (RibbonPicture.ofGraph G₀.1).restrict Vᶜ ∧
    IsDrawing (((RibbonPicture.ofGraph p.1.1).restrict V).map
      (axisAffine (fun _ => 1) !₂[0, -3, 0])) p.2 ∧
    IsStraightRow (RibbonPicture.ofGraph p.1.1) t x (-2) 2 ∧
    IsStraightRow (RibbonPicture.ofGraph p.1.1) t x 4 5}
  -- no circle or one circle of some colour
  let 𝒢 := (p : 𝒢₀) ×
    Option {U : UnrolledWeightModule r // Disjoint C.toFramedLink.image p.1.1.1.image}
  let mid : 𝒢 →
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t := fun p =>
    p.2.elim (SlicedTangle.id t) fun U => SlicedTangle.encircling true t U.1
  let gr : 𝒢 → SpaceRibbonGraph r := fun p =>
    p.2.elim p.1.1.1 fun U => p.1.1.1.withLoops C.toFramedLink (fun _ => U.1) U.2
  let v : 𝒢 → (endsObject id t ⟶ endsObject id t) := fun p =>
    (mid p).eval id (fun _ _ f => f) ≫ p.1.1.2.eval id fun _ _ f => f
  let φ : 𝒢 → ℂ := fun p => (gr p).valueWithLoops L Ω
  suffices h : ∀ a : 𝒢 →₀ ℂ, Finsupp.linearCombination ℂ v a = 0 →
      Finsupp.linearCombination ℂ φ a = 0 by
    set lv := Finsupp.linearCombination ℂ v
    set lφ := Finsupp.linearCombination ℂ φ
    obtain ⟨W, hW⟩ := LinearMap.exists_extend
      (((LinearMap.ker lv).liftQ lφ fun a ha => h a ha) ∘ₗ
        lv.quotKerEquivRange.symm.toLinearMap)
    have key : ∀ p : 𝒢, φ p = W (v p) := fun p => by
      have h := LinearMap.congr_fun hW
        ⟨lv (Finsupp.single p 1), LinearMap.mem_range_self lv _⟩
      have e : W (lv (Finsupp.single p 1)) = lφ (Finsupp.single p 1) := h.trans (by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.quotKerEquivRange_symm_apply_image]
        rfl)
      simpa [lv, lφ] using e.symm
    refine ⟨W, fun G d h1 h2 h3 h4 => ⟨?_, fun U hd =>
      key ⟨⟨(G, d), h1, h2, h3, h4⟩, some ⟨U, hd⟩⟩⟩⟩
    refine (key ⟨⟨(G, d), h1, h2, h3, h4⟩, none⟩).trans (congrArg W ?_)
    show CategoryStruct.comp ((SlicedTangle.id t).eval _ _) _ = _
    rw [SlicedTangle.eval_id, Category.id_comp]
  intro a ha
  -- the circle lies in the column
  have hCbox : C.toFramedLink.image ⊆ columnBox (-1) 1 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hq
    show C.curve i u ∈ _
    rw [show C.curve i u = _ from hcurve i u, ← closedBox_eq_columnBox]
    intro k
    have h1 := abs_le.1 (abs_cos_le_one (2 * π * u))
    have h2 := abs_le.1 (abs_sin_le_one (2 * π * u))
    rw [abs_le]
    fin_cases k <;> simp <;> constructor <;> linarith
  have hLC : Disjoint L.image C.toFramedLink.image :=
    hL.mono_right (hCbox.trans (columnBox_subset (by norm_num) (by norm_num)))
  have hVU : V ⊆ columnBox (-2) 5 := columnBox_subset (by norm_num) (by norm_num)
  have hiff : ∀ p : 𝒢, Disjoint L.image (gr p).1.image ↔ Disjoint L.image G₀.1.image := by
    rintro ⟨p, _ | U⟩
    · exact disjoint_image_iff_of_restrict_eq (hL.mono_right hVU) p.2.1
    · show Disjoint L.image (p.1.1.withLoops C.toFramedLink (fun _ => U.1) U.2).1.image ↔ _
      rw [withLoops, EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph,
        disjoint_union_right, disjoint_image_iff_of_restrict_eq (hL.mono_right hVU) p.2.1]
      exact and_iff_right hLC
  rcases em (Disjoint L.image G₀.1.image) with hG₀ | hG₀
  swap
  · rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [φ, valueWithLoops, mt (hiff p).1 hG₀]
  rw [Finsupp.linearCombination_apply] at ha ⊢
  simp only [φ, valueWithLoops, dif_pos ((hiff _).2 hG₀), smul_eq_mul, Finsupp.sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [mul_left_comm (a _)]
  rw [← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  -- one colouring of the loops
  let n := a.support.card
  let P : Fin n → 𝒢 := fun i => (a.support.equivFin.symm i : 𝒢)
  have hsum : ∀ {X : Type} [AddCommMonoid X] (f : 𝒢 → X),
      ∑ p ∈ a.support, f p = ∑ i : Fin n, f (P i) := fun f => by
    rw [← Finset.sum_attach]
    exact (Equiv.sum_comp a.support.equivFin.symm fun p => f (p : 𝒢)).symm
  have hLG : ∀ i, Disjoint L.image (P i).1.1.1.1.image := fun i =>
    (disjoint_image_iff_of_restrict_eq (hL.mono_right hVU) (P i).1.2.1).2 hG₀
  let R : Fin n → SpaceRibbonGraph r := fun i => (P i).1.1.1.withLoops L c (hLG i)
  have hRloc : ∀ i, ∀ {K : Set E3}, K ⊆ columnBox (-2) 5 →
      (RibbonPicture.ofGraph (R i).1).restrict K =
        (RibbonPicture.ofGraph (P i).1.1.1.1).restrict K := fun i K hK =>
    restrict_withLoops _ L c _ (hL.mono_right hK)
  have hRrow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (R i).1) t x (-2) 2 :=
    fun i => (P i).1.2.2.2.1.congr (hRloc i (columnBox_subset le_rfl (by norm_num)))
  have hRtop : ∀ i, IsStraightRow (RibbonPicture.ofGraph (R i).1) t x 4 5 :=
    fun i => (P i).1.2.2.2.2.congr (hRloc i (columnBox_subset (by norm_num) le_rfl))
  have hmid : ∀ p : 𝒢, ∀ (hp : Disjoint L.image p.1.1.1.1.image),
      IsStraightRow (RibbonPicture.ofGraph (p.1.1.1.withLoops L c hp).1) t x (-1) 1 →
      ∀ (h' : Disjoint L.image (gr p).1.image), ∃ S : SpaceRibbonGraph r,
        ((gr p).withLoops L c h').value = S.value ∧
        (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
          (RibbonPicture.ofGraph (p.1.1.1.withLoops L c hp).1).restrict modelBoxᶜ ∧
        IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox) (mid p) := by
    rintro ⟨p, _ | U⟩ hp hrow h'
    · exact ⟨_, rfl, rfl,
        hrow.isDrawing_id (closedBox_eq_columnBox ▸ hrow.isOfArcs (by norm_num))⟩
    · have hCR : Disjoint C.toFramedLink.image (p.1.1.withLoops L c hp).1.image := by
        simp only [withLoops]
        rw [EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph, disjoint_union_right]
        exact ⟨hLC.symm, U.2⟩
      obtain ⟨S, hS, hout, hin⟩ := exists_encircled_row (p.1.1.withLoops L c hp) hrow hx C hC
        hcurve hf U.1 hCR
      exact ⟨S, (value_withLoops_withLoops_comm hLC c (fun _ => U.1) hp U.2 _ hCR).trans
        (value_eq_value_of_isIsotopic hS), hout, hin⟩
  choose S hSval hSout hSin using fun i => hmid (P i) (hLG i)
    ((hRrow i).mono (by norm_num) (by norm_num)) ((hiff (P i)).2 hG₀)
  choose T hTiso hTpic using fun i => exists_isIsotopic_squeezed (S i)
  have hval : ∀ i, ((gr (P i)).withLoops L c ((hiff (P i)).2 hG₀)).value = (T i).value := fun i =>
    (hSval i).trans (value_eq_value_of_isIsotopic (hTiso i))
  rw [hsum fun p => a p * _]
  simp only [hval]
  have hS : ∀ i, ∀ {K : Set E3}, K ⊆ modelBoxᶜ →
      (RibbonPicture.ofGraph (S i).1).restrict K = (RibbonPicture.ofGraph (R i).1).restrict K :=
    fun i K hK => by
      rw [← RibbonPicture.restrict_restrict _ hK, hSout i, RibbonPicture.restrict_restrict _ hK]
  have hbox : ∀ {a b : ℝ}, b ≤ -1 ∨ 1 ≤ a → columnBox a b ⊆ modelBoxᶜ := fun hab =>
    (disjoint_columnBox_modelBox hab).subset_compl_right
  have hlow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (S i).1) t x (-2) (-1) :=
    fun i => ((hRrow i).mono le_rfl (by norm_num)).congr (hS i (hbox (.inl le_rfl)))
  have hmid : ∀ i, IsStraightRow (RibbonPicture.ofGraph (S i).1) t x 1 2 :=
    fun i => ((hRrow i).mono (by norm_num) le_rfl).congr (hS i (hbox (.inr le_rfl)))
  have htop : ∀ i, IsStraightRow (RibbonPicture.ofGraph (S i).1) t x 4 5 :=
    fun i => (hRtop i).congr (hS i (hbox (.inr (by norm_num))))
  have hcube : ({z | ∀ k, |z k| ≤ 1} : Set E3) = closedBox := rfl
  refine sum_mul_value_eq_zero_of_substitution T (fun i => a (P i))
    (fun i => (mid (P i)).comp (P i).1.1.2) (fun i j => ?_)
    (fun i => ?_) (δ := 1 / 6) (by norm_num) (x := x) (x' := x)
    (fun i => ?_) (hP.imp fun e he => ⟨List.mem_append_left _ he.1, he.2⟩) ?_
  · rw [hcube, hTpic, hTpic, RibbonPicture.restrict_map, RibbonPicture.restrict_map,
      closedBox_eq_columnBox, preimage_compl, stackSqueeze_preimage_columnBox]
    refine congrArg (RibbonPicture.map stackSqueeze) ?_
    set K : Set E3 := (columnBox (3 * -1 + 3 / 2) (3 * 1 + 3 / 2))ᶜ
    have hK : K ⊆ modelBoxᶜ := compl_subset_compl.2 fun z hz => ⟨(hz 0).le, (hz 2).le, by
      have := abs_lt.1 (hz 1); constructor <;> linarith⟩
    have hK' : K ⊆ Vᶜ := compl_subset_compl.2 (columnBox_subset (by norm_num) (by norm_num))
    have hR : ∀ i, (RibbonPicture.ofGraph (R i).1).restrict K =
        ((RibbonPicture.ofGraph (L.toRibbonGraph
          (Coupon := CouponColour (UnrolledWeightModule r)) c).1).restrict K).union
          ((RibbonPicture.ofGraph G₀.1).restrict K) := fun i => by
      rw [ofGraph_withLoops, RibbonPicture.restrict_union,
        ← RibbonPicture.restrict_restrict (RibbonPicture.ofGraph (P i).1.1.1.1) hK', (P i).1.2.1,
        RibbonPicture.restrict_restrict _ hK']
    rw [hS i hK, hS j hK, hR i, hR j]
  · rw [hcube, hTpic]
    refine isDrawing_squeeze_stacked (hlow i) (hmid i) (htop i) (hSin i) ?_
    rw [hS i (hbox (.inr (by norm_num))), hRloc i hVU]
    exact (P i).1.2.2.1
  · rw [hTpic]
    refine ⟨?_, ?_⟩
    · have := ((hlow i).mono (a' := -2) (b' := -(3 / 2)) le_rfl (by norm_num)).map_vertical
        (k := 1 / 3) (by norm_num) (-(1 / 2))
      convert this using 1 <;> norm_num [stackSqueeze]
    · have := ((htop i).mono (a' := 9 / 2) (b' := 5) (by norm_num) le_rfl).map_vertical
        (k := 1 / 3) (by norm_num) (-(1 / 2))
      convert this using 1 <;> norm_num [stackSqueeze]
  · simp only [SlicedTangle.eval_comp]
    rw [Finsupp.sum] at ha
    rw [← ha, hsum fun p => a p • v p]

end SpaceRibbonGraph

end Canon

end
