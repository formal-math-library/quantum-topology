import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepRescale
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Increasing changes of the heights and narrowings of a column

An increasing change of the heights is the end of an isotopy and keeps rows straight. A drawing
and a row stay such when their column is narrowed about the middle line.

## Main definitions

* `Canon.Skein.heightChange`

## Main results

* `Canon.Skein.exists_isIsotopic_heightChange`
* `Canon.Skein.IsStraightRow.map_heightChange`, `Canon.Skein.IsStraightRow.map_narrow`
* `Canon.Skein.IsDrawing.map_narrow`
* `Canon.Skein.IsStraightRow.of_parts`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The map of space that changes the heights by `g`. -/
def heightChange (g : ℝ → ℝ) (z : Space) : Space := !₂[z 0, g (z 1), z 2]

variable {g : ℝ → ℝ}

@[simp] lemma heightChange_apply_one (g : ℝ → ℝ) (z : Space) : heightChange g z 1 = g (z 1) := by
  simp [heightChange]

lemma contDiff_heightChange (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (heightChange g) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [heightChange]
    exacts [contDiff_piLp_apply (p := 2), hg.comp (contDiff_piLp_apply (p := 2)),
      contDiff_piLp_apply (p := 2)]

lemma heightChange_injective (hg' : ∀ y, 0 < deriv g y) : Injective (heightChange g) :=
  fun v w e => PiLp.ext fun i => by
    have := congrArg (fun z : Space => z i) e
    fin_cases i <;> simp [heightChange] at this ⊢
    exacts [this, (strictMono_of_deriv_pos hg').injective this, this]

/-- The differential of a change of the heights scales the vertical coordinate. -/
lemma fderiv_heightChange (hg : ContDiff ℝ ∞ g) (z u : Space) :
    fderiv ℝ (heightChange g) z u = !₂[u 0, deriv g (z 1) * u 1, u 2] := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Space => z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ) z :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hd := ((contDiff_heightChange hg).differentiable (by simp) z).hasFDerivAt
  have hgd : HasDerivAt g (deriv g (z 1)) (z 1) :=
    ((hg.differentiable (by simp)) (z 1)).hasDerivAt
  ext i
  have key := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hd).fderiv
  have key' : fderiv ℝ (fun z : Space => heightChange g z i) z u =
      (fderiv ℝ (heightChange g) z u) i := DFunLike.congr_fun key u
  rw [← key']
  fin_cases i
  · simp [heightChange, (hp 0).fderiv]
  · simp [heightChange]
    exact DFunLike.congr_fun (hgd.comp_hasFDerivAt z (hp 1)).fderiv u
  · simp [heightChange, (hp 2).fderiv]

lemma injective_mfderiv_heightChange (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y) (z : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (heightChange g) z) := by
  rw [mfderiv_eq_fderiv]
  intro u w e
  change fderiv ℝ (heightChange g) z u = fderiv ℝ (heightChange g) z w at e
  obtain ⟨u, rfl⟩ : ∃ u' : Space, (u' : TangentSpace (𝓡 3) z) = u := ⟨u, rfl⟩
  obtain ⟨w, rfl⟩ : ∃ w' : Space, (w' : TangentSpace (𝓡 3) z) = w := ⟨w, rfl⟩
  have e' := (fderiv_heightChange hg z u).symm.trans (e.trans (fderiv_heightChange hg z w))
  show (u : Space) = w
  refine PiLp.ext fun i => ?_
  have := congrArg (fun z : Space => z i) e'
  fin_cases i <;> simpa [(hg' (z 1)).ne'] using this

/-- A closed graph is isotopic to its image under an increasing change of the heights. -/
theorem exists_isIsotopic_heightChange (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y) :
    ∃ S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space, T.IsIsotopic S ∧
      RibbonPicture.ofGraph S.1 = (RibbonPicture.ofGraph T.1).map (heightChange g) := by
  let G : ℝ → ℝ → ℝ := fun s y => y + smoothTransition s * (g y - y)
  have hG : ∀ s, ContDiff ℝ ∞ (G s) := fun s => by simp only [G]; fun_prop
  have hG' : ∀ s y, 0 < deriv (G s) y := fun s y => by
    have hd : HasDerivAt (G s) (1 + smoothTransition s * (deriv g y - 1)) y :=
      (hasDerivAt_id y).add ((((hg.differentiable (by simp)) y).hasDerivAt.sub
        (hasDerivAt_id y)).const_mul _)
    rw [hd.deriv]
    rcases (smoothTransition.nonneg s).eq_or_lt with h | h
    · rw [← h]; simp
    · nlinarith [mul_pos h (hg' y), smoothTransition.le_one s]
  have hjoint : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × Space => heightChange (G p.1) p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    have : ContDiff ℝ ∞ fun p : ℝ × Space => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    fin_cases i <;> simp [heightChange, G] <;> fun_prop
  refine ⟨_, ClosedEmbeddedRibbonGraph.isIsotopic_map T hjoint
    (fun s => heightChange_injective (hG' s))
    (fun s => injective_mfderiv_heightChange (hG s) (hG' s))
    (fun z => PiLp.ext fun i => by fin_cases i <;> simp [heightChange, G]), ?_⟩
  refine (EmbeddedRibbonGraph.ofGraph_map T.1
    (hjoint.comp (contMDiff_const.prodMk contMDiff_id)) (heightChange_injective (hG' 1))
    (injective_mfderiv_heightChange (hG 1) (hG' 1))).trans ?_
  congr 1
  funext z
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [heightChange, G]

lemma heightChange_preimage_columnBox (hg' : ∀ y, 0 < deriv g y) (a b : ℝ) :
    heightChange g ⁻¹' columnBox (g a) (g b) = columnBox a b := by
  have h := strictMono_of_deriv_pos hg'
  ext z
  simp [heightChange, columnBox, h.le_iff_le]

namespace IsStraightRow

variable {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)} {x : Fin s.length → ℝ} {a b : ℝ}

/-- A straight row stays one under an increasing change of the heights. -/
theorem map_heightChange (hP : IsStraightRow P s x a b) (hab : a ≤ b) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ y, 0 < deriv g y) :
    IsStraightRow (P.map (heightChange g)) s x (g a) (g b) := by
  have hco : ∀ v : TangentBundle (𝓡 3) Space, ∀ i,
      coord i (tangentMap (𝓡 3) (𝓡 3) (heightChange g) v) =
        ![coord 0 v, deriv g (v.proj 1) * coord 1 v, coord 2 v] i := fun v i => by
    have e : (mfderiv (𝓡 3) (𝓡 3) (heightChange g) v.proj v.2 : Space) =
        !₂[coord 0 v, deriv g (v.proj 1) * coord 1 v, coord 2 v] := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_heightChange hg _ _
    refine (congrArg (fun q : Space => q i) e).trans ?_
    fin_cases i <;> rfl
  refine ⟨hP.strictMono, hP.abs_lt, ?_, fun j y hy => ?_, ?_⟩
  · rw [RibbonPicture.restrict_map, heightChange_preimage_columnBox hg']
    show _ '' _ = ∅
    rw [hP.coupons, image_empty]
  · obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc hab hg.continuous.continuousOn hy
    obtain ⟨d, hd, e⟩ := hP.covered j w hw
    refine ⟨_, mem_image_of_mem _ hd, ?_⟩
    show heightChange g d.framed.proj = _
    rw [show d.framed.proj = _ from e]
    simp [heightChange]
  · rintro _ ⟨d, hd, rfl⟩ hm
    change heightChange g d.framed.proj ∈ columnBox _ _ at hm
    rw [← mem_preimage, heightChange_preimage_columnBox hg'] at hm
    obtain ⟨j, h0, h2, ⟨hl0, hl⟩, ⟨hc, hs⟩, hd0, hd2⟩ := hP.straight d hd hm
    have hk := hg' (d.framed.proj 1)
    have hk' := hg' (d.direction.proj 1)
    refine ⟨j, ?_, ?_, ⟨?_, ?_⟩, ⟨hc, ?_⟩, ?_, ?_⟩
    · show heightChange g d.framed.proj 0 = _
      simp [heightChange, h0]
    · show heightChange g d.framed.proj 2 = _
      simp [heightChange, h2]
    · exact (hco _ _).trans (by simpa using hl0)
    · simp only [RibbonPoint.framed, RibbonPoint.direction] at hl hd0 hk hk' ⊢
      simp only [hco]
      simp only [hd0] at hl ⊢
      simp
      nlinarith
    · revert hs
      simp only [RibbonPoint.direction, hco]
      cases (s.get j).2 <;> simp <;> intro hs <;> nlinarith [hk']
    · exact (hco _ _).trans (by simpa using hd0)
    · exact (hco _ _).trans (by simpa using hd2)

/-- A straight row of a picture over the square stays one when the column is narrowed about the
middle line, with places in proportion. -/
theorem map_narrow (hP : IsStraightRow P s x a b) (hpts : ∀ z ∈ P.points, |z 0| ≤ 1 ∧ |z 2| ≤ 1)
    {c k : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (hk : 0 < k) (h : ℝ) :
    IsStraightRow (P.map (axisAffine ![c, k, c] !₂[0, h, 0])) s (fun j => c * x j)
      (k * a + h) (k * b + h) := by
  set f := axisAffine ![c, k, c] !₂[0, h, 0]
  have hin : ∀ z ∈ P.points, f z ∈ columnBox (k * a + h) (k * b + h) → z ∈ columnBox a b := by
    rintro z hz ⟨-, -, h1⟩
    refine ⟨(hpts z hz).1, (hpts z hz).2, ?_⟩
    simpa [f, mul_le_mul_iff_right₀ hk] using h1
  refine ⟨fun i j hij => mul_lt_mul_of_pos_left (hP.strictMono hij) hc.1, fun j => ?_, ?_,
    fun j y hy => ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hc.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hc.2) (hP.abs_lt j)
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨q, hq, rfl⟩, p, hp⟩
    exact eq_empty_iff_forall_notMem.1 hP.coupons q
      ⟨hq, p, hin _ (.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩)) hp⟩
  · obtain ⟨d, hd, e⟩ := hP.covered j ((y - h) / k)
      ⟨by rw [le_div_iff₀ hk]; linarith [hy.1], by rw [div_le_iff₀ hk]; linarith [hy.2]⟩
    refine ⟨_, mem_image_of_mem _ hd, ?_⟩
    show f d.framed.proj = _
    rw [show d.framed.proj = _ from e]
    ext i
    fin_cases i <;> simp [f]
    field_simp
    ring
  · rintro _ ⟨d, hd, rfl⟩ hm
    obtain ⟨j, h0, h2, ⟨hl0, hl⟩, ⟨hcol, hs⟩, hd0, hd2⟩ :=
      hP.straight d hd (hin _ (.inl ⟨d, hd, rfl⟩) hm)
    have hco : ∀ (i : Fin 3) (v : TangentBundle (𝓡 3) Space),
        coord i (tangentMap (𝓡 3) (𝓡 3) f v) = ![c, k, c] i * coord i v := fun i v =>
      (congrArg (coord i) (tangentMap_axisAffine _ _ v.proj v.2)).trans (axisScale_apply _ v.2 i)
    refine ⟨j, ?_, ?_, ⟨?_, ?_⟩, ⟨hcol, ?_⟩, ?_, ?_⟩
    · show f d.framed.proj 0 = _
      simp [f, h0]
    · show f d.framed.proj 2 = _
      simp [f, h2]
    · exact (hco _ _).trans (by simp [hl0])
    · simp only [RibbonPoint.framed, RibbonPoint.direction] at hl ⊢
      simp only [hco]
      simp
      nlinarith [mul_pos hc.1 hk]
    · revert hs
      simp only [RibbonPoint.direction, hco]
      cases (s.get j).2 <;> simp <;> intro hs <;> nlinarith
    · exact (hco _ _).trans (by simp [hd0])
    · exact (hco _ _).trans (by simp [hd2])

/-- A picture that is in each of two regions covering a piece of a column what a picture with a
straight row there is has this row. -/
theorem of_parts {Q R : SpacePicture κ Coupon} {A B : Set Space} {a' b' : ℝ}
    (hQ : IsStraightRow Q s x a b) (hR : IsStraightRow R s x a' b')
    (hA : P.restrict A = Q.restrict A) (hB : P.restrict B = R.restrict B)
    (hAB : columnBox a b ⊆ A ∪ B) (hBab : columnBox a b ∩ B ⊆ columnBox a' b') :
    IsStraightRow P s x a b where
  strictMono := hQ.strictMono
  abs_lt := hQ.abs_lt
  coupons := eq_empty_of_forall_notMem fun c hc => by
    obtain ⟨hcP, p, hp⟩ := hc
    rcases hAB hp with hm | hm
    · exact hQ.coupons.subset
        ⟨((congrArg RibbonPicture.coupons hA).subset ⟨hcP, p, hm⟩).1, p, hp⟩
    · exact hR.coupons.subset
        ⟨((congrArg RibbonPicture.coupons hB).subset ⟨hcP, p, hm⟩).1, p, hBab ⟨hp, hm⟩⟩
  covered j y hy := by
    rcases hAB (hQ.mem_columnBox j hy) with hm | hm
    · obtain ⟨d, hd, e⟩ := hQ.covered j y hy
      exact ⟨d, ((congrArg RibbonPicture.ribbons hA).symm.subset
        ⟨hd, (show d.framed.proj = _ from e).symm ▸ hm⟩).1, e⟩
    · obtain ⟨d, hd, e⟩ := hR.covered j y
        (by simpa using (hBab ⟨hQ.mem_columnBox j hy, hm⟩).2.2)
      exact ⟨d, ((congrArg RibbonPicture.ribbons hB).symm.subset
        ⟨hd, (show d.framed.proj = _ from e).symm ▸ hm⟩).1, e⟩
  straight d hd hp := by
    rcases hAB hp with hm | hm
    · exact hQ.straight d ((congrArg RibbonPicture.ribbons hA).subset ⟨hd, hm⟩).1 hp
    · exact hR.straight d ((congrArg RibbonPicture.ribbons hB).subset ⟨hd, hm⟩).1 (hBab ⟨hp, hm⟩)

end IsStraightRow

/-- A drawing stays one when the column is narrowed about the middle line. -/
theorem IsDrawing.map_narrow {P : SpacePicture κ Coupon} {s t : List (TangleEnd κ)}
    {d : SlicedTangle κ Coupon s t} (h : IsDrawing P d) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) :
    IsDrawing (P.map (axisAffine ![c, 1, c] 0) : SpacePicture κ Coupon) d := by
  obtain ⟨hbox, hword, harcs⟩ := h
  have hpts : ∀ z ∈ P.points, z ∈ {z : Space | z 1 ∈ Icc (-1 : ℝ) 1} := fun z hz =>
    abs_le.1 (hbox z hz).2.1
  have hP : P.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1} = P := by
    refine Prod.ext (Set.ext fun e => ⟨fun he => he.1, fun he => ⟨he, hpts _ (.inl ⟨e, he, rfl⟩)⟩⟩)
      (Set.ext fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, ⟨0, by simp⟩,
        hpts _ (.inr (mem_iUnion₂.2 ⟨q, hq, ⟨0, by simp⟩, rfl⟩))⟩⟩)
  have key := isDrawing_map_axisAffine (c := ![c, 1, c]) (P := P)
    (fun i => by fin_cases i <;> simp [hc.1]) (d := 0) (D := d) (a := -1) (b := 1) (by simp)
    (by simp) (fun z hz _ => by
      obtain ⟨h0, -, h2⟩ := hbox z hz
      constructor
      · simpa [abs_mul, abs_of_pos hc.1] using
          lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg (z 0)) hc.2) h0
      · simpa [abs_mul, abs_of_pos hc.1] using
          lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg (z 2)) hc.2) h2)
    (fun q hq p p' _ => hpts _ (.inr (mem_iUnion₂.2 ⟨q, hq, p', rfl⟩)))
    hword (by rwa [hP])
  rwa [RibbonPicture.restrict_map, show axisAffine ![c, 1, c] 0 ⁻¹' {z | z 1 ∈ Icc (-1 : ℝ) 1} =
    {z : Space | z 1 ∈ Icc (-1 : ℝ) 1} from Set.ext fun z => by simp, hP] at key

end Canon.Skein

end
