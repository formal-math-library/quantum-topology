import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepRescale
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Existence
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedWord
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.StackSlabs

/-!
# Classes compose under stacking

The drawing of a stack is the drawings of the two diagrams halved, one above the other, so it
shows the two words one after the other. Since isotopies lift to stacks, a stack has the composite
of the classes of its halves as a class.

## Main results

* `Canon.Skein.RibbonLevel.isDrawing_stack`: drawings of the halves give one of the stack.
* `Canon.Skein.RibbonLevel.isClassOf_stack`: classes compose under stacking.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v w

namespace RibbonPicture

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P Q : RibbonPicture κ Coupon I M}

/-- Two pictures of arcs with one framing vector at each common point are one picture of arcs. -/
theorem IsOfArcs.union_of_framed_eq (hP : P.IsOfArcs) (hQ : Q.IsOfArcs)
    (h : ∀ d ∈ P.ribbons, ∀ d' ∈ Q.ribbons,
      d.framed.proj = d'.framed.proj → d.framed = d'.framed) : (P.union Q).IsOfArcs := by
  obtain ⟨n, b, x, hb, hbeq, hPr⟩ := hP
  obtain ⟨m, b', x', hb', hbeq', hQr⟩ := hQ
  have hmem : ∀ {k : ℕ} {c : Fin k → ℝ → TangentBundle I M} {y : Fin k → κ}
      {R : RibbonPicture κ Coupon I M}, R.ribbons = ⋃ i, strandRibbon (c i) (Icc 0 1) (y i) →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ d ∈ R.ribbons, d.framed = c i t := fun {k c y R} hR i t ht =>
    ⟨_, by rw [hR]; exact mem_iUnion.2 ⟨i, t, ht, 1, one_pos, rfl⟩, rfl⟩
  have hcross : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (b i s).proj = (b' j t).proj → b i s = b' j t := fun i j s hs t ht e => by
    obtain ⟨d, hd, hde⟩ := hmem hPr i s hs
    obtain ⟨d', hd', hde'⟩ := hmem hQr j t ht
    rw [← hde, ← hde'] at e ⊢
    exact h d hd d' hd' e
  refine ⟨n + m, Fin.append b b', Fin.append x x', fun i => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    exacts [by simpa using hb i, by simpa using hb' i]
  · intro i j u hu v hv
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro e
    · exact hbeq i j u hu v hv e
    · exact hcross i j u hu v hv e
    · exact (hcross j i v hv u hu e.symm).symm
    · exact hbeq' i j u hu v hv e
  · show P.ribbons ∪ Q.ribbons = _
    rw [hPr, hQr]
    ext d
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      exacts [⟨Fin.castAdd m i, by simpa using h⟩, ⟨Fin.natAdd n i, by simpa using h⟩]
    · rintro ⟨i, h⟩
      revert h
      refine Fin.addCases (fun i h => .inl ⟨i, by simpa using h⟩)
        (fun i h => .inr ⟨i, by simpa using h⟩) i

end RibbonPicture

namespace RibbonLevel

open RibbonGraphCategory (cubePoint rowEnds IsClassOf)
open RibbonTangle (Space HasEnds IsEnd levelSet restrict_ribbonSet)
open SlicedTangle.DiagramCategory (homMk)
open SkeinDiagram (slabScale contMDiff_slabScale)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Half scale in the height, with a shift. -/
private abbrev halfMove (c : ℝ) : Space → Space :=
  axisAffine ![1, 1 / 2, 1] !₂[0, c, 0]

private lemma halfScale_pos : ∀ i, (0 : ℝ) < ![1, 1 / 2, 1] i := by
  intro i
  fin_cases i <;> norm_num

private lemma halfMove_zero (c : ℝ) (z : Space) : halfMove c z 0 = z 0 := by
  simp [axisAffine_apply]

private lemma halfMove_one (c : ℝ) (z : Space) : halfMove c z 1 = z 1 / 2 + c := by
  simp [axisAffine_apply]
  ring

private lemma halfMove_two (c : ℝ) (z : Space) : halfMove c z 2 = z 2 := by
  simp [axisAffine_apply]

private lemma halfMove_comp_cubePoint :
    halfMove (-1 / 2) ∘ cubePoint = cubePoint ∘ slabScale 0 (1 / 2) ∧
      halfMove (1 / 2) ∘ cubePoint = cubePoint ∘ slabScale (1 / 2) 1 := by
  constructor <;> ext z i <;> fin_cases i <;>
    simp [cubePoint, slabScale, axisAffine_apply] <;> ring

private lemma contMDiff_halfMove (c : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (halfMove c) :=
  ((axisScale ![1, 1 / 2, 1]).contDiff.add contDiff_const).contMDiff

private lemma injective_halfMove (c : ℝ) : Injective (halfMove c) := fun x y e =>
  PiLp.ext fun i => by
    fin_cases i
    · exact (halfMove_zero c x).symm.trans
        ((congrArg (fun z : Space => z 0) e).trans (halfMove_zero c y))
    · show x 1 = y 1
      linarith [(halfMove_one c x).symm.trans
        ((congrArg (fun z : Space => z 1) e).trans (halfMove_one c y))]
    · exact (halfMove_two c x).symm.trans
        ((congrArg (fun z : Space => z 2) e).trans (halfMove_two c y))

variable {X Y Z : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
  {T : SkeinDiagram X Y} {T' : SkeinDiagram Y Z} {U : SkeinDiagram X Z}

/-- The half of a stack in the cube is the drawing of its diagram squeezed into it. -/
private lemma restrict_cube {W W' : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    {R : SkeinDiagram W W'} {a b c : ℝ} (hab : halfMove c ∘ cubePoint = cubePoint ∘ slabScale a b)
    (h : U.picture.restrict {z | z.2 ∈ Icc a b} = R.picture.map (slabScale a b)) :
    (U.picture.map cubePoint : SpacePicture V (CouponColour V)).restrict
        {z | z 1 ∈ Icc (2 * a - 1) (2 * b - 1)} =
      ((R.picture.map cubePoint : SpacePicture V (CouponColour V)).map (halfMove c) :
        SpacePicture V (CouponColour V)) := by
  have hpre : cubePoint ⁻¹' {z | z 1 ∈ Icc (2 * a - 1) (2 * b - 1)} =
      {w : EuclideanSpace ℝ (Fin 2) × ℝ | w.2 ∈ Icc a b} := Set.ext fun w => by
    simp only [mem_preimage, mem_ofPred_eq, mem_Icc, cubePoint_one]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [RibbonPicture.restrict_map, hpre, h,
    RibbonPicture.map_map _ (contMDiff_slabScale.mdifferentiable (by simp))
      (contMDiff_cubePoint.mdifferentiable (by simp)),
    RibbonPicture.map_map _ (contMDiff_cubePoint.mdifferentiable (by simp))
      ((contMDiff_halfMove c).mdifferentiable (by simp)), hab]

/-- Drawings of two diagrams give a drawing of their stack, of the word of the one followed by
that of the other. -/
theorem isDrawing_stack (hX : RibbonGraphCategory.IsRow X)
    (hY : RibbonGraphCategory.IsRow Y) (h : T.IsStack T' U)
    {d : SlicedTangle V (CouponColour V) (rowEnds X) (rowEnds Y)}
    {d' : SlicedTangle V (CouponColour V) (rowEnds Y) (rowEnds Z)}
    (hd : IsDrawing (T.picture.map cubePoint) d) (hd' : IsDrawing (T'.picture.map cubePoint) d') :
    IsDrawing (U.picture.map cubePoint) (d.comp d') := by
  obtain ⟨hbox, hword, harcs⟩ := hd
  obtain ⟨hbox', hword', harcs'⟩ := hd'
  obtain ⟨h₁, h₂⟩ := h.restrict_halves
  set P₁ := ((T.picture.map cubePoint : SpacePicture V (CouponColour V)).map (halfMove (-1 / 2)) :
    SpacePicture V (CouponColour V))
  set P₂ := ((T'.picture.map cubePoint : SpacePicture V (CouponColour V)).map (halfMove (1 / 2)) :
    SpacePicture V (CouponColour V))
  set P := (U.picture.map cubePoint : SpacePicture V (CouponColour V))
  have e₁ : P.restrict {z | z 1 ∈ Icc (-1 : ℝ) 0} = P₁ := by
    have := restrict_cube halfMove_comp_cubePoint.1 h₁
    rwa [show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num] at this
  have e₂ : P.restrict {z | z 1 ∈ Icc (0 : ℝ) 1} = P₂ := by
    have := restrict_cube halfMove_comp_cubePoint.2 h₂
    rwa [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num] at this
  have hU : P = P₁.union P₂ := by
    rw [← e₁, ← e₂]
    have hh : ∀ w : EuclideanSpace ℝ (Fin 2) × ℝ, w.2 ∈ Icc (0 : ℝ) 1 →
        cubePoint w 1 ∈ Icc (-1 : ℝ) 0 ∨ cubePoint w 1 ∈ Icc (0 : ℝ) 1 := fun w hw => by
      rw [cubePoint_one]
      rcases le_total w.2 (1 / 2) with hw' | hw'
      exacts [.inl ⟨by linarith [hw.1], by linarith⟩, .inr ⟨by linarith, by linarith [hw.2]⟩]
    refine Prod.ext (Set.ext fun r => ⟨?_, fun hr => hr.elim (·.1) (·.1)⟩)
      (Set.ext fun q => ⟨?_, fun hq => hq.elim (·.1) (·.1)⟩)
    · rintro ⟨r, hr, rfl⟩
      rcases hh _ (U.height_mem_of_mem_ribbons hr) with h' | h'
      exacts [.inl ⟨⟨r, hr, rfl⟩, h'⟩, .inr ⟨⟨r, hr, rfl⟩, h'⟩]
    · rintro ⟨q, hq, rfl⟩
      rcases hh _ (Ioo_subset_Icc_self (U.height_mem_of_mem_coupons hq ⟨0, le_rfl, zero_le_one⟩))
        with h' | h'
      exacts [.inl ⟨⟨q, hq, rfl⟩, _, h'⟩, .inr ⟨⟨q, hq, rfl⟩, _, h'⟩]
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · rw [hU, RibbonPicture.points_union] at hz
    rcases hz with hz | hz <;> rw [RibbonPicture.points_map] at hz <;> obtain ⟨u, hu, rfl⟩ := hz
    · obtain ⟨h0, h1, h2⟩ := hbox u hu
      rw [abs_le] at h1
      rw [halfMove_zero, halfMove_one, halfMove_two]
      refine ⟨h0, abs_le.2 ?_, h2⟩
      constructor <;> linarith [h1.1, h1.2]
    · obtain ⟨h0, h1, h2⟩ := hbox' u hu
      rw [abs_le] at h1
      rw [halfMove_zero, halfMove_one, halfMove_two]
      refine ⟨h0, abs_le.2 ?_, h2⟩
      constructor <;> linarith [h1.1, h1.2]
  · have hlow : IsWordPicture P d.slices (rowEnds X) (-1) 0 := by
      rw [← isWordPicture_restrict_iff (A := -1) (B := 0) le_rfl le_rfl, e₁]
      have := hword.map_axisAffine halfScale_pos !₂[(0 : ℝ), -1 / 2, 0]
      have hlo : ![(1 : ℝ), 1 / 2, 1] 1 * -1 + !₂[(0 : ℝ), -1 / 2, 0] 1 = -1 := by norm_num
      have hhi : ![(1 : ℝ), 1 / 2, 1] 1 * 1 + !₂[(0 : ℝ), -1 / 2, 0] 1 = 0 := by norm_num
      rwa [hlo, hhi] at this
    have hhigh : IsWordPicture P d'.slices (rowEnds Y) 0 1 := by
      rw [← isWordPicture_restrict_iff (A := 0) (B := 1) le_rfl le_rfl, e₂]
      have := hword'.map_axisAffine halfScale_pos !₂[(0 : ℝ), 1 / 2, 0]
      have hlo : ![(1 : ℝ), 1 / 2, 1] 1 * -1 + !₂[(0 : ℝ), 1 / 2, 0] 1 = 0 := by norm_num
      have hhi : ![(1 : ℝ), 1 / 2, 1] 1 * 1 + !₂[(0 : ℝ), 1 / 2, 0] 1 = 1 := by norm_num
      rwa [hlo, hhi] at this
    refine IsWordPicture.append hlow d.isPath hhigh d'.isPath (by norm_num) (by norm_num) ?_
    obtain ⟨-, hY'⟩ := hasEnds_cubeTangle hX hY T
    rw [levelSet, ofGraph_cubeTangle] at hY'
    obtain ⟨l, hl, hp, hm, -, hend⟩ := hY'
    have hlevel : {z ∈ P.ribbonSet | z 1 = (0 : ℝ)} = halfMove (-1 / 2) ''
        {z ∈ (T.picture.map cubePoint : SpacePicture V (CouponColour V)).ribbonSet | z 1 = 1} := by
      have hrs : P₁.ribbonSet = halfMove (-1 / 2) ''
          (T.picture.map cubePoint : SpacePicture V (CouponColour V)).ribbonSet := by
        show _ '' (_ '' _) = _ '' (_ '' _)
        rw [image_image, image_image]
        rfl
      ext z
      constructor
      · rintro ⟨hz, hz0⟩
        have : z ∈ P₁.ribbonSet := by
          rw [← e₁, restrict_ribbonSet]
          exact ⟨hz, show z 1 ∈ Icc (-1 : ℝ) 0 from hz0.symm ▸ ⟨by norm_num, le_rfl⟩⟩
        rw [hrs] at this
        obtain ⟨u, hu, rfl⟩ := this
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        rw [halfMove_one] at hz0
        linarith
      · rintro ⟨u, ⟨hu, hu1⟩, rfl⟩
        have : halfMove (-1 / 2) u ∈ P₁.ribbonSet := hrs ▸ mem_image_of_mem _ hu
        rw [← e₁, restrict_ribbonSet] at this
        refine ⟨this.1, ?_⟩
        rw [halfMove_one, hu1]
        norm_num
    refine ⟨l.map fun p => (p.1, halfMove (-1 / 2) p.2), by simp [← hl, Function.comp_def],
      List.pairwise_map.2 (hp.imp fun {p q} hpq => by
        simpa only [halfMove_zero] using hpq), fun z => ?_,
      fun z hz => hz.1, fun p hp' r hr he => ?_⟩
    · rw [hlevel]
      simp only [mem_image, List.map_map, List.mem_map, Function.comp_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨p, hpl, rfl⟩ := List.mem_map.1 ((hm u).1 hu)
        exact ⟨p, hpl, rfl⟩
      · rintro ⟨p, hpl, rfl⟩
        exact ⟨p.2, (hm _).2 (List.mem_map.2 ⟨p, hpl, rfl⟩), rfl⟩
    · obtain ⟨p, hpl, rfl⟩ := List.mem_map.1 hp'
      have hz : p.2 ∈ {z ∈ (T.picture.map cubePoint :
          SpacePicture V (CouponColour V)).ribbonSet | z 1 = 1} :=
        (hm _).2 (List.mem_map.2 ⟨p, hpl, rfl⟩)
      have hr' : r ∈ P₁.ribbons := by
        rw [← e₁]
        refine ⟨hr, show r.framed.proj 1 ∈ Icc (-1 : ℝ) 0 from ?_⟩
        rw [he, halfMove_one, hz.2]
        norm_num
      obtain ⟨r₀, hr₀, rfl⟩ := hr'
      obtain ⟨hcol, hdir⟩ := hend p hpl r₀ hr₀ (injective_halfMove _ he)
      have hc : coord 1 (tangentMap (𝓡 3) (𝓡 3) (halfMove (-1 / 2)) r₀.direction) =
          1 / 2 * coord 1 r₀.direction :=
        (congrArg (coord 1) (tangentMap_axisAffine _ _ r₀.direction.proj r₀.direction.2)).trans
          ((axisScale_apply _ r₀.direction.2 1).trans (by rfl))
      refine ⟨hcol, ?_⟩
      show bif p.1.2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) (halfMove (-1 / 2)) r₀.direction)
        else coord 1 (tangentMap (𝓡 3) (𝓡 3) (halfMove (-1 / 2)) r₀.direction) < 0
      rw [hc]
      cases hb : p.1.2 <;> simp only [hb, cond_true, cond_false] at hdir ⊢ <;> linarith
  · rw [hU]
    refine RibbonPicture.IsOfArcs.union_of_framed_eq
      (harcs.map (contMDiff_halfMove _) (injective_halfMove _))
      (harcs'.map (contMDiff_halfMove _) (injective_halfMove _)) fun r hr r' hr' e => ?_
    have hm : r ∈ P.ribbons := hU ▸ .inl hr
    have hm' : r' ∈ P.ribbons := hU ▸ .inr hr'
    obtain ⟨_, ⟨e₀, t, ht, r₀, -, rfl⟩, rfl⟩ := hm
    obtain ⟨_, ⟨e₀', t', ht', r₀', -, rfl⟩, rfl⟩ := hm'
    exact congrArg (tangentMap _ _ cubePoint) (U.graph.band_eq_of_curve_eq ht ht'
      (LeftInverse.injective slabPoint_cubePoint e))

/-- Classes compose under stacking. -/
theorem isClassOf_stack (hX : RibbonGraphCategory.IsRow X)
    (hY : RibbonGraphCategory.IsRow Y)
    {c : (⟨rowEnds X⟩ : SlicedTangle.DiagramCategory V (CouponColour V)) ⟶ ⟨rowEnds Y⟩}
    {c' : (⟨rowEnds Y⟩ : SlicedTangle.DiagramCategory V (CouponColour V)) ⟶ ⟨rowEnds Z⟩}
    (h : T.IsStack T' U) (hc : IsClassOf c T) (hc' : IsClassOf c' T') :
    IsClassOf (c ≫ c') U := by
  obtain ⟨T₁, d, hT, hd, rfl⟩ := hc
  obtain ⟨T₁', d', hT', hd', rfl⟩ := hc'
  obtain ⟨U₁, hU, hst⟩ := h.exists_isIsotopic hT hT'
  exact ⟨U₁, d.comp d', hU, isDrawing_stack hX hY hst hd hd', rfl⟩

end RibbonLevel

end Canon.Skein

end
