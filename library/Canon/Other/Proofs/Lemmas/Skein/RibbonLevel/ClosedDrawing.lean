import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Juxtaposed
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Assembly
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabPictures
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.QuantumInvariant.ClosedRibbonGraph
import Mathlib.Topology.Separation.Connected

/-!
# Drawings of closed ribbon graphs in space

A closed graph in space, its heights squeezed into `(-1, 1)`, is a diagram over the plane between
no points, and isotopic graphs give isotopic diagrams. So the theorem on classes of diagrams
between rows says that every closed graph in space is isotopic to a drawing of a closed sliced
diagram and that drawings of isotopic graphs are drawings of equivalent diagrams.

## Main definitions

* `Canon.Skein.RibbonLevel.closedDiagram`: a closed graph between the faces as a diagram.

## Main results

* `Canon.Skein.RibbonLevel.exists_isIsotopic_isDrawing`
* `Canon.Skein.RibbonLevel.equivalent_of_isIsotopic_of_isDrawing`
* `Canon.Skein.RibbonLevel.exists_end_of_isDrawing`: drawn strands have colours of slice ends.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

universe u v

open RibbonGraphCategory (cubePoint rowEnds IsClassOf)
open RibbonTangle (Space)
open SlabDiagram (slabPoint contMDiff_slabPoint injective_mfderiv_slabPoint)

section HeightSqueeze

/-- Space with the heights squeezed, more and more, towards `(-1, 1)`. -/
def heightSqueeze (s : ℝ) (z : Space) : Space :=
  z + (Real.smoothTransition s * (Real.arctan (z 1) / Real.pi - z 1)) • EuclideanSpace.single 1 1

/-- The squeeze of the height changes only the height. -/
lemma heightSqueeze_apply (s : ℝ) (z : Space) (j : Fin 3) :
    heightSqueeze s z j = if j = 1 then
      z 1 + Real.smoothTransition s * (Real.arctan (z 1) / Real.pi - z 1) else z j := by
  fin_cases j <;> simp [heightSqueeze]

/-- The squeezes form a smooth family. -/
lemma contMDiff_heightSqueeze :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => heightSqueeze p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × Space => p.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  have h : ContDiff ℝ ∞ fun p : ℝ × Space => heightSqueeze p.1 p.2 :=
    contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (((Real.contDiff_arctan.comp h1).div_const _).sub h1)).smul contDiff_const)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact h.contMDiff

/-- The first squeeze is the identity. -/
lemma heightSqueeze_zero (z : Space) : heightSqueeze 0 z = z := by
  simp [heightSqueeze, Real.smoothTransition.zero_of_nonpos]

/-- The profile of the squeezes has positive derivative. -/
lemma deriv_arctan_div_pi_pos (x : ℝ) : 0 < deriv (fun x => Real.arctan x / Real.pi) x := by
  rw [((Real.hasDerivAt_arctan x).div_const _).deriv]
  have := Real.pi_pos
  positivity

/-- A squeeze separates points. -/
lemma injective_heightSqueeze (s : ℝ) : Injective (heightSqueeze s) := fun z w h => by
  obtain ⟨hmono, -⟩ := strictMono_squeeze_family (Real.contDiff_arctan.div_const Real.pi)
    deriv_arctan_div_pi_pos s
  ext j
  have hj := congrArg (fun q : Space => q j) h
  simp only [heightSqueeze_apply] at hj
  split_ifs at hj with h1
  · exact h1 ▸ hmono.injective hj
  · exact hj

/-- A squeeze is immersed. -/
lemma injective_mfderiv_heightSqueeze (s : ℝ) (z : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (heightSqueeze s) z) := by
  have hψ := Real.contDiff_arctan.div_const Real.pi (n := ∞)
  obtain ⟨-, hθ⟩ := strictMono_squeeze_family hψ deriv_arctan_div_pi_pos s
  set θ : ℝ → ℝ := fun t => t + Real.smoothTransition s * (Real.arctan t / Real.pi - t) with hdef
  have hθd : ContDiff ℝ ∞ θ := contDiff_id.add (contDiff_const.mul (hψ.sub contDiff_id))
  have hd : HasFDerivAt (heightSqueeze s) (ContinuousLinearMap.id ℝ Space +
      (deriv θ (z 1) • (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ) -
        EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1)) z := by
    have hf : heightSqueeze s = fun q => q + (θ (q 1) - q 1) • EuclideanSpace.single 1 1 := by
      funext q
      simp [heightSqueeze, hdef]
    rw [hf]
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := z)
    exact (hasFDerivAt_id z).add
      ((((hθd.differentiable (by simp) (z 1)).hasDerivAt.comp_hasFDerivAt z hp).sub hp).smul_const
        _)
  rw [mfderiv_eq_fderiv, hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  change Space at u
  change u + (deriv θ (z 1) * u 1 - u 1) • EuclideanSpace.single 1 1 = (0 : Space) at hu
  have h1 : u 1 = 0 := by
    have := congrArg (fun q : Space => q 1) hu
    simp at this
    exact this.resolve_left (hθ (z 1)).ne'
  show u = 0
  simpa [h1] using hu

/-- A squeeze keeps the heights between the faces. -/
lemma abs_heightSqueeze_lt (s : ℝ) {z : Space} (hz : |z 1| < 1) : |heightSqueeze s z 1| < 1 := by
  have ha : |Real.arctan (z 1) / Real.pi| < 1 := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos, abs_lt]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (z 1), Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two (z 1), Real.pi_pos]⟩
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  rw [heightSqueeze_apply, if_pos rfl, show z 1 + Real.smoothTransition s *
    (Real.arctan (z 1) / Real.pi - z 1) = (1 - Real.smoothTransition s) • z 1 +
      Real.smoothTransition s • (Real.arctan (z 1) / Real.pi) by simp; ring, abs_lt]
  exact (convex_Ioo (-1 : ℝ) 1) (abs_lt.1 hz) (abs_lt.1 ha) (by linarith) h0 (by ring)

/-- The last squeeze has heights between the faces. -/
lemma abs_heightSqueeze_one_lt (z : Space) : |heightSqueeze 1 z 1| < 1 := by
  rw [heightSqueeze_apply, if_pos rfl, Real.smoothTransition.one_of_one_le le_rfl, one_mul,
    add_sub_cancel, abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos, abs_lt]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (z 1), Real.pi_pos],
    by linarith [Real.arctan_lt_pi_div_two (z 1), Real.pi_pos]⟩

end HeightSqueeze

section Faces

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- A vertical picture without ends covers nothing. -/
lemma points_eq_empty_of_isVertical {a b : ℝ} (h : IsVertical P [] a b) : P.points = ∅ := by
  obtain ⟨hc, γ, ⟨-, -, hset, -⟩, -⟩ := h
  simp [RibbonPicture.points, hset, hc]

/-- A word picture from no ends has nothing on its bottom line. -/
lemma apply_one_ne_bottom {w : List (SlicedTangle.Slice κ Coupon)} {t : List (TangleEnd κ)}
    {a b : ℝ} (hab : a < b) (hw : SlicedTangle.IsPath [] w t) (h : IsWordPicture P w [] a b)
    {z : Space} (hz : z ∈ P.points) : z 1 ≠ a := by
  intro e
  cases w with
  | nil =>
    have := mem_points_restrict hz (show z ∈ {y : Space | y 1 ∈ Icc a b} from
      ⟨e.ge, e.le.trans hab.le⟩)
    rw [points_eq_empty_of_isVertical h] at this
    exact this
  | cons x w =>
    obtain ⟨c, hc, ⟨p, q, -, -, -, havoid, hl, hm, hr⟩, -⟩ := h
    have hsrc := hw.1
    simp only [SlicedTangle.Slice.src, List.append_eq_nil_iff] at hsrc
    obtain ⟨hxl, hxg, hxr⟩ := hsrc
    rw [hxl] at hl
    rw [hxr] at hr
    have hI : z 1 ∈ Icc a c := ⟨e.ge, e.le.trans hc.1.le⟩
    obtain ⟨h1, h2⟩ := havoid z hz hI
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · have := mem_points_restrict hz (show z ∈ {y : Space | y 1 ∈ Icc a c ∧ y 0 < p (y 1)} from
        ⟨hI, h1⟩)
      rw [points_eq_empty_of_isVertical hl] at this
      exact this
    rcases lt_or_gt_of_ne h2 with h2 | h2
    swap
    · have := mem_points_restrict hz (show z ∈ {y : Space | y 1 ∈ Icc a c ∧ q (y 1) < y 0} from
        ⟨hI, h2⟩)
      rw [points_eq_empty_of_isVertical hr] at this
      exact this
    have hmem := mem_points_restrict hz
      (show z ∈ {y : Space | y 1 ∈ Icc a c ∧ p (y 1) < y 0 ∧ y 0 < q (y 1)} from ⟨hI, h1, h2⟩)
    generalize P.restrict _ = Q at hm hmem
    generalize x.gen = g at hm hxg
    cases g with
    | crossing u v o => simp [SlicedTangle.Generator.src] at hxg
    | cap u => simp [SlicedTangle.Generator.src] at hxg
    | cup u =>
      obtain ⟨hc0, γ, m, hm', ⟨-, hh, hset, -⟩, -⟩ := hm
      simp only [RibbonPicture.points, hc0, mem_empty_iff_false, iUnion_of_empty, iUnion_empty,
        union_empty, hset, mem_iUnion] at hmem
      obtain ⟨i, y, hy, rfl⟩ := hmem
      rw [hh i y hy] at e
      linarith [hy.1, hm'.1]
    | @coupon s t box =>
      obtain rfl : s = [] := by simpa [SlicedTangle.Generator.src] using hxg
      obtain ⟨o, r, k, γ, -, hk, hao, -, hcp, ⟨-, hh, hset, -⟩, -⟩ := hm
      rcases hmem with hmem | hmem
      · rw [hset] at hmem
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hmem
        rw [hh i y hy] at e
        revert hy
        refine Fin.addCases (fun i => i.elim0) (fun j hy => ?_) i
        simp only [Fin.append_right] at hy
        linarith [hy.1]
      · rw [hcp] at hmem
        simp only [mem_singleton_iff, iUnion_iUnion_eq_left, mem_range] at hmem
        obtain ⟨u, rfl⟩ := hmem
        simp [flatCoupon] at e
        have hu : (0 : ℝ) ≤ u.1.2 := u.2.1.2
        nlinarith [mul_nonneg hk.le hu]

/-- A word picture to no ends has nothing on its top line. -/
lemma apply_one_ne_top {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)}
    {a b : ℝ} (hab : a < b) (hw : SlicedTangle.IsPath s w []) (h : IsWordPicture P w s a b)
    {z : Space} (hz : z ∈ P.points) : z 1 ≠ b := by
  induction w generalizing s a with
  | nil =>
    intro e
    obtain rfl : s = [] := hw
    have := mem_points_restrict hz (show z ∈ {y : Space | y 1 ∈ Icc a b} from
      ⟨hab.le.trans e.ge, e.le⟩)
    rw [points_eq_empty_of_isVertical h] at this
    exact this
  | cons x w ih =>
    obtain ⟨c, hc, -, hw'⟩ := h
    exact ih hc.2 hw.2 hw'

/-- A drawing of a closed diagram stays between the faces. -/
lemma abs_lt_of_isDrawing {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing P d) {z : Space}
    (hz : z ∈ P.points) : |z 1| < 1 := by
  refine lt_of_le_of_ne (hd.1 z hz).2.1 fun h => ?_
  rcases (abs_eq zero_le_one).1 h with e | e
  exacts [apply_one_ne_top (by norm_num) d.isPath hd.2.1 hz e,
    apply_one_ne_bottom (by norm_num) d.isPath hd.2.1 hz e]

/-- Away from finitely many points the ribbons of strands have the colours of their ends. -/
lemma exists_finite_colour_of_isStrands {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi γ) :
    ∃ F : Set Space, F.Finite ∧
      ∀ d ∈ P.ribbons, d.framed.proj ∈ F ∨ ∃ i, d.colour = (e i).1 := by
  refine ⟨range (fun i => γ i (lo i)) ∪ range (fun i => γ i (hi i)),
    (finite_range _).union (finite_range _), fun d hd => ?_⟩
  obtain ⟨i, y, hy, hyd⟩ : ∃ i, ∃ y ∈ Icc (lo i) (hi i), γ i y = d.framed.proj := by
    have : d.framed.proj ∈ P.ribbonSet := ⟨d, hd, rfl⟩
    rw [h.2.2.1] at this
    exact mem_iUnion.1 this
  rcases eq_or_lt_of_le hy.1 with rfl | h1
  · exact .inl (.inl ⟨i, hyd⟩)
  rcases eq_or_lt_of_le hy.2 with rfl | h2
  · exact .inl (.inr ⟨i, hyd⟩)
  exact .inr ⟨i, ((h.2.2.2 d hd).2 i y ⟨h1, h2⟩ hyd.symm).1⟩

/-- Away from finitely many points the ribbons of a slice have the colours of its ends. -/
lemma exists_finite_colour_of_isSlice {x : SlicedTangle.Slice κ Coupon} {a b : ℝ}
    (h : IsSlice P x a b) : ∃ F : Set Space, F.Finite ∧ ∀ d ∈ P.ribbons,
      d.framed.proj 1 ∈ Icc a b → d.framed.proj ∈ F ∨ ∃ e ∈ x.src ++ x.tgt, e.1 = d.colour := by
  obtain ⟨p, q, -, -, -, havoid, ⟨-, γ, hl, -⟩, hm, -, γ', hr, -⟩ := h
  obtain ⟨F₁, hF₁, h₁⟩ := exists_finite_colour_of_isStrands hl
  obtain ⟨F₃, hF₃, h₃⟩ := exists_finite_colour_of_isStrands hr
  obtain ⟨F₂, hF₂, h₂⟩ : ∃ F : Set Space, F.Finite ∧
      ∀ d ∈ (P.restrict {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}).ribbons,
        d.framed.proj ∈ F ∨ ∃ e ∈ x.gen.src ++ x.gen.tgt, e.1 = d.colour := by
    generalize x.gen = g at hm
    cases g with
    | crossing u v o =>
      obtain ⟨-, δ, m, -, hδ, -⟩ := hm
      obtain ⟨F, hF, hc⟩ := exists_finite_colour_of_isStrands hδ
      refine ⟨F, hF, fun d hd => (hc d hd).imp id ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i
      exacts [⟨u, by simp [SlicedTangle.Generator.src], hi.symm⟩,
        ⟨v, by simp [SlicedTangle.Generator.src], hi.symm⟩]
    | cup u =>
      obtain ⟨-, δ, m, -, hδ, -⟩ := hm
      obtain ⟨F, hF, hc⟩ := exists_finite_colour_of_isStrands hδ
      refine ⟨F, hF, fun d hd => (hc d hd).imp id ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i
      exacts [⟨u, by simp [SlicedTangle.Generator.tgt], hi.symm⟩,
        ⟨u.flip, by simp [SlicedTangle.Generator.tgt], hi.symm⟩]
    | cap u =>
      obtain ⟨-, δ, m, -, hδ, -⟩ := hm
      obtain ⟨F, hF, hc⟩ := exists_finite_colour_of_isStrands hδ
      refine ⟨F, hF, fun d hd => (hc d hd).imp id ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i
      exacts [⟨u, by simp [SlicedTangle.Generator.src], hi.symm⟩,
        ⟨u.flip, by simp [SlicedTangle.Generator.src], hi.symm⟩]
    | @coupon s t box =>
      obtain ⟨o, r, k, δ, -, -, -, -, -, hδ, -⟩ := hm
      obtain ⟨F, hF, hc⟩ := exists_finite_colour_of_isStrands hδ
      refine ⟨F, hF, fun d hd => (hc d hd).imp id ?_⟩
      rintro ⟨i, hi⟩
      refine ⟨_, ?_, hi.symm⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
        simp [SlicedTangle.Generator.src, SlicedTangle.Generator.tgt]
  refine ⟨F₁ ∪ F₂ ∪ F₃, (hF₁.union hF₂).union hF₃, fun d hd hI => ?_⟩
  obtain ⟨hp, hq⟩ := havoid _ (.inl ⟨d, hd, rfl⟩) hI
  rcases lt_or_gt_of_ne hp with hp | hp
  · rcases h₁ d ⟨hd, hI, hp⟩ with h | ⟨i, hi⟩
    · exact .inl (.inl (.inl h))
    · exact .inr ⟨x.left.get i, by simp [SlicedTangle.Slice.src], hi.symm⟩
  rcases lt_or_gt_of_ne hq with hq | hq
  · rcases h₂ d ⟨hd, hI, hp, hq⟩ with h | ⟨e, he, hed⟩
    · exact .inl (.inl (.inr h))
    · refine .inr ⟨e, ?_, hed⟩
      simp only [SlicedTangle.Slice.src, SlicedTangle.Slice.tgt, List.mem_append] at he ⊢
      tauto
  · rcases h₃ d ⟨hd, hI, hq⟩ with h | ⟨i, hi⟩
    · exact .inl (.inr h)
    · exact .inr ⟨x.right.get i, by simp [SlicedTangle.Slice.src], hi.symm⟩

/-- Away from finitely many points the ribbons of a word picture have the colours of the ends on
its lines. -/
lemma exists_finite_colour_mem {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} {a b : ℝ} (h : IsWordPicture P w s a b) :
    ∃ F : Set Space, F.Finite ∧ ∀ d ∈ P.ribbons, d.framed.proj 1 ∈ Icc a b →
      d.framed.proj ∈ F ∨ ∃ e ∈ s ++ w.flatMap fun x => x.src ++ x.tgt, e.1 = d.colour := by
  induction w generalizing s a with
  | nil =>
    obtain ⟨-, γ, hγ, -⟩ := h
    obtain ⟨F, hF, hc⟩ := exists_finite_colour_of_isStrands hγ
    exact ⟨F, hF, fun d hd hI => (hc d ⟨hd, hI⟩).imp_right fun ⟨i, hi⟩ =>
      ⟨_, List.mem_append_left _ (List.get_mem s i), hi.symm⟩⟩
  | cons x w ih =>
    obtain ⟨c, -, hx, hw'⟩ := h
    obtain ⟨F, hF, hd₁⟩ := exists_finite_colour_of_isSlice hx
    obtain ⟨F', hF', hd₂⟩ := ih hw'
    refine ⟨F ∪ F', hF.union hF', fun d hd hI => ?_⟩
    rcases le_total (d.framed.proj 1) c with hc | hc
    · refine (hd₁ d hd ⟨hI.1, hc⟩).imp Or.inl fun ⟨e, he, h⟩ => ⟨e, ?_, h⟩
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, List.mem_cons_self, he⟩)
    · refine (hd₂ d hd ⟨hc, hI.2⟩).imp Or.inr fun ⟨e, he, h⟩ =>
        ⟨e, List.mem_append_right _ ?_, h⟩
      rcases List.mem_append.1 he with he | he
      · exact List.mem_flatMap.2 ⟨x, List.mem_cons_self, List.mem_append_right _ he⟩
      · obtain ⟨y, hy, he⟩ := List.mem_flatMap.1 he
        exact List.mem_flatMap.2 ⟨y, List.mem_cons_of_mem _ hy, he⟩

/-- The colour of every strand of a graph drawing a closed diagram is that of an end of one of the
slices. -/
theorem exists_end_of_isDrawing {G : RibbonTangle.Tangle κ Coupon}
    {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing (RibbonPicture.ofGraph G) d) (e : G.Strand) :
    ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = G.strandColour e := by
  obtain ⟨F, hF, hcol⟩ := exists_finite_colour_mem hd.2.1
  by_contra hno
  have hin : ∀ t ∈ G.domain e, G.curve e t ∈ F := fun t ht => by
    have hmem : (G.band e t, (⟨G.curve e t, (1 : ℝ) • G.velocity e t⟩ :
        TangentBundle (𝓡 3) Space), G.strandColour e) ∈ (RibbonPicture.ofGraph G).ribbons :=
      ⟨e, t, ht, 1, one_pos, rfl⟩
    have hh := abs_le.1 (hd.1 _ (.inl ⟨_, hmem, rfl⟩)).2.1
    refine (hcol _ hmem ⟨hh.1, hh.2⟩).resolve_right fun ⟨a, ha, hac⟩ => hno ?_
    obtain ⟨x, hx, hxa⟩ := List.mem_flatMap.1 (List.nil_append (α := TangleEnd κ) _ ▸ ha)
    exact ⟨x, hx, a, hxa, hac⟩
  have hdom : _root_.IsPreconnected (G.domain e) := by
    rcases e with i | i
    exacts [isPreconnected_univ, isPreconnected_Icc]
  have hhalf : (1 / 2 : ℝ) ∈ G.domain e :=
    RibbonTangle.unit_subset_domain G e ⟨by norm_num, by norm_num⟩
  have hconst : ∀ t ∈ G.domain e, G.curve e t = G.curve e (1 / 2) := fun t ht => by
    by_contra hne
    exact _root_.IsPreconnected.infinite_of_nontrivial
      (hdom.image _ (RibbonTangle.contDiffOn_curve G e).continuousOn)
      ⟨_, mem_image_of_mem _ ht, _, mem_image_of_mem _ hhalf, hne⟩
      (hF.subset (image_subset_iff.2 hin))
  refine (RibbonTangle.independent G e hhalf).ne_zero 0 ?_
  show G.velocity e (1 / 2) = 0
  rw [EmbeddedRibbonGraph.velocity, mfderivWithin_congr hconst rfl, mfderivWithin_const]
  rfl

end Faces

section Diagrams

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

variable (V) in
/-- Closed graphs in space coloured by the category. -/
abbrev ClosedGraph : Type _ := ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space

/-- The image of a closed graph under a squeeze of the heights. -/
def squeezed (s : ℝ) (T : ClosedGraph V) : ClosedGraph V :=
  T.map (contMDiff_heightSqueeze.comp (contMDiff_const (c := s).prodMk contMDiff_id))
    (injective_heightSqueeze s) (injective_mfderiv_heightSqueeze s)

/-- A squeeze keeps a graph between the faces. -/
lemma abs_lt_of_mem_image_squeezed (s : ℝ) (T : ClosedGraph V)
    (h : (∀ z ∈ T.1.image, |z 1| < 1) ∨ s = 1) :
    ∀ z ∈ (squeezed s T).1.image, |z 1| < 1 := by
  intro z hz
  rw [squeezed, ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rcases h with h | rfl
  exacts [abs_heightSqueeze_lt s (h w hw), abs_heightSqueeze_one_lt w]

/-- A closed graph between the faces, as a diagram between no points. -/
def closedDiagram (T : ClosedGraph V) (hT : ∀ z ∈ T.1.image, |z 1| < 1) :
    SkeinDiagram (SkeinObject.noPoints V) (SkeinObject.noPoints V) where
  graph := T.1.map contMDiff_slabPoint (LeftInverse.injective cubePoint_slabPoint)
    injective_mfderiv_slabPoint
  free_end := fun _ _ e _ => (Fin.cast T.2 e).elim0
  collar := by
    obtain ⟨m, hm, hle⟩ := T.1.isCompact_image.exists_forall_le'
      (f := fun z : Space => 1 - |z 1|) (a := 0)
      (continuousOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs
        |>.continuousOn)) fun z hz => sub_pos.2 (hT z hz)
    refine ⟨min m (1 / 2) / 3, by have := lt_min hm one_half_pos; linarith,
      by have := min_le_right m (1 / 2); linarith, ?_⟩
    rw [SkeinObject.column_noPoints, SkeinObject.column_noPoints,
      EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.restrict_map]
    have key : ∀ z ∈ (RibbonPicture.ofGraph T.1).points,
        z ∉ slabPoint ⁻¹' {w : Plane × ℝ | w.2 ∉ Ioo (min m (1 / 2) / 3)
          (1 - min m (1 / 2) / 3)} := by
      intro z hz h
      rw [RibbonPicture.points_ofGraph] at hz
      have h1 := hle z hz
      have h2 := min_le_left m (1 / 2)
      have := neg_abs_le (z 1)
      have := le_abs_self (z 1)
      exact h ⟨show _ < (z 1 + 1) / 2 by linarith, show (z 1 + 1) / 2 < _ by linarith⟩
    refine Prod.ext ((Set.eq_empty_iff_forall_notMem.2 ?_).trans (Set.union_empty _).symm)
      ((Set.eq_empty_iff_forall_notMem.2 ?_).trans (Set.union_empty _).symm)
    · rintro _ ⟨d, ⟨hd, hU⟩, rfl⟩
      exact key _ (.inl ⟨d, hd, rfl⟩) hU
    · rintro _ ⟨c, ⟨hc, q, hU⟩, rfl⟩
      exact key _ (.inr (mem_iUnion₂.2 ⟨c, hc, mem_range_self q⟩)) hU

/-- The picture of that diagram in the cube is that of the graph. -/
lemma picture_closedDiagram (T : ClosedGraph V) (hT : ∀ z ∈ T.1.image, |z 1| < 1) :
    (closedDiagram T hT).picture.map cubePoint = RibbonPicture.ofGraph T.1 :=
  (congrArg (RibbonPicture.map cubePoint) (T.1.ofGraph_map contMDiff_slabPoint
    (LeftInverse.injective cubePoint_slabPoint) injective_mfderiv_slabPoint)).trans
    (picture_map_cubePoint _)

/-- A graph between the faces and its squeezes give isotopic diagrams. -/
lemma isIsotopic_closedDiagram_squeezed (T : ClosedGraph V) (hT : ∀ z ∈ T.1.image, |z 1| < 1) :
    (closedDiagram T hT).IsIsotopic (closedDiagram (squeezed 1 T)
      (abs_lt_of_mem_image_squeezed 1 T (.inr rfl))) := by
  have hP := contMDiff_slabPoint.contMDiff_tangentMap (m := ∞) (by simp)
  have hF := contMDiff_tangentMap_family contMDiff_heightSqueeze
  have h0 : ∀ b : TangentBundle (𝓡 3) Space,
      tangentMap (𝓡 3) (𝓡 3) (heightSqueeze 0) b = b := fun b => by
    rw [show heightSqueeze 0 = id from funext heightSqueeze_zero, tangentMap_id]
    rfl
  refine .rel _ _ ⟨fun i p => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint
      (tangentMap (𝓡 3) (𝓡 3) (heightSqueeze p.1) (T.1.loop i p.2)),
    fun i p => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint
      (tangentMap (𝓡 3) (𝓡 3) (heightSqueeze p.1) (T.1.edge i p.2)),
    fun c p => slabPoint (heightSqueeze p.1 (T.1.coupon c p.2)),
    fun i => hP.comp (hF.comp (contDiff_fst.contMDiff.prodMk
      ((T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))),
    fun i => hP.comp_contMDiffOn (hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))),
    fun c => contMDiff_slabPoint.comp (contMDiff_heightSqueeze.comp
      (contDiff_fst.contMDiff.prodMk ((T.1.smooth_coupon c).comp contDiff_snd.contMDiff))),
    fun s => ⟨closedDiagram (squeezed s T) (abs_lt_of_mem_image_squeezed s T (.inl hT)),
      Equiv.refl _, Equiv.refl _, Equiv.refl _,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩,
    fun i t => congrArg _ (h0 _), fun i t _ => congrArg _ (h0 _),
    fun c p _ => congrArg slabPoint (heightSqueeze_zero _),
    Equiv.refl _, Equiv.refl _, Equiv.refl _,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Isotopic graphs give, squeezed, isotopic diagrams. -/
lemma isIsotopic_closedDiagram {T T' : ClosedGraph V} (h : T.IsIsotopic T') :
    (closedDiagram (squeezed 1 T) (abs_lt_of_mem_image_squeezed 1 T (.inr rfl))).IsIsotopic
      (closedDiagram (squeezed 1 T') (abs_lt_of_mem_image_squeezed 1 T' (.inr rfl))) := by
  induction h with
  | rel A B h =>
    obtain ⟨loop, edge, coupon, hl, he, hc, hmid, hl0, he0, hc0, h1⟩ := h
    have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (heightSqueeze 1) :=
      contMDiff_heightSqueeze.comp (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id)
    have hT := (contMDiff_slabPoint.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (hs.contMDiff_tangentMap (m := ∞) (by simp))
    refine .rel _ _ ⟨fun i p => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint
        (tangentMap (𝓡 3) (𝓡 3) (heightSqueeze 1) (loop i p)),
      fun i p => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint
        (tangentMap (𝓡 3) (𝓡 3) (heightSqueeze 1) (edge i p)),
      fun c p => slabPoint (heightSqueeze 1 (coupon c p)), fun i => hT.comp (hl i),
      fun i => hT.comp_contMDiffOn (he i),
      fun c => contMDiff_slabPoint.comp (hs.comp (hc c)), fun s => ?_,
      fun i t => congrArg _ (congrArg _ (hl0 i t)),
      fun i t ht => congrArg _ (congrArg _ (he0 i t ht)),
      fun c p hp => congrArg (fun z => slabPoint (heightSqueeze 1 z)) (hc0 c p hp), ?_⟩
    · obtain ⟨S, hS⟩ := hmid s
      exact ⟨closedDiagram (squeezed 1 S) (abs_lt_of_mem_image_squeezed 1 S (.inr rfl)),
        (hS.map hs (injective_heightSqueeze 1) (injective_mfderiv_heightSqueeze 1)).map
          contMDiff_slabPoint (LeftInverse.injective cubePoint_slabPoint)
          injective_mfderiv_slabPoint⟩
    · exact (h1.map hs (injective_heightSqueeze 1) (injective_mfderiv_heightSqueeze 1)).map
        contMDiff_slabPoint (LeftInverse.injective cubePoint_slabPoint)
        injective_mfderiv_slabPoint
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A diagram between no points has no free ends. -/
lemma numEnds_eq_zero (U : SkeinDiagram (SkeinObject.noPoints V) (SkeinObject.noPoints V)) :
    U.graph.numEnds = 0 := by
  by_contra hne
  obtain ⟨η, h0, h1, hcol⟩ := U.collar
  rw [SkeinObject.column_noPoints, SkeinObject.column_noPoints] at hcol
  set q := U.graph.endpoint.symm (.inr ⟨0, Nat.pos_of_ne_zero hne⟩)
  have hq : U.graph.endpoint (q.1, q.2) = .inr ⟨0, Nat.pos_of_ne_zero hne⟩ :=
    U.graph.endpoint.apply_symm_apply _
  have hout : (U.graph.edge q.1 ((q.2 : ℕ) : ℝ)).proj.2 ∉ Ioo η (1 - η) := fun hm => by
    rcases U.free_end q.1 q.2 _ hq with e | e <;> linarith [hm.1, hm.2]
  have hmem : (_ : RibbonPoint V ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)) ∈
      (U.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).ribbons :=
    ⟨⟨Sum.inr q.1, _, arcEnd_mem_Icc q.2, 1, one_pos, rfl⟩, hout⟩
  rw [hcol] at hmem
  exact hmem.elim id id

/-- The graph in space of a diagram between no points. -/
def spaceGraph (U : SkeinDiagram (SkeinObject.noPoints V) (SkeinObject.noPoints V)) :
    ClosedGraph V :=
  ⟨cubeTangle U, numEnds_eq_zero U⟩

/-- Isotopic diagrams between no points give isotopic graphs in space. -/
lemma isIsotopic_spaceGraph {U U' : SkeinDiagram (SkeinObject.noPoints V) (SkeinObject.noPoints V)}
    (h : U.IsIsotopic U') : (spaceGraph U).IsIsotopic (spaceGraph U') := by
  induction h with
  | rel A B h =>
    obtain ⟨loop, edge, coupon, hl, he, hc, hmid, hl0, he0, hc0, h1⟩ := h
    have hT := contMDiff_cubePoint.contMDiff_tangentMap (m := ∞) (by simp)
    exact .rel _ _ ⟨fun i p => tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint (loop i p),
      fun i p => tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint (edge i p),
      fun c p => cubePoint (coupon c p), fun i => hT.comp (hl i),
      fun i => hT.comp_contMDiffOn (he i), fun c => contMDiff_cubePoint.comp (hc c),
      fun s => let ⟨S, hS⟩ := hmid s; ⟨spaceGraph S, hS.map contMDiff_cubePoint
        (LeftInverse.injective slabPoint_cubePoint) injective_mfderiv_cubePoint⟩,
      fun i t => congrArg _ (hl0 i t), fun i t ht => congrArg _ (he0 i t ht),
      fun c p hp => congrArg cubePoint (hc0 c p hp), h1.map contMDiff_cubePoint
        (LeftInverse.injective slabPoint_cubePoint) injective_mfderiv_cubePoint⟩
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A graph between the faces is isotopic to the graph in space of its diagram. -/
lemma isIsotopic_spaceGraph_closedDiagram (T : ClosedGraph V) (hT : ∀ z ∈ T.1.image, |z 1| < 1) :
    T.IsIsotopic (spaceGraph (closedDiagram T hT)) := by
  have hb : ∀ b : TangentBundle (𝓡 3) Space, tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
      (tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint b) = b := fun b => by
    rw [← comp_apply (f := tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint),
      ← tangentMap_comp (contMDiff_cubePoint.mdifferentiable (by simp))
        (contMDiff_slabPoint.mdifferentiable (by simp)),
      show cubePoint ∘ slabPoint = id from funext cubePoint_slabPoint, tangentMap_id]
    rfl
  exact .rel _ _ ⟨fun i p => T.1.loop i p.2, fun i p => T.1.edge i p.2,
    fun c p => T.1.coupon c p.2,
    fun i => (T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
    fun i => (T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
    fun c => (T.1.smooth_coupon c).comp contDiff_snd.contMDiff,
    fun _ => ⟨T, EmbeddedRibbonGraph.hasPieces_self _⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => hb _, fun i t _ => hb _, fun c p _ => cubePoint_slabPoint _⟩

/-- Every closed graph in space is isotopic to a drawing of a closed sliced diagram. -/
theorem exists_isIsotopic_isDrawing (T : ClosedGraph V) :
    ∃ (T' : ClosedGraph V) (d : ClosedRibbonGraphDiagram V),
      T.IsIsotopic T' ∧ IsDrawing (RibbonPicture.ofGraph T'.1) d := by
  have hN : RibbonGraphCategory.IsRow (SkeinObject.noPoints V) :=
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨-, U, d, hU, hd, -⟩ := exists_isClassOf hN hN
    (closedDiagram (squeezed 1 T) (abs_lt_of_mem_image_squeezed 1 T (.inr rfl)))
  exact ⟨spaceGraph U, d, .trans _ _ _ (ClosedEmbeddedRibbonGraph.isIsotopic_map T
    contMDiff_heightSqueeze injective_heightSqueeze injective_mfderiv_heightSqueeze
    heightSqueeze_zero) (.trans _ _ _ (isIsotopic_spaceGraph_closedDiagram (squeezed 1 T) _)
      (isIsotopic_spaceGraph hU)), (ofGraph_cubeTangle U).symm ▸ hd⟩

/-- Drawings of isotopic closed graphs in space are drawings of equivalent diagrams. -/
theorem equivalent_of_isIsotopic_of_isDrawing {T T' : ClosedGraph V}
    {d d' : ClosedRibbonGraphDiagram V}
    (h : T.IsIsotopic T') (hd : IsDrawing (RibbonPicture.ofGraph T.1) d)
    (hd' : IsDrawing (RibbonPicture.ofGraph T'.1) d') : SlicedTangle.Equivalent d d' :=
  have hT : ∀ z ∈ T.1.image, |z 1| < 1 := fun z hz =>
    abs_lt_of_isDrawing hd (by rwa [RibbonPicture.points_ofGraph])
  have hT' : ∀ z ∈ T'.1.image, |z 1| < 1 := fun z hz =>
    abs_lt_of_isDrawing hd' (by rwa [RibbonPicture.points_ofGraph])
  have hN : RibbonGraphCategory.IsRow (SkeinObject.noPoints V) :=
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  (wordIsotopic_of_isIsotopic hN hN
    (T := closedDiagram T hT) (T' := closedDiagram T' hT')
    ((picture_closedDiagram T hT).symm ▸ hd) ((picture_closedDiagram T' hT').symm ▸ hd')
    (.trans _ _ _ (isIsotopic_closedDiagram_squeezed T hT) (.trans _ _ _
      (isIsotopic_closedDiagram h)
      (.symm _ _ (isIsotopic_closedDiagram_squeezed T' hT'))))).2.2

end Diagrams

end Canon.Skein.RibbonLevel

end
