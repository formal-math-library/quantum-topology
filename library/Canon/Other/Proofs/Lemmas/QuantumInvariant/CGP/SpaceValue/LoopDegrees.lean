import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridianUnique
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BundleBlowUp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DrawingExponent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopCrossings
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.StrandValue
import Canon.Other.Proofs.Lemmas.Skein.DrawingCoupons
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.StrandFlow
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.LinkingClass
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedDrawing

/-!
# The degrees over a loop in a drawing

A compatible class gives each strand of a graph a degree. Unless a coupon between different
degrees forces the values to vanish, the signed degrees of the strands over a loop beside the
graph, in a drawing, add up to the value of the class on the loop and the framing number times
the degree of the loop, modulo two.

## Main results

* `Canon.SpaceRibbonGraph.exists_meridian_degrees`
* `Canon.SpaceRibbonGraph.value_withLoops_eq_zero_of_netFlow`
* `Canon.SpaceRibbonGraph.exists_sum_underDegree_eq`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule RenormalizedInvariant SlicedTangle

/-- The winding of a line as a signed sum. -/
lemma UnrolledWeightModule.endsWinding_eq_sum {κ : Type*} (k : κ → ℤ) :
    ∀ s : List (TangleEnd κ),
      endsWinding k s = (s.map fun a => if a.2 then k a.1 else -k a.1).sum
  | [] => rfl
  | (c, b) :: s => by
    simp only [endsWinding, List.map_cons, List.sum_cons, endsWinding_eq_sum k s]
    cases b <;> rfl

/-- The signed degrees over the shifted strands of a word are linear in the degrees. -/
lemma UnrolledWeightModule.sum_map_underDegree {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} (δ : κ → ℤ) {ι : Type*}
    [Fintype ι] (a : ι → ℂ) (w : ι → κ → ℤ) {g : κ → ℂ} (hg : ∀ c, g c = ∑ j, a j * w j c)
    (l : List (Slice κ Coupon)) :
    (l.map fun x => underDegree δ g x.gen).sum =
      ∑ j, a j * ((l.map fun x => underTerm δ (w j) x.gen).sum : ℤ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add, Finset.sum_add_distrib, ih,
      underDegree_eq_sum δ Finset.univ a w hg x.gen]

namespace SpaceRibbonGraph

open Skein Skein.RibbonLinking

variable {r : ℕ} [r.AtLeastTwo] (R : SpaceRibbonGraph r) (U : SpatialFramedLink)
  (hd : Disjoint U.toFramedLink.image R.1.image)

/-- The complement in space goes into that in the sphere. -/
def complInSphere : C(↥R.1.imageᶜ, ↥R.inSphere.imageᶜ) :=
  ⟨fun x => ⟨toSphereThree x.1, fun h => by
      rw [show R.inSphere.image = toSphereThree '' R.1.image from EmbeddedRibbonGraph.image_map ..,
        toSphereThree_injective.mem_set_image] at h
      exact x.2 h⟩,
    (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _⟩

/-- A meridian in space is one in the sphere. -/
lemma isMeridianLoop_complInSphere (e : R.1.Strand) {μ : C(Circle, ↥R.1.imageᶜ)}
    (h : IsMeridianLoop (standardOrientation 3) R.1.image (R.1.curve e) (R.1.domain e) μ) :
    IsMeridianLoop (ManifoldOrientation.sphere 3) R.inSphere.image (R.inSphere.curve e)
      (R.inSphere.domain e) (R.complInSphere.comp μ) := by
  obtain ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, ha⟩, h6⟩ := h
  have hc := (IsMeridianChart.mk h1 h2 h3 h4 hs hsc fun z => (ha z).2).toSphere
  refine ⟨toSphereThree ∘ φ, hc.localDiffeomorph, hc.injective, hc.oriented, fun x => ?_,
    ⟨s, hs, hsc, fun z => ⟨?_, ?_⟩⟩, fun w => congrArg toSphereThree (h6 w)⟩
  · rw [show R.inSphere.image = toSphereThree '' R.1.image from EmbeddedRibbonGraph.image_map ..]
    exact hc.mem_iff x
  · rcases e with i | i <;> exact (ha z).1
  · rcases e with i | i <;> exact hc.axis z

variable {R U hd}

/-- **A compatible class gives every strand a degree of its colour, its value on all meridians
of the strand.** -/
theorem exists_meridian_degrees
    {θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ : (R.sphereTriple θ).IsCompatible) :
    ∃ g : R.1.Strand → ℂ, (∀ e, weightDegree (QuotientAddGroup.mk (g e)) (R.1.strandColour e)) ∧
      ∀ (e : R.1.Strand) (μ : C(Circle, ↥R.1.imageᶜ)),
        IsMeridianLoop (standardOrientation 3) R.1.image (R.1.curve e) (R.1.domain e) μ →
          θ (loopHomologyClass (R.complInSphere.comp μ)) = QuotientAddGroup.mk (g e) := by
  choose μ hμ using R.1.exists_isMeridianLoop R.2
  choose g hg using fun e =>
    QuotientAddGroup.mk_surjective (θ (loopHomologyClass (R.complInSphere.comp (μ e))))
  refine ⟨g, fun e => ?_, fun e μ' h' => ?_⟩
  · rw [hg e]
    have := hθ e (R.complInSphere.comp (μ e)) (R.isMeridianLoop_complInSphere e (hμ e))
    rcases e with i | i <;> exact this
  · rw [hg e, ← singularHomologyMap_loopHomologyClass, ← singularHomologyMap_loopHomologyClass,
      R.1.loopHomologyClass_meridian_eq e h' (hμ e)]

/-- The ends at a labelled coupon are those of strands. -/
lemma exists_strand_of_mem_box {s t : List (TangleEnd (Option R.1.Strand))}
    (b : R.1.RelabelledBox Option.some s t) {a : TangleEnd (Option R.1.Strand)}
    (ha : a ∈ s ++ t) : ∃ e, a.1 = some e := by
  obtain ⟨c, rfl, rfl⟩ := b
  rcases List.mem_append.1 ha with h | h <;>
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨_, rfl⟩

/-- Weights of the strands without net flow keep the winding at every labelled coupon. -/
lemma endsWinding_eq_of_netFlow {w : R.1.Strand → ℤ}
    (hw : ∀ c, netFlow (R.1.vertexAt · 0) (R.1.vertexAt · 1) w (some c) = 0)
    {s t : List (TangleEnd (Option R.1.Strand))} (b : R.1.RelabelledBox Option.some s t) :
    endsWinding (fun c => c.elim 0 w) s = endsWinding (fun c => c.elim 0 w) t := by
  have h := (R.1.netFlow_vertexAt_some Option.some (fun c => c.elim 0 w) b.1).symm.trans (hw b.1)
  rw [b.2.1, b.2.2, sub_eq_zero] at h
  rw [endsWinding_eq_sum, endsWinding_eq_sum, h]

variable {g : R.1.Strand → ℂ}
  (hg : ∀ e, weightDegree (QuotientAddGroup.mk (g e)) (R.1.strandColour e))

include hg in
/-- A coupon between degrees that differ modulo two acts as zero, whatever the colour of the
loops. -/
lemma pullCoupon_labelBox_eq_zero (X : UnrolledWeightModule r)
    {s t : List (TangleEnd (Option R.1.Strand))} (b : R.1.RelabelledBox Option.some s t)
    (hb : ∀ n : ℤ, netFlow (R.1.vertexAt · 0) (R.1.vertexAt · 1) g (some b.1) ≠ 2 * n) :
    pullCoupon _root_.id (R.labelColour X) couponColour (R.labelBox X) b = 0 := by
  set G : Option R.1.Strand → ℂ := fun c => c.elim 0 g
  have hdeg : ∀ l : List (TangleEnd (Option R.1.Strand)), (∀ a ∈ l, ∃ e, a.1 = some e) →
      weightDegree (QuotientAddGroup.mk ((l.map fun a => if a.2 then G a.1 else -G a.1).sum))
        (endsObject (_root_.id ∘ R.labelColour X) l) := fun l hl => by
    have h := weightDegree_endsObject (F := _root_.id ∘ R.labelColour X)
      (g := fun c => QuotientAddGroup.mk (G c)) l fun a ha => by
        obtain ⟨e, he⟩ := hl a ha
        rw [show (_root_.id ∘ R.labelColour X) a.1 = R.1.strandColour e by rw [he]; rfl,
          show G a.1 = g e by rw [he]; rfl]
        exact hg e
    convert h using 1
    refine (map_list_sum (QuotientAddGroup.mk' _) _).trans ?_
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    rcases a with ⟨c, _ | _⟩ <;> rfl
  refine isObjectGrading_weightDegree.hom_eq_zero (fun e => ?_)
    (hdeg s fun a ha => exists_strand_of_mem_box b (List.mem_append_left _ ha))
    (hdeg t fun a ha => exists_strand_of_mem_box b (List.mem_append_right _ ha)) _
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 e)
  apply hb n
  rw [show netFlow (R.1.vertexAt · 0) (R.1.vertexAt · 1) g (some b.1) = _ from
    R.1.netFlow_vertexAt_some Option.some G b.1, b.2.1, b.2.2]
  rw [zsmul_eq_mul] at hn
  linear_combination -hn

/-- A diagram with a coupon that acts as zero evaluates to zero. -/
lemma evalPath_eq_zero {κ : Type*} {F : κ → UnrolledWeightModule r}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)} :
    ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)} (h : IsPath s w t),
      (∃ x ∈ w, x.gen.eval F G = 0) → evalPath F G w h = 0
  | _, _, [], _, hx => by simp at hx
  | _, _, y :: w, h, hx => by
    obtain ⟨x, hxm, hx0⟩ := hx
    have hpad : ∀ {a b : List (TangleEnd κ)} (l l' : List (TangleEnd κ)),
        padEnds F l l' (0 : endsObject F a ⟶ endsObject F b) = 0 := by
      intro a b l l'
      induction l with
      | nil => simp [padEnds_nil]
      | cons c l ih => rw [padEnds_cons, ih]; exact MonoidalPreadditive.whiskerLeft_zero
    rcases List.mem_cons.1 hxm with rfl | hm
    · simp [evalPath, Slice.eval, hx0, hpad]
      exact Limits.zero_comp
    · simp [evalPath, evalPath_eq_zero h.2 ⟨x, hm, hx0⟩]

include hg in
/-- **A coupon between different degrees makes all values beside loops vanish.** -/
theorem value_withLoops_eq_zero_of_netFlow (c : Fin R.1.numCoupons)
    (hb : ∀ n : ℤ, netFlow (R.1.vertexAt · 0) (R.1.vertexAt · 1) g (some c) ≠ 2 * n)
    (X : UnrolledWeightModule r)
    (hP : (R.withLoops U.toFramedLink (fun _ => X) hd).HasProjectiveStrand) :
    (R.withLoops U.toFramedLink (fun _ => X) hd).value = 0 := by
  classical
  obtain ⟨W, d, hW, hdraw, -, -⟩ :=
    RibbonTangle.exists_isIsotopic_isDrawing (R.withLabelledLoop U hd)
  -- the coupon is drawn
  let f : CouponLabel (Option R.1.Strand) (R.1.RelabelledBox Option.some) → ℕ := fun l =>
    if l.box.1 = c then 0 else 1
  have hzero : ∏ j, f (W.1.label j) = 0 := by
    rw [← prod_coupons_isotopic f hW]
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd 0 c)) ?_
    show f (Sum.elim (fun i => i.elim0) (R.relabel Option.some).1.label
      (finSumFinEquiv.symm (Fin.natAdd 0 c))) = 0
    exact (congrArg (fun z => f (Sum.elim (fun i => i.elim0) (R.relabel Option.some).1.label z))
      (finSumFinEquiv_symm_apply_natAdd (m := 0) c)).trans (if_pos rfl)
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hzero
  obtain ⟨S, hS, -, hprod⟩ := exists_coupons_of_isWordPicture f hdraw.2.1
  have hjS : ((fun p : Icc (0 : ℝ × ℝ) 1 => W.1.coupon j p), W.1.label j) ∈ S := by
    refine (hS _).2 ⟨⟨j, rfl⟩, ⟨0, by simp⟩, abs_le.1 (hdraw.1 _ ?_).2.1⟩
    exact .inr (mem_iUnion₂.2 ⟨_, ⟨j, rfl⟩, mem_range_self _⟩)
  have h0 : (d.slices.map (sliceFactor f)).prod = 0 := hprod ▸ Finset.prod_eq_zero hjS hj
  obtain ⟨x, hx, hfx⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨s, p, q, hp, hq, hS', e, -, hval⟩ :=
    isLevelValue_mapColours_labelColour hW hdraw X hP
  obtain ⟨p₀, q₀, e₀, rfl, rfl⟩ := List.map_eq_append_iff.1 e
  obtain ⟨s₀, hp₀, hq₀⟩ := isPath_append_iff.1 (e₀ ▸ d.isPath : IsPath [] (p₀ ++ q₀) [])
  obtain rfl : s = s₀.map (Prod.map (R.labelColour X) _root_.id) :=
    hp.tgt_unique (hp₀.mapColours _ _)
  have hxz : x.gen.eval (_root_.id ∘ R.labelColour X)
      (pullCoupon _root_.id (R.labelColour X) couponColour (R.labelBox X)) = 0 := by
    rcases hgen : x.gen with _ | _ | _ | box
    case coupon =>
      simp only [sliceFactor, hgen] at hfx
      by_cases hbc : box.1 = c
      · exact pullCoupon_labelBox_eq_zero hg X box (hbc ▸ hb)
      · simp [f, hbc] at hfx
    all_goals simp [sliceFactor, hgen] at hfx
  have cancel : ∀ {A A' B B' : UnrolledWeightModule r} (h : A = A') (h' : B' = B) (u : A' ⟶ B'),
      eqToHom h ≫ u ≫ eqToHom h' = 0 → u = 0 := by
    rintro A A' B B' rfl rfl u hu
    simpa using hu
  rw [hval]
  rcases List.mem_append.1 (e₀ ▸ hx) with hm | hm
  · rw [cancel _ _ _ ((evalPath_mapColours _root_.id (R.labelColour X) couponColour (R.labelBox X)
      hp₀).symm.trans (evalPath_eq_zero hp₀ ⟨x, hm, hxz⟩))]
    exact (congrArg _ Limits.comp_zero).trans (map_zero _)
  · rw [cancel _ _ _ ((evalPath_mapColours _root_.id (R.labelColour X) couponColour (R.labelBox X)
      hq₀).symm.trans (evalPath_eq_zero hq₀ ⟨x, hm, hxz⟩))]
    exact (congrArg _ Limits.zero_comp).trans (map_zero _)

variable {W : ClosedEmbeddedRibbonGraph (Option R.1.Strand) (R.1.RelabelledBox Option.some) (𝓡 3)
    (EuclideanSpace ℝ (Fin 3))}
  {d : SlicedTangle (Option R.1.Strand) (R.1.RelabelledBox Option.some) [] []}
  (hW : (R.withLabelledLoop U hd).IsIsotopic W) (hdraw : IsDrawing (RibbonPicture.ofGraph W.1) d)
  (i₀ : Fin U.numComponents) (hU : U.numComponents = 1)

include hW hdraw in
/-- The self-linking of the labelled graph is read from the drawing. -/
lemma selfLinking_withLabelledLoop_eq {deg : Option R.1.Strand → ℤ}
    (h : IsBalanced (R.withLabelledLoop U hd).1 deg) :
    selfLinking deg (R.withLabelledLoop U hd).1 =
      ((d.slices.map (sliceExponent deg)).sum : ℤ) := by
  obtain ⟨hiff, he⟩ := selfLinking_isotopic (deg := deg) hW
  rw [he, selfLinking_eq_sum_sliceExponent hdraw deg (hiff.1 h)]

include hW hdraw hU in
/-- The loop crosses under itself as often as its framing number says. -/
theorem sum_underTerm_loop :
    (d.slices.map fun x => underTerm (fun c : Option R.1.Strand => c.elim 1 0)
      (fun c => c.elim 1 0) x.gen).sum = U.framingNumber i₀ := by
  have hR : ∀ e, (fun c : Option R.1.Strand => c.elim (1 : ℤ) 0)
      ((R.relabel Option.some).1.strandColour e) = 0 := fun e => by
    rw [show (R.relabel Option.some).1.strandColour e = some e from
      R.1.strandColour_relabel Option.some e]
    rfl
  have h := (selfLinking_withLabelledLoop_eq hW hdraw (isBalanced_withLoop U none _
    (R.disjoint_labelled U hd) _ (flowChain_eq_zero hR).2)).symm.trans
      (selfLinking_withLoop (δ := fun c : Option R.1.Strand => c.elim (1 : ℤ) 0) i₀ hU rfl hR)
  rw [List.map_congr_left fun x _ => sliceExponent_eq_underTerm _ x] at h
  exact_mod_cast h

include hW hdraw hU in
/-- The loop pairs with a flow as the flow crosses over it. -/
lemma pairing_loop_eq_sum_underTerm {w : R.1.Strand → ℤ}
    (hw : ∀ c, netFlow (R.1.vertexAt · 0) (R.1.vertexAt · 1) w (some c) = 0) :
    ChainLinking.pairing (Finsupp.single (U.curve i₀) 1)
        ((ownPlacement (R.relabel Option.some).1).flowChain fun c => c.elim 0 w) =
      ((d.slices.map fun x => underTerm (fun c : Option R.1.Strand => c.elim 1 0)
        (fun c => c.elim 0 w) x.gen).sum : ℤ) := by
  set δ : Option R.1.Strand → ℤ := fun c => c.elim 1 0
  set ŵ : Option R.1.Strand → ℤ := fun c => c.elim 0 w
  have hR : ∀ e, δ ((R.relabel Option.some).1.strandColour e) = 0 := fun e => by
    rw [show (R.relabel Option.some).1.strandColour e = some e from
      R.1.strandColour_relabel Option.some e]
    rfl
  have hwb : IsBalanced (R.relabel Option.some).1 ŵ :=
    EmbeddedRibbonGraph.isBalanced_relabel_of_netFlow_eq_zero R.1 Option.some ŵ hw
  have hδW := isBalanced_withLoop U none _ (R.disjoint_labelled U hd) δ (flowChain_eq_zero hR).2
  have hwW := isBalanced_withLoop U none _ (R.disjoint_labelled U hd) ŵ hwb
  have h := selfLinking_withLoop_add (h := R.disjoint_labelled U hd) i₀ hU (δ := δ) rfl hR hwb rfl
  rw [selfLinking_withLabelledLoop_eq hW hdraw hδW, selfLinking_withLabelledLoop_eq hW hdraw hwW,
    selfLinking_withLabelledLoop_eq hW hdraw (hδW.add hwW)] at h
  have hcomm := sum_underTerm_comm (Coupon := R.1.RelabelledBox Option.some) δ ŵ (fun s t b =>
    ⟨fun a ha => by
      obtain ⟨e, he⟩ := exists_strand_of_mem_box b ha
      simp [δ, he], endsWinding_eq_of_netFlow hw b⟩) d
  have hsum : ∀ l : List (Slice (Option R.1.Strand) (R.1.RelabelledBox Option.some)),
      (l.map (sliceExponent (δ + ŵ))).sum = (l.map (sliceExponent δ)).sum +
        (l.map (sliceExponent ŵ)).sum + ((l.map fun x => underTerm δ ŵ x.gen).sum +
          (l.map fun x => underTerm ŵ δ x.gen).sum) := fun l => by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, sliceExponent_add]; ring
  rw [hsum, ← hcomm, Int.cast_add, Int.cast_add, Int.cast_add] at h
  exact mul_left_cancel₀ (two_ne_zero (α := ℝ)) (by linear_combination -h)

include hW hdraw hU in
/-- **The degrees over the loop add up to the value of the class on it and the framing number
times the degree of the loop, modulo two.** -/
theorem exists_sum_underDegree_eq
    {θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hμ : ∀ (e : R.1.Strand) (μ : C(Circle, ↥R.1.imageᶜ)),
      IsMeridianLoop (standardOrientation 3) R.1.image (R.1.curve e) (R.1.domain e) μ →
        θ (loopHomologyClass (R.complInSphere.comp μ)) = QuotientAddGroup.mk (g e))
    (heven : ∀ c, ∃ n : ℤ, netFlow (R.1.vertexAt · 0) (R.1.vertexAt · 1) g (some c) = 2 * n)
    {γ : C(Circle, ↥R.inSphere.imageᶜ)}
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (U.curve i₀ t))
    {z : ℂ} (hz : θ (loopHomologyClass γ) = QuotientAddGroup.mk z) (v : ℂ) :
    ∃ n : ℤ, (d.slices.map fun x => underDegree (fun c : Option R.1.Strand => c.elim 1 0)
      (fun c => c.elim v g) x.gen).sum = z + U.framingNumber i₀ * v + 2 * n := by
  obtain ⟨m, a, w, n, hw, hgw⟩ := exists_integral_flows (R.1.vertexAt · 0) (R.1.vertexAt · 1)
    (g := g) fun c => by
      cases c with
      | none => exact ⟨0, by rw [R.1.netFlow_vertexAt_none R.2]; simp⟩
      | some c => exact heven c
  set T := (R.relabel Option.some).1
  choose χ hχ hχμ using fun j => exists_flowLinkingClass (T := T) R.2 (fun c => c.elim 0 (w j))
    (EmbeddedRibbonGraph.isBalanced_relabel_of_netFlow_eq_zero R.1 Option.some
      (fun c => c.elim 0 (w j)) fun c => hw j (some c))
  let φ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    ∑ j, (QuotientAddGroup.mk' _).comp ((AddMonoidHom.mulLeft (a j)).comp
      (Complex.ofRealHom.toAddMonoidHom.comp (χ j)))
  have happ : ∀ x, φ x = QuotientAddGroup.mk (∑ j, a j * (χ j x : ℂ)) := fun x => by
    simp only [φ, AddMonoidHom.finsetSum_apply]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))) _ _).symm
  have hθφ : θ.comp (singularHomologyMap 1 R.complInSphere) = φ := by
    refine R.1.hom_ext_meridians R.2 fun e μ hm => ?_
    rw [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass, hμ e μ hm]
    refine Eq.trans ?_ (happ _).symm
    have hval : ∀ j, (χ j (loopHomologyClass μ) : ℂ) = (w j e : ℤ) := fun j => by
      rw [hχμ j e μ hm, show T.strandColour e = some e from
        R.1.strandColour_relabel Option.some e]
      simp
    refine Eq.trans ?_ (congrArg _
      (Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (hval j))).symm
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n e, ?_⟩)
    simp only [zsmul_eq_mul, hgw e]
    push_cast
    ring
  -- the loop, in space
  have hoff : ∀ t, U.curve i₀ t ∉ R.1.image := fun t => Set.disjoint_left.1 hd
    (by rw [U.toFramedLink_image_eq]; exact mem_iUnion.2 ⟨i₀, t, rfl⟩)
  let f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => U.curve i₀ p.1
  have hp : ∀ t z, f (t + 1, z) = f (t, z) := fun t _ => U.periodic i₀ t
  let γ₃ : C(Circle, ↥R.1.imageᶜ) :=
    ⟨fun w => ⟨Link.onSolidTorus f (w, 0), hoff _⟩,
      ((Link.continuous_onSolidTorus hp ((U.smooth i₀).continuous.comp continuous_fst)).comp
        (Continuous.prodMk_left (0 : ℂ))).subtype_mk _⟩
  have hγ₃ : ∀ t : ℝ, (γ₃ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = U.curve i₀ t :=
    fun t => Link.onSolidTorus_tubeCover hp (t, 0)
  have hγeq : R.complInSphere.comp γ₃ = γ := ContinuousMap.ext fun w => Subtype.ext (by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = w :=
      ⟨Complex.arg w / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
    exact (congrArg toSphereThree (hγ₃ t)).trans (hγ t).symm)
  set δ : Option R.1.Strand → ℤ := fun c => c.elim 1 0
  set P : Fin m → ℤ := fun j => (d.slices.map fun x =>
    underTerm δ (fun c => c.elim 0 (w j)) x.gen).sum with hP
  have hzP : (QuotientAddGroup.mk z : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      QuotientAddGroup.mk (∑ j, a j * P j) := by
    have hχP : ∀ j, χ j (loopHomologyClass γ₃) = P j := fun j => by
      rw [hχ j (U.curve i₀) γ₃ (U.smooth i₀) (U.periodic i₀) hγ₃,
        pairing_loop_eq_sum_underTerm hW hdraw i₀ hU fun c => hw j (some c)]
    rw [← hz, ← hγeq, ← singularHomologyMap_loopHomologyClass]
    refine (DFunLike.congr_fun hθφ _).trans ((happ _).trans ?_)
    exact congrArg QuotientAddGroup.mk (Finset.sum_congr rfl fun j _ => congrArg (a j * ·)
      ((congrArg Complex.ofReal (hχP j)).trans (Complex.ofReal_intCast _)))
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hzP)
  -- the degrees as combinations of integral weights
  rw [sum_map_underDegree δ (Sum.elim a ![v, 2])
    (Sum.elim (fun j c => c.elim 0 (w j)) ![δ, fun c => c.elim 0 n]) (g := fun c => c.elim v g)
    fun c => ?_]
  · set N : ℤ := (d.slices.map fun x => underTerm δ (fun c => c.elim 0 n) x.gen).sum with hN
    refine ⟨k + N, ?_⟩
    rw [zsmul_eq_mul] at hk
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← hN,
      show (d.slices.map fun x => underTerm δ δ x.gen).sum = U.framingNumber i₀ from
        sum_underTerm_loop hW hdraw i₀ hU]
    simp only [hP, Int.cast_add] at hk ⊢
    linear_combination -hk
  · rcases c with _ | e
    · simp [δ, Fintype.sum_sum_type, Fin.sum_univ_two]
    · simp only [Option.elim_some, Fintype.sum_sum_type, Fin.sum_univ_two,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        δ, hgw e]
      simp
      ring

end SpaceRibbonGraph

end Canon

end
