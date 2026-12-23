import Canon.Other.Proofs.Lemmas.Knot.CodeValue.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Recolouring
import Canon.Other.Proofs.Lemmas.Knot.Linking.Colour
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.Code

/-!
# The renormalised value of framed links with two-dimensional components

The components of a framed link in space are coloured by typical modules and by the
two-dimensional module. The value of a numbered diagram, times `-A³` to the power of the linking
matrix of the components of the second kind, does not depend on the diagram, the directions of
these components or the framings of the others.

## Main definitions

* `Canon.UnrolledWeightModule.linkingExponent`, `linkValue`

## Main results

* `Canon.UnrolledWeightModule.linkValue_eq`
* `Canon.UnrolledWeightModule.linkValue_reverseComponents`
* `Canon.UnrolledWeightModule.linkValue_of_isIsotopicVia`
* `Canon.UnrolledWeightModule.linkValue_eq_codeValue`, `linkValue_of_framing`
-/

noncomputable section

namespace Canon

namespace UnrolledWeightModule

open SlicedTangle RenormalizedInvariant CodeValue LinkDiagram

variable (r : ℕ) [r.AtLeastTwo] {ι : Type} [DecidableEq ι] (α : ι → ℂ) (ω : ℂˣ)

/-- The entries of the linking matrix among the two-dimensional components, summed. -/
def linkingExponent (F : SpatialFramedLink) (f : Fin F.numComponents → ι ⊕ Unit) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = Sum.inr ()),
    ∑ j ∈ Finset.univ.filter (fun i => f i = Sum.inr ()), F.linkingMatrix i j

/-- Matched linking matrices and colours give one exponent. -/
theorem linkingExponent_eq {F G : SpatialFramedLink} {f : Fin F.numComponents → ι ⊕ Unit}
    {g : Fin G.numComponents → ι ⊕ Unit} (e : Fin F.numComponents ≃ Fin G.numComponents)
    (h : ∀ i k, G.linkingMatrix (e i) (e k) = F.linkingMatrix i k) (hg : ∀ i, g (e i) = f i) :
    linkingExponent G g = linkingExponent F f := by
  refine (Finset.sum_equiv e (fun i => by simp [hg]) fun i _ => ?_).symm
  exact Finset.sum_equiv e (fun j => by simp [hg]) fun j _ => (h i j).symm

open Classical in
/-- The normalised value of a framed link with coloured components. -/
def linkValue (F : SpatialFramedLink) (f : Fin F.numComponents → ι ⊕ Unit) : ℂ :=
  if h : ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon _) [] [], d.IsNumberedDiagram then
    wordValue r α (h.choose.slices.map (Slice.redirect f fun _ => false)) *
      (((-(ω * halfQ r) ^ 3) ^ linkingExponent F f : ℂˣ) : ℂ)
  else 0

variable {r α ω}

/-- Every numbered diagram gives the value of the link. -/
theorem linkValue_eq {F : SpatialFramedLink} (f : Fin F.numComponents → ι ⊕ Unit)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon _) [] []} (hd : d.IsNumberedDiagram) :
    linkValue r α ω F f = wordValue r α (d.slices.map (Slice.redirect f fun _ => false)) *
      (((-(ω * halfQ r) ^ 3) ^ linkingExponent F f : ℂˣ) : ℂ) := by
  have h : ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon _) [] [], d.IsNumberedDiagram :=
    ⟨d, hd⟩
  rw [linkValue, dif_pos h]
  have hiso := h.choose_spec
  revert hiso
  generalize h.choose = d'
  intro hd'
  obtain ⟨M, φ, hφ⟩ := F
  rw [wordValue_congr ((plainIsotopic_of_isNumberedDiagram hd' hd).recolour f)]

omit [r.AtLeastTwo] in
/-- On a numbered diagram the framing factors make up this power. -/
theorem selfWeight_isNumberedDiagram {F : SpatialFramedLink}
    (f : Fin F.numComponents → ι ⊕ Unit)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon _) [] []} (hd : d.IsNumberedDiagram) :
    selfWeight (framingUnit r ω) (d.slices.map (Slice.redirect f fun _ => false)) =
      (-(ω * halfQ r) ^ 3) ^ linkingExponent F f := by
  classical
  obtain ⟨L, hL, strand, e₀, hvia, hiso, hlab, -⟩ := hd
  set d' := d.redirect f fun _ => false with hd'
  have key := prod_labelFactor_addWord (framingUnit r ω) d'.slices d'.isPath
    (PartialCode.initial []) [] rfl
  rw [show (∏ i : Fin (PartialCode.initial ([] : List (TangleEnd (ι ⊕ Unit)))).1,
      labelFactor (framingUnit r ω) ([][i.1]?) ((PartialCode.initial []).2.1 i)) = 1 from
      Fin.prod_univ_zero _, one_mul] at key
  refine key.symm.trans ?_
  change ∏ c : Fin d'.linkDiagram.numCrossings,
    labelFactor (framingUnit r ω) (d'.crossingLabels[c.1]?) (d'.linkDiagram.isPositive c) = _
  obtain ⟨E, hE, -, hpos, -⟩ := linkDiagram_redirect f (fun _ => false) d
    (fun c => e₀ (strand (c, true)).1) (fun c => e₀ (strand (c, false)).1) hlab
  rw [← E.prod_comp]
  let S : Finset (Fin L.numComponents) := Finset.univ.filter fun i => f (e₀ i) = Sum.inr ()
  have hexp : linkingExponent F f =
      ∑ i ∈ S, ∑ j ∈ S, (L.blackboard hL.immersed).linkingMatrix i j := by
    refine (linkingExponent_eq (F := L.blackboard hL.immersed) (f := fun i => f (e₀ i)) e₀
      hiso.linkingMatrix_eq fun _ => rfl).trans ?_
    unfold linkingExponent
    congr! 1
  rw [hexp]
  refine Eq.trans ?_ ((hvia.visits hL).zpow_sum_linkingMatrix S _).symm
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [hE, hpos, crossingLabels_redirect, List.getElem?_map, hlab c]
  simp only [Option.map_some, Prod.map_apply, labelFactor]
  have hk : ∀ b, (strand (c, b)).1 ∈ S ↔ f (e₀ (strand (c, b)).1) = Sum.inr () :=
    fun b => by simp [S]
  simp only [LinkDiagram.IsProjectionVia.visits, hk, beq_self_eq_true, beq_true]
  rcases f (e₀ (strand (c, true)).1) with i | u <;>
    rcases f (e₀ (strand (c, false)).1) with j | u' <;> simp [framingUnit]

/-- Every link has this value on one of its numbered diagrams. -/
theorem exists_linkValue_eq (F : SpatialFramedLink) (f : Fin F.numComponents → ι ⊕ Unit) :
    ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon _) [] [], d.IsNumberedDiagram ∧
      linkValue r α ω F f = wordValue r α (d.slices.map (Slice.redirect f fun _ => false)) *
        ((selfWeight (framingUnit r ω) (d.slices.map (Slice.redirect f fun _ => false)) : ℂˣ) :
          ℂ) := by
  obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
  exact ⟨d, hd, by rw [linkValue_eq f hd, selfWeight_isNumberedDiagram f hd]⟩

/-- The directions of the two-dimensional components do not matter. -/
theorem linkValue_reverseComponents (hω : (ω : ℂ) ^ 2 = -1) (F : SpatialFramedLink)
    (f : Fin F.numComponents → ι ⊕ Unit) {s : Fin F.numComponents → Bool}
    (hs : ∀ i, s i = true → f i = Sum.inr ()) :
    linkValue r α ω (F.reverseComponents s) f = linkValue r α ω F f := by
  obtain ⟨d, hd, e⟩ := exists_linkValue_eq (r := r) (α := α) (ω := ω) F f
  have hd' := hd.redirect s
  rw [e, linkValue_eq (F := F.reverseComponents s) f hd',
    ← selfWeight_isNumberedDiagram (F := F.reverseComponents s) f hd']
  have hmap : (d.redirect _root_.id s).slices.map (Slice.redirect f fun _ => false) =
      d.slices.map (Slice.redirect f s) := by
    refine List.map_map.trans (List.map_congr_left fun x _ => ?_)
    obtain ⟨l, x, m⟩ := x
    cases x with
    | coupon box => exact nomatch box
    | _ => simp [Slice.redirect, Generator.redirect, redirectEnd, Function.comp_def]
  suffices H : ∀ w : Word (ι ⊕ Unit), w = d.slices.map (Slice.redirect f s) →
      wordValue r α w * ((selfWeight (framingUnit r ω) w : ℂˣ) : ℂ) =
        wordValue r α (d.slices.map (Slice.redirect f fun _ => false)) *
          ((selfWeight (framingUnit r ω) (d.slices.map (Slice.redirect f fun _ => false)) : ℂˣ) :
            ℂ) from H _ hmap
  intro w hw₀
  subst hw₀
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_wordValue (r := r) (α := α) (ω := ω) f (L := []) (R := [])
    (E := []) (b := d.slices) (a := []) d.isPath rfl
  have hc : ∀ t : Fin F.numComponents → Bool,
      ColoursFrom [] (([] : List (TangleEnd (Fin F.numComponents))).map (redirectEnd f t))
        ([] : Word (ι ⊕ Unit)) := fun _ x hx => absurd hx List.not_mem_nil
  have h₁ := hΛ s hs [] rfl (hc s) rfl
  have h₀ := hΛ (fun _ => false) (fun _ h => absurd h Bool.false_ne_true) [] rfl (hc _) rfl
  simp only [List.map_nil, List.append_nil] at h₀ h₁
  rw [h₁, h₀]
  have hw := framedWeight_redirect (k := Sum.inr ()) (θ := skeinWeight r α ω) hs
    (inv_skeinWeight hω) d.isPath
  simp only [reversalParity, mul_one] at hw
  rw [hw]
  rfl

omit [r.AtLeastTwo] in
/-- The framing factors of a coloured projection make up the power of the blackboard linking
matrix. -/
theorem codeWeight_isColouredProjection {D : LinkDiagram} [D.Colouring (ι ⊕ Unit)] {M : Link}
    {f : Fin M.numComponents → ι ⊕ Unit} (hD : D.IsColouredProjection M f) :
    codeWeight r ω D = (-(ω * halfQ r) ^ 3) ^ linkingExponent (M.blackboard hD.1.1.immersed) f := by
  classical
  obtain ⟨V⟩ := hD.1.nonempty_visits
  obtain ⟨e, -, hsign, hcol, -⟩ := hD.exists_equiv (V.isProjectionVia.isCrossingList V.generic)
  unfold linkingExponent
  refine Eq.trans ?_ (V.zpow_sum_linkingMatrix _ _).symm
  rw [codeWeight]
  refine Eq.trans ?_ (e.prod_comp _)
  refine Finset.prod_congr rfl fun c _ => ?_
  have hp : D.isPositive c = D.isPositive (e c) := Bool.eq_iff_iff.2
    ((hsign c).trans (V.positive (e c)).symm)
  rw [selfWeight_slotWord, hcol, hcol, hp]
  refine Eq.trans ?_ (if_congr (and_congr Finset.mem_filter Finset.mem_filter) rfl rfl).symm
  simp only [
    show isUpper ((c, 1) : Fin D.numCrossings × Fin 4) = true from rfl,
    show isUpper ((c, 0) : Fin D.numCrossings × Fin 4) = false from rfl]
  rcases f (V.strand (e c, true)).1 with i | u <;>
    rcases f (V.strand (e c, false)).1 with j | u' <;> simp [framingUnit]
  exact fun h => absurd (Finset.mem_univ _) (h (Finset.mem_univ _))

/-- A link isotopic to a blackboard framed one has the value of its code. -/
theorem linkValue_eq_codeValue {D : LinkDiagram} [D.Colouring (ι ⊕ Unit)] {M : Link}
    {F : SpatialFramedLink} {e : Fin M.numComponents ≃ Fin F.numComponents}
    {f : Fin M.numComponents → ι ⊕ Unit} (hD : D.IsColouredProjection M f)
    (h : (M.blackboard hD.1.1.immersed).IsIsotopicVia F e) (g : Fin F.numComponents → ι ⊕ Unit)
    (hg : ∀ i, g (e i) = f i) : linkValue r α ω F g = codeValue r α ω D := by
  have hexp : linkingExponent F g = linkingExponent (M.blackboard hD.1.1.immersed) f :=
    linkingExponent_eq e h.linkingMatrix_eq hg
  obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
  obtain ⟨w, hw⟩ := exists_hasValue (κ := ι ⊕ Unit) hD.1.isPlanar
  rw [linkValue_eq g hd, codeValue_eq hD.1.isPlanar hw, codeWeight_isColouredProjection hD, hexp]
  refine congrArg (· * _) (wordValue_congr ?_)
  obtain ⟨L, e', C, ψ', h', hL, H', v, hv, hvd⟩ := hd.exists_isColouredProjection
  let C' : d.linkDiagram.Colouring (ι ⊕ Unit) :=
    ⟨fun x => g (C.colour x), fun x => congrArg g (C.colour_edge x),
      fun x => congrArg g (C.colour_opposite x), fun k => g (C.circleColour k)⟩
  have hcirc : @circleColours d.linkDiagram (ι ⊕ Unit) C' =
      (@circleColours d.linkDiagram (Fin F.numComponents) C).map g := by
    rw [circleColours, circleColours, Multiset.map_map]
    rfl
  obtain ⟨hproj, u, hu₁, hu₂, hu₃, hu₄, hu₅⟩ := hL
  have hL' : @IsColouredProjection (ι ⊕ Unit) d.linkDiagram C' L (g ∘ e') :=
    ⟨hproj, u, hu₁, hu₂, hu₃, fun x => congrArg g (hu₄ x),
      hcirc.trans (by rw [hu₅, Multiset.map_map])⟩
  have hv' := HasValue.recolour C C' g (fun _ => rfl) hcirc hv
  obtain ⟨ψ, k, H, -⟩ := h
  refine (hvd.recolour g).symm.trans ?_
  refine IsColouredProjection.plainIsotopic hL' hD (e'.trans e.symm) (ψ'.trans ψ.symm)
    (fun i => (h' i).trans (k (e.symm (e' i))).symm) (fun i t => ?_) (fun i => ?_) hv' hw
  · obtain ⟨j, hj⟩ : ∃ j, e j = e' i := ⟨e.symm (e' i), e.apply_symm_apply _⟩
    show ψ.invFun 1 (ψ'.toFun 1 (L.curve i t)) =
      M.curve (e.symm (e' i)) ((k (e.symm (e' i))).symm.toFun ((h' i).toFun t))
    rw [H', ← hj, e.symm_apply_apply, ← (k j).toFun_symm ((h' i).toFun t)]
    refine (congrArg (ψ.invFun 1) (H j _).symm).trans ?_
    rw [ψ.left_inv]
    simp [CircleReparam.symm, CircleReparam.toFun_symm]
    rfl
  · show f (e.symm (e' i)) = g (e' i)
    rw [← hg, e.apply_symm_apply]

/-- Isotopic links with corresponding colours have one value. -/
theorem linkValue_of_isIsotopicVia {F F' : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin F'.numComponents} (h : F.IsIsotopicVia F' e)
    (f' : Fin F'.numComponents → ι ⊕ Unit) :
    linkValue r α ω F (fun i => f' (e i)) = linkValue r α ω F' f' := by
  obtain ⟨d, L, hL, strand, e₀, hvia, hiso, -, -⟩ := F.exists_isNumberedDiagram
  obtain ⟨C, hC⟩ := (show d.linkDiagram.IsProjectionOf L from ⟨hL, strand, hvia⟩).exists_colouring
    fun i => f' (e (e₀ i))
  rw [linkValue_eq_codeValue hC hiso (fun i => f' (e i)) fun i => rfl,
    linkValue_eq_codeValue hC (hiso.trans h) f' fun i => rfl]

/-- Another framing changes the value by `-A³` to the change of the framing numbers of the
two-dimensional components. -/
theorem linkValue_of_framing {M : Link}
    {φ φ' : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {hφ' : ∀ i, IsFraming (M.curve i) (φ' i)}
    (f : Fin M.numComponents → ι ⊕ Unit) :
    linkValue r α ω ⟨M, φ', hφ'⟩ f = linkValue r α ω ⟨M, φ, hφ⟩ f *
      (((-(ω * halfQ r) ^ 3) ^ ∑ i ∈ Finset.univ.filter (fun i => f i = Sum.inr ()),
        (SpatialFramedLink.framingNumber ⟨M, φ', hφ'⟩ i -
          SpatialFramedLink.framingNumber ⟨M, φ, hφ⟩ i) : ℂˣ) : ℂ) := by
  obtain ⟨d, hd⟩ := SpatialFramedLink.exists_isNumberedDiagram ⟨M, φ, hφ⟩
  obtain ⟨d', hd'⟩ := SpatialFramedLink.exists_isNumberedDiagram ⟨M, φ', hφ'⟩
  rw [linkValue_eq f hd, linkValue_eq f hd',
    wordValue_congr ((plainIsotopic_of_isNumberedDiagram hd' hd).recolour f), mul_assoc,
    ← Units.val_mul, ← zpow_add]
  congr
  simp only [linkingExponent]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi]
  have hd₁ : SpatialFramedLink.linkingMatrix ⟨M, φ', hφ'⟩ i i =
      SpatialFramedLink.framingNumber ⟨M, φ', hφ'⟩ i := dif_pos rfl
  have hd₂ : SpatialFramedLink.linkingMatrix ⟨M, φ, hφ⟩ i i =
      SpatialFramedLink.framingNumber ⟨M, φ, hφ⟩ i := dif_pos rfl
  have hoff : ∑ x ∈ (Finset.univ.filter fun i => f i = Sum.inr ()).erase i,
      SpatialFramedLink.linkingMatrix ⟨M, φ', hφ'⟩ i x =
        ∑ x ∈ (Finset.univ.filter fun i => f i = Sum.inr ()).erase i,
          SpatialFramedLink.linkingMatrix ⟨M, φ, hφ⟩ i x :=
    Finset.sum_congr rfl fun j hj => (dif_neg (Finset.ne_of_mem_erase hj).symm).trans
      (dif_neg (Finset.ne_of_mem_erase hj).symm).symm
  linear_combination hoff + hd₁ - hd₂

end UnrolledWeightModule

end Canon
