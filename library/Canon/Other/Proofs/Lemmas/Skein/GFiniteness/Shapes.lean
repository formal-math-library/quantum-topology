import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Recolour
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# Shapes and their colourings

A shape is a ribbon graph whose coupons carry nothing. Graphs with the same pieces as a colouring
of a shape are, up to numbering, colourings of the shapes with these pieces, colourings of two
shapes combine to one of their union, and every graph is a colouring of a shape with finitely many
colours.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v u' v' w

variable {κ : Type u} {κ' : Type u'} {κ₁ κ₂ : Type*}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A label whose ends have the colours of those of `a` changed by `f` is a changed label of
`a`. -/
lemma CouponLabel.exists_mapLabel_eq {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (a : CouponLabel κ Coupon) (f : κ → κ') (b : CouponLabel κ' Coupon')
    (hb : b.bottom = a.bottom.map (Prod.map f id)) (ht : b.top = a.top.map (Prod.map f id)) :
    ∃ box, a.mapLabel f box = b := by
  obtain ⟨s, t, x⟩ := b
  subst hb ht
  exact ⟨x, rfl⟩

/-- Shapes with the same pieces have colourings with the same pieces. -/
lemma EmbeddedRibbonGraph.HasPieces.exists_recolour
    {S T : EmbeddedRibbonGraph κ (fun _ _ => PUnit.{1}) I M}
    (h : S.HasPieces T T.loop T.edge T.coupon) (f : κ → κ')
    (gT : ∀ c, Coupon' ((T.label c).bottom.map (Prod.map f id))
      ((T.label c).top.map (Prod.map f id))) :
    ∃ gS, (S.recolour f gS).HasPieces (T.recolour f gT) (T.recolour f gT).loop
      (T.recolour f gT).edge (T.recolour f gT).coupon := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  have hex : ∀ c', ∃ box, (S.label c').mapLabel f box = (T.recolour f gT).label (eC.symm c') :=
    fun c' => by
      obtain ⟨c, rfl⟩ := eC.surjective c'
      rw [Equiv.symm_apply_apply]
      refine CouponLabel.exists_mapLabel_eq _ _ _ ?_ ?_ <;>
        simp [EmbeddedRibbonGraph.recolour, hc]
  choose gS hgS using hex
  refine ⟨gS, eL, eE, eC, fun i => congrArg f (hl i), fun i => congrArg f (he i), fun c => ?_,
    hL, hE, hC⟩
  exact (hgS _).trans (congrArg (T.recolour f gT).label (eC.symm_apply_apply c))

namespace ClosedEmbeddedRibbonGraph

variable {lvl : κ' → ℕ} {N : ℕ}

/-- Up to numbering, a graph with the pieces of a colouring of a shape is a colouring of a shape
with the pieces of that shape. -/
lemma IsColouring.exists_hasPieces {X X' : ClosedEmbeddedRibbonGraph κ (fun _ _ => PUnit.{1}) I M}
    {T : ClosedEmbeddedRibbonGraph κ' Coupon' I M} (hT : X.IsColouring lvl N T)
    (h : X'.1.HasPieces X.1 X.1.loop X.1.edge X.1.coupon) :
    ∃ T', X'.IsColouring lvl N T' ∧ T'.1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon := by
  obtain ⟨f, g, hf, rfl⟩ := hT
  obtain ⟨g', hg'⟩ := h.exists_recolour f g
  exact ⟨X'.recolour f g', ⟨f, g', hf, rfl⟩, hg'⟩

variable (T : ClosedEmbeddedRibbonGraph κ' Coupon' I M)

/-- The colour of a place of a coupon of a closed graph is the colour of one of its arcs. -/
lemma exists_edgeColour_eq (c : Fin T.1.numCoupons) (p : (T.1.label c).Port) :
    ∃ i, T.1.edgeColour i = ((T.1.label c).portEnd p).1 := by
  obtain ⟨⟨i, b⟩, h⟩ := T.1.endpoint.surjective (Sum.inl ⟨c, p⟩)
  exact ⟨i, (T.1.attached i b c p h).1⟩

/-- A closed graph is, up to numbering, a colouring of a shape with finitely many colours. -/
lemma exists_isColouring (a₀ : κ') :
    ∃ (n : ℕ) (X : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I M)
      (T' : ClosedEmbeddedRibbonGraph κ' Coupon' I M) (N : ℕ),
      X.IsColouring lvl N T' ∧ T'.1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon := by
  classical
  set f : Fin (T.1.numLoops + T.1.numEdges + 1) → κ' :=
    Fin.cons a₀ (Fin.append T.1.loopColour T.1.edgeColour) with hf
  have : Nonempty (Fin (T.1.numLoops + T.1.numEdges + 1)) := ⟨0⟩
  set h : κ' → Fin (T.1.numLoops + T.1.numEdges + 1) := invFun f
  have hl : ∀ i, f (h (T.1.loopColour i)) = T.1.loopColour i := fun i =>
    invFun_eq ⟨(Fin.castAdd _ i).succ, by simp [hf]⟩
  have he : ∀ i, f (h (T.1.edgeColour i)) = T.1.edgeColour i := fun i =>
    invFun_eq ⟨(Fin.natAdd _ i).succ, by simp [hf]⟩
  set X : ClosedEmbeddedRibbonGraph (Fin (T.1.numLoops + T.1.numEdges + 1))
      (fun _ _ => PUnit.{1}) I M := T.recolour h fun _ => ⟨⟩
  have hport : ∀ c, ∀ p, Prod.map (f ∘ h) id ((T.1.label c).portEnd p) = (T.1.label c).portEnd p :=
    fun c p => by
      obtain ⟨i, hi⟩ := T.exists_edgeColour_eq c p
      exact Prod.ext (by simp only [Prod.map_fst, Function.comp_apply, ← hi, he]) rfl
  have hmap : ∀ c, (T.1.label c).bottom.map (Prod.map (f ∘ h) id) = (T.1.label c).bottom ∧
      (T.1.label c).top.map (Prod.map (f ∘ h) id) = (T.1.label c).top := fun c => by
    constructor <;> refine List.ext_getElem (List.length_map _) fun j h₁ h₂ => ?_ <;>
      rw [List.getElem_map]
    exacts [hport c (.inl ⟨j, h₂⟩), hport c (.inr ⟨j, h₂⟩)]
  have hex : ∀ c, ∃ box, (X.1.label c).mapLabel f box = T.1.label c := fun c => by
    refine CouponLabel.exists_mapLabel_eq _ _ _ ?_ ?_
    · show _ = ((T.1.label c).bottom.map (Prod.map h id)).map (Prod.map f id)
      rw [List.map_map, Prod.map_comp_map, Function.comp_id, (hmap c).1]
    · show _ = ((T.1.label c).top.map (Prod.map h id)).map (Prod.map f id)
      rw [List.map_map, Prod.map_comp_map, Function.comp_id, (hmap c).2]
  choose g hg using hex
  have hcol : X.IsColouring lvl (Finset.univ.sup (lvl ∘ f)) (X.recolour f g) :=
    ⟨f, g, fun a => Finset.le_sup (f := lvl ∘ f) (Finset.mem_univ a), rfl⟩
  refine ⟨_, X, X.recolour f g, Finset.univ.sup (lvl ∘ f), hcol,
    Equiv.refl _, Equiv.refl _, Equiv.refl _, hl, he, hg,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Colourings of two shapes that do not meet give, up to numbering, a colouring of their union,
the colours of the first shape numbered first. -/
lemma IsColouring.exists_union {n m : ℕ}
    {X : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I M}
    {Y : ClosedEmbeddedRibbonGraph (Fin m) (fun _ _ => PUnit.{1}) I M}
        (hXY : Disjoint X.1.image Y.1.image)
    {S T : ClosedEmbeddedRibbonGraph κ' Coupon' I M} (hS : X.IsColouring lvl N S)
    (hT : Y.IsColouring lvl N T) (hd : Disjoint S.1.image T.1.image) :
    ∃ U, ((X.recolour (Coupon' := fun _ _ => PUnit.{1}) (Fin.castAdd m) fun _ => ⟨⟩).union
        (Y.recolour (Fin.natAdd n) fun _ => ⟨⟩) hXY).IsColouring lvl N U ∧
      U.1.HasPieces (S.union T hd).1 (S.union T hd).1.loop (S.union T hd).1.edge
        (S.union T hd).1.coupon := by
  obtain ⟨f, g, hf, rfl⟩ := hS
  obtain ⟨f', g', hf', rfl⟩ := hT
  set Z := (X.recolour (Coupon' := fun _ _ => PUnit.{1}) (Fin.castAdd m)
    fun _ => PUnit.unit).union (Y.recolour (Fin.natAdd n) fun _ => PUnit.unit) hXY
  have hcomp : ∀ l : List (TangleEnd (Fin n)),
      (l.map (Prod.map (Fin.castAdd m) id)).map (Prod.map (Fin.append f f') id) =
        l.map (Prod.map f id) := fun l => by
    rw [List.map_map, Prod.map_comp_map, Function.comp_id,
      show Fin.append f f' ∘ Fin.castAdd m = f from funext fun i => Fin.append_left f f' i]
  have hcomp' : ∀ l : List (TangleEnd (Fin m)),
      (l.map (Prod.map (Fin.natAdd n) id)).map (Prod.map (Fin.append f f') id) =
        l.map (Prod.map f' id) := fun l => by
    rw [List.map_map, Prod.map_comp_map, Function.comp_id,
      show Fin.append f f' ∘ Fin.natAdd n = f' from funext fun i => Fin.append_right f f' i]
  have hex : ∀ c, ∃ box, (Z.1.label c).mapLabel (Fin.append f f') box =
      ((X.recolour f g).union (Y.recolour f' g') hd).1.label c := by
    intro c
    show ∃ box, CouponLabel.mapLabel (Sum.elim _ _ (finSumFinEquiv.symm c)) _ box =
      Sum.elim _ _ (finSumFinEquiv.symm c)
    rcases finSumFinEquiv.symm c with j | j
    exacts [CouponLabel.exists_mapLabel_eq _ _ _ (hcomp _).symm (hcomp _).symm,
      CouponLabel.exists_mapLabel_eq _ _ _ (hcomp' _).symm (hcomp' _).symm]
  choose G hG using hex
  refine ⟨Z.recolour (Fin.append f f') G, ⟨Fin.append f f', G, fun a => ?_, rfl⟩,
    Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => ?_, fun i => ?_, hG,
    fun i t => ?_, fun i t _ => ?_, fun i p _ => ?_⟩
  · induction a using Fin.addCases with
    | left a => rw [Fin.append_left]; exact hf a
    | right a => rw [Fin.append_right]; exact hf' a
  · have hap : ∀ {a b : ℕ} (A : Fin a → Fin n) (B : Fin b → Fin m) (i : Fin (a + b)),
        Fin.append f f' (Fin.append (Fin.castAdd m ∘ A) (Fin.natAdd n ∘ B) i) =
          Fin.append (f ∘ A) (f' ∘ B) i := fun A B i => by
      induction i using Fin.addCases <;> simp
    exact hap X.1.loopColour Y.1.loopColour i
  · show Fin.append f f' (Sum.elim _ _ (finSumFinEquiv.symm i)) =
      Sum.elim (f ∘ _) (f' ∘ _) (finSumFinEquiv.symm i)
    rcases finSumFinEquiv.symm i with j | j
    exacts [Fin.append_left f f' _, Fin.append_right f f' _]
  · rfl
  · rfl
  · rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold J ∞ N']

/-- The image of a colouring is a colouring of the image. -/
lemma IsColouring.map {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {X : ClosedEmbeddedRibbonGraph κ Coupon I M}
    {T : ClosedEmbeddedRibbonGraph κ' Coupon' I M} (h : X.IsColouring lvl N T)
    {f : M → N'} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) :
    (X.map hf hinj himm).IsColouring lvl N (T.map hf hinj himm) := by
  obtain ⟨φ, g, hφ, rfl⟩ := h
  exact ⟨φ, g, hφ, rfl⟩

/-- A colouring of the image of a shape is the image of a colouring of the shape. -/
lemma IsColouring.exists_of_map {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {X : ClosedEmbeddedRibbonGraph κ Coupon I M} {f : M → N'} (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))
    {T : ClosedEmbeddedRibbonGraph κ' Coupon' J N'}
    (h : (X.map hf hinj himm).IsColouring lvl N T) :
    ∃ T₀, X.IsColouring lvl N T₀ ∧ T = T₀.map hf hinj himm := by
  obtain ⟨φ, g, hφ, rfl⟩ := h
  exact ⟨X.recolour φ g, ⟨φ, g, hφ, rfl⟩, rfl⟩

end ClosedEmbeddedRibbonGraph

end Canon

end
