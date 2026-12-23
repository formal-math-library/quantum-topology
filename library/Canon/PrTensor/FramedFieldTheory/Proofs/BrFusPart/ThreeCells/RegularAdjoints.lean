/-
Adjoints of 3-morphisms of BrFus out of and into identity 2-morphisms, inside BrTens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.RegularAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.Labels

/-!
# Adjoints at the regular bimodule category, inside BrTens

Let a space be presented as `BrTens` and let the endomorphisms of a regular bimodule category of
`BrFus` be braided in the target of a comparison. The labels of `BrFus` then have finite,
semisimple hom categories of bounded growth and binary adjunction data, so every label out of or
into the regular one has adjoints among them.

* `BraidedDualizability.FFT.exists_adjoints_subRegular`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe v w w' u u'

open CategoryTheory Bicategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading BraidedDualizability.ThreeCells

namespace BraidedDualizability.FFT

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation (⊤ : SubBrTens k) A}
  {X Y : S.Obj} {C : S.One X Y} {T : Type u'} [Bicategory.{w, w'} T]
  (L : Comparison (n := 0) (isComplete_twoHom P (oneTop C) (oneTop C)) T)

/-- The identity 2-morphism, among the labels in `S`. -/
abbrev subRegular : SubCells L :=
  ⟨(Cells.regular C).val⟩

/-- The endomorphisms of the regular label in `S` inherit a braiding. -/
theorem nonempty_braidedCategory_subRegular
    (hb : Nonempty (BraidedCategory
      (L.obj (P.two (twoTop (Cells.regular C).val)) ⟶
        L.obj (P.two (twoTop (Cells.regular C).val))))) :
    Nonempty (BraidedCategory (subRegular L ⟶ subRegular L)) :=
  nonempty_braidedCategory_index (subData L) (subRegular L)
    (nonempty_braidedCategory_index
      ((threeLabels P (oneTop C) (oneTop C)).transportData L) (topObj L (Cells.regular C).val) hb)

/-- **Adjoints out of and into the regular label, among the labels in `BrFus`.** -/
theorem exists_adjoints_subRegular [CharZero k] (hS : S.IsBrFus)
    (hb : Nonempty (BraidedCategory
      (L.obj (P.two (twoTop (Cells.regular C).val)) ⟶
        L.obj (P.two (twoTop (Cells.regular C).val)))))
    (j : SubCells L) :
    (∀ f : subRegular L ⟶ j, IsLeftAdjoint f ∧ IsRightAdjoint f) ∧
      ∀ f : j ⟶ subRegular L, IsLeftAdjoint f ∧ IsRightAdjoint f := by
  obtain ⟨_⟩ := nonempty_braidedCategory_subRegular L hb
  obtain ⟨g, hg, hfin, hc⟩ := Cells.exists_measure hS C
  let R : (subRegular L ⟶ subRegular L) ⥤ (Cells.regular C ⟶ Cells.regular C) :=
    subReadBack L _ _
  have : R.Additive := (fullyFaithfulSubReadBack L _ _).additive_ofFullyFaithful
  have : R.Faithful := (fullyFaithfulSubReadBack L _ _).faithful
  have (Z : subRegular L ⟶ subRegular L) :
      FiniteDimensional k ((R ⋙ Cells.valueAtUnit C g).obj Z) := hfin _
  refine exists_adjoints_of_braided (k := k) (sub_whiskerLeft_add L) (sub_add_whiskerRight L)
    (fun {a b} f => ?_) (fun {a b} f => ?_) (fun {b a} f => ?_) (fun {F G} t => ?_)
    (R ⋙ Cells.valueAtUnit C g) (fun G x => ?_) j
  · have := Cells.finite_hom hS ((subReadBack L a b).obj f) ((subReadBack L a b).obj f)
    exact Module.Finite.of_injective
      ({ toFun := (subReadBack L a b).map
         map_add' := fun _ _ => (subReadBack L a b).map_add
         map_smul' := fun r φ => subReadBack_smul L r φ } :
        (f ⟶ f) →ₗ[k] ((subReadBack L a b).obj f ⟶ (subReadBack L a b).obj f))
      (subReadBack L a b).map_injective
  · obtain ⟨-, g, ⟨adj⟩⟩ := Cells.exists_adjunctions hS (M := ⟨a.val⟩) (N := ⟨b.val⟩) f
    exact ⟨g, _, _, (subComparison L).isBinaryAdjunction adj⟩
  · obtain ⟨⟨g, ⟨adj⟩⟩, -⟩ := Cells.exists_adjunctions hS (M := ⟨a.val⟩) (N := ⟨b.val⟩) f
    exact ⟨g, _, _, (subComparison L).isBinaryAdjunction adj⟩
  · obtain ⟨s, hs⟩ := Cells.exists_regular hS ((subReadBack L _ _).map t)
    refine ⟨(fullyFaithfulSubReadBack L _ _).preimage s, (subReadBack L _ _).map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.map_preimage]
    exact hs
  · obtain ⟨c, hc⟩ := hc ((subReadBack L _ _).obj G) ((subReadBack L _ _).obj x)
    refine ⟨c, fun Z e => ?_⟩
    have h : (subReadBack L _ _).map (G ◁ x ◁ e) =
        (subReadBack L _ _).obj G ◁ (subReadBack L _ _).obj x ◁ (subReadBack L _ _).map e :=
      (subReadBack_whiskerLeft L G (x ◁ e)).trans (congrArg _ (subReadBack_whiskerLeft L x e))
    rw [Functor.comp_map, h]
    exact hc _ _

end BraidedDualizability.FFT

end
