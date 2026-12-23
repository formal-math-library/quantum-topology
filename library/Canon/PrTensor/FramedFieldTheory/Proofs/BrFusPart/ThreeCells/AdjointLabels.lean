/-
Adjoints in BrTens of the 3-morphisms of BrFus are 3-morphisms of BrFus.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.Labels

/-!
# Adjoints of labels of BrFus are labels of BrFus

A functor of `BrFus` has adjoint functors in it, which give binary adjunction data among the
labelled 3-morphisms of a space presented as `BrTens`; their units are universal, so they
determine every adjoint in that bicategory up to isomorphism.

* `BraidedDualizability.FFT.exists_iso_topHom_of_adjunction_left`,
  `exists_iso_topHom_of_adjunction_right`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe v w w' u u'

open CategoryTheory Bicategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading BraidedDualizability.ThreeCells

namespace BraidedDualizability.FFT

/-- A universal unit determines the left 1-morphism up to isomorphism. -/
theorem nonempty_iso_of_unit_right {B : Type u'} [Bicategory.{w, w'} B] {a b : B}
    {f f₀ : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (hη : ∀ f' : a ⟶ b, Function.Bijective fun j : f ⟶ f' => η ≫ j ▷ g) (adj : f₀ ⊣ g) :
    Nonempty (f₀ ≅ f) := by
  obtain ⟨u, hu⟩ := (adj.unit_comp_whiskerRight_bijective (h := f)).2 η
  obtain ⟨v, hv⟩ := (hη f₀).2 adj.unit
  dsimp only at hu hv
  refine ⟨⟨u, v, (adj.unit_comp_whiskerRight_bijective (h := f₀)).1 ?_, (hη f).1 ?_⟩⟩
  · dsimp only
    rw [comp_whiskerRight, reassoc_of% hu, hv]
    simp
  · dsimp only
    rw [comp_whiskerRight, reassoc_of% hv, hu]
    simp

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation (⊤ : SubBrTens k) A}
  {X Y : S.Obj} {C D : S.One X Y} {T : Type u'} [Bicategory.{w, w'} T]
  (K : Comparison (n := 0) (isComplete_twoHom P (oneTop C) (oneTop D)) T) (hS : S.IsBrFus)
  {M N : S.Two C D} (f : S.Three M N)

/-- An adjunction of cells of `S` gives binary data among all the labels. -/
theorem isBinaryAdjunction_topHom {M N : Cells C D} {f : M ⟶ N} {g : N ⟶ M} (adj : f ⊣ g) :
    ∃ (η : 𝟙 (topObj K M.val) ⟶ topHom K f ≫ topHom K g)
      (ε : topHom K g ≫ topHom K f ⟶ 𝟙 (topObj K N.val)), IsBinaryAdjunction η ε :=
  let adjTop := (cellsData (oneTop C) (oneTop D)).liftAdjunction (a := ⟨twoTop M.val⟩)
    (b := ⟨twoTop N.val⟩) (f := threeTop f) (g := threeTop g) ((cellsData C D).mapAdjunction adj)
  ⟨_, _, (comparison K).isBinaryAdjunction adjTop⟩

include hS

/-- A right adjoint of a label of `BrFus` is one of `BrFus`. -/
theorem exists_iso_topHom_of_adjunction_right {G : topObj K N ⟶ topObj K M}
    (adj : topHom K f ⊣ G) : ∃ g : S.Three N M, Nonempty (G ≅ topHom K g) := by
  obtain ⟨-, g, ⟨h⟩⟩ := Cells.exists_adjunctions hS (M := ⟨M⟩) (N := ⟨N⟩) f
  obtain ⟨η, ε, hb⟩ := isBinaryAdjunction_topHom K h
  exact ⟨g, nonempty_iso_of_unit η hb.unit_left adj⟩

/-- A left adjoint of a label of `BrFus` is one of `BrFus`. -/
theorem exists_iso_topHom_of_adjunction_left {G : topObj K N ⟶ topObj K M}
    (adj : G ⊣ topHom K f) : ∃ g : S.Three N M, Nonempty (G ≅ topHom K g) := by
  obtain ⟨⟨g, ⟨h⟩⟩, -⟩ := Cells.exists_adjunctions hS (M := ⟨M⟩) (N := ⟨N⟩) f
  obtain ⟨η, ε, hb⟩ := isBinaryAdjunction_topHom K h
  exact ⟨g, nonempty_iso_of_unit_right η hb.unit_right adj⟩

end BraidedDualizability.FFT

end
