/-
The unit of paired central algebras in a presented space has a retraction after whiskering.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly
import Canon.PrTensor.Presentation.Proofs.AdjointOne.CompositeTransport

/-!
# A retraction of the whiskered unit of a pairing

Let `F` and `G` be 1-morphisms of a sub-4-category with all 1-morphisms and all centred bimodule
categories, paired by an equivalence `h`. The category of `F` is a unit into the chosen composite of
`F` and `G`. By the second triangle identity of `BrTens`, which holds for presented composites, the
unit whiskered by `G` on the left has a retraction, whatever the associator of the presented space
is.

* `BraidedDualizability.AdjointOne.exists_unit_rightTriangle`: the unit and its triangle.
* `BraidedDualizability.AdjointOne.exists_unit_retraction`: the retraction.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {X Y Z : S.Obj} {C C' : S.One X Y} {D D' : S.One Y Z} {E E₀ E' E₀' : S.One X Z}

/-- A split monomorphism stays one at other presentations of composites. -/
theorem isSplitMono_twoClass_hcomposite {c : CentralAlg.Composite C.1 D.1 E.1}
    {c₀ : CentralAlg.Composite C.1 D.1 E₀.1} {c' : CentralAlg.Composite C'.1 D'.1 E'.1}
    {c₀' : CentralAlg.Composite C'.1 D'.1 E₀'.1} (M : S.Two C C') (N : S.Two D D')
    (Q : S.Two E E') (Q₀ : S.Two E₀ E₀') (h : CenteredBimod.HComposite M.1 N.1 c c' Q.1)
    (h₀ : CenteredBimod.HComposite M.1 N.1 c₀ c₀' Q₀.1) [IsSplitMono (twoClass P Q)] :
    IsSplitMono (twoClass P Q₀) := by
  have e := twoClass_hcomposite_transport P M N Q Q₀ h h₀
  refine IsSplitMono.mk' ⟨(compositeChange P c' c₀').inv ≫ retraction (twoClass P Q) ≫
    (compositeChange P c c₀).hom, ?_⟩
  rw [← cancel_epi (compositeChange P c c₀).hom, ← Category.assoc, ← e]
  simp

end BraidedDualizability.Reading

namespace BraidedDualizability.AdjointOne

variable {k : Type u} [Field k]

/-- A unit of paired central algebras at a given composite, whiskered on the left by the second,
is the first leg of a triangle equal to the identity. -/
theorem exists_unit_rightTriangle {X Y : BrTensCat k} {F : CentralAlg X Y} {G : CentralAlg Y X}
    (h : Canon.CentralAlgebra.MopPairing (alg F) (alg G)) [h.functor.IsEquivalence]
    {Q : CentralAlg X X} (cQ : CentralAlg.Composite F G Q) :
    ∃ (U : CenteredBimod (CentralAlg.regular X) Q) (T : CentralAlg Y X)
      (cT : CentralAlg.Composite G Q T) (r : CentralAlg.Composite G (CentralAlg.regular X) G)
      (M : CenteredBimod G T) (R : CenteredBimod T G),
      Nonempty (CenteredBimod.HComposite (CenteredBimod.regular G) U r cT M) ∧
        Nonempty (CenteredBimod.Composite M R (CenteredBimod.regular G)) := by
  obtain ⟨Q₁, -, ⟨cQ₁⟩⟩ := Closure.exists_one_composite (⊤ : SubBrTens k) G F trivial trivial
  obtain ⟨T, -, ⟨cT⟩⟩ := Closure.exists_one_composite (⊤ : SubBrTens k) Q₁ G trivial trivial
  obtain ⟨P₀, -, ⟨cP₀⟩⟩ := Closure.exists_one_composite (⊤ : SubBrTens k) Q F trivial trivial
  obtain ⟨γT', γS', U, V, UC, CV, DU, VD, -, -, -, -, -, -, -, ⟨mU⟩, -, hD⟩ :=
    exists_triangles h (algComposition cQ) (algComposition cQ₁) (algComposition cP₀)
      (algComposition cT)
  let eX := regularIso X
  have pU := hcompBack
    (cC := compositeBack (C := G) (D := CentralAlg.regular X) (T := G)
      (eX.compositionSnd (Canon.CentralAlgebraComposition.rightUnit (alg G))))
    (cD := compositeBack γS')
    (algComposition_compositeBack _) (algComposition_compositeBack _)
    (eX.horizontalSourceSnd mU)
  have hD' := nonempty_centeredComposite_centeredBack hD
  simp only [centeredBack_identityBimodule] at pU hD'
  exact ⟨_, T, _, _, _, _, ⟨pU⟩, hD'⟩

open Reading LevelOne

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j : (oneLabels P).Bicat C₀}

/-- When `S` has every 1-morphism and every centred bimodule category, paired 1-morphisms have a
unit whose whiskering on the left has a retraction. -/
theorem exists_unit_retraction
    (h₁ : ∀ {X Y : BrTensCat k} (C : CentralAlg X Y), S.one C)
    (h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D), S.two M)
    {f : i ⟶ j} {g : j ⟶ i}
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence] :
    ∃ η : 𝟙 i ⟶ f ≫ g, ∃ r : g ≫ f ≫ g ⟶ g,
      (Bicategory.rightUnitor g).inv ≫ g ◁ η ≫ r = 𝟙 g := by
  obtain ⟨U, T, cT, r, M, R, ⟨pM⟩, ⟨cR⟩⟩ :=
    exists_unit_rightTriangle h (labelComposite f g)
  let U' : S.Two (X := i.val) (Y := i.val) ((oneLabels P).label C₀ (𝟙 i))
      ((oneLabels P).label C₀ (f ≫ g)) := ⟨U, h₂ U⟩
  let T' : S.One j.val i.val := ⟨T, h₁ T⟩
  let M' : S.Two ((oneLabels P).label C₀ g) T' := ⟨M, h₂ M⟩
  let R' : S.Two T' ((oneLabels P).label C₀ g) := ⟨R, h₂ R⟩
  have : IsSplitMono (twoClass P M') := IsSplitMono.mk'
    ⟨twoClass P R', (twoClass_composite P (M := M') (N := R')
      (Q := regularTwo P C₀ g) cR).trans (twoClass_regular P _)⟩
  obtain ⟨Q, ⟨pQ⟩, hQ⟩ := exists_whiskerLeft P C₀ g U'
  have hQe : IsSplitMono (twoClass P Q) := isSplitMono_twoClass_hcomposite P
    (C := (oneLabels P).label C₀ g) (D := (oneLabels P).label C₀ (𝟙 i))
    (E := (oneLabels P).label C₀ g) (c := r) (C' := (oneLabels P).label C₀ g)
    (D' := (oneLabels P).label C₀ (f ≫ g)) (E' := T') (c' := cT)
    (regularTwo P C₀ g) U' M' Q pM pQ
  have hs : twoMor P C₀ (f := g ≫ 𝟙 i) (g := g ≫ f ≫ g) Q = g ◁ twoMor P C₀ U' := hQ.symm
  have : IsSplitMono (g ◁ twoMor P C₀ U') := by
    rw [← hs]
    obtain ⟨σ, hσ⟩ := hQe.exists_splitMono.some
    exact IsSplitMono.mk' ⟨(oneLabels P).cell C₀ σ, InducedCategory.Hom.ext hσ⟩
  exact ⟨twoMor P C₀ (f := 𝟙 i) (g := f ≫ g) U',
    retraction (g ◁ twoMor P C₀ U') ≫ (Bicategory.rightUnitor g).hom, by simp⟩

end BraidedDualizability.AdjointOne

end
