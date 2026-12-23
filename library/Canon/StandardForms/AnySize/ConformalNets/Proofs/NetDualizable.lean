import Canon.Lemmas.StatementNotions.ConformalNets.DefectAdjunctions
import Canon.Lemmas.StatementNotions.ConformalNets.NetPairing
import Canon.Lemmas.StatementNotions.GammaReading
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ClassDiagram
import Canon.Lemmas.StatementNotions.OneObjectReading
import Canon.Lemmas.StatementNotions.Tricategory.DeloopingClasses
import Canon.Lemmas.StatementNotions.Trifunctor.Classes
import Canon.StandardForms.AnySize.ConformalNets.Proofs.Criterion
import Canon.StatementNotions.MonoidalPseudofunctor
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.ExactPairing
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.SegalAdjunctions

/-!
# Finite nets are fully dualizable, for targets of any size

A symmetric monoidal complete 3-fold Segal space of any universe whose homotopy 2-category is, as a
monoidal bicategory, that of conformal nets has duals of the objects labelled by finite nets. The
evaluation and the coevaluation are labelled by defects that have adjoints on both sides.

## Main results

* `StandardForms.AnySize.isFullyDualizable_of_areAdjoint`: the criterion.
* `StandardForms.AnySize.isFullyDualizable_of_net`: objects labelled by finite nets.
-/

universe w

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open FieldTheoryResults FieldTheoryResults.ConformalNets StatementNotions StatementNotions.ConformalNets
open HigherCat.SegalDiagram

noncomputable section

namespace StandardForms.AnySize

open HomotopyOneCategory HomotopyTwoCategory

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hT : IsSymmetricMonoidalComplete T)
  {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}

/-- The homotopy categories of `T`, as classes of 1-morphisms. -/
abbrev classes : SegalGamma ⥤ Cat.{w, w} := classDiagram fun m => (hT.2 m).1

/-- Their Segal functors are invertible. -/
theorem segalDiagram_classes : SegalDiagram (classes hT) :=
  segalDiagram_classDiagram hT.2 (FusionFieldTheory.segalDiagram_hoDiagram hT)

/-- The classes of the values of 1-morphisms. -/
abbrev classFunctor (F : Bicat.of (HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1) ⥤ᵖ
    HomotopyTwoCategory C) : gammaLevel (classes hT) 1 ⥤ DeloopingClasses C :=
  HomotopyOneCategory.map F

/-- **A monoidal pseudofunctor is a monoidal functor on classes of 1-morphisms.** -/
theorem nonempty_monoidal_classFunctor
    {F : Bicat.of (HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1) ⥤ᵖ HomotopyTwoCategory C}
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping C) F) :
    letI := (segalDiagram_classes hT).monoidalCategory
    Nonempty (classFunctor hT F).Monoidal := by
  obtain ⟨M, h⟩ := hM
  obtain rfl := eq_of_heq h
  let S : SimplexReading (oneLabel ⋙ classes hT) (TricategoryClasses (delooping C)) := M.classes
  exact S.nonempty_monoidal (segalDiagram_classes hT)

/-- The component of the image of a class of 1-morphisms, between isomorphisms. -/
theorem morClass_mem_of_classes {N : Type*} [Category N]
    {F : HomotopyOneCategory (Bicat.of (HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1)) ⥤ N}
    {χ : Arrow N} {u v : HomotopyOneCategory (Bicat.of (HomotopyBicategory (T.obj (1 : ℕ))
      (hT.2 (1 : ℕ)).1))} (φ : u ⟶ v) {s t : hoCat (T.obj (1 : ℕ))}
    (k : s ≅ (toHoCat (hT.2 (1 : ℕ))).obj u) (l : (toHoCat (hT.2 (1 : ℕ))).obj v ≅ t)
    (h : Nonempty (Arrow.mk (F.map φ) ≅ χ)) {ψ : s ⟶ t}
    (e : ψ = k.hom ≫ (toHoCat (hT.2 (1 : ℕ))).map φ ≫ l.hom) :
    morClass hT ψ ∈ componentsOf hT fun f => Nonempty (Arrow.mk (F.map (homMk f)) ≅ χ) := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
  refine ⟨u.as, v.as, f, h, ?_⟩
  rw [e, morClass_comp_left, morClass_comp_right]
  rfl

/-- **An object has a dual when its image has one.** -/
theorem exists_exactPairing_of_homotopyTwoCategory
    {F : Bicat.of (HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1) ⥤ᵖ HomotopyTwoCategory C}
    (hF : F.IsBiequivalence)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping C) F) {a b : HoCat C}
    (p : ExactPairing a b) {x : (T.obj (1 : ℕ)).Obj}
    (i : (classFunctor hT F).obj ⟨⟨x⟩⟩ ≅ (HoCat.toDelooping C).obj b) :
    letI : MonoidalCategory (hoCat (T.obj (1 : ℕ))) :=
      (FusionFieldTheory.segalDiagram_hoDiagram hT).monoidalCategory
    ∃ (y : (T.obj (1 : ℕ)).Obj) (q : ExactPairing (hoCat.mk y) (hoCat.mk x)),
      morClass hT q.coevaluation' ∈ componentsOf hT (fun f =>
        Nonempty (Arrow.mk ((classFunctor hT F).map (homMk f)) ≅
          Arrow.mk ((HoCat.toDelooping C).map p.coevaluation'))) ∧
      morClass hT q.evaluation' ∈ componentsOf hT (fun f =>
        Nonempty (Arrow.mk ((classFunctor hT F).map (homMk f)) ≅
          Arrow.mk ((HoCat.toDelooping C).map p.evaluation'))) := by
  obtain ⟨_⟩ := HoCat.nonempty_monoidal_toDelooping C
  obtain ⟨p₁, ⟨hp₁⟩, ⟨hp₁'⟩⟩ := exists_exactPairing_obj (HoCat.toDelooping C) p
  have h : (classFunctor hT F).IsEquivalence := isEquivalence_map F hF
  obtain ⟨⟨⟨y⟩⟩, ⟨j⟩⟩ := h.essSurj.mem_essImage ((HoCat.toDelooping C).obj a)
  obtain ⟨q, ⟨u, v, φ, k, l, ⟨e⟩, eq⟩, u', v', φ', k', l', ⟨e'⟩, eq'⟩ :=
    exists_exactPairing_levelFunctor (P := classes hT) (classDiagramMap hT.2)
      (segalDiagram_classes hT) (FusionFieldTheory.segalDiagram_hoDiagram hT) (classFunctor hT F)
      (nonempty_monoidal_classFunctor hT hM) p₁ j i
  exact ⟨y, q, morClass_mem_of_classes hT φ k l ⟨e ≪≫ hp₁⟩ eq,
    morClass_mem_of_classes hT φ' k' l' ⟨e' ≪≫ hp₁'⟩ eq'⟩

/-- **An object is fully dualizable when its image has a dual** whose evaluation and coevaluation
are adjoint on both sides. -/
theorem isFullyDualizable_of_areAdjoint
    {F : Bicat.of (HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1) ⥤ᵖ HomotopyTwoCategory C}
    (hF : F.IsBiequivalence)
    (hF' : ∀ {a b : HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1} {f g : a ⟶ b} {η : f ⟶ g},
      IsAmbidextrous (F.map₂ η) → IsAmbidextrousCell (n := 0) η)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping C) F) {a b : HoCat C}
    (p : ExactPairing a b) {X Y : HomotopyTwoCategory C} {r : X ⟶ Y} {s : Y ⟶ X}
    (hr : Nonempty (Arrow.mk p.evaluation' ≅ Arrow.mk (HoCat.oneClass r.as)))
    (hs : Nonempty (Arrow.mk p.coevaluation' ≅ Arrow.mk (HoCat.oneClass s.as)))
    (hrs : AreAdjoint (homMk r) (homMk s)) (hsr : AreAdjoint (homMk s) (homMk r))
    {x : (T.obj (1 : ℕ)).Obj} (i : (classFunctor hT F).obj ⟨⟨x⟩⟩ ≅ (HoCat.toDelooping C).obj b) :
    IsFullyDualizable T x := by
  obtain ⟨y, q, hq, hq'⟩ := exists_exactPairing_of_homotopyTwoCategory hT hF hM p i
  let S {a b : HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1} (f : a ⟶ b) : Prop :=
    Nonempty (Arrow.mk (homMk (F.map f)) ≅ Arrow.mk (homMk r)) ∨
      Nonempty (Arrow.mk (homMk (F.map f)) ≅ Arrow.mk (homMk s))
  have hE := hF.2
  refine isFullyDualizable_of_exactPairing hT S ?_ q ?_ ?_
  · rintro a b f (⟨⟨j⟩⟩ | ⟨⟨j⟩⟩)
    · obtain ⟨g, hg, k⟩ := exists_hasCellAdjunction_right hE hF' hrs j
      obtain ⟨g', hg', k'⟩ := exists_hasCellAdjunction_left hE hF' hsr j
      exact ⟨⟨g, Or.inr hg, k⟩, g', Or.inr hg', k'⟩
    · obtain ⟨g, hg, k⟩ := exists_hasCellAdjunction_right hE hF' hsr j
      obtain ⟨g', hg', k'⟩ := exists_hasCellAdjunction_left hE hF' hrs j
      exact ⟨⟨g, Or.inl hg, k⟩, g', Or.inl hg', k'⟩
  · obtain ⟨hs⟩ := hs
    obtain ⟨a, b, f, k, e⟩ := hq
    exact ⟨a, b, f, Or.inr (k.map (· ≪≫ (HoCat.classes C).mapArrow.mapIso hs)), e⟩
  · obtain ⟨hr⟩ := hr
    obtain ⟨a, b, f, k, e⟩ := hq'
    exact ⟨a, b, f, Or.inl (k.map (· ≪≫ (HoCat.classes C).mapArrow.mapIso hr)), e⟩

/-- **An object labelled by a finite net is fully dualizable.** -/
theorem isFullyDualizable_of_net
    {F : Bicat.of (HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1) ⥤ᵖ HomotopyTwoCategory C}
    (hF : F.IsBiequivalence)
    (hF' : ∀ {a b : HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1} {f g : a ⟶ b} {η : f ⟶ g},
      IsAmbidextrous (F.map₂ η) → IsAmbidextrousCell (n := 0) η)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping C) F) {S : SpatialTensor}
    {O : Operations} (hS : HasNetTensorCells S C.toCells)
    (hO : IsNetsDicategory O C.toTransformations) (A : FiniteNet) {x : (T.obj (1 : ℕ)).Obj}
    (i : (classFunctor hT F).obj ⟨⟨x⟩⟩ ≅ (HoCat.toDelooping C).obj (netObject hO A)) :
    IsFullyDualizable T x := by
  obtain ⟨B, τ, r, s, ⟨hr, hs⟩, hrs, hsr⟩ := exists_adjoint_defects hO A
  obtain ⟨p, hp, hp'⟩ := ConformalNets.exists_exactPairing hO hS A hr hs
  exact isFullyDualizable_of_areAdjoint hT hF hF' hM p hp' hp hrs hsr i

end StandardForms.AnySize
