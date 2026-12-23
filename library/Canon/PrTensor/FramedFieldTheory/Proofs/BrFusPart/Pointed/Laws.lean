/-
Pointed cells over the braided fusion categories.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Units
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Invertible.Main
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Identifications
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Labelled
import Canon.PrTensor.Presentation.Proofs.DualLabels.Labels
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.Fusion

/-!
# Pointed cells over `BrFus`

The sub-4-category `BrFus` contains the points of its objects, and a central algebra between two
of them on the tensor category of one of its 1-morphisms. A bimodule category between multifusion
categories with a right generator is finite semisimple, and so is an invertible one, and whiskering
by a point keeps the category. So the closure laws hold, and between validly pointed 1-morphisms
every invertible 2-morphism is good.

* `BraidedDualizability.FFT.isTwoIn_of_isIso`: invertible classes are in `BrFus`.
* `BraidedDualizability.FFT.closed_of_isBrFus`: the closure laws.
* `BraidedDualizability.FFT.isGood_of_isIso`: invertible 2-morphisms are good.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.FFT

open Reading LevelOne RigidField

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} (hR : R.IsBrFus)

/-- Being finite semisimple passes along linear equivalences. -/
theorem isFiniteSemisimple_of_isEquivalence {M N : Type (u + 1)} [Category.{u} M] [Preadditive M]
    [Linear k M] [Category.{u} N] [Preadditive N] [Linear k N] (F : M ⥤ N) [F.IsEquivalence]
    [F.Additive] [F.Linear k] (h : IsFiniteSemisimple k M) : IsFiniteSemisimple k N :=
  Closure.isFiniteSemisimple_of_ind
    (BrTensModel.Cut.IsFinSemisimple.of_functor F (Closure.exists_isIndFiniteSemisimple h))

include hR

/-- The point of an object of `BrFus` is one of its 1-morphisms. -/
theorem isOneIn_pointLabel (i : (oneLabels P).Bicat C₀) (hi : R.obj i.val.1) :
    IsOneIn P C₀ R (pointLabel P C₀ i) :=
  (DualLabels.hasBopCells_of_isBrFus hR).one_of_toTensCat_eq hi R.obj_vect hi rfl

/-- A 1-morphism between objects of `BrFus` on the tensor category of a 1-morphism of `BrFus`
is one. -/
theorem isOneIn_of_toTensCat_eq {i j : (oneLabels P).Bicat C₀} (hi : R.obj i.val.1)
    (hj : R.obj j.val.1) {C : i ⟶ j} {D : vectObj P C₀ ⟶ j}
    (h : ((oneLabels P).label C₀ C).1.toTensCat = ((oneLabels P).label C₀ D).1.toTensCat)
    (hD : IsOneIn P C₀ R D) : IsOneIn P C₀ R C := by
  refine (hR.2.2.1 (X := ⟨i.val.1, hi⟩) (Y := ⟨j.val.1, hj⟩) _).2 ?_
  have hc : IsPrMultifusion k ((oneLabels P).label C₀ D).1.toTensCat.carrier :=
    (hR.2.2.1 (X := ⟨BrTensCat.vect k, R.obj_vect⟩) (Y := ⟨j.val.1, hj⟩) _).1 hD
  change IsPrMultifusion k ((oneLabels P).label C₀ C).1.toTensCat.carrier
  rw [h]
  exact hc

variable {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}

/-- A labelled 1-morphism of `BrFus` has a multifusion category. -/
theorem isPrMultifusion_of_isOneIn (hf : IsOneIn P C₀ R f) :
    IsPrMultifusion k ((oneLabels P).label C₀ f).1.carrier :=
  (hR.2.2.1 (X := ⟨_, R.obj_source hf⟩) (Y := ⟨_, R.obj_target hf⟩) _).1 hf

/-- A centred bimodule category between 1-morphisms of `BrFus` is one of its 2-morphisms when
and only when it is finite semisimple. -/
theorem two_iff_isFiniteSemisimple (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g)
    (M : CenteredBimod ((oneLabels P).label C₀ f).1 ((oneLabels P).label C₀ g).1) :
    R.two M ↔ IsFiniteSemisimple k M.carrier :=
  hR.2.2.2.1 (X := ⟨_, R.obj_source hf⟩) (Y := ⟨_, R.obj_target hf⟩) (C := ⟨_, hf⟩)
    (D := ⟨_, hg⟩) M

/-- A 2-morphism with a right generator between 1-morphisms of `BrFus` belongs to it. -/
theorem isTwoIn_of_hasRightGenerator (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g) {φ : f ⟶ g}
    (hφ : HasRightGenerator P φ) : IsTwoIn P C₀ R φ := by
  obtain ⟨M, hM, m, hm⟩ := hφ
  refine ⟨M, hM, (two_iff_isFiniteSemisimple hR hf hg M.1).2 ?_⟩
  let F := (MonoidalCategory.MonoidalRightAction.curriedAction ((oneLabels P).label C₀ g).1.carrier
    M.1.carrier).flip.obj m
  have hF : IsCocontinuousLinear k F := M.1.toBimodCatB.rightAction_bilinear.2 m
  have := hF.1
  have := hF.2.1
  exact isFiniteSemisimple_of_isEquivalence F
    (Closure.isFiniteSemisimple_of_isPrMultifusion ((oneLabels P).label C₀ g).1.toTensCat
      (isPrMultifusion_of_isOneIn hR hg))

/-- An invertible 2-morphism between 1-morphisms of `BrFus` belongs to it. -/
theorem isTwoIn_of_isIso (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g) (φ : f ⟶ g) [IsIso φ] :
    IsTwoIn P C₀ R φ := by
  obtain ⟨M, hM⟩ := exists_twoMor_eq P φ
  have : IsIso (twoClass P M) := ⟨(oneLabels P).cellHom C₀ (inv φ),
    (congrArg (· ≫ _) (congrArg ((oneLabels P).cellHom C₀) hM)).trans
      (congrArg ((oneLabels P).cellHom C₀) (IsIso.hom_inv_id φ)),
    (congrArg (_ ≫ ·) (congrArg ((oneLabels P).cellHom C₀) hM)).trans
      (congrArg ((oneLabels P).cellHom C₀) (IsIso.inv_hom_id φ))⟩
  obtain ⟨N, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_inverse_of_isIso P M
  exact ⟨M, hM, (two_iff_isFiniteSemisimple hR hf hg M.1).2
    (isFiniteSemisimple_of_invertible c₁ c₂ (isPrMultifusion_of_isOneIn hR hf)
      (isPrMultifusion_of_isOneIn hR hg))⟩

/-- A labelled 2-morphism between 1-morphisms of `BrFus` belongs to it when it does so whiskered by
the point of the source. -/
theorem isTwoIn_of_pointWhisker (hi : R.obj i.val.1) (hf : IsOneIn P C₀ R f)
    (hg : IsOneIn P C₀ R g) {θ : f ⟶ g} (hθ : IsTwoIn P C₀ R (pointLabel P C₀ i ◁ θ)) :
    IsTwoIn P C₀ R θ := by
  obtain ⟨Q, hQ, hQR⟩ := hθ
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P θ
  obtain ⟨Q', hQ', G, hG, hG'⟩ := exists_pointWhisker P M
  obtain ⟨e⟩ := exists_equivalence_of_twoClass_eq P (M := Q) (N := Q')
    (congrArg ((oneLabels P).cellHom C₀) (hQ.trans hQ'))
  let E : Q.1.carrier ⥤ Q'.1.carrier := e.hom.toHom.toBimoduleFunctor.toFunctor
  have : E.IsEquivalence := isEquivalence_toFunctor e
  have := e.hom.toHom.toBimoduleFunctor.isRightExactLinear.1
  have : E.Linear k := e.hom.toHom.toBimoduleFunctor.isRightExactLinear.2.1
  have : G.asEquivalence.functor.Additive := hG'.1
  have : G.asEquivalence.functor.Linear k := hG'.2.1
  have : G.inv.Additive := inferInstanceAs G.asEquivalence.inverse.Additive
  have : G.inv.Linear k := inferInstanceAs (G.asEquivalence.inverse.Linear k)
  have hp := isOneIn_pointLabel hR i hi
  exact ⟨M, rfl, (two_iff_isFiniteSemisimple hR hf hg M.1).2
    (isFiniteSemisimple_of_isEquivalence G.inv (isFiniteSemisimple_of_isEquivalence E
      ((two_iff_isFiniteSemisimple hR (hp.comp hf) (hp.comp hg) Q.1).1 hQR)))⟩

variable (hC₀ : ∀ x y, (C₀.hom x y).EssSurj)

include hC₀

/-- A valid pointing over `BrFus` is labelled in all frames. -/
theorem nonempty_labelledPointing_of_isBrFus {x y : B}
    {q : labelObj P C₀ (vectObj P C₀) ⟶ x} {r : labelObj P C₀ (vectObj P C₀) ⟶ y}
    {g : x ⟶ y} {σ : r ⟶ q ≫ g} (hσ : IsValid P C₀ R σ) (b : PointFrame P C₀ R q)
    (b' : PointFrame P C₀ R r) : Nonempty (LabelledPointing b b' σ) :=
  nonempty_labelledPointing hC₀
    (fun {_ _} hi hj {_ _} h hD => isOneIn_of_toTensCat_eq hR hi hj h hD)
    (fun _ hi => isOneIn_pointLabel hR _ hi) hσ b b'

/-- The closure laws of pointed cells hold over `BrFus`. -/
theorem closed_of_isBrFus : Closed P C₀ R where
  point _ hi := isOneIn_pointLabel hR _ hi
  detect hi hf hg _ hθ := isTwoIn_of_pointWhisker hR hi hf hg hθ
  labelled hσ b b' := nonempty_labelledPointing_of_isBrFus hR hC₀ hσ b b'
  isTwoIn hμ _ a a' _ h :=
    isTwoIn_of_labelled (fun {_ _ _ _} hf hg {_} hθ => isTwoIn_of_hasRightGenerator hR hf hg hθ)
      (fun _ hi => isOneIn_pointLabel hR _ hi)
      (fun {_ _ _ _ _ _} hσ b b' => nonempty_labelledPointing_of_isBrFus hR hC₀ hσ b b') hμ a a' h

/-- An invertible 2-morphism between validly pointed 1-morphisms is good over `BrFus`, whatever
it does to the pointings. -/
theorem isGood_of_isIso {x : B} {q t t' : labelObj P C₀ (vectObj P C₀) ⟶ x} {π : q ⟶ t}
    {σ : q ⟶ t'} (hπ : IsValid P C₀ R π) (hσ : IsValid P C₀ R σ) (μ : t ⟶ t') [IsIso μ] :
    IsGood P C₀ R π σ μ := by
  obtain ⟨b, ⟨a⟩⟩ := hπ
  obtain ⟨a'⟩ := (closed_of_isBrFus hR hC₀).nonempty_pointing hσ b
  obtain ⟨φ, h⟩ := exists_witness a a' μ
  let T := ((oneLabels P).transportData C₀).map (vectObj P C₀) b.obj
  have : T.Full := ((oneLabels P).transportData C₀).full _ _
  have : T.Faithful := ((oneLabels P).transportData C₀).faithful _ _
  let G := T ⋙ (b.equiv.postcompEquivalence (labelObj P C₀ (vectObj P C₀))).functor
  have : IsIso (G.map φ) := by
    change IsIso (labelCell P C₀ φ ▷ b.equiv.hom)
    rw [← (Iso.comp_inv_eq a'.iso).2 h]
    infer_instance
  have : IsIso φ := isIso_of_reflects_iso φ G
  exact ⟨b, a, a', φ, isTwoIn_of_isIso hR a.mem a'.mem φ, h⟩

end BraidedDualizability.FFT

end
