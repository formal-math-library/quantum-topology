/-
Good 2-morphisms and fullness of a part of a witness marking.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Decomposition
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.EdgeCriterion
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreWitness

/-!
# Good 2-morphisms in a part

Let a witness marking read a class of its 2-cells as the cells good for the pointings of their
faces. In a part with those of these cells that have faces in it, every 2-morphism is good for
the pointings of its sides, and a good 2-morphism of the images of two 1-morphisms is an image as
soon as it is one from the whole space.

* `BraidedDualizability.RigidField.IsWitnessMarking.isGood_map₂_part`,
  `IsWitnessMarking.exists_map₂_eq_part`, `exists_map₂_eq_part_of_full`: goodness and fullness.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {W W' : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)}
  {hW : IsMarked σ} {hW' : IsMarked σ'}
  {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
    endMark P hP R (markOf σ x)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}
  {H : IsWitnessMarking hA σ Φ mark}

variable (hW hW') in
/-- An inclusion over the marks, as a map of marked spaces. -/
abbrev partMarkMap (i : W' ⟶ W) (hi : ∀ x, markOf σ (mapPoint i x) = markOf σ' x) :
    MarkMap hW' hW where
  space := i
  marks := id
  markOf_mapPoint := hi

variable {i : W' ⟶ W} (hi : ∀ x, markOf σ (mapPoint i x) = markOf σ' x)
  {hΦ' : ∀ x : levelPoint W' 0, markOf (pinnedMark _) (mapPoint (i ≫ Φ) x) =
    endMark P hP R (markOf σ' x)}

/-- The pointing of a 1-morphism of the part is that of its image. -/
theorem IsWitnessMarking.pointing_partMarkMap {a b : MarkedBicat hW'} (f : a ⟶ b) :
    (H.precomp i hi).pointing (hΦ := hΦ') f =
      H.pointing (hΦ := hΦ) ((partMarkMap hW hW' i hi).pseudofunctor.map f) :=
  HoPoint.arrow_injective (((H.precomp i hi).arrow_pointing (hΦ := hΦ') f).trans
    (H.arrow_pointing (hΦ := hΦ) ((partMarkMap hW hW' i hi).pseudofunctor.map f)).symm)

/-- The image of a 2-morphism of the part is that of its image. -/
theorem map₂_partMarkMap {a b : MarkedBicat hW'} {f g : a ⟶ b} (η : f ⟶ g) :
    (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map₂ η =
      (witnessMap hW Φ hΦ).pseudofunctor.map₂
        ((partMarkMap hW hW' i hi).pseudofunctor.map₂ η) := by
  let F := partMarkMap hW hW' i hi
  change (witnessMap hW' (i ≫ Φ) hΦ').cell η = (witnessMap hW Φ hΦ).cell (F.cell η)
  refine HoPoint.arrow_injective ((IsPinned.arrow_mapCell _ _ _ _).trans ?_)
  refine Eq.trans ?_ (IsPinned.arrow_mapCell _ _ _ _).symm
  exact (HoArrow.map_map _ _ _).symm.trans
    (congrArg (HoArrow.map _) (IsPinned.arrow_mapCell hW'.isPinned hW.isPinned i η).symm)

variable
  (hpath : ∀ {a b : MarkedBicat hW} (f₀ f₁ : a ⟶ b) (φ : f₀ ⟶ f₁)
    (R' : (Δ[1] : SSet.{u + 1}) ⟶ (W _⦋1⦌) _⦋0⦌),
    intervalVertex 0 ≫ R' = SSet.const f₀.edge → intervalVertex 1 ≫ R' = SSet.const f₁.edge →
    HoPoint.arrow φ = (pathArrow R').map (constMap (W _⦋1⦌)) →
    H.pointing (hΦ := hΦ) f₁ = H.pointing (hΦ := hΦ) f₀ ≫
      markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ φ)
  {good : Set (((W _⦋1⦌) _⦋1⦌) _⦋0⦌)}
  (hgood : ∀ {a b : MarkedBicat hW} {s t : a ⟶ b} (μ : s ⟶ t) (c : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌),
    HoPoint.arrow μ = HoArrow.ofEdge c →
      (c ∈ good ↔ IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) s)
        (H.pointing (hΦ := hΦ) t)
        (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ μ)))
  (hinc : ∀ a b, IsComponentInclusion ((i.app a).app b))
  (hrange : ∀ c : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌,
    edgeSource (W _⦋1⦌) c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
    edgeTarget (W _⦋1⦌) c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
    (c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) ↔ c ∈ good))

include hi hinc in
/-- The faces of an edge under a 2-morphism between images lie in the part. -/
theorem mem_range_faces_of_map₂ {a b : MarkedBicat hW'} {f g : a ⟶ b}
    {η : (partMarkMap hW hW' i hi).pseudofunctor.map f ⟶
      (partMarkMap hW hW' i hi).pseudofunctor.map g}
    {c : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌} (hc : SSet.π₀.mk c = (HoPoint.arrow η).edgeClass) :
    edgeSource (W _⦋1⦌) c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ∧
      edgeTarget (W _⦋1⦌) c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  obtain ⟨t, ht⟩ := SSet.π₀.mk_surjective
    (η : SSet.π₀ (mapSpace (W _⦋1⦌) (mapPoint i f.edge) (mapPoint i g.edge)))
  have h := mem_range_ends (φ := i.app (op ⦋1⦌)) (fun b => hinc _ b) (x := f.edge) (y := g.edge) t
  have e : SSet.π₀.mk c = SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) t) :=
    hc.trans (edgeClass_arrow_eq t ht)
  exact ⟨((hinc _ _).mem_range_of_π₀_eq (π₀_mk_app_eq
      ((W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) e)).2 h.1,
    ((hinc _ _).mem_range_of_π₀_eq (π₀_mk_app_eq
      ((W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) e)).2 h.2⟩

include hpath hgood hinc hrange

/-- **Every 2-morphism of the part is good.** -/
theorem IsWitnessMarking.isGood_map₂_part {a b : MarkedBicat hW'} {f g : a ⟶ b} (η : f ⟶ g) :
    IsGood P (markedComparison P.complete) R ((H.precomp i hi).pointing (hΦ := hΦ') f)
      ((H.precomp i hi).pointing (hΦ := hΦ') g)
      (markPoint a.mark ◁ (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map₂ η) := by
  obtain ⟨c, s, t, μ, hc, hμ, h⟩ :=
    H.exists_edge_isGood_iff hpath ((partMarkMap hW hW' i hi).pseudofunctor.map₂ η)
  have hmem : c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
    obtain ⟨c', hc'⟩ := SSet.π₀.mk_surjective (HoPoint.arrow η).edgeClass
    refine ((hinc _ _).mem_range_of_π₀_eq ?_).2 ⟨c', rfl⟩
    have e₁ : HoPoint.arrow ((partMarkMap hW hW' i hi).cell η) =
        (HoPoint.arrow η).map (i.app (op ⦋1⦌)) :=
      IsPinned.arrow_mapCell hW'.isPinned hW.isPinned i η
    refine hc.trans ((congrArg HoArrow.edgeClass e₁).trans ((edgeClass_map _ _).trans ?_))
    rw [← hc', SSet.mapπ₀_mk]
  obtain ⟨h₀, h₁⟩ := mem_range_faces_of_map₂ hi hinc hc
  rw [H.pointing_partMarkMap (hW := hW) (hΦ := hΦ) hi,
    H.pointing_partMarkMap (hW := hW) (hΦ := hΦ) hi,
    map₂_partMarkMap (hW := hW) (hΦ := hΦ) hi]
  exact h.2 ((hgood μ c hμ).1 ((hrange c h₀ h₁).1 hmem))

/-- **A good 2-morphism of images is an image**, when it is one from the whole space. -/
theorem IsWitnessMarking.exists_map₂_eq_part {a b : MarkedBicat hW'} {f g : a ⟶ b}
    {θ : (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map f ⟶
      (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map g}
    (hθ : ∃ η : (partMarkMap hW hW' i hi).pseudofunctor.map f ⟶
      (partMarkMap hW hW' i hi).pseudofunctor.map g,
      (witnessMap hW Φ hΦ).pseudofunctor.map₂ η = θ)
    (hg : IsGood P (markedComparison P.complete) R ((H.precomp i hi).pointing (hΦ := hΦ') f)
      ((H.precomp i hi).pointing (hΦ := hΦ') g) (markPoint a.mark ◁ θ)) :
    ∃ η : f ⟶ g, (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map₂ η = θ := by
  obtain ⟨η, rfl⟩ := hθ
  obtain ⟨c, s, t, μ, hc, hμ, h⟩ := H.exists_edge_isGood_iff hpath η
  rw [H.pointing_partMarkMap (hW := hW) (hΦ := hΦ) hi,
    H.pointing_partMarkMap (hW := hW) (hΦ := hΦ) hi] at hg
  obtain ⟨h₀, h₁⟩ := mem_range_faces_of_map₂ hi hinc hc
  have hmem := (hrange c h₀ h₁).2 ((hgood μ c hμ).2 (h.1 hg))
  obtain ⟨t', ht'⟩ := SSet.π₀.mk_surjective
    (η : SSet.π₀ (mapSpace (W _⦋1⦌) (mapPoint i f.edge) (mapPoint i g.edge)))
  obtain ⟨η₀, hη₀⟩ := exists_mapπ₀_eq (φ := i.app (op ⦋1⦌)) (fun b => hinc _ b) (x := f.edge)
    (y := g.edge) t' (((hinc _ _).mem_range_of_π₀_eq (hc.trans (edgeClass_arrow_eq t' ht'))).1 hmem)
  refine ⟨η₀, (map₂_partMarkMap (hW := hW) (hΦ := hΦ) hi η₀).trans
    (congrArg (witnessMap hW Φ hΦ).pseudofunctor.map₂ ?_)⟩
  exact hη₀.trans ht'

/-- **A good 2-morphism of images is an image**, when every 2-morphism between images of the
whole space is one. -/
theorem IsWitnessMarking.exists_map₂_eq_part_of_full
    (hfull : ∀ {a b : MarkedBicat hW} (f g : a ⟶ b)
      (β : (witnessMap hW Φ hΦ).pseudofunctor.map f ⟶ (witnessMap hW Φ hΦ).pseudofunctor.map g),
      ∃ η : f ⟶ g, (witnessMap hW Φ hΦ).pseudofunctor.map₂ η = β)
    {a b : MarkedBicat hW'} {f g : a ⟶ b}
    {α : (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map f ⟶
      (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map g}
    (hg : IsGood P (markedComparison P.complete) R ((H.precomp i hi).pointing (hΦ := hΦ') f)
      ((H.precomp i hi).pointing (hΦ := hΦ') g) (markPoint a.mark ◁ α)) :
    ∃ η : f ⟶ g, (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map₂ η = α :=
  H.exists_map₂_eq_part hi hpath hgood hinc hrange
    (hfull ((partMarkMap hW hW' i hi).pseudofunctor.map f)
      ((partMarkMap hW hW' i hi).pseudofunctor.map g) α) hg

end BraidedDualizability.RigidField

end
