import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrix
import Canon.Other.Proofs.Lemmas.Category.Rigidity.SimpleDuals
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationFunctor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# The colouring sum sees only the link

The weighted sum over colourings by simple objects does not change when the labels are renamed,
when components are reversed, since duality permutes the classes of simple objects and keeps their
dimensions, or when the diagram moves. So it depends only on the unoriented framed link.

## Main results

* `Canon.colouringSum_colourStrands`
* `Canon.colouringSum_redirect`
* `Canon.colouringSum_eq_of_isIsotopicUnoriented`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)] [IsFusionCategory k C]

open SlicedTangle

omit [BraidedCategory C] [RibbonCategory C] in
include k in
/-- Duality permutes the classes of simple objects. -/
theorem exists_dualPermutation :
    ∃ t : SimpleClass C ≃ SimpleClass C, ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)) := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  let t : SimpleClass C → SimpleClass C := fun s =>
    haveI := SimpleDuals.simple_rightDual s.rep
    SimpleClass.mk (s.repᘁ : C)
  have ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)) := fun s => by
    have := SimpleDuals.simple_rightDual s.rep
    exact SimpleClass.rep_mk _
  have hinj : Function.Injective t := fun s s' h => by
    obtain ⟨e⟩ := ht s
    obtain ⟨e'⟩ := ht s'
    rw [← SimpleClass.mk_rep s, ← SimpleClass.mk_rep s']
    refine SimpleClass.mk_eq_mk_iff.2 ⟨leftDualIso (HasRightDual.exact (X := s.rep))
      (@exactPairingCongrRight C _ _ s'.rep (s.repᘁ : C) (s'.repᘁ : C) HasRightDual.exact
        (e.symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ e'))⟩
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.1 hinj), ht⟩

/-- Renaming the labels of the components does not change the weighted sum. -/
theorem colouringSum_colourStrands {m n : ℕ} (σ : Fin m ≃ Fin n)
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) (hd : d.IsComponentLabelled)
    (hd' : (d.colourStrands σ : SlicedTangle _ (NoCoupon (Fin n)) [] []).IsComponentLabelled) :
    colouringSum k C (d.colourStrands σ) hd' = colouringSum k C d hd := by
  rw [colouringSum, colouringSum]
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (Fintype.prod_equiv σ _ _ fun i => rfl).symm
  · exact congrArg _ (eval_colourStrands σ _ d)

/-- Reversing components does not change the weighted sum. -/
theorem colouringSum_redirect {m : ℕ} (r : Fin m → Bool)
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) (hd : d.IsComponentLabelled)
    (hd' : (d.redirect _root_.id r).IsComponentLabelled) :
    colouringSum k C (d.redirect _root_.id r) hd' = colouringSum k C d hd := by
  obtain ⟨t, ht⟩ := exists_dualPermutation k C
  rw [colouringSum, colouringSum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i => bif r i then t else Equiv.refl _) _ _
    fun f => ?_
  have e : ∀ i, Nonempty (((bif r i then t else Equiv.refl (SimpleClass C)) (f i)).rep ≅
      bif r i then ((f i).repᘁ : C) else (f i).rep) := fun i => by
    cases r i
    · exact ⟨Iso.refl _⟩
    · exact ht (f i)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
  · show qdim k (f i).rep = qdim k ((bif r i then t else Equiv.refl (SimpleClass C)) (f i)).rep
    rw [qdim_congr (e i).some]
    cases r i
    · rfl
    · exact (qdim_rightDual _).symm
  · exact congrArg _ (eval_redirect_of_iso _root_.id r (fun i => (e i).some) d)

/-- Diagrams numbered by the components of one framed link have one weighted sum. -/
theorem colouringSum_eq_of_isNumberedDiagram {F : SpatialFramedLink}
    {d d' : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (h : d.IsNumberedDiagram) (h' : d'.IsNumberedDiagram) :
    colouringSum k C d h.isComponentLabelled = colouringSum k C d' h'.isComponentLabelled := by
  rw [colouringSum, colouringSum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [eval_eq_of_equivalent (respectsCouponMoves_noCoupon _) (h.equivalent h')]

/-- Diagrams of one framed link, labelled by its components, have one weighted sum. -/
theorem colouringSum_eq_of_representsFramed {L : SpatialFramedLink} {m m' : ℕ}
    {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
    {d' : SlicedTangle (Fin m') (NoCoupon (Fin m')) [] []}
    (hd : d.IsComponentLabelled) (hd' : d'.IsComponentLabelled)
    (h : d.linkDiagram.RepresentsFramed L) (h' : d'.linkDiagram.RepresentsFramed L) :
    colouringSum k C d hd = colouringSum k C d' hd' := by
  obtain ⟨σ, hσ⟩ := hd.exists_isNumberedDiagram h
  obtain ⟨σ', hσ'⟩ := hd'.exists_isNumberedDiagram h'
  rw [← colouringSum_colourStrands k C σ d hd hσ.isComponentLabelled,
    ← colouringSum_colourStrands k C σ' d' hd' hσ'.isComponentLabelled]
  exact colouringSum_eq_of_isNumberedDiagram k C hσ hσ'

/-- Diagrams of framed links that are isotopic up to orientation, labelled by their components,
have one weighted sum. -/
theorem colouringSum_eq_of_isIsotopicUnoriented {L L' : SpatialFramedLink} {m m' : ℕ}
    {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
    {d' : SlicedTangle (Fin m') (NoCoupon (Fin m')) [] []}
    (hd : d.IsComponentLabelled) (hd' : d'.IsComponentLabelled)
    (hLL : L.IsIsotopicUnoriented L') (h : d.linkDiagram.RepresentsFramed L)
    (h' : d'.linkDiagram.RepresentsFramed L') :
    colouringSum k C d hd = colouringSum k C d' hd' := by
  obtain ⟨r, hr⟩ := hLL
  obtain ⟨σ, hσ⟩ := hd.exists_isNumberedDiagram h
  have hflip := hσ.redirect r
  rw [← colouringSum_colourStrands k C σ d hd hσ.isComponentLabelled,
    ← colouringSum_redirect k C r _ hσ.isComponentLabelled hflip.isComponentLabelled]
  exact colouringSum_eq_of_representsFramed k C _ hd'
    (hflip.representsFramed.of_isIsotopic hr) h'

end Canon
