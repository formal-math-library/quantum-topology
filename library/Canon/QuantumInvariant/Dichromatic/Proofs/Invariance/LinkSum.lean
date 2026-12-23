/-
The weighted sum of a framed link in the 3-sphere.
-/
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedTransport
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.WeightedSum

/-!
# The weighted sum of a framed link in the 3-sphere

An integer-framed link in the 3-sphere is, up to an isotopy that keeps labels and directions, a
framed link in space, which has a diagram numbered by its components.  The weighted sum of that
diagram depends on the framed link alone.  It follows isotopies and renumberings, and it does not
see the direction of a component whose weight is the same on dual classes.

## Main definitions

* `HandleCalculus.SpatialModel`: a framed link in space with the same labelled oriented link and
  framings.
* `HandleCalculus.linkSum`: the weighted sum of a framed link in the 3-sphere.

## Main results

* `HandleCalculus.linkSum_eq`: it is the weighted sum of every numbered diagram of every model.
* `HandleCalculus.linkSum_eq_of_reorient`: invariance under isotopy, renumbering and reversal.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold
open Canon (SimpleClass SlicedTangle endScalar SpatialFramedLink)
open Canon.SlicedTangle (NoCoupon noCouponMap)

namespace HandleCalculus

universe w v u

/-- The framed link `F` in space, numbered by `a`, has in the sphere the labelled oriented link
and the framings of `L`, up to isotopy. -/
structure SpatialModel {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (F : SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents) : Prop where
  /-- The links are isotopic with labels and directions. -/
  isotopic : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink a).toSphere
  /-- The framings agree. -/
  framing : ∀ i, L.framing i = F.framingNumber (a i)

variable {m m' : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}

/-- Every framed link of the 3-sphere has a model in space, with any number for each component. -/
theorem exists_spatialModel
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (F : SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents), SpatialModel L F a := by
  obtain ⟨K, hK⟩ := L.toLink.exists_isotopic_toSphere
  obtain ⟨F, a, hF⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨K, L.framing⟩
  refine ⟨F, a, ?_, fun i => ?_⟩
  · have h : Knot.Link.ofPeriodOne F.toLink a = K := congrArg Knot.IntFramedLink.toLink hF
    rw [h]
    exact hK
  · exact (congrFun (congrArg Knot.IntFramedLink.framing hF) i).symm

/-- Models of one framed link are isotopic with their numbers. -/
theorem SpatialModel.isIsotopicVia {F G : SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents}
    {b : Fin m ≃ Fin G.numComponents} (hF : SpatialModel L F a) (hG : SpatialModel L G b) :
    F.IsIsotopicVia G (a.symm.trans b) :=
  Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink (hF.isotopic.symm.trans hG.isotopic)
    fun i => (hF.framing i).symm.trans (hG.framing i)

/-- A model follows isotopy, renumbering and reversal. -/
theorem SpatialModel.transport {F : SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents}
    (hF : SpatialModel L F a) (σ : Fin m' ≃ Fin m) (ε : Fin m' → Bool)
    (hiso : ((L.toLink.sublink σ.toEmbedding).reorient ε).IsotopicB L'.toLink)
    (hfr : ∀ j, L'.framing j = L.framing (σ j)) :
    SpatialModel L' (F.reverseComponents fun i => ε (σ.symm (a.symm i))) (σ.trans a) := by
  refine ⟨?_, fun j => ?_⟩
  · have h : Knot.Link.ofPeriodOne (F.reverseComponents fun i => ε (σ.symm (a.symm i))).toLink
        (σ.trans a) = ((Knot.Link.ofPeriodOne F.toLink a).sublink σ.toEmbedding).reorient ε := by
      refine Knot.Link.ext fun j t => ?_
      show (if ε (σ.symm (a.symm (a (σ j)))) then F.curve (a (σ j)) (-((2 * Real.pi)⁻¹ * t))
        else F.curve (a (σ j)) ((2 * Real.pi)⁻¹ * t)) =
          F.curve (a (σ j)) ((2 * Real.pi)⁻¹ * Knot.Link.flip (ε j) t)
      rw [a.symm_apply_apply, σ.symm_apply_apply]
      cases ε j <;> simp [Knot.Link.flip]
    rw [h, Knot.Link.toSphere_reorient, Knot.Link.toSphere_sublink]
    exact hiso.symm.trans ((hF.isotopic.sublink σ.toEmbedding).reorient ε)
  · exact (hfr j).trans ((hF.framing (σ j)).trans
      (F.framingNumber_reverseComponents _ _).symm)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Finite (SimpleClass C)]

/-- Equivalent diagrams have one weighted sum. -/
theorem weightedSum_eq_of_equivalent (W : Fin m → SimpleClass C → k)
    {d d' : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (h : d.Equivalent d') :
    weightedSum W d = weightedSum W d' :=
  Finset.sum_congr rfl fun f _ => by
    rw [SlicedTangle.eval_eq_of_equivalent (SlicedTangle.respectsCouponMoves_noCoupon _) h]

/-- Reversing components whose weights are the same on dual classes keeps the weighted sum. -/
theorem weightedSum_redirect (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C))) (W : Fin m → SimpleClass C → k)
    (r : Fin m → Bool) (hW : ∀ i, r i = true → ∀ s, W i (t s) = W i s)
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) :
    weightedSum W (d.redirect _root_.id r) = weightedSum W d := by
  rw [weightedSum, weightedSum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i => bif r i then t else Equiv.refl _) _ _
    fun f => congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
  · show W i (f i) = W i ((bif r i then t else Equiv.refl (SimpleClass C)) (f i))
    cases hr : r i
    · rfl
    · exact (hW i hr (f i)).symm
  · have e : ∀ i, Nonempty (((bif r i then t else Equiv.refl (SimpleClass C)) (f i)).rep ≅
        bif r i then ((f i).repᘁ : C) else (f i).rep) := fun i => by
      cases r i
      · exact ⟨Iso.refl _⟩
      · exact ht (f i)
    exact congrArg _ (SlicedTangle.eval_redirect_of_iso _root_.id r (fun i => (e i).some) d)

/-- Numbered diagrams of isotopic framed links have the same weighted sums, the weights carried
along. -/
theorem weightedSum_eq_of_isIsotopicVia {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (hFG : F.IsIsotopicVia G e)
    (W : Fin G.numComponents → SimpleClass C → k)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram)
    {d' : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}
    (hd' : d'.IsNumberedDiagram) : weightedSum (W ∘ e) d = weightedSum W d' :=
  (weightedSum_colourStrands e W d).symm.trans
    (weightedSum_eq_of_equivalent W ((hd.colourStrands_of_isIsotopicVia hFG).equivalent hd'))

variable (W : Fin m → SimpleClass C → k)

/-- The weighted sum of a framed link in the 3-sphere: each component `i` carries the colour
`∑ W i a • a`, the link is oriented along its parametrisation, and a model in space is evaluated
by a numbered diagram. -/
def linkSum (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : k :=
  weightedSum (W ∘ (exists_spatialModel L).choose_spec.choose.symm)
    (exists_spatialModel L).choose.exists_isNumberedDiagram.choose

/-- The weighted sum is read from every numbered diagram of every model. -/
theorem linkSum_eq {F : SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents}
    (hF : SpatialModel L F a)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) : linkSum W L = weightedSum (W ∘ a.symm) d := by
  have h := (exists_spatialModel L).choose_spec.choose_spec
  have h' := weightedSum_eq_of_isIsotopicVia (h.isIsotopicVia hF) (W ∘ a.symm)
    (exists_spatialModel L).choose.exists_isNumberedDiagram.choose_spec hd
  refine Eq.trans ?_ h'
  refine congrArg (fun W' => weightedSum W' _) (funext fun i => congrArg W ?_)
  exact (a.symm_apply_apply _).symm

/-- The weighted sum follows isotopy, renumbering, and reversal of components whose weights are
the same on dual classes. -/
theorem linkSum_eq_of_reorient (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C))) (σ : Fin m' ≃ Fin m) (ε : Fin m' → Bool)
    (hiso : ((L.toLink.sublink σ.toEmbedding).reorient ε).IsotopicB L'.toLink)
    (hfr : ∀ j, L'.framing j = L.framing (σ j))
    (hW : ∀ j, ε j = true → ∀ s, W (σ j) (t s) = W (σ j) s) :
    linkSum (W ∘ σ) L' = linkSum W L := by
  obtain ⟨F, a, hF⟩ := exists_spatialModel L
  obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
  rw [linkSum_eq W hF hd,
    linkSum_eq (W ∘ σ) (hF.transport σ ε hiso hfr) (hd.redirect fun i => ε (σ.symm (a.symm i)))]
  refine Eq.trans ?_ (weightedSum_redirect t ht (W ∘ a.symm) (fun i => ε (σ.symm (a.symm i)))
    (fun i hi s => ?_) d)
  · refine congrArg (fun W' => weightedSum W' _) (funext fun i => congrArg W ?_)
    exact σ.apply_symm_apply _
  · have h := hW _ hi s
    simpa only [Function.comp_apply, σ.apply_symm_apply] using h

end HandleCalculus
