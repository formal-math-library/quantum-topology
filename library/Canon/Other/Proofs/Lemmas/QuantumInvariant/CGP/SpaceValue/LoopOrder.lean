import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried

/-!
# Values of graphs with several links of loops

Three links of loops may be added in cyclically permuted order, and the loops of a link may be
framed by any framings with the same framing numbers.

## Main results

* `Canon.SpaceRibbonGraph.value_withLoops_rotate`
* `Canon.SpaceRibbonGraph.value_withLoops_eq_of_framingNumber_eq`
* `Canon.SpaceRibbonGraph.hasProjectiveStrand_withLoops_loop`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo] {G : SpaceRibbonGraph r}
  {A B C J : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- Three links of loops added one after another give the value of their union. -/
lemma value_withLoops_three
    (e : Fin J.numComponents ≃
      Fin A.numComponents ⊕ (Fin B.numComponents ⊕ Fin C.numComponents))
    (hb : ∀ i, J.band i = Sum.elim A.band (Sum.elim B.band C.band) (e i))
    (a : Fin A.numComponents → UnrolledWeightModule r)
    (b : Fin B.numComponents → UnrolledWeightModule r)
    (c : Fin C.numComponents → UnrolledWeightModule r) (hJ : Disjoint J.image G.1.image)
    (hA : Disjoint A.image G.1.image) (hB : Disjoint B.image (G.withLoops A a hA).1.image)
    (hC : Disjoint C.image ((G.withLoops A a hA).withLoops B b hB).1.image) :
    (((G.withLoops A a hA).withLoops B b hB).withLoops C c hC).value =
      (G.withLoops J (fun i => Sum.elim a (Sum.elim b c) (e i)) hJ).value := by
  have hC' : Disjoint C.image (G.withLoops A a hA).1.image ∧ Disjoint B.image C.image := by
    rw [image_withLoops, disjoint_union_right] at hC
    exact ⟨hC.2, hC.1.symm⟩
  obtain ⟨W, f, hf⟩ := exists_joined_link hC'.2
  have hW : Disjoint W.image (G.withLoops A a hA).1.image := by
    rw [FramedLink.image_eq_union f hf]; exact hB.union_left hC'.1
  rw [← value_eq_value_of_isIsotopic
    (withLoops_withLoops_isIsotopic f hf b c hW hB hC)]
  let e' : Fin J.numComponents ≃ Fin A.numComponents ⊕ Fin W.numComponents :=
    e.trans ((Equiv.refl _).sumCongr f.symm)
  have he : ∀ i, e' i = Sum.map id f.symm (e i) := fun i => rfl
  have hb' : ∀ i, J.band i = Sum.elim A.band W.band (e' i) := fun i => by
    rw [hb i, he]
    rcases e i with x | x
    · rfl
    · simp [hf]
  rw [← value_eq_value_of_isIsotopic (withLoops_withLoops_isIsotopic e' hb' a _ hJ hA hW)]
  refine congrArg (fun k => (G.withLoops J k hJ).value) (funext fun i => ?_)
  rw [he]
  rcases e i with x | x
  · rfl
  · simp

/-- Three links of loops may be added in cyclically permuted order. -/
theorem value_withLoops_rotate (a : Fin A.numComponents → UnrolledWeightModule r)
    (b : Fin B.numComponents → UnrolledWeightModule r)
    (c : Fin C.numComponents → UnrolledWeightModule r)
    (hA : Disjoint A.image G.1.image) (hB : Disjoint B.image (G.withLoops A a hA).1.image)
    (hC : Disjoint C.image ((G.withLoops A a hA).withLoops B b hB).1.image)
    (hB' : Disjoint B.image G.1.image) (hC' : Disjoint C.image (G.withLoops B b hB').1.image)
    (hA' : Disjoint A.image ((G.withLoops B b hB').withLoops C c hC').1.image) :
    (((G.withLoops A a hA).withLoops B b hB).withLoops C c hC).value =
      (((G.withLoops B b hB').withLoops C c hC').withLoops A a hA').value := by
  have h := hA'
  rw [image_withLoops, image_withLoops, disjoint_union_right, disjoint_union_right] at h
  obtain ⟨hAC, hAB, -⟩ := h
  have h' := hC'
  rw [image_withLoops, disjoint_union_right] at h'
  obtain ⟨W, f, hf⟩ := exists_joined_link h'.1.symm
  obtain ⟨J, e, he⟩ := exists_joined_link (L := A) (U := W) (by
    rw [FramedLink.image_eq_union f hf]; exact hAB.union_right hAC)
  have hJ : Disjoint J.image G.1.image := by
    rw [FramedLink.image_eq_union e he, FramedLink.image_eq_union f hf]
    exact hA.union_left (hB'.union_left h'.2)
  let e₁ := e.trans ((Equiv.refl (Fin A.numComponents)).sumCongr f)
  have hb₁ : ∀ i, J.band i = Sum.elim A.band (Sum.elim B.band C.band) (e₁ i) := fun i => by
    rw [he i]
    simp only [e₁, Equiv.trans_apply, Equiv.sumCongr_apply]
    rcases e i with x | x
    · rfl
    · exact hf x
  let e₂ := e₁.trans ((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _))
  have hb₂ : ∀ i, J.band i = Sum.elim B.band (Sum.elim C.band A.band) (e₂ i) := fun i => by
    rw [hb₁ i]
    simp only [e₂, Equiv.trans_apply]
    rcases e₁ i with x | x | x <;> rfl
  rw [value_withLoops_three e₁ hb₁ a b c hJ hA hB hC,
    value_withLoops_three e₂ hb₂ b c a hJ hB' hC' hA']
  refine congrArg (fun k => (G.withLoops J k hJ).value) (funext fun i => ?_)
  simp only [e₂, Equiv.trans_apply]
  rcases e₁ i with x | x | x <;> rfl

/-- Loops on one link with framings of equal framing numbers give one value. -/
theorem value_withLoops_eq_of_framingNumber_eq (G : SpaceRibbonGraph r) (L : Link)
    {v w : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, IsFraming (L.curve i) (v i)) (hw : ∀ i, IsFraming (L.curve i) (w i))
    (h : ∀ i, (⟨L, v, hv⟩ : SpatialFramedLink).framingNumber i =
      (⟨L, w, hw⟩ : SpatialFramedLink).framingNumber i)
    (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint (⟨L, v, hv⟩ : SpatialFramedLink).toFramedLink.image G.1.image)
    (hd' : Disjoint (⟨L, w, hw⟩ : SpatialFramedLink).toFramedLink.image G.1.image) :
    ((G.withLoops (⟨L, v, hv⟩ : SpatialFramedLink).toFramedLink c hd).value) =
      (G.withLoops (⟨L, w, hw⟩ : SpatialFramedLink).toFramedLink c hd').value := by
  refine value_eq_value_of_isIsotopic (withLoops_isIsotopic_of_motion
    (⟨L, v, hv⟩ : SpatialFramedLink) ⟨L, w, hw⟩ (Equiv.refl _) AmbientIsotopy.refl
    (fun i => ⟨CircleReparam.id, fun t => rfl, ?_⟩) ?_ c hd hd')
  · simpa [AmbientIsotopy.refl, CircleReparam.id] using
      SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq hv hw i (h i)
  · exact .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun i t => congrFun tangentMap_id (G.1.loop i t))
      (fun i t _ => congrFun tangentMap_id (G.1.edge i t)) fun _ _ _ => rfl

/-- A graph with a loop coloured by a projective module has a projective strand. -/
lemma hasProjectiveStrand_withLoops_loop (c : Fin A.numComponents → UnrolledWeightModule r)
    (hA : Disjoint A.image G.1.image) (i : Fin A.numComponents)
    (h : CategoryTheory.Projective (c i)) :
    (G.withLoops A c hA).HasProjectiveStrand := by
  refine ⟨.inl (Fin.castAdd G.1.numLoops i), ?_⟩
  show CategoryTheory.Projective (Fin.append c G.1.loopColour (Fin.castAdd _ i))
  rwa [Fin.append_left]

end Canon.SpaceRibbonGraph

end
