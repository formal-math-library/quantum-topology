/-
The Kirby evaluation of a framed closure as a weighted sum of the framed link.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.ColouredTrace
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Expansion
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum

/-!
# The Kirby evaluation as a weighted sum

The evaluation of a dotted framed link through any of its framed closures is the weighted sum of
the framed link in the 3-sphere: a dotted component carries the coefficients `dim a`, another one
those of `FΩ_C`.  So it does not depend on the word.

## Main results

* `HandleCalculus.kirbyEvaluation_eq_linkSum`
-/

noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits TensorCat
open scoped Manifold
open ReshetikhinTuraev ReshetikhinTuraev.braidClosureValue
open Dichromatic (imageKirbyColour kirbyEvaluation colour)

namespace HandleCalculus

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Fintype (SimpleClass C)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion k D] [Fintype (SimpleClass D)]
  [Finite (Canon.SimpleClass D)] [Canon.HasScalarEnd_o k (𝟙_ D)]

/-- **The Kirby evaluation is a weighted sum of the framed link.** -/
theorem kirbyEvaluation_eq_linkSum (θ : 𝟭 D ≅ 𝟭 D) (hθ : IsRibbon θ) (F : C ⥤ D)
    [HasBiproduct (colour F)] [HasBiproduct fun a : SimpleClass D => a.out]
    (t : Canon.SimpleClass D ≃ Canon.SimpleClass D)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : D)))
    (hv : ∀ a : Canon.SimpleClass D,
      ribbonScalarDim k θ (t a).rep = ribbonScalarDim k θ a.rep)
    (hu : ∀ a, imageKirbyColour k F (otherSimpleClassEquiv (t a)) =
      imageKirbyColour k F (otherSimpleClassEquiv a))
    {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : Braid.IsFramedClosure w L e) (d : Set (Fin m)) :
    letI := toOtherRibbonCategory θ hθ
    kirbyEvaluation k θ F w (e '' d) =
      linkSum (fun i (a : Canon.SimpleClass D) =>
        dotWeights d (fun a : SimpleClass D => ribbonScalarDim k θ a.out) (imageKirbyColour k F) i
          (otherSimpleClassEquiv a)) L := by
  classical
  let _ := toOtherRibbonCategory θ hθ
  have htr : ∀ {X : D} (f : X ⟶ X), Canon.catTrace f = ribbonTrace θ f := fun f => rfl
  obtain ⟨L₀, v, hvf, g, hL₀, hg, heg, hnum⟩ := h.exists_isLabelledClosure
  let G : Canon.SpatialFramedLink := ⟨L₀.toPeriodOne, v, hvf⟩
  have hG : SpatialModel L G (Equiv.refl (Fin m)) := by
    refine ⟨?_, fun i => (hnum i).symm⟩
    rw [show Knot.Link.ofPeriodOne G.toLink (Equiv.refl (Fin m)) = L₀ from
      Knot.Link.ofPeriodOne_toPeriodOne L₀]
    exact hL₀
  obtain ⟨dg, hdg⟩ := (G.reverseComponents fun _ => true).exists_isNumberedDiagram
  set W : Fin m → Canon.SimpleClass D → k := fun i a =>
    dotWeights d (fun a : SimpleClass D => ribbonScalarDim k θ a.out) (imageKirbyColour k F) i
      (otherSimpleClassEquiv a) with hW
  have hWt : ∀ i s, W i (t s) = W i s := fun i s => by
    by_cases hi : i ∈ d
    · simp only [hW, dotWeights_of_mem _ _ hi, out_otherSimpleClassEquiv]
      exact hv s
    · simp only [hW, dotWeights_of_not_mem _ _ hi]
      exact hu s
  have hdg' : Canon.SlicedTangle.IsNumberedDiagram (F := G) (dg.redirect _root_.id fun _ => true) :=
    isNumberedDiagram_congr
      ((G.reverseComponents_reverseComponents (fun _ => true) fun _ => true).trans
        ((congrArg G.reverseComponents (funext fun _ => Bool.xor_self true)).trans
          G.reverseComponents_false))
      HEq.rfl
      (hdg.redirect fun _ => true)
  let E : Fin m ≃ Component w := Equiv.ofBijective e h.bijective
  calc kirbyEvaluation k θ F w (e '' d)
      = ∑ f : Component w → SimpleClass D,
          (∏ x, dotWeights (e '' d) (fun a : SimpleClass D => ribbonScalarDim k θ a.out)
              (imageKirbyColour k F) x (f x)) *
            endScalar k (colouredTrace θ (fun a : SimpleClass D => a.out) w f) :=
        kirbyEvaluation_eq_sum θ F w (e '' d)
    _ = weightedSum W dg := by
        refine Fintype.sum_equiv (E.symm.arrowCongr otherSimpleClassEquiv.symm) _ _ fun f => ?_
        refine congrArg₂ (· * ·) ?_ ?_
        · refine (Fintype.prod_equiv E _ _ fun i => ?_).symm
          exact congrFun (dotWeights_image E d _ _ i).symm (f (E i))
        · rw [colouredTrace_eq_eval θ htr (fun a : SimpleClass D => a.out) w f hg
            (fun i => (f (e i)).out) (fun p => eqToIso (congrArg (fun x => (f x).out) (heg p)))
            dg hdg]
          exact otherEndScalar_eq k _ |>.symm
    _ = weightedSum W (dg.redirect _root_.id fun _ => true) :=
        (weightedSum_redirect t ht W (fun _ => true) (fun i _ s => hWt i s) dg).symm
    _ = linkSum W L := (linkSum_eq W hG hdg').symm

end HandleCalculus

end
