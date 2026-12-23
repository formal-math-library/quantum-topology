import Canon.Other.Proofs.Lemmas.Skein.Splitting.StackPreimage
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Mathlib.RingTheory.PiTensorProduct

/-!
# State sums with values in the pieces

Given a value for every stated tangle in each piece of a cut surface, a tangle with an inverse
image gets the sum over the compatible states of the tensor products of the values. It does not
depend on the inverse image when the values are isotopy invariant, and it is multiplicative for
stacking when they are.
-/

noncomputable section

open Set
open scoped Manifold ContDiff TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S) {R : Type*} [CommRing R]
  {B : Fin G.numPieces → Type*}

section Module

variable [∀ k, AddCommMonoid (B k)] [∀ k, Module R (B k)]
  (v : ∀ k, StatedTangle (G.piece k).punctured → B k)

variable (R) in
/-- The sum over the compatible states of the tensor products of the values in the pieces. -/
def stateValue (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured) :
    ⨂[R] k, B k :=
  ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k => v k ⟨β k, s k⟩

/-- The state value does not depend on the inverse image, for isotopy invariant values. -/
theorem stateValue_eq_of_isPreimage (hv : ∀ k a b, StatedTangle.IsIsotopic a b → v k a = v k b)
    {α : StatedTangle S.punctured} {β β' : ∀ k, Tangle (G.piece k).punctured}
    (h : G.IsPreimage α.toTangle β) (h' : G.IsPreimage α.toTangle β') :
    G.stateValue R v α β = G.stateValue R v α β' := by
  classical
  have hsupp : ∀ k, (β k).support = (β' k).support := fun k => (h k).trans (h' k).symm
  have hend : ∀ k (q : (β' k).End), ∃ p, (β k).endPoint p = (β' k).endPoint q := fun k q =>
    (β k).exists_endPoint_of_mem_support ((hsupp k).symm ▸ (β' k).endPoint_mem_support q)
      ((β' k).isTangleBand.end_boundary q.1 q.2)
  choose e he using hend
  have hbij : ∀ k, Function.Bijective (e k) := fun k =>
    ⟨fun p q hpq => (β' k).endPoint_injective (by rw [← he, ← he, hpq]), fun p => by
      obtain ⟨q, hq⟩ := (β' k).exists_endPoint_of_mem_support
        ((hsupp k) ▸ (β k).endPoint_mem_support p) ((β k).isTangleBand.end_boundary p.1 p.2)
      exact ⟨q, (β k).endPoint_injective (by rw [he, hq]; rfl)⟩⟩
  choose d hd using fun k p => (hbij k).2 p
  refine Finset.sum_nbij' (fun s k q => s k (e k q)) (fun s k p => s k (d k p))
    (fun s hs => ?_) (fun s hs => ?_) (fun s _ => ?_) (fun s _ => ?_) fun s _ => ?_
  · simp only [compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨fun k p k' p' hp => hs.1 k _ k' _ (by rwa [he, he]),
      fun k p q hp => hs.2 k _ q (by rwa [he])⟩
  · simp only [compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨fun k p k' p' hp => hs.1 k _ k' _ (by rwa [← he, ← he, hd, hd]),
      fun k p q hp => hs.2 k _ q (by rwa [← he, hd])⟩
  · exact funext fun k => funext fun p => congrArg (s k) (hd k p)
  · exact funext fun k => funext fun q => congrArg (s k) ((hbij k).1 (hd k _))
  · refine congrArg (PiTensorProduct.tprod R) (funext fun k => hv k _ _
      (StatedTangle.isIsotopic_of_support_eq (hsupp k) fun p q hpq => ?_))
    exact congrArg (s k) ((β k).endPoint_injective (by rw [he]; exact hpq.symm))

end Module

section Algebra

variable [∀ k, Semiring (B k)] [∀ k, Algebra R (B k)]
  (v : ∀ k, StatedTangle (G.piece k).punctured → B k)

/-- The state value of a stack is the product of the state values. -/
theorem stateValue_stack (hv : ∀ k a b, v k (StatedTangle.stack a b) = v k a * v k b)
    {α α' : StatedTangle S.punctured} {β β' : ∀ k, StatedTangle (G.piece k).punctured} :
    G.stateValue R v (α.stack α') (fun k => ((β k).stack (β' k)).toTangle) =
      G.stateValue R v α (fun k => (β k).toTangle) *
        G.stateValue R v α' fun k => (β' k).toTangle := by
  refine (sum_compatibleStates_stack (fun k => (β k).state) (fun k => (β' k).state) _).trans ?_
  simp only [stateValue, Finset.sum_mul_sum, PiTensorProduct.tprod_mul_tprod]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg _ (funext fun k =>
    hv k ⟨(β k).toTangle, x k⟩ ⟨(β' k).toTangle, y k⟩)

end Algebra

end Canon.SurfaceGluing

end
