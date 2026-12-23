import Canon.Other.Proofs.Lemmas.Combinatorics.IntegralFlows
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.StrandFlow
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.LinkingClass

/-!
# Classes modulo two with given values on the meridians

Complex weights of the strands of a closed graph in space whose net flow out of each coupon is an
even integer are, modulo two, the values on the meridians of a class on its complement: they are
twice integers plus combinations of integral flows, and each flow has the class of its linking.

## Main results

* `Canon.Skein.RibbonLinking.exists_class_of_netFlow`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLinking

open RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **Weights of the strands with even net flow at the coupons are the meridian values of a class
modulo two.** -/
theorem exists_class_of_netFlow (T : Tangle κ Coupon) (hT : T.numEnds = 0) (g : T.Strand → ℂ)
    (hg : ∀ c, ∃ b : ℤ, netFlow (T.vertexAt · 0) (T.vertexAt · 1) g (some c) = 2 * b) :
    ∃ θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      ∀ (e : T.Strand) (μ : C(Circle, ↥T.imageᶜ)),
        IsMeridianLoop (standardOrientation 3) T.image (T.curve e) (T.domain e) μ →
          θ (loopHomologyClass μ) = QuotientAddGroup.mk (g e) := by
  obtain ⟨m, a, w, n, hw, hge⟩ := exists_integral_flows (T.vertexAt · 0) (T.vertexAt · 1)
    (g := g) fun c => by
      rcases c with _ | c
      · exact ⟨0, by rw [T.netFlow_vertexAt_none hT g, Int.cast_zero, mul_zero]⟩
      · exact hg c
  choose χ hχ₁ hχ using fun j => exists_flowLinkingClass (T := T.relabel id) hT (w j)
    (T.isBalanced_relabel_of_netFlow_eq_zero id (w j) fun c => hw j (some c))
  let χ' : Fin m → singularHomology 1 ↥T.imageᶜ →+ ℝ := χ
  refine ⟨(QuotientAddGroup.mk' _).comp (∑ j, ((AddMonoidHom.mulLeft (a j)).comp
    (Complex.ofRealHom.toAddMonoidHom.comp (χ' j)))), fun e μ hμ => ?_⟩
  have hv : ∀ j, χ' j (loopHomologyClass μ) = w j e := fun j => by
    have h := hχ j e μ (by rcases e with i | i <;> exact hμ)
    rwa [T.strandColour_relabel] at h
  show QuotientAddGroup.mk ((∑ j, _ : _ →+ ℂ) (loopHomologyClass μ)) = _
  rw [AddMonoidHom.finsetSum_apply, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨n e, ?_⟩
  have : ∀ j, ((AddMonoidHom.mulLeft (a j)).comp
      (Complex.ofRealHom.toAddMonoidHom.comp (χ' j))) (loopHomologyClass μ) = a j * w j e :=
    fun j => by simpa using congrArg (fun r : ℝ => a j * (r : ℂ)) (hv j)
  rw [Finset.sum_congr rfl fun j _ => this j, hge, zsmul_eq_mul]
  ring

end Canon.Skein.RibbonLinking

end
