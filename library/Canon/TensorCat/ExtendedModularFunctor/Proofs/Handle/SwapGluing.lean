/-
Gluings with the two glued circles in the other order.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Gluings read with the circles in the other order

The identification of two glued circles by `z ↦ -conj z` is an involution, so a gluing of `a` and
`b` is one of `b` and `a`.

## Main definitions

* `BordismPresentation.ModularFunctor.swapGluing G`: the gluing in the other order.
-/

open AlgebraicTopology BordismB BordismB.ParametrizedSurface
open Metric Set

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index}

/-- The seam in the other order. -/
theorem seam_swap {x y : S.surface.carrier} : S.Seam b a x y ↔ S.Seam a b y x := by
  constructor <;> rintro ⟨w, hw, rfl, rfl⟩ <;>
    refine ⟨-starRingEnd ℂ w, by simpa using hw, rfl, ?_⟩ <;> simp

/-- Collapsing two caps does not depend on their order. -/
def pinchedSwap (a b : S.index) : C(S.Pinched a b, S.Pinched b a) :=
  ⟨Quot.map id fun x y h => by simpa only [CapRel, union_comm, id] using h,
    continuous_coinduced_dom.2 continuous_quot_mk⟩

/-- The two changes of order are inverse. -/
theorem pinchedSwap_comp (a b : S.index) :
    (pinchedSwap (S := S) b a).comp (pinchedSwap a b) = ContinuousMap.id _ := by
  ext x
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rfl

/-- **A gluing of `a` and `b` as a gluing of `b` and `a`.** -/
def swapGluing (G : Gluing S a b T) : Gluing S b a T where
  ne := G.ne.symm
  keep := G.keep
  injective_keep := G.injective_keep
  range_keep := by rw [G.range_keep, pair_comm]
  toFun := G.toFun
  continuousOn_toFun := G.continuousOn_toFun
  image_body := G.image_body
  toFun_eq_iff x hx y hy := by
    simp only [G.toFun_eq_iff x hx y hy, seam_swap (a := a) (b := b)]
    exact or_congr_right or_comm
  toFun_disc := G.toFun_disc
  preserves := G.preserves
  collapse := (pinchedSwap a b).comp G.collapse
  collapse_toFun x hx := by
    rw [ContinuousMap.comp_apply, G.collapse_toFun x hx]
    rfl
  collapse_disc j z hz := by
    rw [ContinuousMap.comp_apply, G.collapse_disc j z hz]
    rfl
  lagrangian_eq := by
    have hp : S.pinch b a = (pinchedSwap a b).comp (S.pinch a b) := rfl
    have hs : Function.Surjective (singularCohomologyB.map ℝ ℝ 1 (pinchedSwap (S := S) a b)) :=
      fun c => ⟨singularCohomologyB.map ℝ ℝ 1 (pinchedSwap b a) c, by
        rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, pinchedSwap_comp,
          singularCohomologyB.map_id, LinearMap.id_apply]⟩
    rw [hp, singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
      Submodule.map_comp, Submodule.map_comap_eq_of_surjective hs, ← G.lagrangian_eq]

end BordismPresentation.ModularFunctor

end
