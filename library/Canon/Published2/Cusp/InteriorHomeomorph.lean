/-
A cusped hyperbolic 3-manifold as the interior of its truncation.
-/
import Canon.Lemmas.Links2.Cusp.InteriorTruncation

/-!
# A cusped hyperbolic manifold is the interior of its truncation

Let the ends of a complete hyperbolic 3-manifold `M` with cusps be cut off along horospherical tori.
What is left is a compact manifold `M₀` with boundary whose interior is homeomorphic to `M`: the
points of `M₀` near the boundary are pushed along the geodesics that run into the cusps.

## Main definition

* `Published2.Cusp.interiorHomeomorph hr hg hd`: the homeomorphism of the interior of `M₀` with `M`.
-/

open Hyperbolic

noncomputable section

namespace Published2.Cusp

/-- A complete hyperbolic 3-manifold `M` with `k` cusps **is the interior of its truncation**: this
is the homeomorphism with `M` of the interior of the compact manifold `M₀` that is left when every
end of `M` is cut off along a torus. The `i`-th end is the image of a horoball of `H³`, which in the
coordinate `g i` consists of the points of height more than one, and any two translates of these
horoballs under the group of `M` are equal or disjoint. All ends are cut off at the height `r > 1`.
The homeomorphism is the identity outside the ends. In an end it moves the points of height `t`, for
`1 < t < r`, along the geodesics that run into the cusp to the height `(r - 1) / (r - t)`, which
tends to infinity at the boundary of `M₀`.

See more: thurston-gt3m-notes p.116
See more: thurston-gt3m-notes p.114
Convention: the homeomorphism depends on the horoballs and on the height `r`, and the source does not write it down. -/
def interiorHomeomorph {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
    {B : S.CuspBasis k} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {r : ℝ} (hr : 1 < r)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr))
    (hd : ∀ γ ∈ S.Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨
      Disjoint (γ '' horoball (g i)) (horoball (g j))) :
    interior (S.truncation hg) ≃ₜ X where
  toFun x := S.homeomorph.symm
    (CuspPush.quotientPush hd (CuspPush.one_lt_stretch (CuspPush.heights hr)) (S.homeomorph x))
  invFun y := ⟨S.homeomorph.symm
      (CuspPush.quotientPush hd (CuspPush.one_lt_shrink (CuspPush.heights hr)) (S.homeomorph y)),
    (CuspPush.mem_interior_truncation_iff hr hg hd).2
      ((S.homeomorph.apply_symm_apply _).symm ▸ CuspPush.quotientPush_shrink_mem hd _ _)⟩
  left_inv x := Subtype.ext <| S.homeomorph.symm_apply_eq.2 <|
    (congrArg _ (S.homeomorph.apply_symm_apply _)).trans <|
      CuspPush.quotientPush_shrink_stretch hd _ <|
        (CuspPush.mem_interior_truncation_iff hr hg hd).1 x.2
  right_inv _ := S.homeomorph.symm_apply_eq.2 <|
    (congrArg _ (S.homeomorph.apply_symm_apply _)).trans <|
      CuspPush.quotientPush_stretch_shrink hd _ _
  continuous_toFun := S.homeomorph.symm.continuous.comp <|
    (CuspPush.continuousOn_quotientPush_stretch hd _).comp_continuous
      (S.homeomorph.continuous.comp continuous_subtype_val)
      fun x => (CuspPush.mem_interior_truncation_iff hr hg hd).1 x.2
  continuous_invFun := (S.homeomorph.symm.continuous.comp
    ((CuspPush.continuous_quotientPush_shrink hd _).comp S.homeomorph.continuous)).subtype_mk _

end Published2.Cusp
