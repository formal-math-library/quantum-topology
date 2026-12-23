/-
The half-translation structure with the two foliations exchanged.
-/
import Canon.Published2.HalfTranslation.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Quarter turn of a half-translation structure

The quadratic differential `- q` has the natural coordinates of `q` multiplied by `i`.  Its flat
metric is the same, and its horizontal foliation is the vertical one of `q`.

## Main definitions

* `Published2.HalfTranslation.FlatStructure.rotate F`: the half-translation structure `F` with its
  natural charts turned by a right angle.
-/

open Complex Set

namespace Published2.HalfTranslation

/-- The half-translation structure `F` with every natural chart turned by a right angle.  If `F`
belongs to the quadratic differential `q`, this one belongs to `- q`: the cone points are the same,
and the horizontal and the vertical foliation are exchanged.

See more: standard textbooks -/
noncomputable def FlatStructure.rotate {X : Type*} [TopologicalSpace X] (F : FlatStructure X) :
    FlatStructure X where
  t2Space := F.t2Space
  singular := F.singular
  charts := (fun e => e.transHomeomorph (Homeomorph.mulLeft₀ I I_ne_zero)) '' F.charts
  eventually_notMem_singular := F.eventually_notMem_singular
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
    exact ⟨_, mem_image_of_mem _ he, hxe⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    obtain ⟨σ, c, h⟩ := F.compatible e he e' he' x hx
    refine ⟨σ, I * c, h.mono fun w hw => ?_⟩
    show I * e' w = _ * (I * e w) + I * c
    rw [hw]
    ring
  prongs q hq := by
    obtain ⟨p, hp, h, hs, h0, hev⟩ := F.prongs q hq
    refine ⟨p, hp, h.transHomeomorph (Homeomorph.mulLeft₀ (exp (Real.pi * I / p)) (exp_ne_zero _)),
      hs, ?_, ?_⟩
    · show _ * h q = 0
      rw [h0, mul_zero]
    · rintro _ ⟨e, he, rfl⟩ x hx hxh
      obtain ⟨a, ha⟩ := hev e he x hx hxh
      refine ⟨I * a, ha.mono fun w hw => ?_⟩
      show (I * e w - I * a) ^ 2 = (exp (Real.pi * I / p) * h w) ^ p
      rw [mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (show p ≠ 0 by omega)),
        exp_pi_mul_I, ← mul_sub, mul_pow, I_sq, hw, id]

end Published2.HalfTranslation
