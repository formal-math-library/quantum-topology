/-
The maps of the surgery mapping cone for the hat version of Heegaard Floer homology.
-/
import Canon.Lemmas.Links3.KnotFloer.HatRestriction
import Canon.Published3.KnotFloer.HatComplex
import Mathlib.Algebra.DirectSum.Module

/-!
# The hat version of the surgery mapping cone

Let `C` be the full knot complex `CFK^∞` of a knot in the three-sphere.  The elements of the
quotient complexes `A⁺ₛ` and `B⁺` that the variable `U` kills are the complexes `Âₛ` and `B̂`, and
the maps `vₛ` and `hₛ` restrict to maps `v̂ₛ` and `ĥₛ` between them.  They make the mapping cone
whose homology is the group `ĤF` of a surgery on the knot.

## Main definitions

* `Published3.KnotFloer.hatVerticalMap C s`, `Published3.KnotFloer.hatHorizontalMap C s e`: the
  chain maps `v̂ₛ` and `ĥₛ`.
* `Published3.KnotFloer.hatConeMap C e i p q`: the map `D̂` of the mapping cone.
-/

noncomputable section

namespace Published3.KnotFloer

open _root_.KnotFloer FloerAnalysis

variable {G : Type*}

/-- The chain map `v̂ₛ : Âₛ → B̂`, the restriction of `vₛ : A⁺ₛ → B⁺` to the elements that `U`
kills.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.26 -/
def hatVerticalMap (C : KnotComplex G) (s : ℤ) :
    {f : (hatAComplex C s).Chain →ₗ[ZMod 2] (hatBComplex C).Chain //
      IsGradedChainMap (hatAComplex C s) (hatBComplex C) 0 f} :=
  ⟨hatRestriction _ _ (verticalMap C s).1,
    isGradedChainMap_hatRestriction (isUpperSet_aRegion s) (isHatRegion_hookRegion s)
      isUpperSet_bRegion isHatRegion_column (verticalMap C s).2⟩

/-- The chain map `ĥₛ : Âₛ → B̂`, the restriction of `hₛ : A⁺ₛ → B⁺` to the elements that `U`
kills.  The map `hₛ` is the projection onto `C{j ≥ s}`, followed by multiplication by `U ^ s`, which
identifies this complex with `C{j ≥ 0}`, and by the chain homotopy equivalence `e` from `C{j ≥ 0}`
to `C{i ≥ 0}`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.26
Convention: the equivalence `e`, which the source does not give explicitly, is an argument, as it is for `hₛ` in `KnotFloer.horizontalMap`. -/
def hatHorizontalMap (C : KnotComplex G) (s : ℤ) (e : FlipEquivalence C) :
    {f : (hatAComplex C s).Chain →ₗ[ZMod 2] (hatBComplex C).Chain //
      IsGradedChainMap (hatAComplex C s) (hatBComplex C) (-(2 * s)) f} :=
  ⟨hatRestriction _ _ (e.1 ∘ₗ projection (infinityShift G s) (aComplex C s).basis _),
    isGradedChainMap_hatRestriction (isUpperSet_aRegion s) (isHatRegion_hookRegion s)
      isUpperSet_bRegion isHatRegion_column
      (add_zero (-(2 * s)) ▸ e.2.1.comp (isGradedChainMap_projection_shift C s))⟩

/-- For a canonical equivalence `e` the map `ĥₛ` is the restriction of `KnotFloer.horizontalMap`. -/
theorem hatHorizontalMap_eq {C : KnotComplex G} {e : FlipEquivalence C}
    (he : FurtherNotions.KnotFloer.IsCanonicalFlip C e.1) (s : ℤ) :
    (hatHorizontalMap C s e).1 = hatRestriction _ _ (horizontalMap C s e).1 := by
  rw [horizontalMap]
  rfl

open DirectSum in
/-- The chain map `D̂` of the hat version of the mapping cone for the surgery with the coefficient
`p / q` and the structure `i`.  It goes from the direct sum of the complexes `Âₛ` with the label `n`
and `s = ⌊(i + p n) / q⌋` to that of the copies of `B̂` with the label `n`, for the integers `n`: it
sends `a` with the label `n` to `v̂ₛ a` with the label `n` plus `ĥₛ a` with the label `n + 1`.  For
an integral coefficient `p` the complexes `Âₛ` are those with `s = i + p n`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.41
See more: ozsvath-szabo-knot-floer-integer-surgeries p.26
Convention: over the field with two elements; meant for `q > 0`, and `q = 1` gives the map of the second source. -/
def hatConeMap (C : KnotComplex G) (e : FlipEquivalence C) (i p q : ℤ) :
    (⨁ n : ℤ, (hatAComplex C ((i + p * n) / q)).Chain) →ₗ[ZMod 2]
      ⨁ _n : ℤ, (hatBComplex C).Chain :=
  DirectSum.toModule _ _ _ fun n =>
    DirectSum.lof _ _ _ n ∘ₗ (hatVerticalMap C ((i + p * n) / q)).1 +
      DirectSum.lof _ _ _ (n + 1) ∘ₗ (hatHorizontalMap C ((i + p * n) / q) e).1

end Published3.KnotFloer
