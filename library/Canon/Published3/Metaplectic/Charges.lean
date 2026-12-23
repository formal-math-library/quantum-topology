/-
Charges of the simple objects of SO(N)₂, and fusion with the boson.
-/
import Canon.Metaplectic.FusionRules
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Charges of simple objects of `SO(N)₂`

Let `N > 1` be odd.  The simple object `Z` of `SO(N)₂` is a boson.  Tensoring with it permutes the
simple objects, and after its condensation the objects `1`, `Z` and `Y_i` become sums of invertible
objects.  These form the cyclic group `ℤ/N`, and `Y_i` is the sum of `i` and `-i`.

## Main definitions

* `Published3.Metaplectic.fuseBoson`: the permutation of the simple objects by fusion with `Z`.
* `Published3.Metaplectic.chargeLabel hN a`: the simple object of charge `a`.
-/

namespace Published3.Metaplectic

open _root_.Metaplectic

variable {N : ℕ}

/-- **Fusion with the boson** `Z` permutes the simple objects of `SO(N)₂`: it interchanges `1` and
`Z`, interchanges the two objects `X`, and fixes every `Y_i`.

See more: ardonne-cheng-rowell-wang-metaplectic p.3 -/
def fuseBoson (N : ℕ) {hN : Odd N} : Equiv.Perm (Label N hN) :=
  Function.Involutive.toPerm
    (fun
      | .one => .Z
      | .Z => .one
      | .Y i hi => .Y i hi
      | .X a => .X (1 - a))
    fun
      | .one => rfl
      | .Z => rfl
      | .Y _ _ => rfl
      | .X a => congrArg Label.X (sub_sub_cancel 1 a)

/-- The **simple object of charge** `a`, an element of `ℤ/N`: it is `Y_i` when `a` is `i` or `-i`
for an index `i` from `1` to `(N - 1) / 2`.

See more: bbcw-symmetry-fractionalization-defects p.137
See more: ardonne-cheng-rowell-wang-metaplectic p.4
Convention: the cyclic group of the source is identified with `ℤ/N` such that `Y₁` has the charges `1` and `-1`; the charge `0`, which belongs to `1` and to `Z`, stands for the unit `1`. -/
def chargeLabel (hN : Odd N) (a : ZMod N) : Label N hN :=
  if h : a = 0 then .one
  else .Y a.valMinAbs.natAbs ⟨Int.natAbs_pos.2 (mt (ZMod.valMinAbs_eq_zero a).1 h), by
    have := hN.pos
    have : NeZero N := ⟨this.ne'⟩
    obtain ⟨k, rfl⟩ := hN
    have := ZMod.natAbs_valMinAbs_le a
    omega⟩

end Published3.Metaplectic
