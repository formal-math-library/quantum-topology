import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Topology.Path

open unitInterval

/-!
# Geometric braids

A braid on `n` strands is a motion of `n` points of the plane `ℝ × ℝ` that begins and ends on
the points `(j, 0)`. The strand parameter `t` plays the part of height: `t = 0` is the end at the
fixed points `pᵢ` and `t = 1` the end at their projections `qᵢ`.
-/

namespace GeometricBraid

/-- The `j`-th fixed end point `(j, 0)` of a braid, counted from `0`.

Convention: the standard points `(k, 0)` of the plane, with `k` counted from `0` instead of `1`; sources that put the points in a box of unit width differ by an increasing change of the coordinate `x`, which moves no crossing.

See more: paris-braid-groups-artin p.4
See more: rolfsen-tutorial-braid-groups p.3 -/
def basePoint {n : ℕ} (j : Fin n) : ℝ × ℝ := ((j : ℝ), 0)

end GeometricBraid

/-- A braid on `n` strands: a permutation `perm` and an `n`-tuple of paths in the plane, the path
`strand j` running from the `j`-th fixed point to the `perm j`-th one, such that at each time the
`n` paths are at distinct points. Drawn against the time as height, the strands are graphs over
the height axis. A representative: equivalence of braids is not part of this notion.

Convention: the standard motion of `n` distinct points of the plane (Artin): continuous paths, counted from `0`, `n = 0` allowed; equivalent to smooth tangles in a box with no horizontal tangent, as every tuple deforms through braids to a polynomial one and the plane is diffeomorphic to the box's open section.

See more: paris-braid-groups-artin p.4
See more: rolfsen-tutorial-braid-groups p.3 -/
structure GeometricBraid (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  strand : (j : Fin n) → Path (GeometricBraid.basePoint j) (GeometricBraid.basePoint (perm j))
  injective : ∀ t : I, Function.Injective fun j => strand j t

namespace GeometricBraid

variable {n : ℕ}

/-- Constant strands at distinct fixed points never meet. -/
lemma injective_refl_apply (t : I) :
    Function.Injective fun j : Fin n => Path.refl (basePoint j) t := fun j k h => by
  have h' : ((j : ℕ) : ℝ) = (k : ℕ) := congrArg Prod.fst h
  exact Fin.ext (by exact_mod_cast h')

/-- The trivial braid, every strand of which runs straight: the unit of stacking up to
isotopy.

See more: paris-braid-groups-artin p.4 -/
def refl (n : ℕ) : GeometricBraid n where
  perm := Equiv.refl _
  strand j := Path.refl (basePoint j)
  injective := injective_refl_apply

/-- Stacked strands never meet. -/
lemma injective_trans_apply (β γ : GeometricBraid n) (t : I) :
    Function.Injective fun j => (β.strand j).trans (γ.strand (β.perm j)) t := fun j k h => by
  have hj := Path.trans_apply (β.strand j) (γ.strand (β.perm j)) t
  have hk := Path.trans_apply (β.strand k) (γ.strand (β.perm k)) t
  have e := hj.symm.trans (h.trans hk)
  split_ifs at e
  · exact β.injective _ e
  · exact β.perm.injective (γ.injective _ e)

/-- Stacking: `β` first, in the parameter, followed by `γ`. -/
noncomputable def trans (β γ : GeometricBraid n) : GeometricBraid n where
  perm := β.perm.trans γ.perm
  strand j := (β.strand j).trans (γ.strand (β.perm j))
  injective := injective_trans_apply β γ

/-- The horizontal displacement of strand `j` in the elementary braid exchanging the strands
`i` and `i + 1`: `1` for `j = i`, `-1` for `j = i + 1`, and `0` for the straight strands.

See more: standard textbooks -/
def generatorShift (i j : ℕ) : ℝ := (if j = i then 1 else 0) - if j = i + 1 then 1 else 0

/-- Strand `j` of the elementary braid on the strands `i`, `i + 1`. Strand `i` moves right and
strand `i + 1` left, on opposite sides of the line `y = 0`, strand `i` on the side `y < 0` iff
`positive`; the other strands are straight.

Convention: the viewer is on the side `y < 0`, so the strand that bulges to `y < 0` is the over strand: for `positive` this is the strand `i` and the strand of the source's `σ_{i+1}`; for `false`, of its inverse; indices are counted from `0`.

See more: standard textbooks -/
def generatorStrand (i : Fin (n - 1)) (positive : Bool) (j : Fin n) :
    Path (basePoint j) (basePoint (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ j)) where
  toFun t := ((j : ℝ) + t * generatorShift i j,
    (if positive then -1 else 1) * ((t : ℝ) * (1 - t)) * generatorShift i j)
  continuous_toFun := by fun_prop
  source' := by
    simp only [Set.Icc.coe_zero, zero_mul, add_zero, sub_zero, mul_one, mul_zero, basePoint]
  target' := by
    simp only [Set.Icc.coe_one, one_mul, sub_self, mul_zero, zero_mul, basePoint, Prod.mk.injEq,
      and_true]
    by_cases ha : j = ⟨i, by omega⟩
    · subst ha
      simp only [generatorShift, ↓reduceIte, Nat.left_eq_add, one_ne_zero, sub_zero,
        Equiv.swap_apply_left, Nat.cast_add, Nat.cast_one]
    · by_cases hb : j = ⟨i + 1, by omega⟩
      · subst hb
        simp only [Nat.cast_add, Nat.cast_one, generatorShift, Nat.add_eq_left, one_ne_zero,
          ↓reduceIte, zero_sub, add_neg_cancel_right,
          Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
        have ha' : (j : ℕ) ≠ i := fun h => ha (Fin.ext h)
        have hb' : (j : ℕ) ≠ i + 1 := fun h => hb (Fin.ext h)
        simp only [generatorShift, ha', ↓reduceIte, hb', sub_self, add_zero]

@[simp] lemma generatorStrand_apply (i : Fin (n - 1)) (positive : Bool) (j : Fin n) (t : I) :
    generatorStrand i positive j t = ((j : ℝ) + t * generatorShift i j,
      (if positive then -1 else 1) * ((t : ℝ) * (1 - t)) * generatorShift i j) := rfl

/-- The strands of an elementary braid never meet. -/
lemma injective_generatorStrand_apply (i : Fin (n - 1)) (positive : Bool) (t : I) :
    Function.Injective fun j => generatorStrand i positive j t := fun j k h => by
  rcases eq_or_ne t 0 with rfl | h0
  · have h' := congrArg Prod.fst h
    simp only [generatorStrand_apply, Set.Icc.coe_zero, zero_mul, add_zero] at h'
    exact Fin.ext (by exact_mod_cast h')
  rcases eq_or_ne t 1 with rfl | h1
  · have h' : basePoint _ = basePoint _ :=
      ((generatorStrand i positive j).target.symm.trans h).trans
        (generatorStrand i positive k).target
    exact (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩).injective
      (Fin.ext (by simpa only [basePoint, Nat.cast_inj] using congrArg Prod.fst h'))
  have ht : (if positive then (-1 : ℝ) else 1) * ((t : ℝ) * (1 - t)) ≠ 0 := by
    refine mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero (fun e => h0 (Subtype.ext e)) ?_)
    exact sub_ne_zero.2 fun e => h1 (Subtype.ext e.symm)
  simp only [generatorStrand_apply, Prod.mk.injEq] at h
  have hc := mul_left_cancel₀ ht h.2
  rw [hc] at h
  exact Fin.ext (by exact_mod_cast add_right_cancel h.1)

/-- The elementary braid in which the strands `i` and `i + 1` cross once, indices counted from
`0`, so that this is the source's `σ_{i+1}` for `positive = true` and its inverse for `false`.
Diagrams are drawn in the `x`-`t` plane and seen from the side `y < 0`: for `positive` the strand
`i` passes over the strand `i + 1`.

Convention: the viewer is on the side `y < 0`, so for `positive` the strand `i` passes over the strand `i + 1`, as in the source's `σ_{i+1}`, and `false` gives its inverse; indices are counted from `0`; a representative, not a class.

See more: standard textbooks -/
def generator (i : Fin (n - 1)) (positive : Bool) : GeometricBraid n where
  perm := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
  strand := generatorStrand i positive
  injective := injective_generatorStrand_apply i positive

/-- The braid of a word in the elementary braids and their inverses: the letters are stacked in
their order in the list, the first at the end `t = 0`, and the empty word gives the trivial
braid. The braid is a representative; it is not taken up to isotopy.

See more: standard textbooks
See more: paris-braid-groups-artin p.4 -/
noncomputable def ofWord : List (Fin (n - 1) × Bool) → GeometricBraid n
  | [] => refl n
  | l :: w => (generator l.1 l.2).trans (ofWord w)

def wordWrithe {m : ℕ} (w : List (Fin m × Bool)) : ℤ :=
  (w.map fun l => if l.2 then 1 else -1).sum

end GeometricBraid
