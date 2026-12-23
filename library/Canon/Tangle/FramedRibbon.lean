/-
The ribbon structure of the category of framed tangles of Etingof–Gelaki–Nikshych–Ostrik,
Tensor categories, Remark 8.10.3: its braiding by crossings, its duality by cups and caps, and
its twist, the straight ribbon with one full turn.

Main declarations: `TangleB.FT.braidedCategory`, `TangleB.FT.rigidCategory`, `TangleB.FT.twist`.
-/
import Canon.Tangle.FramedMonoidal
import Canon.TensorCat.Ribbon
import Canon.Lemmas.Tangle.Ribbon.FTTwist
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The braiding of the category of framed tangles. The braiding of two words `v` and `w` is
the class of the braid from `v ⊗ w` to `w ⊗ v` in which the strands of `v` pass over the strands
of `w`, from the left to the right. It is made of crossings of two strands in which the strand
from the bottom left is the over-strand (`FramedTangleB.crossing true`), one for each strand of
`v` and each strand of `w`. Its inverse is the braid in which the strands of `w` pass back under
the strands of `v`. That these braids are natural in both words and satisfy the hexagon
identities is proved.

See more: egno-tensor-categories p.214
See more: egno-tensor-categories p.233
See more: egno-tensor-categories p.233
Convention: the strands of the first word pass over those of the second, as in the source; the over-strand is the one in front for a viewer on the side of negative `y`, as for `TangleB.crossing`.
-/
noncomputable instance braidedCategory : BraidedCategory FT where
  braiding v w := ⟨braid true v w, braid false w v, braid_comp_braid_not _ v w,
    braid_comp_braid_not _ w v⟩
  braiding_naturality_right := braid_naturality_right _
  braiding_naturality_left := braid_naturality_left _
  hexagon_forward := braid_hexagon_forward _
  hexagon_reverse := braid_hexagon_reverse _

/-- The one-letter word of the opposite sign is a right dual of a one-letter word: the
coevaluation is the class of the cup and the evaluation is the class of the cap. -/
@[instance_reducible]
noncomputable def strandPairing (s : Bool) : ExactPairing (of [s]) (of [!s]) where
  coevaluation' := FramedHom.cup s
  evaluation' := FramedHom.cap s
  coevaluation_evaluation' := (pairing s).coevaluation_evaluation'
  evaluation_coevaluation' := (pairing s).evaluation_coevaluation'

/-- The right dual of a word: the letters are dualised one after the other, so the dual of a
word is the word of the opposite signs in the reverse order. -/
@[instance_reducible]
noncomputable def hasRightDual : (v : List Bool) → HasRightDual (of v)
  | [] => hasRightDualUnit
  | s :: v => @hasRightDualTensor FT _ _ (of [s]) (of v)
      (@HasRightDual.mk FT _ _ (of [s]) (of [!s]) (strandPairing s)) (hasRightDual v)

/-- The one-letter word of the opposite sign is also a left dual of a one-letter word: the
coevaluation is the class of the cup of the opposite sign and the evaluation is the class of the
cap of the opposite sign. -/
@[instance_reducible]
noncomputable def strandPairing' (s : Bool) : ExactPairing (of [!s]) (of [s]) where
  coevaluation' := FramedHom.cup' s
  evaluation' := FramedHom.cap' s
  coevaluation_evaluation' := (pairing' s).coevaluation_evaluation'
  evaluation_coevaluation' := (pairing' s).evaluation_coevaluation'

/-- The left dual of a word: the letters are dualised one after the other, so the dual of a
word is the word of the opposite signs in the reverse order. -/
@[instance_reducible]
noncomputable def hasLeftDual : (v : List Bool) → HasLeftDual (of v)
  | [] => hasLeftDualUnit
  | s :: v => @hasLeftDualTensor FT _ _ (of [s]) (of v)
      (@HasLeftDual.mk FT _ _ (of [s]) (of [!s]) (strandPairing' s)) (hasLeftDual v)

/-- The duality of the category of framed tangles. The dual of a one-letter word, on the right
and on the left, is the one-letter word of the opposite sign, and the coevaluations and the
evaluations are the classes of the cups and the caps: the right dual of `[s]` has the cup from
the empty word to `[s, !s]` and the cap from `[!s, s]` to the empty word, and the left dual has
the cup from the empty word to `[!s, s]` and the cap from `[s, !s]` to the empty word. The dual
of a word, on either side, is the word of the opposite signs in the reverse order, with the cups
and the caps of its letters nested. That cups and caps satisfy the zigzag identities is proved.

See more: egno-tensor-categories p.233
See more: egno-tensor-categories p.233
Convention: the source calls the category of framed tangles a ribbon category and does not spell out its duals; they are the usual ones: the dual of a word is the reversed word of opposite signs, and the cups and the caps are the coevaluations and the evaluations, on both sides.
-/
noncomputable instance rigidCategory : RigidCategory FT where
  rightDual := hasRightDual
  leftDual := hasLeftDual

/-- The twisted ribbons on the strands of the words (`TangleB.FT.twistHom`) as an automorphism
of the identity functor: its component at the word `v` is the twisted ribbon on `v`. That these
components are natural isomorphisms is proved. -/
noncomputable def twistIso : 𝟭 FT ≅ 𝟭 FT :=
  NatIso.ofComponents (fun v => @asIso _ _ _ _ (twistHom v) (isIso_twistHom v))
    (fun f => twistHom_naturality f)

/-- The twisted ribbons are balanced with the braiding of the category of framed tangles: they
satisfy the law `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` of a twist for all words `X`
and `Y`. -/
theorem isTwist_twistIso : TensorCat.IsTwist twistIso :=
  twistHom_append

/-- The twist of the category of framed tangles: the twist, for the braiding
`TangleB.FT.braidedCategory`, whose component at the one-letter word `[true]` is the class of the
straight ribbon with one full turn (`FramedTangleB.fullTwist`). Its component at `[false]` is the
dual of that class, and its component at a word `s :: v` is the double crossing of the first
strand with the others followed by the components at `[s]` and at `v` side by side
(`TangleB.FT.twistHom`). It is given as an element of the set of the automorphisms `θ` of the
identity functor that satisfy the balancing law `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`
for all words `X` and `Y` (`TangleB.FT.isTwist_twistIso`).

See more: egno-tensor-categories p.233
Convention: the source's double twist is two half twists, that is one full turn of the framing, right-handed as in `FramedTangleB.fullTwist`; this is the direction that is balanced with the braiding in which the strand from the bottom left crosses in front.
-/
noncomputable def twist : 𝟭 FT ≅ 𝟭 FT :=
  (⟨twistIso, isTwist_twistIso⟩ :
    {θ : 𝟭 FT ≅ 𝟭 FT // @TensorCat.IsTwist FT _ _ braidedCategory θ}).1

end FT

end TangleB
