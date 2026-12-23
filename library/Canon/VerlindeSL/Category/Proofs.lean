import Canon.VerlindeSL.Category.Statements
import Canon.Lemmas.VerlindeSL.Categorification

/-!
# The Kazhdan–Wenzl theorem for the Verlinde ring of `SL_n`: proof

`VerlindeSL.kazhdan_wenzl_verlinde_proved`: a fusion category over `ℂ` that categorifies the
based Grothendieck ring of the Verlinde category of `SL_n` at a root of unity `q`, with `q ^ 2`
of order at least `n`, is tensor equivalent to the Verlinde category of a root of unity `q'`
with the same based ring, with its associativity constraint twisted by a 3-cocycle on `ℤ/n`.
-/

universe v u

namespace VerlindeSL

open CategoryTheory TensorCat

/-- **Kazhdan–Wenzl theorem for the Verlinde ring of `SL_n`.** Let `n ≥ 2` and let `q` be a root
of unity such that the order of `q ^ 2` is at least `n`. Every fusion category over `ℂ` that
categorifies the Grothendieck ring of the Verlinde category `Ver q n`, based by the classes of
its simple objects, is tensor equivalent to the twist by a normalized 3-cocycle on `ℤ/n` of the
Verlinde category of a root of unity `q'` with `q' ^ 2` of order at least `n` and with the same
based Grothendieck ring.

Route: the source quotes the theorem from Kazhdan and Wenzl without proof; the proof,
`VerlindeSL.exists_isTensorEquivalent_twist_of_isCategorification`, follows Kazhdan and Wenzl's plan
(Hecke algebras acting on the tensor powers of the object of the vector representation, the
embedding of the unit object into the `n`-th power, a twist by a 3-cocycle), with the departures
listed at the end. The results on which that plan rests are proved in the library. The Verlinde
category is a semisimple tensor category (`VerlindeSL.Ver.isTensor`, `VerlindeSL.Ver.isSemisimple`).
For `q ^ 2` of order `l > n` its vector object has a Pieri system on the Young diagrams of the
alcove of level `l - n`, of cyclic type `n`, and for `l ≥ n + 2` the Hecke algebras with parameter
`q ^ 2` map onto the endomorphism algebras of its tensor powers:
`VerlindeSL.Ver.exists_alcovePieri`. Its summands are cut out of the words in the vector comodule of
`O_q(SL_n)` by the products of Lagrange polynomials in the Jucys–Murphy elements along the paths of
alcove diagrams, which act by orthogonal idempotents (`VerlindeSL.alcoveIdem_comp_self`,
`VerlindeSL.alcoveIdem_comp_of_ne`), the one of the column with two cells being the antisymmetrizer
(`VerlindeSL.alcoveIdem_col_two`). The last generator exchanges the idempotents of two paths that
differ in their last but one diagram, with a nonzero factor (`VerlindeSL.exists_alcoveIdem_swap`),
so that two paths to one diagram give isomorphic summands (`VerlindeSL.exists_alcoveIdem_iso`). The
idempotents have rank one for the quantum trace (`VerlindeSL.isRankOne_alcoveIdem`), by descent from
the rectangles with `n` rows, whose summands are powers of the determinant
(`VerlindeSL.exists_unit_retract_alcoveIdem_of_rect`). Between the idempotents of paths to different
diagrams there are only negligible maps (`VerlindeSL.isNegligible_alcoveIdem_comp_comp_of_forall`),
because the scalars by which the Jucys–Murphy elements act on the idempotents
(`VerlindeSL.heckeEnd_jmMul_comp_alcoveIdem`) determine the diagrams
(`KazhdanWenzl.Alc.eq_of_bisim`). What is left of a summand tensored with the vector comodule,
beyond the summands of the alcove, is negligible (`VerlindeSL.isNegligible_wallIdem`): an induction
along the wall of the alcove (`VerlindeSL.isNegligible_wallIdem_of_iso_of_rows_eq`) and the addition
of columns (`VerlindeSL.exists_isNegligible_wallIdem_of_rows_eq_of_row`) reduce this to the row with
`l - n + 1` cells (`VerlindeSL.isNegligible_wallIdem_of_row`), the quantum symmetric power, whose
endomorphisms are scalars (`VerlindeSL.exists_heckeEnd_comp_comp_eq_smul`) and whose quantum
dimension is zero (`VerlindeSL.quantumTraceB_heckeEnd_eq_zero_of_forall_T_mul`). The classes of the
idempotents in the quotient by the negligible maps then give the Pieri system and its Hecke maps
(`VerlindeSL.Ver.exists_alcovePieri_of_wordEnd`). The classification: if `l = n`, every simple
object of `Ver q n` and of the given category is the unit object and both are equivalent to the
category of vector spaces (`VerlindeSL.isTensorEquivalent_twist_of_level_zero`). If `l > n`, the
isomorphism of based rings carries the Pieri system to the given category, with an object `X` for
the vector object (`KazhdanWenzl.PieriSystem.IsCyclicType.exists_of_ringEquiv`). For `l ≥ n + 2` the
projection of `X ⊗ X` onto the summand of the column with two cells satisfies the relation of the
Hecke algebra on three strands with a scalar `τ ≠ 0`, and every `t` with `τ (1 + t) ^ 2 = t` is a
primitive `l`-th root of unity (`KazhdanWenzl.PieriSystem.exists_braidRel_of_alcove`); with `q' ^ 2
= t`, the Hecke algebras with parameter `t` map onto the endomorphism algebras of the tensor powers
of `X` with the same kernels as for the vector object of `Ver q' n`, and one element of the Hecke
algebra on `n` strands goes on both sides to the idempotent of a retraction of the `n`-th power onto
the unit object (`KazhdanWenzl.PieriSystem.exists_heckeHom_of_alcove`). For `l = n + 1` the tensor
powers are simple or zero, the Hecke algebras act by `T_i ↦ -1` and `q' = q`
(`KazhdanWenzl.PieriSystem.exists_heckeHom_of_alcove_level_one`). Such Hecke maps give a tensor
equivalence of the given category with the twist of `Ver q' n` by the carry cocycle of an `n`-th
root of unity (`KazhdanWenzl.exists_isTensorEquivalent_carryTwist_of_hecke`; the vector object has
the degree of the generator by `VerlindeSL.grading_component_vector`), and the equivalence
identifies the based Grothendieck rings (`VerlindeSL.conclusion_of_isTensorEquivalent`). Departures:
the Verlinde category is built from the comodules over `O_q(SL_n)` (summands of the tensor powers of
the vector comodule, modulo negligible maps), and its semisimplicity, Pieri rule and Hecke maps are
proved here from the path idempotents and the quantum trace, where Kazhdan and Wenzl quote the
representation theory of quantum groups and of Hecke algebras at roots of unity; on the side of the
given category only the Pieri rule for the vector object is used, and the scalar `τ` with the order
of `t` comes from a recursion with partial traces for the projections onto the objects of the
columns and of the rows (`KazhdanWenzl.PieriSystem.exists_tower_of_chains`), which stops for the
columns at `n` and for the rows at `l - n` (`KazhdanWenzl.Tower.Chain.isPrimitiveRoot_of_stop`); the
Hecke parameter is `t = q ^ 2`; the levels `l - n = 0` and `l - n = 1`, where the Hecke relation
carries no information, are treated separately; and of the cohomology of `ℤ/n` only the carry
cocycles `groupCohomology.carryCocycle₃` of the `n`-th roots of unity are used, as representatives,
with no computation of `H³`. -/
theorem kazhdan_wenzl_verlinde_proved (n : ℕ) [NeZero n] (hn : 2 ≤ n) (q : ℂˣ)
    (hq : IsOfFinOrder q) (hℓ : n ≤ orderOf (q ^ 2)) (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C]
    (i : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing C)
    (hi : IsCategorification ℂ C (GrothendieckRing.simpleClasses (Ver q n).1) i) :
    ∃ q' : ℂˣ, IsOfFinOrder q' ∧ n ≤ orderOf (q' ^ 2) ∧
      (∃ e : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing (Ver q' n).1,
        IsBasedRingIso (GrothendieckRing.simpleClasses (Ver q n).1)
          (GrothendieckRing.simpleClasses (Ver q' n).1) e) ∧
      ∃ (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
        (hω : groupCohomology.IsNormalizedMulCocycle₃ ω),
        IsTensorEquivalent ℂ C ((grading q' n).Twist ω hω.1).1 :=
  exists_isTensorEquivalent_twist_of_isCategorification n hn q hq hℓ C i hi

end VerlindeSL
