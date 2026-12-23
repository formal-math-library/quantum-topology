import Canon.Other.Proofs.Lemmas.Skein.StripModel.Band
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Straight arcs across the model triangle

At a fixed place `y ≠ 0` the segment from the level `0` to the level `1`, rising in height from
`1 / 3` to `2 / 3` with upright vectors, is a vertical arc of the model triangle from the bottom to
one of the two sides on the top.

## Main definitions

* `Canon.Skein.StripModel.straightArc`: this arc with given signs.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StripModel

open Bigon (Spot dom uniqueDiffOn_dom)

/-- The segment at the place `y` across the strip. -/
def straightBand (y : ℝ) : Fin 0 ⊕ Fin 1 → ℝ → Spot × Spot := fun _ t =>
  ((t, y, 1 / 3 + t / 3), (0, 0, 1))

lemma hasDerivAt_straightBand (y : ℝ) (k : Fin 0 ⊕ Fin 1) (t : ℝ) :
    HasDerivAt (fun u => (straightBand y k u).1) (((1 : ℝ), (0 : ℝ), (1 / 3 : ℝ)) : Spot) t :=
  HasDerivAt.prodMk (hasDerivAt_id t) (HasDerivAt.prodMk (hasDerivAt_const t _)
    (((hasDerivAt_id t).div_const 3).const_add (1 / 3 : ℝ)))

variable {y : ℝ}

/-- The segment is a band. -/
lemma isBand_straightBand (hy : y ≠ 0) : IsBand false (straightBand y) where
  smooth _ := by
    unfold straightBand
    exact ((contDiff_id.prodMk (contDiff_const.prodMk
      (contDiff_const.add (contDiff_id.div_const 3)))).prodMk contDiff_const).contDiffOn
  periodic i := i.elim0
  mem k t ht := by
    rcases k with i | i
    · exact i.elim0
    exact ⟨ht, fun _ => hy, by simp⟩
  height k t ht := by
    rcases k with i | i
    · exact i.elim0
    show 1 / 3 + t / 3 ∈ _
    constructor <;> linarith [ht.1, ht.2]
  loop_interior i := i.elim0
  arc_interior _ _ ht := ht
  ends _ e := by cases e <;> simp [straightBand, endTime]
  injective k l s _ t _ h :=
    ⟨by rcases k with i | i <;> rcases l with j | j <;>
        first | exact i.elim0 | exact j.elim0 | exact congrArg _ (Subsingleton.elim _ _),
      .inl (congrArg Prod.fst h)⟩
  independent k t ht := by
    rw [(hasDerivAt_straightBand y k t).hasDerivWithinAt.derivWithin (uniqueDiffOn_dom k t ht)]
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    simp [straightBand, Prod.smul_mk] at h
    exact ⟨h.1, by linarith [h.2]⟩
  transverse i e := by
    rw [(hasDerivAt_straightBand y (.inr i) _).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one _ (endTime_mem e))]
    norm_num
  vertical _ _ := ⟨1, one_pos, rfl⟩
  ends_ne p q hpq _ h := by
    have hp : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext (Subsingleton.elim _ _) h2)
    simp only [straightBand] at h
    cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp [hp2, hq2, endTime] at h hp ⊢

/-- The straight arc at the place `y` with the sign `ν` at the bottom and `μ` at the top. -/
def straightArc (hy : y ≠ 0) (ν μ : ℤˣ) : StatedTangle (surface false).punctured :=
  ⟨(isBand_straightBand hy).tangle, fun p => cond p.2 μ ν⟩

/-- A straight arc is vertical. -/
lemma isVerticalArc_straightArc (hy : y ≠ 0) (ν μ : ℤˣ) :
    (straightArc hy ν μ).IsVerticalArc := by
  refine ⟨rfl, rfl, fun i => ⟨fun s hs t ht h => ?_, fun t ht => ⟨1, one_pos, ?_⟩⟩⟩
  · have e := congrArg (fun z => (coordAt false (z, (0 : ℝ))).1) h
    change (coordAt false (pointAt false (straightBand y (.inr i) s).1)).1 =
      (coordAt false (pointAt false (straightBand y (.inr i) t).1)).1 at e
    rwa [coordAt_pointAt ((isBand_straightBand hy).mem (.inr i) s hs),
      coordAt_pointAt ((isBand_straightBand hy).mem (.inr i) t ht)] at e
  · exact pointDeriv_vertical ((isBand_straightBand hy).mem (.inr i) t ht) 1

/-- The ends of a straight arc in coordinates. -/
lemma coordAt_endPoint_straightArc (hy : y ≠ 0) (ν μ : ℤˣ) (p : (straightArc hy ν μ).End) :
    coordAt false ((straightArc hy ν μ).endPoint p).proj =
      (endTime p.2, y, 1 / 3 + endTime p.2 / 3) :=
  coordAt_pointAt ((isBand_straightBand hy).mem (.inr p.1) _ (endTime_mem p.2))

end Canon.Skein.StripModel

end
