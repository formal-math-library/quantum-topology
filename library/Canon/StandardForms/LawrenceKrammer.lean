import Canon.Braid.Homological.PairConfig
import Canon.Topology.Knot.Braid.LawrenceKrammer.Fork

/-!
# Pairs of points in a punctured disc: arcs and winding numbers

Two moving points of a punctured disc that never meet give an arc in the configuration space of
unordered pairs of points; loops of this kind are used to describe the homomorphism that defines
the Lawrence–Krammer covering.

## Main definitions

* `StandardForms.LawrenceKrammer.pairArc P α β`: the arc `{α, β}`.
* `StandardForms.LawrenceKrammer.windingHom P`: the homomorphism `φ` on loops of pairs.
-/

namespace StandardForms.LawrenceKrammer

open Braid

/-- The arc `{α, β}` of the configuration space, for two paths `α` and `β` of points of the closed
unit disc that avoid the punctures and are never at the same point: at the time `s` it is the
unordered pair of `α s` and `β s`.

See more: bigelow-braid-groups-linear p.2
Convention: the paths may end anywhere, so loops in which the two points return or change places are both covered; the disc is that of `Braid.PairConfig`. -/
noncomputable def pairArc (P : Finset (Metric.ball (0 : ℂ) 1))
    (α β : C(unitInterval, Metric.closedBall (0 : ℂ) 1))
    (hα : ∀ s, ∀ p ∈ P, (α s : ℂ) ≠ (p : ℂ)) (hβ : ∀ s, ∀ p ∈ P, (β s : ℂ) ≠ (p : ℂ))
    (h : ∀ s, α s ≠ β s) : C(unitInterval, PairConfig P) where
  toFun s := PairConfig.mk P (α s) (β s)
    (fun ⟨p, hp, e⟩ => hα s p hp e.symm) (fun ⟨p, hp, e⟩ => hβ s p hp e.symm) (h s)
  continuous_toFun :=
    continuous_quot_mk.comp ((α.continuous.prodMk β.continuous).subtype_mk fun _ =>
      PairConfig.mem_orderedConfig P (fun ⟨p, hp, e⟩ => hα _ p hp e.symm)
        (fun ⟨p, hp, e⟩ => hβ _ p hp e.symm) (h _))

/-- The marked points as a finite set of complex numbers. -/
noncomputable def markValues (P : Finset (Metric.ball (0 : ℂ) 1)) : Finset ℂ :=
  P.map ⟨Subtype.val, Subtype.val_injective⟩

/-- A point of the closed disc that is no marked point lies in the disc without `markValues P`. -/
theorem mem_diff_markValues (P : Finset (Metric.ball (0 : ℂ) 1))
    {z : Metric.closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∉ punctures P) :
    (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ (markValues P : Set ℂ) :=
  ⟨z.2, by simpa [markValues, punctures] using hz⟩

/-- The pairs of distinct unmarked points of the unit disc, read in `UnorderedConfigTwo` of the
disc without the marked points. -/
noncomputable def toUnorderedConfig (P : Finset (Metric.ball (0 : ℂ) 1)) :
    C(PairConfig P,
      UnorderedConfigTwo ↥(Metric.closedBall (0 : ℂ) 1 \ (markValues P : Set ℂ))) where
  toFun := Quotient.lift
    (fun w : orderedConfig P => UnorderedConfigTwo.mk
      ⟨w.1.1, mem_diff_markValues P w.2.1⟩ ⟨w.1.2, mem_diff_markValues P w.2.2.1⟩
      fun e => w.2.2.2 (Subtype.ext (congrArg (fun z : ↥(Metric.closedBall (0 : ℂ) 1 \
        (markValues P : Set ℂ)) => (z : ℂ)) e)))
    (by
      rintro a b (hab | hab)
      · obtain rfl : a = b := Subtype.ext hab
        rfl
      · refine Quot.sound (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · exact congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ))
            (congrArg Prod.snd hab).symm
        · exact congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ))
            (congrArg Prod.fst hab).symm)
  continuous_toFun := by
    refine Continuous.quotient_lift (continuous_quot_mk.comp ?_) _
    fun_prop

/-- The homomorphism `φ` from the fundamental group of the space of pairs, at its base pair, to
the free abelian group on `q` and `t`.  The class of a loop goes to `q ^ a * t ^ b`, written
`Multiplicative.ofAdd (a, b)`: here `a` is the number of turns that the two points make together
about all the marked points, that is the winding number about `0` of
`{x, y} ↦ ∏ p, (x - p) * (y - p)` along the loop, and `b` is twice the number of turns that they
make about each other, that is the winding number of `{x, y} ↦ (x - y) ^ 2`.  It is
`BraidGroup.windingHom` for the closed unit disc.

See more: bigelow-braid-groups-linear p.2
Convention: counterclockwise turns count positively and `q = (1, 0)`, `t = (0, 1)`; the base pair is `Braid.PairConfig.base P`; for P = ∅, outside the source, a is 0. -/
noncomputable def windingHom (P : Finset (Metric.ball (0 : ℂ) 1)) :
    FundamentalGroup (PairConfig P) (PairConfig.base P) →* Multiplicative (ℤ × ℤ) :=
  (BraidGroup.windingHom (markValues P) (toUnorderedConfig P (PairConfig.base P))).comp
    (FundamentalGroup.map (toUnorderedConfig P) (PairConfig.base P))

end StandardForms.LawrenceKrammer
