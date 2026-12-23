import Canon.Lemmas.FurtherNotions.Proofs.FreeTangles.CompleteTargets
import Canon.StandardForms.AnySize.TangleOrigin.Statements

/-!
# The tangle hypothesis for pointed targets of any size: proof

The framed tangles are small, so the claim is decided on small parts of the target, which are lifts
of targets in the universe of the tangles.

## Main results

* `StandardForms.AnySize.isWeakEquivalence_evOrigin_proved`: the theorem.
-/

universe w

open HigherCat FurtherNotions.FreeTangles

namespace StandardForms.AnySize

/-- **The tangle hypothesis for targets of any size.**

Route: departs from both sources.  Neither speaks of the size of the target.  A target of any
universe is reduced to small ones by `FurtherNotions.FreeTangles.isWeakEquivalence_map_point`: a lifting
problem for evaluation at the origin lies in a small part of the target, that part lies in a small
one which is again complete with adjoints
(`TangleGeneral.Freeness.exists_small_retractsCountable`), and this one is the lift of a target in
the universe of the tangles (`TangleGeneral.Freeness.exists_isTangleTarget_iso_ulift`).

For a target in that universe the theorem is `TangleGeneral.Higher.evOriginEquivalence`, which also
proves `HigherTangle.isWeakEquivalence_evOrigin`; the docstring of that proof says what stands in
the place of each step of Lurie's.  Of what the sources cite nothing is used.  Lurie derives Theorem
4.4.7 from the cobordism hypothesis with singularities (Theorem 4.3.11), for functors to a higher
category of correspondences.  Ayala and Francis complete the tangles and then apply their Theorem
3.14, which rests on Conjecture 2.35, Lemma 3.3, the Yoneda lemma and Theorem 2.32.  Here the
tangles are not completed, and evaluation is shown to be an equivalence directly, by induction on
the dimension of the tangles. -/
theorem isWeakEquivalence_evOrigin_proved (n k : ℕ) (C : NUpleSimplicialSpace.{w} (k + n))
    (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) (x : C.Obj) :
    IsWeakEquivalence (liftedEvOrigin k n C x) :=
  isWeakEquivalence_map_point n k C hC hA x

end StandardForms.AnySize
