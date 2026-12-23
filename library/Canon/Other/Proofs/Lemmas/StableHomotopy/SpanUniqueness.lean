import Canon.Other.Proofs.Lemmas.StableHomotopy.ClassDifferenceNatural
import Canon.Other.Proofs.Lemmas.StableHomotopy.PositiveStageConnectivity
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanLoopsLift
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanLoopsNatural
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanPositiveLeg
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistVanishing
import Canon.Other.Proofs.StableHomotopy.StableRestriction

/-!
# Classes on a span of theories are determined by their two parts

A class of loops on the boundary of a span differs from the twist of a class on the positive side
by one that comes from the bulk, when the positive leg is an equivalence and the span maps to one
whose leg to the bulk is, by a map that is highly connected on the positive side. For the span of
theories in dimension `n` the stabilisation is such a map. As loops from the bulk and twisted
loops from the positive side give trivial classes of the span, two classes of the span of theories
with the same bulk and the same positive part are then equal.

## Main statements

* `Canon.StableHomotopy.exists_difference_eq_incl`
* `Canon.StableHomotopy.StableSymmetryType.Splitting.exists_difference_eq_incl_theorySpan`
* `Canon.StableHomotopy.StableSymmetryType.Splitting.eq_of_toBulk_eq_of_toPositive_eq`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum

/-- Every underlying class between twists is that of the twist of a class. -/
theorem exists_forget_gammaTwistClasses {E F : Spectrum}
    (v : HomotopyClasses (gammaTwistFunctor.obj E).V (gammaTwistFunctor.obj F).V) :
    ∃ b : HomotopyClasses E F, borelForgetClasses.map (gammaTwistClasses.map b) = v := by
  let i := forgetTwistIso
  refine ⟨(i.app (stableEquivalences.Q.obj E)).inv ≫ v ≫
    (i.app (stableEquivalences.Q.obj F)).hom, ?_⟩
  have h := i.hom.naturality ((i.app (stableEquivalences.Q.obj E)).inv ≫ v ≫
    (i.app (stableEquivalences.Q.obj F)).hom)
  exact (cancel_mono (i.app (stableEquivalences.Q.obj F)).hom).1
    (h.trans (Iso.hom_inv_id_assoc (i.app (stableEquivalences.Q.obj E)) _))

/-- A class of the boundary differs from the twist of one on the positive side by one that comes
from the bulk: what is left forgets to the trivial class, so it extends along the map to a span
whose leg to the bulk is an equivalence. -/
theorem exists_difference_eq_incl {X X' : RestrictionData} {U : Spectrum} (r : X ⟶ X')
    (hproj : borelEquivalences TwoGroup X.proj) (hincl : borelEquivalences TwoGroup X'.incl)
    {m : ℕ} (hs : ∀ k ≤ (m : ℤ), Function.Surjective (stableHomotopyMap r.positive k))
    (hi : ∀ k < (m : ℤ), Function.Injective (stableHomotopyMap r.positive k))
    (hU : ∀ k > (m : ℤ) + 1, Subsingleton (U.StableHomotopyGroup k))
    (htor : ∀ d : U.StableHomotopyGroup ((m : ℤ) + 1), d + d = 0 → d = 0)
    (h : BorelHomotopyClasses X.boundary (gammaTwistFunctor.obj U)) :
    ∃ (b : HomotopyClasses X.positive U)
      (a : BorelHomotopyClasses X.bulk (gammaTwistFunctor.obj U)),
      twistDifference h ((borelEquivalences TwoGroup).Q.map X.proj ≫ gammaTwistClasses.map b) =
        (borelEquivalences TwoGroup).Q.map X.incl ≫ a := by
  let Q := (borelEquivalences TwoGroup).Q
  have : IsIso (Q.map X.proj) := MorphismProperty.Q_inverts _ _ hproj
  have : IsIso (Q.map X'.incl) := MorphismProperty.Q_inverts _ _ hincl
  obtain ⟨b, hb⟩ := exists_forget_gammaTwistClasses
    (E := X.positive) (F := U) (borelForgetClasses.map (inv (Q.map X.proj) ≫ h))
  obtain ⟨e, he⟩ := exists_extension_of_forget r.positive hU htor hs hi
    (forget_twistDifference_eq_trivial hb.symm)
  refine ⟨b, Q.map r.bulk ≫ inv (Q.map X'.incl) ≫ Q.map X'.proj ≫ e, ?_⟩
  rw [← reassoc_of% (Q.map_comp X.incl r.bulk), r.incl_comm, Functor.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc, ← reassoc_of% (Q.map_comp r.boundary X'.proj), ← r.proj_comm,
    Functor.map_comp, Category.assoc, he]
  refine Eq.trans ?_ (comp_twistDifference _ _ _).symm
  rw [IsIso.hom_inv_id_assoc]

/-- Classes with the same two parts are equal when every class of loops on the boundary differs
from the twist of one on the positive side by one from the bulk. -/
theorem eq_of_toBulk_eq_of_toPositive_eq {X : RestrictionData} {T : Spectrum}
    (hX : ∀ h : BorelHomotopyClasses X.boundary (gammaTwistFunctor.obj T.loop),
      ∃ (b : HomotopyClasses X.positive T.loop)
        (a : BorelHomotopyClasses X.bulk (gammaTwistFunctor.obj T.loop)),
        twistDifference h ((borelEquivalences TwoGroup).Q.map X.proj ≫ gammaTwistClasses.map b) =
          (borelEquivalences TwoGroup).Q.map X.incl ≫ a)
    {x y : HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences X T}
    (hb : HomotopyPullbackClasses.toBulk x = HomotopyPullbackClasses.toBulk y)
    (hp : HomotopyPullbackClasses.toPositive x = HomotopyPullbackClasses.toPositive y) :
    x = y := by
  obtain ⟨h, hh⟩ := exists_loopSpanClass (spanDifference x y)
    ((toBulk_spanDifference x y).trans (hb ▸ twistDifference_self _))
    ((toPositive_spanDifference x y).trans (hp ▸ (imageDifference_self keepsSquaresId _).trans
      (Q_comp_trivialMap _)))
  obtain ⟨b, a, hba⟩ := hX h
  refine eq_of_spanDifference_eq_trivial x y (hh.trans ?_)
  have h₀ := (loopSpanClass_difference h _).symm.trans
    ((congrArg loopSpanClass hba).trans
      (loopSpanClass_incl a))
  rw [loopSpanClass_proj, spanDifference_trivial] at h₀
  exact h₀

namespace IsAndersonDual

variable {J : Spectrum} {n m : ℕ}

/-- The loops of the target of theories in dimension `m + 1` have no stable homotopy above degree
`m + 1`. -/
theorem subsingleton_loop_shift (hJ : IsAndersonDual J) {k : ℤ} (hk : (m : ℤ) + 1 < k) :
    Subsingleton ((J.shift (m + 1 + 1)).loop.StableHomotopyGroup k) :=
  have := hJ.subsingleton_pos (k := k + 1 - ((m + 1 + 1 : ℕ) : ℤ)) (by push_cast; omega)
  @Equiv.subsingleton _ _ (((J.shift (m + 1 + 1)).loopHomotopyEquiv k).trans
    (J.shiftHomotopyEquiv (m + 1 + 1) _)) this

/-- In degree `m + 1` the loops of that target have no class of order two. -/
theorem eq_zero_of_add_self_loop_shift (hJ : IsAndersonDual J)
    (d : (J.shift (m + 1 + 1)).loop.StableHomotopyGroup ((m : ℤ) + 1)) (hd : d + d = 0) :
    d = 0 := by
  let f : (J.shift (m + 1 + 1)).loop.StableHomotopyGroup ((m : ℤ) + 1) →+
      J.StableHomotopyGroup ((m : ℤ) + 1 + 1 - ((m + 1 + 1 : ℕ) : ℤ)) :=
    (AddMonoidHom.mk' (J.ofShift (m + 1 + 1) _) fun a b => ofShift_add a b).comp
      (AddMonoidHom.mk' ((J.shift (m + 1 + 1)).loopHomotopyEquiv _) fun a b =>
        loopHomotopyEquiv_add a b)
  have hf : Function.Injective f :=
    (J.shiftHomotopyEquiv (m + 1 + 1) _).injective.comp
      ((J.shift (m + 1 + 1)).loopHomotopyEquiv _).injective
  have h₀ : IsAddTorsionFree
      (J.StableHomotopyGroup ((m : ℤ) + 1 + 1 - ((m + 1 + 1 : ℕ) : ℤ))) := by
    rw [show (m : ℤ) + 1 + 1 - ((m + 1 + 1 : ℕ) : ℤ) = 0 by push_cast; ring]
    exact hJ.isAddTorsionFree_zeroth
  have := hf.isAddTorsionFree
  exact (nsmul_eq_zero_iff_right (two_ne_zero : (2 : ℕ) ≠ 0)).1 ((two_nsmul d).trans hd)

end IsAndersonDual

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} {hn : 0 < n}
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn)) {J : Spectrum}

/-- On the span of theories a class of loops of the target differs from the twist of one on the
positive side by one that comes from the bulk. -/
theorem exists_difference_eq_incl_theorySpan (h₁ : n = 1 → P.HasTimeReversal)
    (hJ : IsAndersonDual J)
    (h : BorelHomotopyClasses (σ.theorySpan hn).boundary
      (gammaTwistFunctor.obj (theoryTarget J n).loop)) :
    ∃ (b : HomotopyClasses (σ.theorySpan hn).positive (theoryTarget J n).loop)
      (a : BorelHomotopyClasses (σ.theorySpan hn).bulk
        (gammaTwistFunctor.obj (theoryTarget J n).loop)),
      twistDifference h ((borelEquivalences TwoGroup).Q.map (σ.theorySpan hn).proj ≫
          gammaTwistClasses.map b) =
        (borelEquivalences TwoGroup).Q.map (σ.theorySpan hn).incl ≫ a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact exists_difference_eq_incl (σ.stabilisation hn)
    (σ.borelEquivalences_toPositive (disjoint_range_auxiliary _) (last_mem_range hn))
    (σ.stableSpan_incl_mem_borelEquivalences hn) (m := m)
    (fun k hk => σ.surjective_toStable_stage h₁ (by push_cast; omega))
    (fun k hk => (σ.bijective_toStable_stage h₁ (by push_cast; omega)).1)
    (fun k hk => hJ.subsingleton_loop_shift hk) hJ.eq_zero_of_add_self_loop_shift h

/-- A reflection positive theory in dimension `n` is determined by its part with reflection
structure and its positive part. -/
theorem eq_of_toBulk_eq_of_toPositive_eq (h₁ : n = 1 → P.HasTimeReversal)
    (hJ : IsAndersonDual J) {x y : ReflectionPositiveTheoryClasses (σ.theorySpan hn) J n}
    (hb : HomotopyPullbackClasses.toBulk x = HomotopyPullbackClasses.toBulk y)
    (hp : HomotopyPullbackClasses.toPositive x = HomotopyPullbackClasses.toPositive y) : x = y :=
  Canon.StableHomotopy.eq_of_toBulk_eq_of_toPositive_eq
    (σ.exists_difference_eq_incl_theorySpan h₁ hJ) hb hp

end StableSymmetryType.Splitting

end StableHomotopy

end Canon

end
