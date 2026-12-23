import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.StateMaps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Fusion

/-!
# The states of one grading sphere

A shift by one degree changes no state of a connected surface, and on a grading sphere it acts by
the factor of the degree, so a sphere of degree not zero has no state but zero. Where the identity
of `Ŝ₀` is cut into a ball backwards and a ball, every state of `Ŝ₀` is a multiple of the ball, as
values of closed pieces multiply.

Existence, uniqueness and associativity of composites, existence and uniqueness of the values and
their invariance, the shift on a sphere and the cut along `Ŝ₀` are hypotheses here.

## Main results

* `Canon.IsStatePairing.subsingleton_gradingSphere`;
* `Canon.IsStatePairing.span_vector_eq_top_of_cut`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- A cobordism beside the empty cylinder is that cobordism. -/
private theorem DecoratedCobordism.isDiffeomorphic_empty_beside {S T : DecoratedSurface r}
    (K : DecoratedCobordism S T) :
    ((((empty r).identityCylinder.disjointSum K).relabel
        ((Relabelling.sumComm (empty r) T).trans (Relabelling.sumEmpty T (empty r)))).relabelIn
      ((Relabelling.sumEmpty S (empty r)).symm.trans
        (Relabelling.sumComm S (empty r)))).IsDiffeomorphic K := by
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  refine (((isDiffeomorphic_relabel_relabel _ _ _).symm.trans
    (((isDiffeomorphic_relabel_sumComm _ K).relabel _).trans
      ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
        ((isDiffeomorphic_relabel_sumEmpty K (empty r).identityCylinder rfl).relabelIn
          _)))).relabelIn _).trans ?_
  refine (isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
    ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
      ((isDiffeomorphic_relabelIn_congr K (L' := Relabelling.refl S) fun x ↦ ?_).trans
        (isDiffeomorphic_relabelIn_refl K)))
  rfl

variable {P : StatePairing r}
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)

namespace IsStatePairing

include hP hZ hU in
/-- Where shifts act on a sphere by the factor of its degree, a sphere of degree not zero has no
state but zero: a shift by one degree changes no state of it. -/
theorem subsingleton_gradingSphere
    (hS : ∀ (B : DecoratedSurface r) (n : ℤ) (β : ℂ)
      (W : DecoratedCobordism (empty r) (B.disjointUnion (gradingSphere r n))),
        universalSpace.vector (P (B.disjointUnion (gradingSphere r n)))
            (W.degreeShift (Fin.append 0 fun _ ↦ QuotientAddGroup.mk β)) =
          qPow r (-2 * (halfOrder r : ℂ) * n * β) • universalSpace.vector (P _) W)
    {n : ℤ} (hn : n ≠ 0) : Subsingleton (decoratedStateSpace P (gradingSphere r n)) := by
  have : IsEmpty (empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  let L := Relabelling.ofEmptyLeft (empty r) (gradingSphere r n)
  obtain ⟨e, he⟩ := hP.exists_linearEquiv_relabel hU hZ L
  have hN : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hh : (halfOrder r : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (UnrolledWeightModule.halfOrder_pos (r := r)).ne'
  set β : ℂ := -1 / (2 * halfOrder r * n) with hβ
  have hq : qPow r (-2 * (halfOrder r : ℂ) * n * β) ≠ 1 := fun h ↦ by
    obtain ⟨m, hm⟩ := (qPow_eq_one_iff (NeZero.ne r)).1 h
    have h1 : ((2 * r * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      push_cast
      rw [← hm]
      rw [hβ]
      field_simp
    have h2 : 2 * (r * m) = (1 : ℤ) := by rw [← mul_assoc]; exact_mod_cast h1
    omega
  have h0 : ∀ W, universalSpace.vector (P (gradingSphere r n)) W = 0 := fun W ↦ by
    refine e.map_eq_zero_iff.1 ?_
    rw [he]
    have h := hS (empty r) n β (W.relabel L)
    rw [show (W.relabel L).degreeShift (Fin.append 0 fun _ ↦ QuotientAddGroup.mk β) = W.relabel L
      from (congrArg _ (funext fun i ↦
        Fin.addCases (fun j ↦ j.elim0) (fun j ↦ Fin.append_right _ _ j) i)).trans
          (degreeShift_const _ _)] at h
    exact (smul_eq_zero.1 (show (qPow r (-2 * (halfOrder r : ℂ) * n * β) - 1) •
      universalSpace.vector (P _) (W.relabel L) = 0 by
        rw [sub_smul, one_smul, ← h, sub_self])).resolve_left (sub_ne_zero.2 hq)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hx := (universalSpace.span_vector (Z := P (gradingSphere r n))).ge
    (Submodule.mem_top (x := x))
  rwa [Submodule.span_eq_bot.2 (forall_mem_range.2 h0), Submodule.mem_bot] at hx

variable
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)

include hC hU hA hP hZ hI in
/-- Where the identity of `Ŝ₀` is cut into a test and a state, that state spans the states of
`Ŝ₀`. -/
theorem span_vector_eq_top_of_cut {Bu : DecoratedCobordism (empty r) (gradingSphere r 0)}
    {Bd : DecoratedCobordism (gradingSphere r 0) (empty r)}
    (hcut : ∃ (N : DecoratedCobordism (gradingSphere r 0) (gradingSphere r 0)) (c : ℂ),
      c ≠ 0 ∧ IsComposite Bd Bu N ∧ ActsAs P c (gradingSphere r 0).identityCylinder N) :
    Submodule.span ℂ {universalSpace.vector (P (gradingSphere r 0)) Bu} = ⊤ := by
  obtain ⟨N, c, -, hN, hact⟩ := hcut
  rw [eq_top_iff, ← universalSpace.span_vector, Submodule.span_le]
  rintro _ ⟨W, rfl⟩
  obtain ⟨C, hCW⟩ := hC W Bd
  obtain ⟨z, hz, -⟩ := hZ C
  obtain ⟨X', hX'⟩ := hC C Bu
  obtain ⟨V, hV⟩ := hC W N
  have hWV : universalSpace.vector (P (gradingSphere r 0)) W =
      c • universalSpace.vector (P (gradingSphere r 0)) V :=
    hact.vector_eq_smul_of_sum hC hU hA hP hZ _ _ (isDiffeomorphic_empty_beside _)
      (isDiffeomorphic_empty_beside _) (isComposite_identityCylinder W) hV
  have hVX : universalSpace.vector (P (gradingSphere r 0)) X' =
      z • universalSpace.vector (P (gradingSphere r 0)) Bu :=
    universalSpace.ext_evaluate fun M ↦ by
      rw [map_smul, universalSpace.evaluate_vector, universalSpace.evaluate_vector]
      obtain ⟨D, hD⟩ := hC Bu M
      obtain ⟨K, hK⟩ := hC X' M
      obtain ⟨K', hK'⟩ := hC C D
      exact (hZ K).unique ((hP _ M X').2 K hK)
        ((hz.mul_of_isComposite hI ((hP _ M Bu).2 D hD) hK').of_isDiffeomorphic hI
          (hA C Bu M X' D K K' hX' hK hD hK').symm)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨c * z, ?_⟩
  rw [mul_smul, ← hVX, hWV, hP.vector_eq_of_isDiffeomorphic hZ
    (hA W Bd Bu C N X' V hCW hX' hN hV)]

end IsStatePairing

end Canon

end
