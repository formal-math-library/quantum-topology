import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.ManifoldInvariance

/-!
# The value `⟨·⟩'_r` of disjoint unions

The multiplicative value is `1` on empty manifolds, multiplies under disjoint union, and is the
value given by surgery on connected manifolds.

## Main results

* `Canon.ClosedOrientedManifold.IsMultiplicativeSO3RTInvariant.disjointUnion`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

namespace IsMultiplicativeSO3RTInvariant

variable {M N X : ClosedOrientedManifold 3} {r : ℕ} {a : ℂˣ} {x y : ℂ}

/-- A value given by surgery is a value. -/
theorem of_isSO3RTInvariant (h : M.IsSO3RTInvariant r a x) :
    M.IsMultiplicativeSO3RTInvariant r a x :=
  ⟨h.1, 1, fun _ => M, fun _ => x, AreOrientedHomeomorphic.disjointUnion_empty M, fun _ => h,
    by simp⟩

/-- An empty manifold has no value other than `1`. -/
theorem eq_one_of_isEmpty [IsEmpty M.carrier] (h : M.IsMultiplicativeSO3RTInvariant r a x) :
    x = 1 := by
  obtain ⟨-, n, C, v, ⟨f, -⟩, hC, rfl⟩ := h
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨p⟩ := (hC 0).connectedSpace.toNonempty
    rw [List.ofFn_succ, List.foldr_cons] at f
    exact isEmptyElim (f (Sum.inl p))

/-- Bracketing of disjoint unions does not matter. -/
theorem areOrientedHomeomorphic_assoc (A B C : ClosedOrientedManifold 3) :
    AreOrientedHomeomorphic ((A.disjointUnion B).disjointUnion C).orientation
      (A.disjointUnion (B.disjointUnion C)).orientation :=
  ⟨(Diffeomorph.sumAssoc (𝓡 3) A.carrier ∞ B.carrier C.carrier).toHomeomorph,
    isTopologicallyOrientationPreserving_of_mdifferentiable
      ((Diffeomorph.sumAssoc (𝓡 3) A.carrier ∞ B.carrier C.carrier).mdifferentiable (by simp))
      (isOrientationPreserving_sumAssoc (n := ∞) _ _ _ (by simp))⟩

/-- The values multiply under disjoint union. -/
theorem disjointUnion (hM : M.IsMultiplicativeSO3RTInvariant r a x)
    (hN : N.IsMultiplicativeSO3RTInvariant r a y)
    (e : AreOrientedHomeomorphic (M.disjointUnion N).orientation X.orientation) :
    X.IsMultiplicativeSO3RTInvariant r a (x * y) := by
  obtain ⟨hr, n, C, v, hMC, hC, rfl⟩ := hM
  obtain ⟨-, k, C', v', hNC, hC', rfl⟩ := hN
  suffices key : ∀ (n : ℕ) (C : Fin n → ClosedOrientedManifold 3) (v : Fin n → ℂ),
      (∀ i, (C i).IsSO3RTInvariant r a (v i)) →
      ∃ (l : ℕ) (K : Fin l → ClosedOrientedManifold 3) (w : Fin l → ℂ),
        AreOrientedHomeomorphic
          ((List.ofFn K).foldr ClosedOrientedManifold.disjointUnion (empty 3)).orientation
          ((((List.ofFn C).foldr ClosedOrientedManifold.disjointUnion (empty 3))).disjointUnion
            N).orientation ∧
        (∀ i, (K i).IsSO3RTInvariant r a (w i)) ∧ (∏ i, v i) * ∏ i, v' i = ∏ i, w i by
    obtain ⟨l, K, w, hK, hw, hprod⟩ := key n C v hC
    exact ⟨hr, l, K, w, hK.trans ((hMC.disjointUnion (.refl _)).trans e), hw, hprod⟩
  intro n
  induction n with
  | zero =>
    intro C v _
    refine ⟨k, C', v', hNC.trans ?_, hC', by simp⟩
    refine AreOrientedHomeomorphic.symm ?_
    rw [List.ofFn_zero, List.foldr_nil]
    exact ⟨Homeomorph.emptySum (X := N.carrier) (Y := (empty 3).carrier),
      isTopologicallyOrientationPreserving_sum_iff.2
        ⟨⟨continuous_of_discreteTopology, fun p => isEmptyElim p⟩,
          isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
            (isOrientationPreserving_id N.orientation)⟩⟩
  | succ n ih =>
    intro C v hC
    obtain ⟨l, K, w, hK, hw, hprod⟩ := ih (fun i => C i.succ) (fun i => v i.succ) fun i => hC _
    refine ⟨l + 1, Fin.cons (C 0) K, Fin.cons (v 0) w, ?_, Fin.cases (hC 0) hw, ?_⟩
    · rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons]
      exact ((AreOrientedHomeomorphic.refl _).disjointUnion hK).trans
        (areOrientedHomeomorphic_assoc _ _ _).symm
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [mul_assoc, hprod]

end IsMultiplicativeSO3RTInvariant

end Canon.ClosedOrientedManifold

end
