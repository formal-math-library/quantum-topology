/-
Tests for finite sets of signed points.
-/
import Canon.Bordism.Witnesses.SignedCount
import Canon.Lemmas.Bordism.SignedCountInvariant
import Canon.Published2.SignedPoints

/-!
# Tests for signed points

The signs are those that the library reads off a manifold of dimension zero, and they can be any
signs.  Every closed oriented manifold of dimension zero is a set of signed points.  Examples: a set
of signed points is a boundary exactly when its signs cancel.
-/

namespace Published2.SignedPointsSanity

open Module SignedPoints
open scoped Manifold ContDiff

/-- Value. Euclidean space of dimension zero has its standard orientation exactly when its point has
the sign `1`. -/
theorem orientation_eq_euclidean_iff (s : ℤˣ) :
    (orientation fun _ : EuclideanSpace ℝ (Fin 0) => s) = Manifold.Orientation.euclidean 0 ↔
      s = 1 := by
  refine ⟨fun h => (Int.units_eq_one_or s).resolve_right fun hs => ?_, fun h => ?_⟩
  · exact Module.Ray.ne_neg_self ((Manifold.Orientation.euclidean 0).toFun 0)
      ((congrArg (fun o => o.toFun 0) h).symm.trans (if_neg (by rw [hs]; decide)))
  · refine Manifold.Orientation.ext fun x => (if_pos h).trans ?_
    rw [Subsingleton.elim x 0]

/-- Value. A point of the manifold has the standard orientation exactly when its sign is `1`. -/
theorem toFun_manifold_eq_iff {X : Type} [TopologicalSpace X] [T1Space X] [Finite X] (ε : X → ℤˣ)
    (x : X) : (manifold ε).orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 ↔
      ε x = 1 := by
  refine ⟨fun h => (Int.units_eq_one_or (ε x)).resolve_right fun hs => ?_, fun h => if_pos h⟩
  exact Module.Ray.ne_neg_self ((Manifold.Orientation.euclidean 0).toFun 0)
    (h.symm.trans (if_neg (by rw [hs]; decide)))

/-- Value. The sign of a point of the manifold is the given sign. -/
theorem pointSign_manifold {X : Type} [TopologicalSpace X] [T1Space X] [Finite X] (ε : X → ℤˣ)
    (x : X) : BordismB.pointSign (manifold ε) x = ε x := by
  rcases Int.units_eq_one_or (ε x) with h | h
  · rw [h]
    exact if_pos (if_pos h)
  · rw [h]
    refine if_neg fun h1 => Module.Ray.ne_neg_self ((Manifold.Orientation.euclidean 0).toFun 0) ?_
    exact h1.symm.trans (if_neg (by rw [h]; decide))

/-- Value. The signed count of the points is the sum of their signs. -/
theorem signedCount_manifold {X : Type} [TopologicalSpace X] [T1Space X] [Fintype X]
    (ε : X → ℤˣ) : BordismB.signedCount (manifold ε) = ∑ x, (ε x : ℤ) := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_congr (pointSign_manifold ε)

/-- Property. Every orientation of a manifold of dimension zero is given by signs, in one way. -/
theorem existsUnique_orientation_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] [IsManifold (𝓡 0) 1 X]
    (o : Manifold.Orientation (𝓡 0) X) : ∃! ε : X → ℤˣ, orientation ε = o := by
  classical
  let e := (Manifold.Orientation.euclidean 0).toFun 0
  refine ⟨fun x => if o.toFun x = e then 1 else -1, ?_, fun ε h => ?_⟩
  · refine Manifold.Orientation.ext fun x => ?_
    have hx (a b : Orientation ℝ (EuclideanSpace ℝ (Fin 0))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))) : a = b ∨ a = -b :=
      Orientation.eq_or_eq_neg a b (Fintype.card_fin _)
    rcases hx (o.toFun x) e with h | h
    · exact (if_pos (if_pos h)).trans h.symm
    · have h1 : o.toFun x ≠ e := fun h2 => Module.Ray.ne_neg_self e (h2.symm.trans h)
      have h2 : (if o.toFun x = e then (1 : ℤˣ) else -1) ≠ 1 := by
        rw [if_neg h1]
        decide
      exact (if_neg h2).trans h.symm
  · subst h
    funext x
    rcases Int.units_eq_one_or (ε x) with h | h
    · rw [h]
      exact (if_pos (if_pos h)).symm
    · rw [h]
      refine (if_neg fun h1 => Module.Ray.ne_neg_self e ?_).symm
      exact h1.symm.trans (if_neg (by rw [h]; decide))

/-- Property. Two finite sets of signed points are bordant exactly when their signs have the same
sum. -/
theorem nonempty_bordism_iff {X Y : Type} [TopologicalSpace X] [T1Space X] [Fintype X]
    [TopologicalSpace Y] [T1Space Y] [Fintype Y] (ε : X → ℤˣ) (δ : Y → ℤˣ) :
    Nonempty (BordismB (manifold ε) (manifold δ)) ↔ ∑ x, (ε x : ℤ) = ∑ y, (δ y : ℤ) := by
  rw [← signedCount_manifold, ← signedCount_manifold]
  exact ⟨fun ⟨W⟩ => BordismB.finsum_sign_eq_of_bordism W,
    BordismB.nonempty_bordism_of_signedCount_eq⟩

/-- Example. The end points `0` and `1` of the interval, with the signs `-1` and `1`, are a
boundary; with two equal signs they are not. -/
theorem nonempty_bordism_endPoints_iff (ε : ({0, 1} : Set ℝ) → ℤˣ) :
    Nonempty (BordismB (manifold ε) (BordismB.ClosedOrientedManifold.empty 0)) ↔
      ε ⟨1, Or.inr rfl⟩ = -ε ⟨0, Or.inl rfl⟩ := by
  classical
  have h0 : BordismB.signedCount (BordismB.ClosedOrientedManifold.empty 0) = 0 :=
    finsum_of_isEmpty _
  have h1 : BordismB.signedCount (manifold ε) = ε ⟨0, Or.inl rfl⟩ + ε ⟨1, Or.inr rfl⟩ := by
    rw [signedCount_manifold]
    refine Fintype.sum_eq_add _ _ (fun h => zero_ne_one (congrArg Subtype.val h)) ?_
    rintro ⟨x, rfl | rfl⟩ ⟨h, h'⟩
    · exact absurd rfl h
    · exact absurd rfl h'
  have h2 : Nonempty (BordismB (manifold ε) (BordismB.ClosedOrientedManifold.empty 0)) ↔
      (ε ⟨0, Or.inl rfl⟩ + ε ⟨1, Or.inr rfl⟩ : ℤ) = 0 := by
    rw [← h1]
    exact ⟨fun ⟨W⟩ => (BordismB.finsum_sign_eq_of_bordism W).trans h0,
      BordismB.nonempty_bordism_empty_of_signedCount_eq_zero⟩
  rw [h2, Units.ext_iff, Units.val_neg, eq_neg_iff_add_eq_zero, add_comm]

end Published2.SignedPointsSanity
