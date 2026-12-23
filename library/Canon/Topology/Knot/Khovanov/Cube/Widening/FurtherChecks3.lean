import Canon.Topology.Knot.Khovanov.Cube

universe u v

namespace Khovanov

variable (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]

/-- On the class of an ordering `x` of `L`, the structure map `E(L) → E(La)` (which appends `a`
last) equals `(-1)^{|L|}` times the class of the ordering `a :: x` that puts `a` first: moving
`a` from the end to the front takes `|L|` transpositions of neighbours, each a sign.
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
theorem orientationMap_mk_eq_cons (L : Finset I) (a : I) (ha : a ∉ L) (x : TotalOrdering L)
    (y : TotalOrdering (insert a L)) (hy : y.1 = a :: x.1) :
    orientationMap k L a ha (Submodule.Quotient.mk (Finsupp.single x 1)) =
      (-1 : k) ^ L.card • Submodule.Quotient.mk (Finsupp.single y 1) := by
  have key : ∀ {L' : Finset I} (m l₁ l₂ : List I) (P Q : TotalOrdering L'),
      P.1 = l₁ ++ m ++ a :: l₂ → Q.1 = l₁ ++ a :: (m ++ l₂) →
      (Submodule.Quotient.mk (Finsupp.single P (1 : k)) : OrientationModule k L') =
        (-1 : k) ^ m.length • Submodule.Quotient.mk (Finsupp.single Q 1) := by
    intro L' m
    induction m with
    | nil =>
      intro l₁ l₂ P Q hP hQ
      have hPQ : P = Q := Subtype.ext (by rw [hP, hQ]; simp)
      subst hPQ
      simp
    | cons b m ih =>
      intro l₁ l₂ P Q hP hQ
      have hperm : (l₁ ++ b :: a :: (m ++ l₂)).Perm P.1 := by
        rw [hP, List.append_assoc, List.cons_append]
        exact List.Perm.append_left l₁ (List.Perm.cons b List.perm_middle.symm)
      let R : TotalOrdering L' := ⟨l₁ ++ b :: a :: (m ++ l₂), hperm.nodup_iff.2 P.2.1,
        (List.toFinset_eq_of_perm _ _ hperm).trans P.2.2⟩
      have h1 := ih (l₁ ++ [b]) l₂ P R (by rw [hP]; simp) (by simp [R])
      have h2 : (Submodule.Quotient.mk (Finsupp.single R (1 : k)) : OrientationModule k L') =
          -Submodule.Quotient.mk (Finsupp.single Q 1) := by
        rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨R, Q, l₁, m ++ l₂, b, a, rfl, hQ, rfl⟩
      rw [h1, h2, List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_neg]
  have hx : orientationMap k L a ha (Submodule.Quotient.mk (Finsupp.single x 1)) =
      Submodule.Quotient.mk (Finsupp.single (x.append ha) 1) := by
    simp only [orientationMap, Submodule.liftQ_apply, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Submodule.mkQ_apply]
  have hcard : L.card = x.1.length := by
    have h := congrArg Finset.card x.2.2
    rw [List.toFinset_card_of_nodup x.2.1] at h
    exact h.symm
  rw [hx, hcard]
  exact key x.1 [] [] (x.append ha) y (by simp [TotalOrdering.append]) (by simp [hy])

end Khovanov
