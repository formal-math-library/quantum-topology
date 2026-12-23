import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipSymm
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.FlipRelations
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation

/-!
# Uniqueness of coordinate change families

A family of isomorphisms between the Chekhov–Fock skew fields of all ideal triangulations that
composes, renames generators under re-indexing and obeys the exchange rule in the cases listed by
Bonahon and Liu is fixed along every chain of re-indexings and diagonal exchanges: an exchange
outside the list is the exchange back of one in the list.

## Main results

* `Canon.TriangleGluing.IsFlip.listed_symm`
* `Canon.IdealTriangulation.coordinateChange_eq_of_steps`
-/

namespace Canon

open BasedQuantumTorus

namespace TriangleGluing

variable {E E' F F' : Type*} {G : TriangleGluing E F} {i : E}

/-- An exchange whose square is in none of the listed cases is undone by one in a listed case. -/
theorem IsFlip.listed_symm {G' : TriangleGluing E F'} (hf : G.IsFlip G' i)
    (hn : ¬∀ j k l m, G.IsSquare i j k l m → j ≠ m ∧ k ≠ l ∧ (k = m → j = l)) :
    ∀ j k l m, G'.IsSquare i j k l m → j ≠ m ∧ k ≠ l ∧ (k = m → j = l) := by
  classical
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, h₁, h₂, h₁', h₂', -⟩ := hf
  have hsq : G.IsSquare i j k l m := ⟨T₁, T₂, hne, h₁, h₂⟩
  have hsq' : G'.IsSquare i k l m j := ⟨π T₁, π T₂, π.injective.ne hne, h₁', h₂'⟩
  obtain ⟨t₁, t₂, t₃, t₄⟩ := not_three_sides_of_square hsq
  have hbad : j = m ∨ k = l ∨ (k = m ∧ j ≠ l) := by
    by_contra hc
    simp only [not_or, not_and, not_not] at hc
    obtain ⟨c₁, c₂, c₃⟩ := hc
    refine hn fun j' k' l' m' hs => ?_
    rcases isSquare_unique hsq hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨c₁, c₂, c₃⟩
    · exact ⟨Ne.symm c₂, Ne.symm c₁, fun e => (c₃ e.symm).symm⟩
  intro j' k' l' m' hs
  rcases isSquare_unique hsq' hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals grind

/-- Renaming the edges renames the squares. -/
theorem isSquare_relabel_iff (e : E ≃ E') (G : TriangleGluing E F) (j k l m : E) :
    (G.relabel e).IsSquare (e i) (e j) (e k) (e l) (e m) ↔ G.IsSquare i j k l m := by
  have key : ∀ (s : Fin 3 → E) (a b c : E),
      IsRotation (fun n => e (s n)) ![e a, e b, e c] ↔ IsRotation s ![a, b, c] := fun s a b c =>
    exists_congr fun d => forall_congr' fun n => by
      rw [← e.injective.eq_iff (a := s n)]
      generalize n + d = x
      fin_cases x <;> rfl
  exact exists_congr fun T₁ => exists_congr fun T₂ =>
    and_congr_right' (and_congr (key _ _ _ _) (key _ _ _ _))

end TriangleGluing

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- Two triangulations differ by one re-indexing or one diagonal exchange. -/
def Step (T T' : IdealTriangulation S) : Prop :=
  (∃ σ, IsReindexing T T' σ) ∨ ∃ i, IsFlip T T' i

variable {R : Type} [CommRing R] [IsDomain R] {q : Rˣ}

open TriangleGluing in
/-- Families that compose, rename under re-indexing and obey the exchange rule in the listed cases
agree on two triangulations joined by re-indexings and diagonal exchanges. -/
theorem coordinateChange_eq_of_steps
    (hgl : ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges), IsFlip T T' i →
      ∃ h : T'.numEdges = T.numEdges, T.gluing.IsFlip (T'.gluing.relabel (finCongr h)) i)
    {Φ Ψ : ∀ T T' : IdealTriangulation S,
      FractionRing q T'.gluing.skewAdjacency ≃ₐ[R] FractionRing q T.gluing.skewAdjacency}
    (hΦ : ∀ T T' T'', Φ T T'' = (Φ T' T'').trans (Φ T T'))
    (hΨ : ∀ T T' T'', Ψ T T'' = (Ψ T' T'').trans (Ψ T T'))
    (rΦ : ∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
        IsReindexing T T' σ → ∀ i,
          Φ T T' (toFractionRing q _ (gen q T'.gluing.skewAdjacency i)) =
            toFractionRing q _ (gen q T.gluing.skewAdjacency (σ i)))
    (rΨ : ∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
        IsReindexing T T' σ → ∀ i,
          Ψ T T' (toFractionRing q _ (gen q T'.gluing.skewAdjacency i)) =
            toFractionRing q _ (gen q T.gluing.skewAdjacency (σ i)))
    (fΦ : ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges) (h : T'.numEdges = T.numEdges),
        IsFlip T T' i → (∀ j k l m, T.gluing.IsSquare i j k l m → j ≠ m ∧ k ≠ l ∧ (k = m → j = l)) →
          IsDiagonalExchangeMap T.gluing T'.gluing q (finCongr h) i (Φ T T').toAlgHom)
    (fΨ : ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges) (h : T'.numEdges = T.numEdges),
        IsFlip T T' i → (∀ j k l m, T.gluing.IsSquare i j k l m → j ≠ m ∧ k ≠ l ∧ (k = m → j = l)) →
          IsDiagonalExchangeMap T.gluing T'.gluing q (finCongr h) i (Ψ T T').toAlgHom)
    {T T' : IdealTriangulation S} (hTT' : Relation.ReflTransGen Step T T') :
    Φ T T' = Ψ T T' := by
  have self : ∀ {X : ∀ T T' : IdealTriangulation S,
      FractionRing q T'.gluing.skewAdjacency ≃ₐ[R] FractionRing q T.gluing.skewAdjacency},
      (∀ T T' T'', X T T'' = (X T' T'').trans (X T T')) → ∀ T, X T T = AlgEquiv.refl := by
    intro X hX T
    refine AlgEquiv.ext fun x => (X T T).injective ?_
    exact (DFunLike.congr_fun (hX T T T) x).symm
  have back : ∀ {T T' : IdealTriangulation S}, Φ T' T = Ψ T' T → Φ T T' = Ψ T T' := by
    intro T T' h
    refine AlgEquiv.ext fun x => (Φ T' T).injective ?_
    have a := DFunLike.congr_fun ((hΦ T' T T').symm.trans (self hΦ T')) x
    have b := DFunLike.congr_fun ((hΨ T' T T').symm.trans (self hΨ T')) x
    simp only [AlgEquiv.trans_apply] at a b
    rw [a, h]
    exact b.symm
  induction hTT' with
  | refl => rw [self hΦ, self hΨ]
  | @tail T' T'' _ hs ih =>
    rw [hΦ T T' T'', hΨ T T' T'', ih]
    congr 1
    rcases hs with ⟨σ, hσ⟩ | ⟨i, hi⟩
    · exact AlgEquiv.coe_toAlgHom_injective
        (fractionAlgHom_ext_gen fun j => (rΦ _ _ σ hσ j).trans (rΨ _ _ σ hσ j).symm)
    · obtain ⟨h, hfl⟩ := hgl _ _ i hi
      by_cases hc : ∀ j k l m, T'.gluing.IsSquare i j k l m → j ≠ m ∧ k ≠ l ∧ (k = m → j = l)
      · exact AlgEquiv.coe_toAlgHom_injective ((fΦ _ _ i h hi hc).eq q (fΨ _ _ i h hi hc))
      · refine back (AlgEquiv.coe_toAlgHom_injective ?_)
        have hc' : ∀ j k l m, T''.gluing.IsSquare (finCongr h.symm i) j k l m →
            j ≠ m ∧ k ≠ l ∧ (k = m → j = l) := fun j k l m hs => by
          have hs' := (isSquare_relabel_iff (finCongr h) T''.gluing j k l m).2 hs
          rw [show finCongr h (finCongr h.symm i) = i by simp] at hs'
          have := hfl.listed_symm hc _ _ _ _ hs'
          simpa using this
        exact (fΦ _ _ _ h.symm (hi.symm h) hc').eq q (fΨ _ _ _ h.symm (hi.symm h) hc')

end IdealTriangulation

end Canon
