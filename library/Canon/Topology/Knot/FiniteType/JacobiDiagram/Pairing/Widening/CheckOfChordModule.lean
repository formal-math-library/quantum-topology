import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing

namespace OfChordModuleCheck

open JacobiDiagram (HalfEdge)

/-- The descent hypothesis of `ClosedJacobiSpace.ofChordModule` holds in every degree `n`: the
renaming relations and the 4T relations of chord diagrams of degree `n` on the circle go to `0`
in `ClosedJacobiSpace R`, closed diagrams modulo the relators (renaming and STU among them). It
holds for every `n`, not only in low degree.
Catalogue: qt-con-the-map-c-a-c-a-t. -/
theorem chordRelations_le_ker_ofChords (R : Type*) [CommRing R] (n : ℕ) :
    TangleSkeleton.chordRelations R _ n ≤ LinearMap.ker (ClosedJacobiSpace.ofChords R n) := by
  have hs : ∀ D : ((TangleSkeleton.twist 0).withCircles 1).ChordGenerator n,
      ClosedJacobiSpace.ofChords R n (.single D 1) = ClosedJacobiSpace.mk R ⟨D.1, fun e he =>
        ⟨e, by obtain ⟨j, t, rfl⟩ := D.2.1 e he; rfl, .refl⟩⟩ := fun D => by
    simp [ClosedJacobiSpace.ofChords, ClosedJacobiSpace.mk]
  have hbc : ∀ {S T U : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Empty},
      JacobiDiagram.IsSTU S T U → T.IsChordDiagram → S.IsBoundaryConnected := by
    intro S T U hS hT e he
    obtain ⟨v, j, t, t', -, hv0, -, -, hTp⟩ := hS
    have hvk : ∀ k, Relation.ReflTransGen
        (fun a b => b = S.pair a ∨ ∃ w k k', a = HalfEdge.inner w k ∧ b = .inner w k')
        (.inner v k) (.foot j t) := fun k =>
      .head (Or.inr ⟨v, k, 0, rfl, rfl⟩) (.single (Or.inl hv0.symm))
    cases e with
    | foot c s => exact ⟨.foot c s, rfl, .refl⟩
    | leg y m => exact y.elim
    | inner w k =>
      refine ⟨.foot j t, rfl, ?_⟩
      by_cases hw : w = v
      · subst hw
        exact hvk k
      by_cases h1 : HalfEdge.inner w k = S.pair (.inner v 1)
      · have h1' : S.pair (.inner w k) = .inner v 1 := by rw [h1, S.pair_pair]
        exact .head (Or.inl h1'.symm) (hvk 1)
      by_cases h2 : HalfEdge.inner w k = S.pair (.inner v 2)
      · have h2' : S.pair (.inner w k) = .inner v 2 := by rw [h2, S.pair_pair]
        exact .head (Or.inl h2'.symm) (hvk 2)
      exfalso
      have hT' := hTp (.inner w k)
      have n1 : (HalfEdge.inner w k : HalfEdge _ Empty) ≠ .foot j t := by simp
      have n2 : (HalfEdge.inner w k : HalfEdge _ Empty) ≠ .foot j t' := by simp
      have n3 : ¬ ∃ k', HalfEdge.inner w k = (HalfEdge.inner v k' : HalfEdge
          ((TangleSkeleton.twist 0).withCircles 1) Empty) := by
        rintro ⟨k', hk'⟩
        exact hw (HalfEdge.inner.inj hk').1
      rw [if_neg n1, if_neg n2, if_neg n3, if_neg h1, if_neg h2] at hT'
      have hne : S.pair (.inner w k) ≠ .inner w k := fun h => ((S.pair_eq_self _).1 h) he
      have hmem : HalfEdge.inner w k ∈ T.ends := by
        by_contra hn
        exact hne (hT'.symm.trans ((T.pair_eq_self _).2 hn))
      obtain ⟨j', t'', h'⟩ := hT _ hmem
      cases h'
  refine Submodule.span_le.2 ?_
  rintro x (⟨D, D', h, rfl⟩ | ⟨D, h4, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hs, hs, sub_eq_zero, ClosedJacobiSpace.mk,
      ClosedJacobiSpace.mk, Submodule.Quotient.eq]
    refine Submodule.subset_span (?_ : JacobiDiagram.Relator R false _)
    rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact JacobiDiagram.Relator.iso h
  · obtain ⟨-, -, -, -, S, S', hSS, h1, h2⟩ := h4
    have e1 : ClosedJacobiSpace.mk R ⟨S, hbc h1 (D 0).2.1⟩ -
        ClosedJacobiSpace.ofChords R n (.single (D 0) 1) +
        ClosedJacobiSpace.ofChords R n (.single (D 1) 1) = 0 := by
      rw [hs, hs, ClosedJacobiSpace.mk, ClosedJacobiSpace.mk, ClosedJacobiSpace.mk,
        ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      refine Submodule.subset_span (?_ : JacobiDiagram.Relator R false _)
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      exact JacobiDiagram.Relator.stu h1
    have e2 : ClosedJacobiSpace.mk R ⟨S', hbc h2 (D 2).2.1⟩ -
        ClosedJacobiSpace.ofChords R n (.single (D 2) 1) +
        ClosedJacobiSpace.ofChords R n (.single (D 3) 1) = 0 := by
      rw [hs, hs, ClosedJacobiSpace.mk, ClosedJacobiSpace.mk, ClosedJacobiSpace.mk,
        ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      refine Submodule.subset_span (?_ : JacobiDiagram.Relator R false _)
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      exact JacobiDiagram.Relator.stu h2
    have e3 : ClosedJacobiSpace.mk R ⟨S, hbc h1 (D 0).2.1⟩ =
        ClosedJacobiSpace.mk R ⟨S', hbc h2 (D 2).2.1⟩ := by
      rw [ClosedJacobiSpace.mk, ClosedJacobiSpace.mk, Submodule.Quotient.eq]
      refine Submodule.subset_span (?_ : JacobiDiagram.Relator R false _)
      rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      exact JacobiDiagram.Relator.iso hSS
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, map_sub]
    calc _ = (ClosedJacobiSpace.mk R ⟨S', hbc h2 (D 2).2.1⟩ -
          ClosedJacobiSpace.ofChords R n (.single (D 2) 1) +
          ClosedJacobiSpace.ofChords R n (.single (D 3) 1)) -
        (ClosedJacobiSpace.mk R ⟨S, hbc h1 (D 0).2.1⟩ -
          ClosedJacobiSpace.ofChords R n (.single (D 0) 1) +
          ClosedJacobiSpace.ofChords R n (.single (D 1) 1)) +
        (ClosedJacobiSpace.mk R ⟨S, hbc h1 (D 0).2.1⟩ -
          ClosedJacobiSpace.mk R ⟨S', hbc h2 (D 2).2.1⟩) := by abel
      _ = 0 := by rw [e1, e2, e3, sub_self, sub_self, add_zero]

end OfChordModuleCheck
