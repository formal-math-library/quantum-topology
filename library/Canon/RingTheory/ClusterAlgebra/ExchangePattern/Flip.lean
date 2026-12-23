import Canon.RingTheory.ClusterAlgebra.ExchangePattern

open MvPolynomial

namespace ClusterAlgebra

variable {P I : Type*} [CommGroup P]

variable [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

namespace ExchangePattern

/-- The involution `M ↦ M'` on exchange patterns: `M'_j(t) = M_j(t')` for each edge `t —j— t'`,
with the family `flipFamily M.mono`. `M'` satisfies (2.4)–(2.7): (2.4) and (2.5) are those of `M`
at `t'`, (2.6) is that of `M` at the far end of the path `t —i— · —j— ·`, and (2.7) is that of `M`
with both sides inverted. Not claimed here: that `M ↦ M'` is an involution.
See more: Fomin–Zelevinsky, Cluster algebras I, §2, equation (2.8).
Catalogue: qt-con-the-involution-m-m-on-exchange-patterns. -/
def flip (M : ExchangePattern P I) : ExchangePattern P I where
  mono := flipFamily M.mono
  exp_self t j := M.exp_self (t.step j) j
  exp_step t j i h := M.exp_step (t.step j) j i h
  exp_iff t i j := by
    have hs : ∀ (s : RegularTree I) (l : I), (s.step l).step l = s := by
      rintro ⟨_ | ⟨a, _ | ⟨b, w⟩⟩, h⟩ l <;> apply Subtype.ext
      · simp only [RegularTree.step, ↓reduceDIte]
      · by_cases ha : a = l
        · subst ha
          simp only [RegularTree.step, ↓reduceDIte]
        · simp only [RegularTree.step, ha, ↓reduceDIte]
      · by_cases ha : a = l
        · subst ha
          simp only [RegularTree.step, ↓reduceDIte, (List.isChain_cons_cons.1 h).1.symm]
        · simp only [RegularTree.step, ha, ↓reduceDIte]
    have h := M.exp_iff ((t.step i).step j) j i
    rw [hs] at h
    exact h.symm
  ratio t₁ i j hij := by
    have hs : ∀ (s : RegularTree I) (l : I), (s.step l).step l = s := by
      rintro ⟨_ | ⟨a, _ | ⟨b, w⟩⟩, h⟩ l <;> apply Subtype.ext
      · simp only [RegularTree.step, ↓reduceDIte]
      · by_cases ha : a = l
        · subst ha
          simp only [RegularTree.step, ↓reduceDIte]
        · simp only [RegularTree.step, ha, ↓reduceDIte]
      · by_cases ha : a = l
        · subst ha
          simp only [RegularTree.step, ↓reduceDIte, (List.isChain_cons_cons.1 h).1.symm]
        · simp only [RegularTree.step, ha, ↓reduceDIte]
    have h := M.ratio t₁ i j hij
    simp only [flipFamily, hs] at h ⊢
    rw [add_comm ((M.mono ((t₁.step i).step j) j).toMvPolynomial)]
    have h' := congrArg (·⁻¹) h
    simp only [inv_div] at h'
    exact h'

end ExchangePattern

end ClusterAlgebra
