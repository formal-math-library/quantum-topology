/-
Tests for `Canon.Published2.Clasper.SchemeBrackets`: the alternating sums of graph schemes.
-/
import Canon.Clasper.YFiltration.Sanity
import Canon.Published2.Clasper.SchemeBrackets

/-!
# Tests for the alternating sums of graph schemes

* The sums of degree `k` generate the step `k` of the clasper filtration.
* Values: the sums of degree `0` are the classes of manifolds; for one clasper the sum is the
  difference of the manifold and of the result of surgery; in positive degree the coefficients add
  up to zero, so that the class of a manifold is no such sum.
* A sum of degree `1` that is not zero.
-/

namespace Published2.Clasper.SchemeBracketsSanity

open _root_.Clasper

variable {M N N' : BordismB.ClosedOrientedManifold 3}

/-- The sums generate the clasper filtration. -/
theorem closure_schemeBrackets (M : BordismB.ClosedOrientedManifold 3) (k : ℕ) :
    AddSubgroup.closure (schemeBrackets M k) = yFiltration M k :=
  rfl

/-- **Degree `0`.** The sums of degree `0` are the classes of the manifolds `Y_1`-equivalent to
`M`: a member of a scheme has a node, so that only the empty scheme has degree `0`. -/
theorem schemeBrackets_zero (M : BordismB.ClosedOrientedManifold 3) :
    schemeBrackets M 0 = Set.range FreeAbelianGroup.of := by
  ext x
  constructor
  · rintro ⟨N, m, S, U, κ, W, hW, hN, hS, -, h0, -, rfl⟩
    have hm : m = 0 := by
      by_contra hne
      have hi := (Finset.sum_eq_zero_iff.1 h0) ⟨0, Nat.pos_of_ne_zero hne⟩ (Finset.mem_univ _)
      have hpos := (hS ⟨0, Nat.pos_of_ne_zero hne⟩).2.1.numNodes_pos
        (hS ⟨0, Nat.pos_of_ne_zero hne⟩).1.nonempty
      omega
    subst hm
    refine ⟨YClass.mk M (W ∅) (hW ∅), ?_⟩
    rw [Fintype.sum_eq_single (∅ : Finset (Fin 0)) fun s hs => absurd (Subsingleton.elim s ∅) hs,
      Finset.card_empty, pow_zero, one_smul]
  · rintro ⟨c, rfl⟩
    obtain ⟨N, hN, rfl⟩ := c.exists_eq_mk
    exact isSchemeBracket_zero_of hN

/-- **One clasper.** If `N'` is the result of surgery on a connected allowable graph clasper with
`k` nodes in `N`, then `[N] - [N']` is a sum of degree `k`. -/
theorem sub_mem_schemeBrackets {k : ℕ} (hN : YEquivalent 1 M N) (hN' : YEquivalent 1 M N')
    (h : IsYSurgery k N N') :
    FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N' hN') ∈
      schemeBrackets M k :=
  isSchemeBracket_sub_of_isYSurgery hN hN' h

/-- **A sum that is not zero.** Surgery on some graph clasper with one node changes the 3-torus. -/
theorem exists_ne_zero_mem_schemeBrackets_one :
    ∃ x ∈ schemeBrackets InstantonFloer.TorusAxis.closedManifold 1, x ≠ 0 := by
  obtain ⟨N, h, hN, -, hne⟩ :=
    YFiltrationSanity.exists_sub_mem_yFiltration_one_torus_notMem_zmultiples
  exact ⟨_, sub_mem_schemeBrackets (YEquivalent.refl 1 _) h hN, fun h0 => hne (h0 ▸ zero_mem _)⟩

/-- In positive degree the coefficients of a sum add up to zero. -/
theorem coefficient_sum_eq_zero {k : ℕ} (hk : 0 < k) {x : FreeAbelianGroup (YClass M)}
    (hx : x ∈ schemeBrackets M k) : FreeAbelianGroup.lift (fun _ : YClass M => (1 : ℤ)) x = 0 :=
  augmentation_eq_zero_of_isSchemeBracket hk hx

/-- So the class of a manifold is no sum of positive degree. -/
theorem of_notMem_schemeBrackets {k : ℕ} (hk : 0 < k) (c : YClass M) :
    FreeAbelianGroup.of c ∉ schemeBrackets M k :=
  YFiltrationSanity.not_isSchemeBracket_of hk c

end Published2.Clasper.SchemeBracketsSanity
