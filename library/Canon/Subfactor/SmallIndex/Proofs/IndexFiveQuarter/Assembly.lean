import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.PrincipalGraph.Dynkin
import Canon.Subfactor.SmallIndex.Proofs.ReducibleGraph
import Canon.Subfactor.SmallIndex.Proofs.TemperleyLiebJones
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# Index in `(5, 21/4]`: the reduction to lattices and models

The classification of standard invariants of index in `(5, 21/4]` whose principal graph is neither
`A∞` nor the two-sided infinite path follows from two parts, since reducible inclusions in this
range have the two-sided infinite path as principal graph: the standard invariants of extremal
inclusions in this range with `A 0 1` scalar that are not Temperley–Lieb–Jones fall into fifteen
classes, two
lattices of one class being isomorphic; there are fifteen such inclusions with pairwise
non-isomorphic standard invariants.

An irreducible inclusion never has the two-sided infinite path as principal graph, and in index
at least four it has `A∞` exactly when it is Temperley–Lieb–Jones.

## Main results

* `SmallIndexSubfactors.not_isPrincipalGraph_dynkinAInftyInfty`
* `SmallIndexSubfactors.fifteen_of_parts`
-/

open Module
open VonNeumannAlgebra (jonesIndex)
open scoped ENNReal

namespace SmallIndexSubfactors

universe u

open Subfactor

/-- Two closed walks of length two start at the base of the two-sided infinite path. -/
theorem walkCount_two_dynkinAInftyInfty :
    PointedGraph.dynkinAInftyInfty.walkCount 2 PointedGraph.dynkinAInftyInfty.base = 2 := by
  classical
  have hadj : ∀ i j : ℤ, PointedGraph.dynkinAInftyInfty.adj i j =
      if j = i + 1 ∨ i = j + 1 then 1 else 0 := fun i j => by
    simp only [PointedGraph.dynkinAInftyInfty, PointedGraph.ofSimpleGraph,
      SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj]
    split_ifs <;> omega
  have hone : ∀ v : ℤ, PointedGraph.dynkinAInftyInfty.walkCount 1 v =
      PointedGraph.dynkinAInftyInfty.adj v 0 := fun v => by
    rw [PointedGraph.walkCount_succ,
      finsum_eq_single _ PointedGraph.dynkinAInftyInfty.base fun w hw => by
        rw [PointedGraph.walkCount_zero, if_neg hw, zero_mul],
      PointedGraph.walkCount_zero_base, one_mul]
    rfl
  rw [PointedGraph.walkCount_succ_eq_sum _ _ _ {1, -1} fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [hadj] at hw
      by_contra hne
      exact hw (if_neg (by
        simp [PointedGraph.dynkinAInftyInfty, PointedGraph.ofSimpleGraph]; omega)),
    Finset.sum_pair (by decide), hone, hone]
  simp [PointedGraph.dynkinAInftyInfty, PointedGraph.ofSimpleGraph]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The principal graph of an irreducible inclusion is not the two-sided infinite path: its base
would have two edges. -/
theorem not_isPrincipalGraph_dynkinAInftyInfty (hirr : IsIrreducible N M) :
    ¬ N.IsPrincipalGraph M PointedGraph.dynkinAInftyInfty := by
  intro hA
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := exists_standardInvariant hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1
  have h1 := finrank_alg_eq_walkCount hG hA 1
  rw [(isIrreducible_iff hG).1 hirr, mul_one, walkCount_two_dynkinAInftyInfty] at h1
  have := G.nontrivial
  have h2 : finrank ℂ (⊥ : StarSubalgebra ℂ 𝔄) = 1 := Subalgebra.finrank_bot
  omega

/-- **Index in `(5, 21/4]` from its parts.** Suppose that the standard tracial
λ-lattices with squared modulus in this range and scalar `A 0 1` that are realised by extremal
inclusions and are not Temperley–Lieb–Jones lie in fifteen classes, two lattices of one class
being isomorphic; and that
fifteen irreducible inclusions in this range, none Temperley–Lieb–Jones, have pairwise
non-isomorphic standard invariants. Then exactly fifteen standard invariants in this range have a
principal graph other than `A∞` and the two-sided infinite path. -/
theorem fifteen_of_parts
    (C : Fin 15 → ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄],
      LambdaLattice 𝔄 → Prop)
    (hcover : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄), L.IsStandard → IsRealised.{u} L → L.alg 0 1 = ⊥ →
      5 < L.modulus ^ 2 → L.modulus ^ 2 ≤ 21 / 4 →
      ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones →
      ∃ i, C i 𝔄 L)
    (hsame : ∀ (i : Fin 15) (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] (L : LambdaLattice 𝔄)
      (L' : LambdaLattice 𝔅), L.IsStandard → L'.IsStandard → C i 𝔄 L → C i 𝔅 L' → L.Isomorphic L')
    (hmodels : ∃ (H : Fin 15 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        5 < jonesIndex (N k) (M k) ∧ jonesIndex (N k) (M k) ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) :
    ∃ (H : Fin 15 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ N k ≤ M k ∧
        5 < VonNeumannAlgebra.jonesIndex (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ VonNeumannAlgebra.IsPrincipalGraph (N k) (M k) PointedGraph.dynkinAInfty ∧
        ¬ VonNeumannAlgebra.IsPrincipalGraph (N k) (M k) PointedGraph.dynkinAInftyInfty) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), P.IsIIOneFactor → Q.IsIIOneFactor → P ≤ Q →
        5 < VonNeumannAlgebra.jonesIndex P Q →
        VonNeumannAlgebra.jonesIndex P Q ≤ ENNReal.ofReal (21 / 4) →
        ¬ VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInfty →
        ¬ VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInftyInfty →
        ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k) := by
  have h45 : (4 : ℝ≥0∞) ≤ 5 := by norm_num
  have h21 : ENNReal.ofReal (21 / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the lattice and the class of an irreducible inclusion of the range that is not of type `A∞`
  have hclass : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (P Q : VonNeumannAlgebra K), P.IsIIOneFactor → Q.IsIIOneFactor → IsIrreducible P Q →
      5 < jonesIndex P Q → jonesIndex P Q ≤ ENNReal.ofReal (21 / 4) →
      ¬ IsTemperleyLiebJones P Q →
      ∃ (i : Fin 15) (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄)
        (_ : StarModule ℂ 𝔄) (L : LambdaLattice 𝔄),
        L.IsStandard ∧ C i 𝔄 L ∧ IsStandardInvariant P Q L.toCommutingSquareLattice := by
    intro K _ _ _ P Q hP hQ hirr h5 h21' hT
    have hext := isExtremal_of_isIrreducible hirr hP hQ (ne_top_of_le_ne_top h21 h21')
    obtain ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, hL, heq⟩ := exists_lambdaLattice_of_isExtremal hext
    have hreal : IsRealised.{u} L := ⟨K, _, _, _, P, Q, hext, heq, hL⟩
    have hb : L.alg 0 1 = ⊥ := (isIrreducible_iff hL).1 hirr
    rw [heq, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by simp,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)] at h5
    rw [heq, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h21'
    obtain ⟨i, hi⟩ := hcover 𝔄 L hst hreal hb h5 h21' fun h =>
      hT ((isTemperleyLiebJones_iff hL).2 h)
    exact ⟨i, 𝔄, i₁, i₂, i₃, i₄, L, hst, hi, hL⟩
  obtain ⟨H, i₁, i₂, i₃, N, M, hNM, hne⟩ := hmodels
  choose c 𝔄 r₁ r₂ r₃ r₄ Lc hstc hc hLc using fun k =>
    hclass (H k) (N k) (M k) (hNM k).1 (hNM k).2.1 (hNM k).2.2.1 (hNM k).2.2.2.1
      (hNM k).2.2.2.2.1 (hNM k).2.2.2.2.2
  have hinj : Function.Injective c := fun k l hkl => hne k l
    ((haveIsomorphic_iff (hLc k) (hLc l)).2
      (hsame (c k) _ _ _ _ (hstc k) (hstc l) (hc k) (hkl ▸ hc l)))
  refine ⟨H, i₁, i₂, i₃, N, M, fun k => ?_, hne, ?_⟩
  · obtain ⟨hN, hM, hirr, h5, h21', hT⟩ := hNM k
    refine ⟨hN, hM, hirr.1, h5, h21', fun hA => hT ?_, not_isPrincipalGraph_dynkinAInftyInfty hirr⟩
    exact (isTemperleyLiebJones_iff_isPrincipalGraph hN hM hirr.1
      (ne_top_of_le_ne_top h21 h21') (h45.trans h5.le)).2 hA
  · intro K _ _ _ P Q hP hQ hPQ h5 h21' hA hAA
    have hirr : IsIrreducible P Q := by
      by_contra h
      exact hAA (isPrincipalGraph_dynkinAInftyInfty_of_five_lt hP hQ hPQ h5 h21' h)
    have hT : ¬ IsTemperleyLiebJones P Q := fun h => hA
      ((isTemperleyLiebJones_iff_isPrincipalGraph hP hQ hPQ
        (ne_top_of_le_ne_top h21 h21') (h45.trans h5.le)).1 h)
    obtain ⟨i, 𝔅, _, _, _, _, L, hst, hi, hL⟩ := hclass K P Q hP hQ hirr h5 h21' hT
    obtain ⟨k, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) i
    exact ⟨k, (haveIsomorphic_iff hL (hLc k)).2 (hsame (c k) _ _ _ _ hst (hstc k) hi (hc k))⟩

end SmallIndexSubfactors
