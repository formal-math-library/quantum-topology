import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.SuTwoFive
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TensorLeaf
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Assembly
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ClassBasics
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.DepthTwo.IntermediateDual
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Settled

/-!
# Index in `(5, 21/4]`: the fifteen classes

The lattices of the range are divided by depth two. Two pairs of branches give `su(2)` at level
five, one vertex gives the seven shapes, and a single invertible vertex in the lattice or its dual
gives an intermediate factor of indices `(3 + √5) / 2` and `2`. The last case is the composite
one: the free composition, its dual, and five classes given by graphs.

The theorem `FarTopology.Subfactor.fifteen_of_classes` turns a proof that the seven shapes and
these composite classes exhaust their cases, with fifteen models, into the classification.

## Main results

* `FarTopology.Subfactor.card_one_or_suTwoFive_or_composite`: the division at depth two.
* `FarTopology.Subfactor.fifteen_of_classes`: the classification from its classes.
-/

open LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration
open VonNeumannAlgebra (jonesIndex)
open scoped ENNReal

universe u

namespace FarTopology.Subfactor

open _root_.Subfactor _root_.Subfactor.Gap

/-- The lattice or its dual is realised with an intermediate factor of index `(3 + √5) / 2` over
the smaller factor, in which the larger one has index `2`. -/
def HasCompositeRealisation {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) : Prop :=
  ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (N P M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ P.IsIIOneFactor ∧ M.IsIIOneFactor ∧
      N ≤ P ∧ P ≤ M ∧
      (IsStandardInvariant N M L.toCommutingSquareLattice ∨
        IsStandardInvariant N M L.dual.toCommutingSquareLattice) ∧
      jonesIndex N P = ENNReal.ofReal ((3 + √5) / 2) ∧ jonesIndex P M = 2

/-- **The division at depth two.** -/
theorem card_one_or_suTwoFive_or_composite {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h01 : L.alg 0 1 = ⊥) (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) :
    (L.wgraph.level 2).card = 1 ∨ (HasHeavyPair L ∧ HasHeavyPair L.dual) ∨
      (L.modulus ^ 2 = 3 + √5 ∧ (HasSingleInvertible L ∨ HasSingleInvertible L.dual) ∧
        HasCompositeRealisation.{u} L) := by
  obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
  rcases card_one_or_single_or_heavyPair hst h01 h5 h21 hc with h | ⟨hx, h⟩ | h
  · exact Or.inl h
  · obtain ⟨K, _, _, _, P, Q, -, -, hL⟩ := hR
    obtain ⟨N, R, M, hN, hR', hM, hNR, hRM, hor, hp, hq⟩ :=
      exists_intermediate_above_of_hasSingleInvertible hL hst h01 h5 h21 h
    exact Or.inr (Or.inr ⟨hx, h, K, _, _, _, N, R, M, hN, hR', hM, hNR, hRM, hor, hp, hq⟩)
  · exact Or.inr (Or.inl h)

/-- **The classification from its classes.** Let `F` be a class of isomorphic lattices, the
duals of which form another class, let two tests on states be rigid, each giving a class and the
class of the duals, and let every lattice at `3 + √5` with a composite realisation be in one of
these classes or have the graphs of the tensor product. If the seven shapes exhaust the lattices
with one vertex at depth two, and there are fifteen models, then exactly fifteen standard
invariants of index in `(5, 21 / 4]` have a principal graph other than `A∞` and the two-sided
infinite path. -/
theorem fifteen_of_classes
    (F : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄],
      LambdaLattice 𝔄 → Prop)
    (p : Fin 2 → List LevelUnits → Bool)
    (hF : ∀ (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] (L : LambdaLattice 𝔄)
      (L' : LambdaLattice 𝔅), F 𝔄 L → F 𝔅 L' → L.Isomorphic L')
    (hp : ∀ (i : Fin 2) (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] (L : LambdaLattice 𝔄)
      (L' : LambdaLattice 𝔅), HasLeaf (p i) L → HasLeaf (p i) L' → L.Isomorphic L')
    (hcomposite : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄), L.IsStandard → L.alg 0 1 = ⊥ → L.modulus ^ 2 = 3 + √5 →
      HasSingleInvertible L ∨ HasSingleInvertible L.dual → HasCompositeRealisation.{u} L →
      F 𝔄 L ∨ F L.dualCarrier L.dual ∨ HasLeaf tensorLeaf L ∨
        ∃ i, HasLeaf (p i) L ∨ HasLeaf (p i) L.dual)
    (hshape : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄) (hst : L.IsStandard), IsRealised.{u} L → L.alg 0 1 = ⊥ →
      5 < L.modulus ^ 2 → L.modulus ^ 2 ≤ 21 / 4 →
      ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones → (L.wgraph.level 2).card = 1 →
      ∃ lv lv' s, IsTruncationFrom (depthMatching L hst) 0 lv lv' s ∧ fiveQuarterShape s = true)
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
        5 < jonesIndex (N k) (M k) ∧ jonesIndex (N k) (M k) ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ VonNeumannAlgebra.IsPrincipalGraph (N k) (M k) PointedGraph.dynkinAInfty ∧
        ¬ VonNeumannAlgebra.IsPrincipalGraph (N k) (M k) PointedGraph.dynkinAInftyInfty) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), P.IsIIOneFactor → Q.IsIIOneFactor → P ≤ Q →
        5 < jonesIndex P Q → jonesIndex P Q ≤ ENNReal.ofReal (21 / 4) →
        ¬ VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInfty →
        ¬ VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInftyInfty →
        ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k) := by
  refine fifteen_of_parts
    (fun i 𝔄 _ _ _ _ L => (![L.alg 0 1 = ⊥ ∧ 5 < L.modulus ^ 2 ∧ L.modulus ^ 2 ≤ 21 / 4 ∧
        HasHeavyPair L ∧ HasHeavyPair L.dual,
      HasLeaf suThreeFourLeaf L, F 𝔄 L, F L.dualCarrier L.dual, HasLeaf tensorLeaf L,
      HasLeaf (p 0) L, HasLeaf (p 0) L.dual, HasLeaf (p 1) L, HasLeaf (p 1) L.dual,
      HasLeaf twoDTwoLeaf L, HasLeaf twoDTwoDualLeaf L, HasLeaf q3333Leaf L,
      HasLeaf cyclicSpokeLeaf L, HasLeaf cyclicSpokeDualLeaf L, HasLeaf q4442Leaf L] :
        Fin 15 → Prop) i) ?_ ?_ hmodels
  · intro 𝔄 _ _ _ _ L hst hR h01 h5 h21 hT
    rcases card_one_or_suTwoFive_or_composite hst hR h01 h5 h21 with h | h | ⟨hx, hsi, h⟩
    · obtain ⟨lv, lv', s, ht, hs⟩ := hshape 𝔄 L hst hR h01 h5 h21 hT h
      have hleaf : ∀ q : List LevelUnits → Bool, q s = true → HasLeaf q L :=
        fun q hq => ⟨hst, lv, lv', s, ht, hq⟩
      simp only [fiveQuarterShape, Bool.or_eq_true] at hs
      rcases hs with (((((hs | hs) | hs) | hs) | hs) | hs) | hs
      · exact ⟨1, hleaf _ hs⟩
      · exact ⟨9, hleaf _ hs⟩
      · exact ⟨10, hleaf _ hs⟩
      · exact ⟨11, hleaf _ hs⟩
      · exact ⟨12, hleaf _ hs⟩
      · exact ⟨13, hleaf _ hs⟩
      · exact ⟨14, hleaf _ hs⟩
    · exact ⟨0, h01, h5, h21, h⟩
    · rcases hcomposite 𝔄 L hst h01 hx hsi h with h | h | h | ⟨i, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · fin_cases i
        exacts [h.elim (fun h => ⟨5, h⟩) fun h => ⟨6, h⟩, h.elim (fun h => ⟨7, h⟩) fun h => ⟨8, h⟩]
  · intro i 𝔄 𝔅 _ _ _ _ _ _ _ _ L L' hst hst' h h'
    fin_cases i
    · exact isomorphic_of_hasHeavyPair hst h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hst' h'.1 h'.2.1
        h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2
    · exact HasLeaf.isomorphic h h' fun _ _ _ _ _ _ _ _ => isomorphic_of_suThreeFourLeaf _ _
    · exact hF 𝔄 𝔅 L L' h h'
    · exact isomorphic_of_isomorphic_dual (hF L.dualCarrier L'.dualCarrier L.dual L'.dual h h')
    · exact HasLeaf.isomorphic h h' fun _ _ _ _ _ _ _ _ => isomorphic_of_tensorLeaf _ _
    · exact hp 0 𝔄 𝔅 L L' h h'
    · exact isomorphic_of_isomorphic_dual (hp 0 L.dualCarrier L'.dualCarrier L.dual L'.dual h h')
    · exact hp 1 𝔄 𝔅 L L' h h'
    · exact isomorphic_of_isomorphic_dual (hp 1 L.dualCarrier L'.dualCarrier L.dual L'.dual h h')
    · exact HasLeaf.isomorphic h h' fun _ _ _ _ _ _ _ _ => isomorphic_of_twoDTwoLeaf _ _
    · exact HasLeaf.isomorphic h h' fun _ _ _ _ _ _ _ _ => isomorphic_of_twoDTwoDualLeaf _ _
    · exact HasLeaf.isomorphic h h' fun _ _ _ _ _ _ _ _ => isomorphic_of_q3333Leaf _ _
    · exact HasLeaf.isomorphic h h' fun _ _ _ _ _ _ _ _ => isomorphic_of_cyclicSpokeLeaf _ _
    · exact HasLeaf.isomorphic h h' fun _ _ _ _ _ _ _ _ => isomorphic_of_cyclicSpokeDualLeaf _ _
    · exact HasLeaf.isomorphic h h' fun _ _ _ _ _ _ _ _ => isomorphic_of_q4442Leaf _ _

end FarTopology.Subfactor
