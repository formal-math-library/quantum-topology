import Canon.TensorCat.ModuleClassification.Statements
import Canon.Lemmas.Ostrik.LevelExistence
import Canon.Lemmas.Ostrik.LevelFamily

/-!
# Proof of the classification of module categories at level `n` by diagrams

The diagram of a module category is the fusion graph of the object of spin one half; the module
category is rebuilt from its diagram through the Temperley–Lieb generators.
-/

universe w v u v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Ostrik's Theorem 6: module categories at level `n` are classified by `A`, `D`, `E`.**

Route: as in Ostrik's section on module categories over `sl₂`, with departures. The based-module
classification of Di Francesco–Zuber and Etingof–Khovanov is replaced by the positive
eigenvector of the fusion graph (`Ostrik.exists_levelGraph`) and the list of connected graphs of
norm below `2` (`PointedGraph.isADEDiagram_of_pos_eigenvector`). Tadpoles are excluded
(`Ostrik.exists_levelEigenvector`) by the sign of the loop value `-2 cos (π/(n+2))`: the numbers on
the edges given by cup and cap come from an eigenvector with the negated eigenvalue. Existence and
uniqueness are not derived type by type from algebras in the category (conformal embeddings, the
table and Lemmas 7.5 and 7.6 of Kirillov–Ostrik, Ostrik's Claims 4 and 5 and Lemmas 7 and 8): these
numbers are determined by the graph (`Ostrik.ratio_unique`), and as the Temperley–Lieb generators
generate the endomorphisms of the powers of `V_1`
(`QuantumSl2.VerlindeCat.adjoin_range_tlEnd_eq_top`) they determine the module category
(`Ostrik.exists_equivalence_of_levelGraph`); conversely the weights of a positive eigenvector of a
diagram give an action on families of vector spaces at its vertices, well defined because the
weighted trace is non-degenerate (`Ostrik.exists_moduleCategory_of_eigenvector`). -/
theorem isADEDiagram_fusionGraph_classification_proved (n : ℕ) (hn : 1 ≤ n) (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / (n + 2))) :
    (∀ (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
        [MonoidalLeftAction (QuantumSl2.VerlindeCat s) M]
        [IsModuleCategory ℂ (QuantumSl2.VerlindeCat s) M] [IsFiniteAbelian ℂ M] [IsSemisimple M],
        IsIndecomposableModuleCategory (QuantumSl2.VerlindeCat s) M →
          ∃ (V : Type) (G : PointedGraph V), G.IsADEDiagram (n + 2) ∧
            IsFusionGraph ℂ M (QuantumSl2.VerlindeCat.spinHalf s) G.adj) ∧
      (∀ (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
        [MonoidalLeftAction (QuantumSl2.VerlindeCat s) M]
        [IsModuleCategory ℂ (QuantumSl2.VerlindeCat s) M] [IsFiniteAbelian ℂ M] [IsSemisimple M]
        (N : Type u₂) [Category.{v₂} N] [Preadditive N] [Linear ℂ N]
        [MonoidalLeftAction (QuantumSl2.VerlindeCat s) N]
        [IsModuleCategory ℂ (QuantumSl2.VerlindeCat s) N] [IsFiniteAbelian ℂ N] [IsSemisimple N],
        IsIndecomposableModuleCategory (QuantumSl2.VerlindeCat s) M →
        IsIndecomposableModuleCategory (QuantumSl2.VerlindeCat s) N →
          ∀ (V W : Type) (G : PointedGraph V) (H : PointedGraph W),
            IsFusionGraph ℂ M (QuantumSl2.VerlindeCat.spinHalf s) G.adj →
            IsFusionGraph ℂ N (QuantumSl2.VerlindeCat.spinHalf s) H.adj →
              (IsModuleEquivalent ℂ (QuantumSl2.VerlindeCat s) M N ↔
                G.UnderlyingIsomorphic H)) ∧
      ∀ (V : Type) (G : PointedGraph V), G.IsADEDiagram (n + 2) →
        ∃ (M : Type 1) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℂ M)
          (_ : MonoidalLeftAction (QuantumSl2.VerlindeCat s) M),
          IsModuleCategory ℂ (QuantumSl2.VerlindeCat s) M ∧ IsFiniteAbelian ℂ M ∧
            IsSemisimple M ∧ IsIndecomposableModuleCategory (QuantumSl2.VerlindeCat s) M ∧
            IsFusionGraph ℂ M (QuantumSl2.VerlindeCat.spinHalf s) G.adj :=
  ⟨fun _ _ _ _ _ _ _ _ hM => Ostrik.exists_isADEDiagram_isFusionGraph (K := n) hs hM,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM _ _ _ _ _ hG hH =>
      Ostrik.isModuleEquivalent_iff_underlyingIsomorphic (K := n) hs hn hM hG hH,
    fun _ G hG => Ostrik.exists_moduleCategory_of_isADEDiagram hn s hs G hG⟩

end TensorCat
