import Canon.TensorCat.ModuleClassification.Statements
import Canon.Lemmas.Ostrik.RigidAlgebra.Classification
import Canon.Lemmas.Ostrik.RigidAlgebra.Pairing
import Canon.Lemmas.QuantumSl2.VerlindePositivity

/-!
# Proof of the classification of commutative algebras in the Verlinde category of quantum `sl₂`

The algebra of a diagram is that of the internal endomorphisms of a vertex with trivial twist in
the module category with that diagram.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **The ADE classification of commutative algebras in the Verlinde category of quantum `sl₂`.**

Route: with trivial twist rigidity agrees with the bare condition on the pairing, every morphism to
the unit being a multiple of the counit and every dimension being positive
(`TensorCat.isRigidAlgebra_iff_exists_pairing`), and with being condensable
(`IsRigidAlgebra.isCondensable`, `IsCondensable.isRigidAlgebra`). So the algebra is separable, its
modules are semisimple (Theorem 3.3 of Kirillov and Ostrik,
`RightMod.isFiniteAbelian_and_isSemisimple`) and form an indecomposable module category (their
Corollary 1.7, `RightMod.isIndecomposableModuleCategory`). That the graph is a diagram of Coxeter
number `n + 2`, for which they cite Etingof and Khovanov, is
`Ostrik.exists_isADEDiagram_isFusionGraph`: the positive vector of `Ostrik.exists_levelGraph` stands
for the dimensions of their Theorem 1.18, and the sign of the loop value excludes loops.

In place of their Lemma 6.3, Theorem 6.5 and Lemma 6.6, the walk from the regular module gives the
components of the algebra (`Ostrik.exists_twistFree_walk`), and their twists exclude `D` of odd
index and `E₇` (`SmallNormGraph.not_excluded_of_twistFree`). Further departures: uniqueness comes
from that of the module category of a graph (`Ostrik.exists_equivalence_of_levelGraph`) with
vertices matched by an automorphism (`RightMod.nonempty_iso_of_regular`) instead of case
computations and the Lie algebra `G₂`, and existence takes the internal endomorphisms of a twist
free vertex in the module category of the diagram (`Ostrik.exists_moduleCategory_of_isADEDiagram`)
instead of conformal embeddings; they are commutative by the scalars of the braiding on the channels
and, for `E₈`, because the scalar of commutation of the components `10` and `28` is multiplicative
(`Ostrik.isCommMonObj_of_returnSteps`). -/
theorem isADEDiagram_rigidAlgebra_classification_proved (n : ℕ) (hn : 1 ≤ n) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (n + 2)))) :
    (∀ A : Mon (QuantumSl2.VerlindeCat s),
        (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app A.X = 𝟙 A.X →
          (IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X ↔
              IsCommMonObj A.X ∧
                Module.finrank ℂ (𝟙_ (QuantumSl2.VerlindeCat s) ⟶ A.X) = 1 ∧
                ∃ ε : A.X ⟶ 𝟙_ (QuantumSl2.VerlindeCat s),
                  ε ≠ 0 ∧ TensorCat.IsNondegeneratePairing (MonObj.mul (X := A.X) ≫ ε)) ∧
            (IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X ↔
              IsCondensable ℂ A.X)) ∧
      (∀ A : Mon (QuantumSl2.VerlindeCat s),
        IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X →
        (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app A.X = 𝟙 A.X →
          IsSemisimple (RightMod A.X) ∧
          ∃ (V : Type) (G : PointedGraph V), G.IsADEDiagram (n + 2) ∧
            (¬ ∃ m, 5 ≤ m ∧ Odd m ∧ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeD m)) ∧
            ¬ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 7) ∧
            IsFusionGraph ℂ (RightMod A.X) (QuantumSl2.VerlindeCat.spinHalf s) G.adj) ∧
      (∀ A B : Mon (QuantumSl2.VerlindeCat s),
        IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X →
        (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app A.X = 𝟙 A.X →
        IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 B.X →
        (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app B.X = 𝟙 B.X →
          ∀ (V W : Type) (G : PointedGraph V) (H : PointedGraph W),
            IsFusionGraph ℂ (RightMod A.X) (QuantumSl2.VerlindeCat.spinHalf s) G.adj →
            IsFusionGraph ℂ (RightMod B.X) (QuantumSl2.VerlindeCat.spinHalf s) H.adj →
              (Nonempty (A ≅ B) ↔ G.UnderlyingIsomorphic H)) ∧
      ∀ (V : Type) (G : PointedGraph V), G.IsADEDiagram (n + 2) →
        (¬ ∃ m, 5 ≤ m ∧ Odd m ∧ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeD m)) →
        ¬ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 7) →
          ∃ A : Mon (QuantumSl2.VerlindeCat s),
            IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X ∧
              (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app A.X = 𝟙 A.X ∧
              IsFusionGraph ℂ (RightMod A.X) (QuantumSl2.VerlindeCat.spinHalf s) G.adj :=
  have hℓ : 2 ≤ n + 2 := by omega
  have hs' : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((n + 2 : ℕ) : ℂ))) := by
    rw [hs]
    congr 1
    push_cast
    rw [show (4 : ℂ) * ((n : ℂ) + 2) = 2 * (2 * ((n : ℂ) + 2)) by ring,
      show 2 * (Real.pi : ℂ) * Complex.I = 2 * (Real.pi * Complex.I) by ring,
      mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  have := QuantumSl2.VerlindeCat.isFusion hℓ
    (QuantumSl2.VerlindeCat.isPrimitiveRoot_pow_four_of_eq_exp_four_mul hℓ hs')
  have hdim : ∀ X : QuantumSl2.VerlindeCat s, ¬Limits.IsZero X →
      ribbonScalarDim ℂ (QuantumSl2.VerlindeCat.twist s) X ≠ 0 := fun X hX => by
    obtain ⟨d, hd, h⟩ :=
      QuantumSl2.VerlindeCat.exists_one_le_ribbonDim_twist_of_eq_exp hℓ hs' X hX
    rw [ribbonScalarDim, h, endScalar_smul_id ℂ
      (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := ℂ)
        (C := QuantumSl2.VerlindeCat s)))]
    exact Complex.ofReal_ne_zero.2 (by linarith)
  ⟨fun A hθ => ⟨isRigidAlgebra_iff_exists_pairing (QuantumSl2.VerlindeCat s).2.2.2.2 hdim,
      fun h => h.isCondensable hθ,
      fun h => h.isRigidAlgebra (QuantumSl2.VerlindeCat s).2.2.2.2 hθ⟩,
    fun A hA hθ => Ostrik.isSemisimple_and_exists_diagram hs hn A hA hθ,
    fun A B hA hθA hB hθB _ _ _ _ hG hH =>
      Ostrik.nonempty_iso_iff_underlyingIsomorphic hs hn A B hA hθA hB hθB hG hH,
    fun _ _ hG hD hE => Ostrik.exists_isRigidAlgebra_isFusionGraph hs hn hG hD hE⟩

end TensorCat
