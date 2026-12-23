import Canon.Quantum.Entropy
import Canon.Quantum.GroundSpace
import Canon.StringNet.SplitEdge
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.OrthonormalFamily
import Canon.TensorCat.UnitarySpherical

/-!
# Topological entanglement entropy of string-net ground states: statement
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

/-- Topological entanglement entropy of Levin–Wen ground states. Let `C` be a unitary fusion
category with its canonical spherical structure. Its dimensions `d`
are positive, `D = ∑ d²`, and the squared dimensions of the simple objects of the Drinfeld centre
sum to `D²`. For a trivalent
graph `Γ` on the sphere with discs as faces, in the model with split links written with any
orthonormal bases of the vertex spaces, the ground state is unique up to a scalar, and for a set
`R` of vertices of a disc, both sides non-empty and connected, crossed by `n ≥ 2` links, the
entropy of the ground state on the vertices of `R` with their half-edges is `α n - log D`, where
`α = -∑ (d² / D) log (d / D)`: so `γ = log D`.

Catalogue: qt-thm-w-topological-entanglement-entropy-of-levinwen-str
Convention: a disc whose boundary crosses links only at midpoints, each at most once, is given by the set `R` of vertices in it, with both sides connected through links inside them; the links it crosses are those from `R` to its complement.
First proved or stated (we believe): Levin, Wen (2006), Detecting topological order in a ground state wave function (entropy formula); Müger (2003), From subfactors to categories and topology II: The quantum double of tensor categories and subfactors (dimension of the Drinfeld centre). -/
theorem levinWen_topologicalEntanglementEntropy
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
    [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
    {D V E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype F] (Γ : CombinatorialMapB D V E F) (hΓ : Γ.HasGenus 0)
    (h3 : ∀ v, Nat.card {h : D // Γ.vert h = v} = 3)
    (o : {o : D → Bool // ∀ h, o (Γ.dual.flip h) = !o h})
    (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) :
    (∃ B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W),
      ∀ W, IsOrthonormalFamily (B W)) ∧
    ((∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear ℂ (DrinfeldCenter C)),
      DrinfeldCenter.IsInherited ℂ C)) ∧
    ∃ d : SimpleClass C → ℝ, (∀ k, 0 < d k) ∧
      (∀ k, (d k : ℂ) • 𝟙 (𝟙_ C) = PivotalCategoryB.dim k.out) ∧
      (∀ [Preadditive (DrinfeldCenter C)] [Linear ℂ (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited ℂ C → ∃ dZ : SimpleClass (DrinfeldCenter C) → ℝ,
          (∀ a, (dZ a : ℂ) • 𝟙 (𝟙_ (DrinfeldCenter C)) = PivotalCategoryB.dim a.out) ∧
          Real.sqrt (∑ᶠ a, dZ a ^ 2) = ∑ᶠ k, d k ^ 2) ∧
      ∀ B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
          ∀ W, IsOrthonormalFamily (B W)},
        Module.finrank ℂ (Quantum.groundSpace (latticeHamiltonian Γ o first B true)) = 1 ∧
        ∀ ψ ∈ Quantum.groundSpace (latticeHamiltonian Γ o first B true), ‖ψ‖ = 1 →
          ∀ R : Finset V, R.Nonempty → Rᶜ.Nonempty →
            (∀ v ∈ R, ∀ w ∈ R, ∃ γ, Γ.IsPath γ v w ∧
              ∀ x ∈ γ, Γ.vert x ∈ R ∧ Γ.vert (Γ.flip x) ∈ R) →
            (∀ v ∉ R, ∀ w ∉ R, ∃ γ, Γ.IsPath γ v w ∧
              ∀ x ∈ γ, Γ.vert x ∉ R ∧ Γ.vert (Γ.flip x) ∉ R) →
            ∀ n : ℕ, n = {h : D | Γ.vert h ∈ R ∧ Γ.vert (Γ.flip h) ∉ R}.ncard → 2 ≤ n →
              Quantum.vonNeumannEntropy (Quantum.reducedState
                  ((Finset.univ.filter fun h => Γ.vert h ∈ R).disjSum R) ψ) =
                (-∑ᶠ k, d k ^ 2 / (∑ᶠ j, d j ^ 2) * Real.log (d k / ∑ᶠ j, d j ^ 2)) * n -
                  Real.log (∑ᶠ k, d k ^ 2) :=
  sorry

end StringNet
