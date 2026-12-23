/-
Small perturbations of the complex structure that leave the hat complex unchanged.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Naturality.SmallPerturbation

/-!
# Small perturbations for the hat complex

The hat complex of an embedded diagram counts the discs of index one that miss the basepoint.  When
the diagram is weakly admissible their energy is bounded, though that of all discs need not be.  So
the hat complex remains unchanged under small perturbations of the complex structure and the path of
almost complex structures, as long as these discs, and those into which they can break, stay cut out
transversally.

## Main definitions

* `StatementNotions.IsHatPerturbation s D J D' J'`: the choices `(D', J')` are a small perturbation of
  `(D, J)` for the hat complex.

Its part is `StatementNotions.HasRegularHatDiscs`, the transversality of these discs.
-/

open scoped Manifold ContDiff

open FloerAnalysis HeegaardFloer

namespace StatementNotions

/-- The discs of Maslov index at most one between the tuples of `G` *into which a disc of the hat
complex can break* are cut out transversally by the path `J`, for the curves `a` and `b` and the
basepoint `z`: those whose multiplicities are not greater than those of a class of index zero or one
that misses the basepoint. -/
def HasRegularHatDiscs {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (z : S) (G : Set (SymmetricProductSpace S d))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus a) (torus b) x y), ∀ μ ≤ (1 : ℤ),
    IsMaslovIndex a b φ μ →
    (∃ x' ∈ G, ∃ y' ∈ G, ∃ ψ : WhitneyClass (torus a) (torus b) x' y',
      (IsMaslovIndex a b ψ 0 ∨ IsMaslovIndex a b ψ 1) ∧ IsClassMultiplicity a b z ψ 0 ∧
        ∀ p ∉ ⋃ i, a i ∪ b i, ∀ m n, IsClassMultiplicity a b p φ m → IsClassMultiplicity a b p ψ n →
          m ≤ n) →
      IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk a b J φ

variable {X : BasedThreeManifold}

/-- The choices `(D', J')` of a complex structure and a path for one embedded diagram are a *small
perturbation* of the choices `(D, J)` *for the hat complex* of the `Spin^c` structure `s`: a smooth
path of choices `(j_t, J^t)`, `0 ≤ t ≤ 1`, leads from the one to the other, in which every `J^t` is
nearly symmetric for `j_t` and for data that do not move, and at every `t` the discs of the complex,
those of its continuation maps and those into which they can break are cut out transversally.  Then
none of them is born and none dies on the way, and the hat complex remains unchanged.

See more: ozsvath-szabo-holomorphic-disks p.50 ; ozsvath-szabo-holomorphic-disks p.49 ; jtz-naturality-mapping-class p.98
Convention: the form for the hat flavour of `AreJoinedByRegularChoices`, which asks for all discs of index at most one; the discs without the basepoint have bounded energy on a weakly admissible diagram, so admissibility is that of the vertices; how small is said by the discs that persist, not by a distance. -/
def IsHatPerturbation (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath) : Prop :=
  ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
    (h : ∀ t, D.Surface ≃ₜ (E t).Surface) (F : ∀ t, D.SymProduct → (E t).SymProduct),
    (⟨E 0, K 0⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D, J⟩ ∧
    (⟨E 1, K 1⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D', J'⟩ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (E t).nearDiagonal (E t).metric (K t) ∧
      HasRegularHatDiscs (Set.range ∘ (E t).lower) (Set.range ∘ (E t).upper) (E t).basepoint
        (Subtype.val '' (E t).spinGenerators s) (K t)) ∧
    DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Set.Icc (0 : ℝ) 1) Set.univ ∧
    DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
      (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ

end StatementNotions
