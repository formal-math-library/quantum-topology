import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Hopf.FDRep.RibbonCategory
import Canon.FurtherTheorems.KitaevVacuum
import Canon.Quantum.Entropy
import Canon.Quantum.GroundSpace
import Canon.Quantum.KitaevMap
import Canon.TensorCat.Modular
import Canon.TensorCat.QuantumDimension
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.RepresentationTheory.FDRep

/-!
# Topological entanglement entropy of Kitaev's quantum double model: statement
-/

namespace CombinatorialMapB

open CategoryTheory MonoidalCategory

open Classical in
/-- Topological entanglement entropy of the quantum double model. Let `M` be a cell decomposition
of a closed connected oriented surface without loop edges, oriented by `o`, and `G` a finite group.
(i) On the sphere the ground space of the Hamiltonian is one-dimensional. The sphere cut into one
vertex and one face, with no edge, has no dart and so is no combinatorial map: its register is empty,
with the one labelling `Empty → G`, and (i) holds there for every self-adjoint Hamiltonian, in
particular for `-A_v - B_f`. On every surface, such as the square lattice on the torus, where the
ground space is larger, the vector `ξ₀ = ∏ A_v |e⟩` is a non-zero ground vector. (ii) Take a split
of the edges into `A` and its complement, both non-empty and connected as subgraphs, with `n` common
vertices, and a unit ground vector: any one on the sphere, a multiple of `ξ₀` on the other surfaces.
Its reduced state on `A` has exactly `|G| ^ (n - 1)` non-zero eigenvalues, all equal, and entropy
`n log |G| - log |G|`. (iii) The representations of `D(G)` form a modular category; for every
choice of an element in each conjugacy class its simple objects are labelled by a class `K` and an
irreducible representation `π` of the centraliser of that element, `π` being the part of degree
that element; the quantum dimension is `|K| dim π`, the sum of the squares is `|G| ^ 2`, and so
`γ = log |G|` is `log D`.

Catalogue: qt-thm-w-topological-entanglement-entropy-of-kitaev-s-qua
Convention: the graph with one vertex and no edge has no dart, so it enters (i) as the empty register, with an arbitrary self-adjoint Hamiltonian in place of minus the sum of its two terms; (ii) needs two edges and (iii) does not involve the graph.
First proved or stated (we believe): Levin, Wen (2006), Detecting topological order in a ground state wave function [string-net models]; Kitaev, Preskill (2006), Topological entanglement entropy [independently, field theory methods]; Cui, Ding, Han, Penington, Ranard, Rayhaun, Shangnan (2020), Kitaev's quantum double model as an error correcting code [eigenvalue count and entropy for rectangles]. -/
theorem quantumDouble_topologicalEntanglementEntropy (G : Type) [Group G] [Fintype G]
    [DecidableEq G] {D V E F : Type} [Finite D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] (M : CombinatorialMapB D V E F) {g : ℕ}
    (hM : M.HasGenus g)
    (hloop : ∀ d, M.vert (M.flip d) ≠ M.vert d)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) :
    (g = 0 → Module.finrank ℂ (Quantum.groundSpace (M.quantumDoubleHamiltonian o G)) = 1) ∧
    (∀ H : EuclideanSpace ℂ (Empty → G) →L[ℂ] EuclideanSpace ℂ (Empty → G), IsSelfAdjoint H →
      Module.finrank ℂ (Quantum.groundSpace H) = 1) ∧
    FurtherTheorems.KitaevVacuum.groundState M o G ∈
      Quantum.groundSpace (M.quantumDoubleHamiltonian o G) ∧
    FurtherTheorems.KitaevVacuum.groundState M o G ≠ 0 ∧
    (∀ ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G), ‖ψ‖ = 1 →
      (g = 0 ∨ ψ ∈ Submodule.span ℂ {FurtherTheorems.KitaevVacuum.groundState M o G}) →
      ∀ A : Finset E, A.Nonempty → Aᶜ.Nonempty →
      (∀ d d', M.edge d ∈ A → M.edge d' ∈ A →
        ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, M.edge x ∈ A) →
      (∀ d d', M.edge d ∉ A → M.edge d' ∉ A →
        ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, M.edge x ∉ A) →
      ∀ n : ℕ, n = {v | (∃ d, M.vert d = v ∧ M.edge d ∈ A) ∧
          ∃ d, M.vert d = v ∧ M.edge d ∉ A}.ncard →
        (∃ h : (Quantum.reducedState A ψ).IsHermitian,
          (Finset.univ.filter fun i => h.eigenvalues i ≠ 0).card = Fintype.card G ^ (n - 1) ∧
          ∀ i j, h.eigenvalues i ≠ 0 → h.eigenvalues j ≠ 0 →
            h.eigenvalues i = h.eigenvalues j) ∧
        Quantum.vonNeumannEntropy (Quantum.reducedState A ψ) =
          n * Real.log (Fintype.card G) - Real.log (Fintype.card G)) ∧
    ∃ hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ (MonoidAlgebra ℂ G))
        (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ (MonoidAlgebra ℂ G))),
      letI := (Hopf.FDRep.ribbonCategory hv).1.1
      let θ := (Hopf.FDRep.ribbonCategory hv).1.2
      let C := Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ (MonoidAlgebra ℂ G))
      TensorCat.IsModular ℂ θ ∧
      (∀ c : ConjClasses G → G, (∀ K, ConjClasses.mk (c K) = K) →
        ∃ φ : (Σ K : ConjClasses G,
            TensorCat.SimpleClass (FDRep ℂ (Subgroup.centralizer ({c K} : Set G)))) ≃
            TensorCat.SimpleClass C,
          ∀ p, TensorCat.quantumDimension ℂ θ (φ p).out =
              (Nat.card p.1.carrier * Module.finrank ℂ p.2.out : ℕ) ∧
            ∃ ι : p.2.out →ₗ[ℂ] (φ p).out.V, Function.Injective ι ∧
              LinearMap.range ι = LinearMap.range ((φ p).out.ρ
                (Hopf.DrinfeldDouble.dualInclusion ℂ (MonoidAlgebra ℂ G)
                  ((MonoidAlgebra.basis G ℂ).coord (c p.1)))) ∧
              ∀ h, ι ∘ₗ p.2.out.ρ h = (φ p).out.ρ (Hopf.DrinfeldDouble.inrBialgHom ℂ
                (MonoidAlgebra ℂ G) (MonoidAlgebra.single (h : G) 1)) ∘ₗ ι) ∧
      ∑ᶠ s : TensorCat.SimpleClass C, TensorCat.quantumDimension ℂ θ s.out ^ 2 =
        (Fintype.card G : ℂ) ^ 2 ∧
      Real.sqrt (∑ᶠ s : TensorCat.SimpleClass C,
        ‖TensorCat.quantumDimension ℂ θ s.out‖ ^ 2) = Fintype.card G :=
  sorry

end CombinatorialMapB
