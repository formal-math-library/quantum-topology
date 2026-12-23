import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Relabelling
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.ExchangeRules
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface
import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra

/-!
# Seeds that model triangulations, with their indices renamed

A seed models a triangulation when, after a renaming of the indices, it has the matrices of the
triangulation and its variables are the classes of the links on the edges. Such seeds are kept by
reindexing; in a skew field where every triangulation has a seed their monomials are those of that
seed, and over `ℤ[q^(±1/2)]` their compatibility matrix is determined by the variables.

## Main declarations

* `Canon.IdealTriangulation.IsSeedModel`;
* `Canon.QuantumSeed.compatibilityMatrix_eq_of_single`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

/-- A power of the Laurent variable, as a Laurent polynomial. -/
lemma coe_halfVariable_zpow (n : ℤ) :
    ((MarkedSurface.halfVariable ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T n := by
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih]; exact (LaurentPolynomial.T_add _ _).symm
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg]
    exact (LaurentPolynomial.T_add _ _).symm

/-- The powers of the Laurent variable are distinct. -/
lemma halfVariable_zpow_injective :
    Function.Injective fun n : ℤ => (MarkedSurface.halfVariable : ℤ[T;T⁻¹]ˣ) ^ n := by
  intro m n h
  have h' : (LaurentPolynomial.T m : ℤ[T;T⁻¹]) = LaurentPolynomial.T n := by
    rw [← coe_halfVariable_zpow, ← coe_halfVariable_zpow]; exact congrArg Units.val h
  exact AddMonoidAlgebra.single_left_injective one_ne_zero h'

namespace QuantumSeed

variable {ι ι' : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
  {ex : Finset ι} {ex' : Finset ι'}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- Two multiples of one monomial by powers of `v` agree only when the powers do. -/
lemma zpow_eq_of_smul_M_eq (S : QuantumSeed v F ex) {m n : ℤ} {α : ι → ℤ}
    (h : ((v ^ m : kˣ) : k) • S.M α = ((v ^ n : kˣ) : k) • S.M α) : v ^ m = v ^ n :=
  Units.ext (S.linearIndependent_M.smul_left_injective α h)

/-- For a unit without torsion the variables determine the compatibility matrix. -/
theorem compatibilityMatrix_eq_of_single (hv : Function.Injective fun n : ℤ => v ^ n)
    (S : QuantumSeed v F ex) (S' : QuantumSeed v F ex') (e : ι ≃ ι')
    (hM : ∀ j, S'.M (Pi.single (e j) 1) = S.M (Pi.single j 1)) (j l : ι) :
    S'.Λ (e j) (e l) = S.Λ j l := by
  have h := S'.M_mul_comm (Pi.single (e j) 1) (Pi.single (e l) 1)
  rw [hM, hM, S.M_mul_comm, pairing_single_single, pairing_single_single, M_mul_M, smul_smul,
    smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add] at h
  have := hv (S.zpow_eq_of_smul_M_eq h)
  omega

end QuantumSeed

namespace IdealTriangulation

open MarkedSurface

variable {S : MarkedSurface} {k : Type*} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D]
  [Algebra k D] {κ : Type*} [DecidableEq κ] [Fintype κ] {ex : Finset κ}

/-- The seed `Q` models the triangulation `T` read through `ι`, its index `σ i` standing for the
`i`-th edge: it has the matrices of `T`, and the class of a link on an edge is its variable. -/
structure IsSeedModel (T : IdealTriangulation S) (ι : MullerAlgebra S k v →ₐ[k] D)
    (σ : Fin T.numEdges ≃ κ) (Q : QuantumSeed v D ex) : Prop where
  mem_iff : ∀ j, σ j ∈ ex ↔ j ∈ T.gluing.interiorEdges
  exchangeMatrix_eq : ∀ (j : Fin T.numEdges) (l : T.gluing.interiorEdges) (h : σ l ∈ ex),
    Q.B (σ j) ⟨σ l, h⟩ = T.gluing.clusterExchangeMatrix j l
  compatibilityMatrix_eq : ∀ j l, Q.Λ (σ j) (σ l) = T.gluing.orientationMatrix j l
  variable_eq : ∀ i L, T.IsEdgeLink i L →
    Q.M (Pi.single (σ i) 1) = ι (MullerAlgebra.mk k v L)

variable {T : IdealTriangulation S} {ι : MullerAlgebra S k v →ₐ[k] D}

/-- The seed of a triangulation models it. -/
lemma IsTriangulationSeed.isSeedModel {Q : QuantumSeed v D T.gluing.interiorEdges}
    (h : T.IsTriangulationSeed ι Q) : T.IsSeedModel ι (Equiv.refl _) Q :=
  ⟨fun _ => Iff.rfl, fun j l _ => by rw [h.2.1]; rfl, fun j l => by rw [h.2.2.1]; rfl,
    fun i L hL => (h.2.2.2 i).2 L hL⟩

namespace IsSeedModel

variable {σ : Fin T.numEdges ≃ κ} {Q : QuantumSeed v D ex}

/-- A reindexed model is a model. -/
lemma reindex (h : T.IsSeedModel ι σ Q) {π : Equiv.Perm κ} {Q' : QuantumSeed v D ex}
    (hπ : QuantumSeed.IsReindexing π Q Q') : T.IsSeedModel ι (σ.trans π) Q' where
  mem_iff j := (hπ.mem_iff _).trans (h.mem_iff j)
  exchangeMatrix_eq j l hl :=
    (hπ.exchangeMatrix_eq (σ j) ⟨σ l, (h.mem_iff _).2 l.2⟩ hl).trans (h.exchangeMatrix_eq j l _)
  compatibilityMatrix_eq j l :=
    (hπ.compatibilityMatrix_eq _ _).trans (h.compatibilityMatrix_eq j l)
  variable_eq i L hL := by
    rw [Equiv.trans_apply, ← QuantumSeed.single_comp_symm, hπ.frame_eq, h.variable_eq i L hL]

/-- A model has the matrices of each seed of the triangulation. -/
lemma haveRelabelledMatrices (h : T.IsSeedModel ι σ Q) {k₁ : Type*} [CommRing k₁] {v₁ : k₁ˣ}
    {D₁ : Type*} [DivisionRing D₁] [Algebra k₁ D₁] {ι₁ : MullerAlgebra S k₁ v₁ →ₐ[k₁] D₁}
    {Q₁ : QuantumSeed v₁ D₁ T.gluing.interiorEdges} (h₁ : T.IsTriangulationSeed ι₁ Q₁) :
    QuantumSeed.HaveRelabelledMatrices σ Q₁ Q where
  mem_iff := h.mem_iff
  exchangeMatrix_eq j l hl := by rw [h.exchangeMatrix_eq j l hl, h₁.2.1]
  compatibilityMatrix_eq j l := by rw [h.compatibilityMatrix_eq, h₁.2.2.1]

/-- A model has the variables of the seed of the triangulation. -/
lemma single_eq (h : T.IsSeedModel ι σ Q) {Q₁ : QuantumSeed v D T.gluing.interiorEdges}
    (h₁ : T.IsTriangulationSeed ι Q₁) (j : Fin T.numEdges) :
    Q.M (Pi.single (σ j) 1) = Q₁.M (Pi.single j 1) := by
  obtain ⟨⟨L, hL⟩, hM⟩ := h₁.2.2.2 j
  rw [h.variable_eq j L hL, hM L hL]

/-- A model has the torus of the seed of the triangulation. -/
lemma laurentTorus_le (h : T.IsSeedModel ι σ Q) {Q₁ : QuantumSeed v D T.gluing.interiorEdges}
    (h₁ : T.IsTriangulationSeed ι Q₁) : Q₁.laurentTorus ≤ Q.laurentTorus := by
  refine fun x hx => ?_
  change x ∈ Submodule.span k (Set.range Q₁.M) at hx
  refine (Submodule.span_le.2 ?_) hx
  rintro _ ⟨α, rfl⟩
  exact Submodule.subset_span
    ⟨_, (h.haveRelabelledMatrices h₁).M_eq (h.single_eq h₁) α⟩

end IsSeedModel

end IdealTriangulation

end Canon

end
