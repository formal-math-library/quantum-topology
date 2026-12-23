/-
The cup product of simplicial cochains of an ordered simplicial complex.
-/
import Canon.Published2.Topology.SimplicialCohomology
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The cup product of simplicial cochains

Let `K` be an abstract simplicial complex with a total order on its vertices.  The cup product of
two simplicial cochains is given by the formula of Alexander and Whitney, and a simplicial chain
turns it into a bilinear form on cochains.  For the fundamental cycle of an oriented closed
triangulated manifold this is the intersection pairing on the level of cochains.

## Main definitions

* `Published2.SimplicialCup.cup m p q`: the cup product of a `p`-cochain and a `q`-cochain.
* `Published2.SimplicialCup.cupPairing p q z`: the pairing `(φ, ψ) ↦ ⟨φ ∪ ψ, z⟩` of cochains.
* `Published2.SimplicialCup.cupForm p z`: the quadratic form `φ ↦ ⟨φ ∪ φ, z⟩` on cocycles.
-/

universe u v v' v'' w

noncomputable section

open Published2.SimplicialCohomology

namespace Published2.SimplicialCup

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V}

/-- The `k`-simplex spanned by the vertices `v_{j 0} < ⋯ < v_{j k}` of an `n`-simplex with the
vertices `v_0 < ⋯ < v_n`, for increasing positions `j`. -/
def face {k n : ℕ} (j : Fin (k + 1) ↪o Fin (n + 1)) (s : K.Simplex n) : K.Simplex k where
  vertices := Finset.univ.map (j.trans s.vertex).toEmbedding
  mem := (K.isRelLowerSet_faces s.mem).2
    (fun _ hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      exact s.vertex_mem (j i))
    Finset.univ_nonempty.map
  card_eq := by rw [Finset.card_map, Finset.card_fin]

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B] {C : Type v''} [AddCommGroup C] [Module R C]

/-- The **cup product of simplicial cochains** of a simplicial complex with totally ordered
vertices, for a bilinear pairing `m` of the coefficients.  On a `(p + q)`-simplex with the vertices
`v_0 < ⋯ < v_{p+q}` the product `φ ∪ ψ` has the value
`m (φ ⟨v_0, …, v_p⟩) (ψ ⟨v_p, …, v_{p+q}⟩)`.  For a ring of coefficients `m` is the
multiplication.

See more: standard notion (Friedl, Algebraic topology I - VI, Section 67.4, Definition; Møller, From singular
chains to Alexander Duality; Rognes, Lecture Notes on Algebraic Topology II (2012)) -/
def cup (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ) :
    ((K.simplicialChainComplex R).X p →ₗ[R] A) →ₗ[R]
      ((K.simplicialChainComplex R).X q →ₗ[R] B) →ₗ[R]
        ((K.simplicialChainComplex R).X (p + q) →ₗ[R] C) :=
  LinearMap.mk₂ R
    (fun φ ψ => Finsupp.linearCombination R fun s : K.Simplex (p + q) =>
      m (φ (Finsupp.single
          (face (Fin.castLEOrderEmb (Nat.succ_le_succ (Nat.le_add_right p q))) s) 1))
        (ψ (Finsupp.single (face (Fin.natAddOrderEmb p) s) 1)))
    (fun φ φ' _ => (congrArg (Finsupp.linearCombination R) (funext fun _ =>
      m.map_add₂ (φ _) (φ' _) _)).trans ((Finsupp.bilinearCombination R R).map_add _ _))
    (fun r φ _ => (congrArg (Finsupp.linearCombination R) (funext fun _ =>
      m.map_smul₂ r (φ _) _)).trans ((Finsupp.bilinearCombination R R).map_smul r _))
    (fun _ ψ ψ' => (congrArg (Finsupp.linearCombination R) (funext fun _ =>
      (m _).map_add (ψ _) (ψ' _))).trans ((Finsupp.bilinearCombination R R).map_add _ _))
    (fun r _ ψ => (congrArg (Finsupp.linearCombination R) (funext fun _ =>
      (m _).map_smul r (ψ _))).trans ((Finsupp.bilinearCombination R R).map_smul r _))

/-- The **cup product pairing on a simplicial chain** `z` of degree `p + q`: the bilinear map that
sends a simplicial `p`-cochain `φ` and a simplicial `q`-cochain `ψ` with values in the commutative
ring `R` to the value `⟨φ ∪ ψ, z⟩` of their cup product on `z`.  When `z` is the signed sum of the
top simplices of an oriented closed triangulated manifold, this is the intersection pairing on the
level of cochains.

See more: standard textbooks -/
def cupPairing (p q : ℕ) (z : (K.simplicialChainComplex R).X (p + q)) :
    ((K.simplicialChainComplex R).X p →ₗ[R] R) →ₗ[R]
      ((K.simplicialChainComplex R).X q →ₗ[R] R) →ₗ[R] R :=
  (cup (LinearMap.mul R R) p q).compr₂ (LinearMap.applyₗ z)

/-- The quadratic form `φ ↦ ⟨φ ∪ φ, z⟩` on the simplicial `p`-cocycles.

See more: standard textbooks -/
def cupForm (p : ℕ) (z : (K.simplicialChainComplex R).X (p + p)) :
    QuadraticForm R (cocycles K R R p) :=
  LinearMap.BilinMap.toQuadraticMap
    ((cupPairing p p z).domRestrict₁₂ (cocycles K R R p) (cocycles K R R p))

end Published2.SimplicialCup
