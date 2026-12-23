import Canon.Skein.Cluster.Ensemble.Lattice


noncomputable section

open CategoryTheory AlgebraicGeometry Module

namespace ClusterAlgebra

namespace FeedLattice

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ]
  (L : FeedLattice I Λ)

def dualMutationAut (k : I) : L.dualLattice ≃ₗ[ℤ] L.dualLattice :=
  let f := L.quasidualBasis
  let c : I → ℤ := fun b => max (-L.toFeed.ε k b) 0
  let t := f.constr ℤ fun j => if j = k then -f k + ∑ b, c b • f b else f j
  LinearEquiv.ofInvolutive t fun x => LinearMap.congr_fun
    (show t ∘ₗ t = LinearMap.id from f.ext fun j => by
      have ht : ∀ b, t (f b) = if b = k then -f k + ∑ b, c b • f b else f b :=
        fun b => f.constr_basis ℤ _ b
      have hc : c k = 0 := by
        have h := L.toFeed.skew k k
        have h0 : L.toFeed.ε k k = 0 := (mul_eq_zero.1 (by linarith :
          L.toFeed.ε k k * L.toFeed.d k = 0)).resolve_right (L.toFeed.d_pos k).ne'
        simp only [c, h0, neg_zero, max_self]
      have hs : ∑ b, c b • t (f b) = ∑ b, c b • f b := Finset.sum_congr rfl fun b _ => by
        by_cases hb : b = k
        · rw [hb, hc, zero_smul, zero_smul]
        · rw [ht, if_neg hb]
      by_cases h : j = k
      · rw [LinearMap.comp_apply, LinearMap.id_apply, ht, if_pos h, map_add, map_neg, ht,
          if_pos rfl, map_sum]
        simp only [map_smul, hs, h]
        abel
      · rw [LinearMap.comp_apply, LinearMap.id_apply, ht, if_neg h, ht, if_neg h]) x

end FeedLattice

namespace Feed

variable {I : Type} [Fintype I] [DecidableEq I]

def basisChangeX (i : Feed I) (k : I) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  (i.mutate k).toFeedLattice.basis.equiv (i.toFeedLattice.mutatedBasis k) (Equiv.refl I)

def basisChangeDual (i : Feed I) (k : I) :
    (i.mutate k).toFeedLattice.dualLattice ≃ₗ[ℤ] i.toFeedLattice.dualLattice :=
  (i.mutate k).toFeedLattice.quasidualBasis.equiv
    (i.toFeedLattice.quasidualBasis.map (i.toFeedLattice.dualMutationAut k)) (Equiv.refl I)

def basisChangeD (i : Feed I) (k : I) :
    (i.mutate k).toFeedLattice.DoubleLattice ≃ₗ[ℤ] i.toFeedLattice.DoubleLattice :=
  (i.mutate k).toFeedLattice.doubleBasis.equiv ((i.toFeedLattice.mutatedBasis k).prod
    (i.toFeedLattice.quasidualBasis.map (i.toFeedLattice.dualMutationAut k))) (Equiv.refl _)

def mutationIsoX (i : Feed I) (k : I) :
    i.toFeedLattice.torusX ≅ (i.mutate k).toFeedLattice.torusX :=
  torusOfLattice.isoOfAddEquiv
    (i.basisChangeX k).toAddEquiv

def mutationIsoA (i : Feed I) (k : I) :
    i.toFeedLattice.torusA ≅ (i.mutate k).toFeedLattice.torusA :=
  torusOfLattice.isoOfAddEquiv
    (i.basisChangeDual k).toAddEquiv

def mutationIsoD (i : Feed I) (k : I) :
    i.toFeedLattice.torusD ≅ (i.mutate k).toFeedLattice.torusD :=
  torusOfLattice.isoOfAddEquiv
    (i.basisChangeD k).toAddEquiv

variable {K : Type*} [Field K]

def monomialPlus (i : Feed I) (k : I) (x : I → K) : K := ∏ j, x j ^ (i.ε k j).toNat

def monomialMinus (i : Feed I) (k : I) (x : I → K) : K := ∏ j, x j ^ (-i.ε k j).toNat

/-- The birational automorphism `μ♯_k` of the torus of the coordinates `A_j` of a feed, on
points with values in a field: it keeps every coordinate but `A_k`, and sends `A_k` to
`A_k (1 + A_k⁺ / A_k⁻)⁻¹`.

See more: fock-goncharov-quantum-dilogarithm p.20
See more: fock-goncharov-quantum-dilogarithm p.19
See more: fock-goncharov-quantum-dilogarithm p.20
Convention: the map is defined where the coordinates and `A_k⁺ + A_k⁻` are non-zero; elsewhere in `K^I`, outside its domain, the same formula gives a default value, with `a / 0 = 0`. -/
def mutateASharp (i : Feed I) (k : I) (x : I → K) : I → K :=
  Function.update x k (x k * (1 + i.monomialPlus k x / i.monomialMinus k x)⁻¹)

/-- The isomorphism `μ'_k` from the torus of the coordinates `A_j` of a feed to that of the
mutated feed, on points with values in a field and in the coordinates indexed by the same `I`:
`A'_k = A_k⁻ / A_k`, the other coordinates being kept.

See more: fock-goncharov-quantum-dilogarithm p.20
See more: fock-goncharov-quantum-dilogarithm p.19
See more: fock-goncharov-quantum-dilogarithm p.20
Convention: the map is read on the torus, the points with non-zero coordinates; elsewhere in `K^I`, outside its domain, the same formula gives a default value, with `a / 0 = 0`. -/
def mutateAPrime (i : Feed I) (k : I) (x : I → K) : I → K :=
  Function.update x k (i.monomialMinus k x / x k)

def mutateXSharp (i : Feed I) (k : I) (x : I → K) : I → K :=
  fun a => x a * (1 + x k) ^ (-i.ε a k)

def mutateXPrime (i : Feed I) (k : I) (x : I → K) : I → K :=
  fun a => if a = k then (x k)⁻¹ else x a * x k ^ (i.ε a k).toNat

def mutateDSharp (i : Feed I) (k : I) (p : (I → K) × (I → K)) : (I → K) × (I → K) :=
  (Function.update p.1 k (p.1 k * (1 + p.2 k) * (1 + i.tildeX p.2 p.1 k)⁻¹), i.mutateXSharp k p.2)

def mutateDPrime (i : Feed I) (k : I) (p : (I → K) × (I → K)) : (I → K) × (I → K) :=
  (Function.update p.1 k (i.monomialMinus k p.1 / p.1 k), i.mutateXPrime k p.2)

end Feed

end ClusterAlgebra
