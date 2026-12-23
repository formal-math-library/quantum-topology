import Canon.AlgebraicTopology.CharacteristicClass.Chern
import Canon.Geometry.Manifold.Instances.Grassmannian
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.TensorProduct.Basic


open Bundle MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Grassmannian

variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (k : ℕ)

abbrev orthogonalBundle (V : Grassmannian ℂ W k) : Type := (V.1)ᗮ

local instance orthogonalBundle.TotalSpace.topologicalSpace {F : Type*} :
    TopologicalSpace (TotalSpace F (orthogonalBundle W k)) :=
  TopologicalSpace.induced (fun p => (p.proj, (p.snd : W))) inferInstance

variable {T : OrdinaryCohomologyWithCup.{0} ℤ}

def tautologicalChernClass (c : ChernClasses T) (i : ℕ)
    [FiberBundle (EuclideanSpace ℂ (Fin k)) (Tautological ℂ W k)]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin k)) (Tautological ℂ W k)] :=
  c.chernClass i k (Tautological ℂ W k)

def orthogonalChernClass [FiniteDimensional ℂ W] (c : ChernClasses T) (j : ℕ)
    [FiberBundle (EuclideanSpace ℂ (Fin (Module.finrank ℂ W - k))) (orthogonalBundle W k)]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ W - k))) (orthogonalBundle W k)] :=
  c.chernClass j (Module.finrank ℂ W - k) (orthogonalBundle W k)

end Grassmannian

variable (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]

abbrev PartialFlag (k m : ℕ) : Type _ :=
  {p : Grassmannian K V k × Grassmannian K V m // p.1.1 ≤ p.2.1}

abbrev IteratedFlag {r : ℕ} (ks : Fin (r + 1) → ℕ) : Type _ :=
  {F : (i : Fin (r + 1)) → Grassmannian K V (ks i) //
    ∀ i : Fin r, (F i.castSucc).1 ≤ (F i.succ).1 ∨ (F i.succ).1 ≤ (F i.castSucc).1}

namespace Grassmannian

def chernPoly {σ : Type} {r : ℕ} (f : Fin r → σ) : Polynomial (MvPolynomial σ ℚ) :=
  1 + ∑ i : Fin r, Polynomial.C (X (f i)) * Polynomial.X ^ (i.1 + 1)

def whitneyIdeal {σ : Type} (P : Polynomial (MvPolynomial σ ℚ)) : Ideal (MvPolynomial σ ℚ) :=
  Ideal.span {a | ∃ g, 0 < g ∧ a = P.coeff g}

abbrev Cohomology (N k : ℕ) : Type :=
  MvPolynomial (Fin k ⊕ Fin (N - k)) ℚ ⧸ if k ≤ N then
    whitneyIdeal (chernPoly (Sum.inl : Fin k → Fin k ⊕ Fin (N - k)) * chernPoly Sum.inr) else ⊤

def weight (N k : ℕ) : ℤ := 2 * k - N

def Cohomology.x (N k j : ℕ) : Cohomology N k :=
  if hj : j = 0 then 1 else
    if h : j ≤ k then Ideal.Quotient.mk _ (X (.inl ⟨j - 1, by omega⟩)) else 0

def Cohomology.y (N k j : ℕ) : Cohomology N k :=
  if hj : j = 0 then 1 else
    if h : j ≤ N - k then Ideal.Quotient.mk _ (X (.inr ⟨j - 1, by omega⟩)) else 0

end Grassmannian

open Grassmannian

abbrev FlagCohomology (N k m : ℕ) : Type :=
  MvPolynomial (Fin k ⊕ Fin (m - k) ⊕ Fin (N - m)) ℚ ⧸ if k ≤ m ∧ m ≤ N then
    whitneyIdeal (chernPoly (Sum.inl : Fin k → Fin k ⊕ Fin (m - k) ⊕ Fin (N - m)) *
      chernPoly (fun a : Fin (m - k) => (.inr (.inl a) : Fin k ⊕ Fin (m - k) ⊕ Fin (N - m))) *
      chernPoly (fun b : Fin (N - m) => (.inr (.inr b) : Fin k ⊕ Fin (m - k) ⊕ Fin (N - m))))
    else ⊤

namespace FlagCohomology

def xi (N k : ℕ) : FlagCohomology N k (k + 1) :=
  Ideal.Quotient.mk _ (X (.inr (.inl ⟨0, by omega⟩)))

def structureMaps (N k m : ℕ) :
    (Cohomology N k →+* FlagCohomology N k m) × (Cohomology N m →+* FlagCohomology N k m) :=
  let x := chernPoly (Sum.inl : Fin k → Fin k ⊕ Fin (m - k) ⊕ Fin (N - m))
  let z := chernPoly (fun a : Fin (m - k) => (.inr (.inl a) : Fin k ⊕ Fin (m - k) ⊕ Fin (N - m)))
  let y := chernPoly (fun b : Fin (N - m) => (.inr (.inr b) : Fin k ⊕ Fin (m - k) ⊕ Fin (N - m)))
  have hcx : ∀ {σ : Type} {r : ℕ} (f : Fin r → σ), chernPoly f =
      1 + ∑ i : Fin r, Polynomial.C (X (f i)) * Polynomial.X ^ (i.1 + 1) := fun f => by
    simp only [chernPoly, Polynomial.C_mul_X_pow_eq_monomial]
  have hcp : ∀ {σ : Type} {r : ℕ} (f : Fin r → σ),
      chernPoly f = 1 + ∑ i : Fin r, Polynomial.monomial (i.1 + 1) (X (f i)) := fun f => by
    rw [hcx]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have h0 : ∀ {σ : Type} {r : ℕ} (f : Fin r → σ), (chernPoly f).coeff 0 = 1 := fun f => by
    simp only [hcp, Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Nat.add_one_ne_zero, if_false, Finset.sum_const_zero, add_zero]
  have hd : ∀ {σ : Type} {r : ℕ} (f : Fin r → σ), (chernPoly f).natDegree ≤ r := fun f => by
    rw [hcp]
    exact Polynomial.natDegree_add_le_of_degree_le
      (by simp only [Polynomial.natDegree_one, zero_le]) (Polynomial.natDegree_sum_le_of_forall_le
        _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans i.2)
  have hrec : ∀ {σ : Type} (r : ℕ) (Q : Polynomial (MvPolynomial σ ℚ)), Q.coeff 0 = 1 →
      Q.natDegree ≤ r → 1 + ∑ i : Fin r, Polynomial.C (Q.coeff (i.1 + 1)) *
        Polynomial.X ^ (i.1 + 1) = Q := fun r Q hQ hr => by
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hr), Finset.sum_range_succ']
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (Q.coeff (i + 1)) *
      Polynomial.X ^ (i + 1)), hQ, pow_zero, map_one, mul_one, add_comm]
  have hmap : ∀ {σ : Type} {r : ℕ} (f : Fin r → σ) (φ : MvPolynomial σ ℚ →+* _),
      (chernPoly f).map φ = 1 + ∑ i : Fin r, Polynomial.C (φ (X (f i))) *
        Polynomial.X ^ (i.1 + 1) := fun f φ => by
    simp only [hcp, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
      Polynomial.map_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  have hw : ∀ {σ : Type} (P : Polynomial (MvPolynomial σ ℚ)) (φ : MvPolynomial σ ℚ →+* _),
      P.map φ = x * z * y → whitneyIdeal P ≤ Ideal.comap φ (whitneyIdeal (x * z * y)) :=
    fun P φ h => Ideal.span_le.2 fun _ ⟨g, hg, he⟩ => by
      rw [he, SetLike.mem_coe, Ideal.mem_comap, ← Polynomial.coeff_map, h]
      exact Ideal.subset_span ⟨g, hg, rfl⟩
  let lift : ∀ {σ : Type} (I : Ideal (MvPolynomial σ ℚ))
      (φ : MvPolynomial σ ℚ →+* MvPolynomial (Fin k ⊕ Fin (m - k) ⊕ Fin (N - m)) ℚ),
      (k ≤ m ∧ m ≤ N → I ≤ Ideal.comap φ (whitneyIdeal (x * z * y))) →
      (MvPolynomial σ ℚ ⧸ I →+* FlagCohomology N k m) :=
    fun I φ h => Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp φ) fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      split_ifs with hkm
      · exact h (by omega) ha
      · exact Submodule.mem_top
  (lift _ (aeval (R := ℚ) (Sum.elim (fun i => X (.inl i))
      fun j : Fin (N - k) => (z * y).coeff (j.1 + 1))).toRingHom
      fun h => by
        split_ifs with hc
        · refine hw _ _ ?_
          rw [Polynomial.map_mul, hmap, hmap]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl,
            Sum.elim_inr]
          rw [hrec (N - k) (z * y) (by rw [Polynomial.mul_coeff_zero, h0, h0, one_mul])
            (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hd _) (hd _)).trans (by omega))),
            ← mul_assoc, ← hcx (Sum.inl : Fin k → Fin k ⊕ Fin (m - k) ⊕ Fin (N - m))]
        · exact (hc (by omega)).elim,
    lift _ (aeval (R := ℚ) (Sum.elim (fun i : Fin m => (x * z).coeff (i.1 + 1))
      fun j => X (.inr (.inr j)))).toRingHom
      fun h => by
        split_ifs with hc
        · refine hw _ _ ?_
          rw [Polynomial.map_mul, hmap, hmap]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl,
            Sum.elim_inr]
          rw [hrec m (x * z) (by rw [Polynomial.mul_coeff_zero, h0, h0, one_mul])
            (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hd _) (hd _)).trans (by omega))),
            ← hcx (fun b : Fin (N - m) => (.inr (.inr b) : Fin k ⊕ Fin (m - k) ⊕ Fin (N - m)))]
        · exact (hc (by omega)).elim)

def fromSmall (N k m : ℕ) : Cohomology N k →+* FlagCohomology N k m := (structureMaps N k m).1

def fromLarge (N k m : ℕ) : Cohomology N m →+* FlagCohomology N k m := (structureMaps N k m).2

def bimodule (N a b : ℕ) :
    Σ R : CommRingCat.{0}, (Cohomology N a →+* R) × (Cohomology N b →+* R) :=
  if a ≤ b then ⟨CommRingCat.of (FlagCohomology N a b), fromSmall N a b, fromLarge N a b⟩
  else ⟨CommRingCat.of (FlagCohomology N b a), fromLarge N b a, fromSmall N b a⟩

def iterated (N : ℕ) : (k : ℕ) → (ks : List ℕ) → Σ R : CommRingCat.{0},
    (Cohomology N k →+* R) × (Cohomology N ((k :: ks).getLast (List.cons_ne_nil k ks)) →+* R)
  | k, [] => ⟨CommRingCat.of (Cohomology N k), RingHom.id _, RingHom.id _⟩
  | k, k' :: ks =>
    letI := (bimodule N k k').2.2.toAlgebra
    letI := (iterated N k' ks).2.1.toAlgebra
    ⟨CommRingCat.of ((bimodule N k k').1 ⊗[Cohomology N k'] (iterated N k' ks).1),
      Algebra.TensorProduct.includeLeftRingHom.comp (bimodule N k k').2.1,
      (Algebra.TensorProduct.includeRight (R := Cohomology N k')
        (A := (bimodule N k k').1)).toRingHom.comp (iterated N k' ks).2.2⟩

end FlagCohomology
