import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.PowerSeries.Exp


noncomputable section

open Matrix TensorProduct

namespace QuantumGroup

variable {ι R U Q : Type*} [CommRing R] [Ring U] [Algebra R U] [AddCommGroup Q]

def symmetrizedCartanForm [Fintype ι] (A : Matrix ι ι ℤ) (d : ι → ℤ) :
    (ι → ℤ) →+ (ι → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
    (fun v => u ⬝ᵥ (Matrix.of fun i j => d i * A i j) *ᵥ v) fun v w => by
      simp only [Matrix.mulVec_add, dotProduct_add]) fun u v => by
    ext w; simp only [add_dotProduct, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]

def weightPairing (q : Rˣ) (B : Q →+ Q →+ ℤ) : Q →+ Q →+ Additive Rˣ :=
  B.compr₂ (zmultiplesHom (Additive Rˣ) (Additive.ofMul q))

def pairingAnnihilator (q : Rˣ) (B : Q →+ Q →+ ℤ) : AddSubgroup Q := (weightPairing q B).ker

abbrev RootLatticeQuotient (q : Rˣ) (B : Q →+ Q →+ ℤ) : Type _ := Q ⧸ pairingAnnihilator q B

def quotientPairing (q : Rˣ) (B : Q →+ Q →+ ℤ) (hB : ∀ a b, B a b = B b a) :
    Q ⧸ pairingAnnihilator q B →+ Q ⧸ pairingAnnihilator q B →+ Additive Rˣ :=
  (QuotientAddGroup.lift _ (QuotientAddGroup.lift _ (weightPairing q B) le_rfl).flip fun b hb =>
    AddMonoidHom.mem_ker.2 <| QuotientAddGroup.addMonoidHom_ext _ <| AddMonoidHom.ext fun a => by
      show weightPairing q B a b = 0
      rw [show weightPairing q B a b = weightPairing q B b a by
        simp only [weightPairing, AddMonoidHom.compr₂_apply, hB a b]]
      exact DFunLike.congr_fun (AddMonoidHom.mem_ker.1 hb) a).flip

def cartanWeightSpace (q : Rˣ) (B : Q →+ Q →+ ℤ) (K : Multiplicative Q →* Uˣ) (α : ι → Q)
    (μ : Q) : Submodule R U :=
  ⨅ i, Module.End.eigenspace (LinearMap.mulLeft R (K (.ofAdd (α i)) : U) ∘ₗ
    LinearMap.mulRight R ((K (.ofAdd (α i)))⁻¹ : Uˣ)) ((q ^ B (α i) μ : Rˣ) : R)

def hWeightSpace [Fintype ι] (A : Matrix ι ι ℤ) (H : ι → U) (μ : ι → ℤ) : Submodule R U :=
  ⨅ i, Module.End.eigenspace (LinearMap.mulLeft R (H i) - LinearMap.mulRight R (H i))
    ((A *ᵥ μ) i : R)

abbrev annihilatorIdeal (ε : Rˣ) (B : Q →+ Q →+ ℤ) (K : Multiplicative Q →* Uˣ) : Ideal U :=
  (TwoSidedIdeal.span {x | ∃ g ∈ pairingAnnihilator ε B, x = (K (.ofAdd g) : U) - 1}).asIdeal

abbrev AnnihilatorQuotient (ε : Rˣ) (B : Q →+ Q →+ ℤ) (K : Multiplicative Q →* Uˣ) : Type _ :=
  U ⧸ annihilatorIdeal ε B K

def annihilatorLattice [Fintype ι] (A : Matrix ι ι ℤ) (d : ι → ℕ) (l : ℕ) :
    AddSubgroup (ι → ℤ) :=
  ⨅ i, (AddSubgroup.zmultiples ((if d i ∣ l then l / d i else l : ℕ) : ℤ)).comap
    (AddMonoidHom.mk' (fun u => (A *ᵥ u) i) fun u v => by
      simp only [Matrix.mulVec_add, Pi.add_apply])

def annihilatorTypeA (n l : ℕ) : AddSubgroup (Fin n → ℤ) :=
  (annihilatorLattice (CartanMatrix.A n) 1 (l.gcd (n + 1))).map
    (DistribSMul.toAddMonoidHom (Fin n → ℤ) ((l / l.gcd (n + 1) : ℕ) : ℤ))

def coefficientRing (N : ℕ) : Subalgebra ℤ (RatFunc ℚ) :=
  Algebra.adjoin ℤ {RatFunc.X, RatFunc.X⁻¹, (RatFunc.X - RatFunc.X⁻¹)⁻¹,
    (balancedFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) N)⁻¹}

def structureConstantIndex {σ : Type*} (c : σ → RatFunc ℚ) : ℕ :=
  sInf {N | 0 < N ∧ ∀ s, c s ∈ coefficientRing N}

def integralForm {U : Type*} [Ring U] [Algebra (RatFunc ℚ) U] (N : ℕ) (K : ι → Uˣ)
    (E F : ι → U) : Subalgebra (coefficientRing N) U :=
  Algebra.adjoin _ (Set.range (fun i => (K i : U)) ∪ Set.range (fun i => ((K i)⁻¹ : Uˣ)) ∪
    Set.range E ∪ Set.range F)

structure Specialization (N : ℕ) {U : Type*} [Ring U] [Algebra (RatFunc ℚ) U] (Kq : ι → Uˣ)
    (Eq Fq : ι → U) {k H Q : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup Q] (ε : kˣ)
    (B : Q →+ Q →+ ℤ) (K : Multiplicative Q →* Hˣ) (α : ι → Q) (E F : ι → H) where
  ev : coefficientRing N →+* k
  ev_X : ev ⟨RatFunc.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = ε
  toRingHom : integralForm N Kq Eq Fq →+* AnnihilatorQuotient ε B K
  map_algebraMap : ∀ c, toRingHom (algebraMap _ _ c) = algebraMap k _ (ev c)
  map_K : ∀ i, toRingHom ⟨Kq i, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩ =
    Ideal.Quotient.mkₐ k _ (K (.ofAdd (α i)) : H)
  map_E : ∀ i, toRingHom ⟨Eq i, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩ =
    Ideal.Quotient.mkₐ k _ (E i)
  map_F : ∀ i, toRingHom ⟨Fq i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ =
    Ideal.Quotient.mkₐ k _ (F i)

variable {k : Type*} [Field k] [CharZero k]

def IsHAdicExp {V : Type*} [Ring V] [Algebra (PowerSeries k) V] (x y : V) : Prop :=
  ∀ n : ℕ, ∃ z : V, y - ∑ j ∈ Finset.range n,
    (PowerSeries.C ((j.factorial : k)⁻¹) * PowerSeries.X ^ j) • x ^ j =
      ((PowerSeries.X : PowerSeries k) ^ n) • z

end QuantumGroup
