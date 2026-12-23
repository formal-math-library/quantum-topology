import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.LinearAlgebra.Trace

open Finset

namespace QuantumGroup

section QuantumInteger

variable {R : Type*} [CommRing R]

def rootParameter {Q : Type*} [AddCommGroup Q] (v : Rˣ) (B : Q →+ Q →+ ℤ) (γ : Q) : Rˣ :=
  v ^ (B γ γ / 2)

end QuantumInteger

section Sl2

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]

def cartanFallingProd (v : Fˣ) (K : Aˣ) (a : ℤ) (i : ℕ) : A :=
  ∏ j ∈ range i, ((v : F) - ((v⁻¹ : Fˣ) : F))⁻¹ •
    (((v ^ (a - j) : Fˣ) : F) • (K : A) - ((v ^ (-a + j) : Fˣ) : F) • ((K⁻¹ : Aˣ) : A))

def sl2StructureFunction (v : Fˣ) (K : Aˣ) (m : ℕ) (k : ℤ) (n m' : ℕ) (k' : ℤ) (n' i : ℕ) : A :=
  (((v ^ (2 * k * ((i : ℤ) - m') + 2 * k' * ((i : ℤ) - n)) : Fˣ) : F) * balancedBinomial v n i *
      balancedBinomial v m' i * balancedFactorial v i) •
    (cartanFallingProd v K (2 * i - n - m') i * ((K ^ (k + k') : Aˣ) : A))

end Sl2

section SkewDerivation

variable {F ι Q U : Type*} [Field F] [DecidableEq ι] [AddCommGroup Q] [DecidableEq Q] [Ring U]
  [Algebra F U]

structure IsSkewDerivationPair (v : Fˣ) (B : Q →+ Q →+ ℤ) (simpleRoot : ι → Q)
    (𝒰 : Q → Submodule F U) [SetLike.GradedMonoid 𝒰] (gen : ι → U) (α : ι) (r r' : U →ₗ[F] U) :
    Prop where
  isInternal : DirectSum.IsInternal 𝒰
  gen_mem : ∀ β, gen β ∈ 𝒰 (simpleRoot β)
  map_mul : ∀ μ ν x y, x ∈ 𝒰 μ → y ∈ 𝒰 ν →
    r (x * y) = r x * y + ((v ^ B (simpleRoot α) μ : Fˣ) : F) • (x * r y)
  map_mul' : ∀ μ ν x y, x ∈ 𝒰 μ → y ∈ 𝒰 ν →
    r' (x * y) = x * r' y + ((v ^ B (simpleRoot α) ν : Fˣ) : F) • (r' x * y)
  map_gen : ∀ β, r (gen β) = if β = α then 1 else 0
  map_gen' : ∀ β, r' (gen β) = if β = α then 1 else 0

end SkewDerivation

section QuantumTrace

variable {R U : Type*} [CommRing R] [Ring U] [Algebra R U]

noncomputable def quantumTrace (V : Type*) [AddCommGroup V] [Module U V] [Module R V]
    [IsScalarTower R U V] (K2ρ : Uˣ) (x : U) : R :=
  LinearMap.trace R V (Module.toModuleEnd R V (x * ((K2ρ⁻¹ : Uˣ) : U)))

end QuantumTrace

section QuantumTraceUqAt

variable {k : Type*} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)

def UqAt.unitK (i : I) : (UqAt A d q)ˣ where
  val := UqAt.gen A d q (.K i)
  inv := UqAt.gen A d q (.Kinv i)
  val_inv := by
    rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel k (UqAt.Rel.K_Kinv i), map_one]
  inv_val := by
    rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel k (UqAt.Rel.Kinv_K i), map_one]

noncomputable def UqAt.cartanUnit [Fintype I] (μ : I → ℤ) : (UqAt A d q)ˣ :=
  ((Finset.univ : Finset I).toList.map fun i => UqAt.unitK A d q i ^ μ i).prod

noncomputable def quantumTraceUqAt [Fintype I] (V : Type*) [AddCommGroup V]
    [Module (UqAt A d q) V] [Module k V] [IsScalarTower k (UqAt A d q) V]
    (c : I → ℤ) (_hc : ∀ i, ∑ j, A i j * c j = 2) (x : UqAt A d q) : k :=
  quantumTrace V (UqAt.cartanUnit A d q c) x

end QuantumTraceUqAt

noncomputable def _root_.Algebra.structureConstants {R A ι : Type*} [CommRing R] [Ring A]
    [Algebra R A] (x : Module.Basis ι R A) (σ σ' σ'' : ι) : R :=
  x.repr (x σ * x σ') σ''

end QuantumGroup
