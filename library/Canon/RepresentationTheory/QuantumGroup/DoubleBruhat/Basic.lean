import Canon.RepresentationTheory.QuantumGroup.HabiroLe.KillingForm
import Canon.LinearAlgebra.RootSystem.GeneralizedCartan


noncomputable section
open Module

def Subgroup.borelOfRootSubgroups {G I : Type*} [Group G] (H : Subgroup G) (U : I → Subgroup G) :
    Subgroup G :=
  H ⊔ ⨆ i, U i

namespace Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)

def simpleCorootReflection (i : I) (c : I → ℤ) : I → ℤ :=
  c - (∑ j, c j * A j i) • Pi.single i 1

def wordCoroot (w : List I) (n : Fin w.length) : I → ℤ :=
  (w.drop (n + 1)).foldl (fun c j => A.simpleCorootReflection j c) (Pi.single w[n] 1)

namespace Realization
variable {A} {K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  (R : A.Realization K H) (hA : A.IsGeneralizedCartan)

def IsAdaptedDoubleWord (u v : R.weylGroup hA) (i : DoubleWord I) : Prop :=
  (∀ j : I, (i.take (Fintype.card I)).count (1, j) = 1) ∧
    R.IsReducedWordFor hA u v (i.drop (Fintype.card I))

end Realization
end Matrix

namespace QuantumGroup

def Gen.signedE {I : Type} (a : ℤˣ × I) : Gen I := if a.1 = 1 then .E a.2 else .F a.2

namespace UqAt
variable {k : Type*} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)

def torusSubalgebra : Subalgebra k (UqAt A d q) :=
  Algebra.adjoin k (Set.range (fun i => gen A d q (.K i)) ∪ Set.range fun i => gen A d q (.Kinv i))

def signedSubalgebra (a : ℤˣ × I) : Subalgebra k (UqAt A d q) :=
  torusSubalgebra A d q ⊔ Algebra.adjoin k {gen A d q (Gen.signedE a)}

def doubleWordSubspace (w : DoubleWord I) : Submodule k (UqAt A d q) :=
  Subalgebra.toSubmodule (torusSubalgebra A d q) *
    (w.map fun a => Subalgebra.toSubmodule (signedSubalgebra A d q a)).prod

def doubleBruhatSubspace [Fintype I] {K H : Type*} [Field K] [CharZero K] [AddCommGroup H]
    [Module K H] (R : A.Realization K H) (hA : A.IsGeneralizedCartan) (u v : R.weylGroup hA) :
    Submodule k (UqAt A d q) :=
  ⨆ (i : DoubleWord I) (_ : R.IsReducedWordFor hA u v i), doubleWordSubspace A d q i

structure Transpose where
  toAlgHom : UqAt A d q →ₐ[k] (UqAt A d q)ᵐᵒᵖ
  map_E (i : I) : toAlgHom (gen A d q (.E i)) = MulOpposite.op (gen A d q (.F i))
  map_F (i : I) : toAlgHom (gen A d q (.F i)) = MulOpposite.op (gen A d q (.E i))
  map_K (i : I) : toAlgHom (gen A d q (.K i)) = MulOpposite.op (gen A d q (.K i))

def Transpose.action {A : Matrix I I ℤ} {d : I → ℕ} {q : kˣ} (T : Transpose A d q)
    (X Y : UqAt A d q) :
    (UqAt A d q → k) →ₗ[k] (UqAt A d q → k) :=
  LinearMap.funLeft k k fun u => (T.toAlgHom X).unop * u * Y

end UqAt

section Cell
variable {k : Type*} [Field k] {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ)
  (q : kˣ)
  {K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H] (R : A.Realization K H)
  (hA : A.IsGeneralizedCartan)

def Uvrat.quantumMinor (iu jv : List I) (l : I → ℕ) (Δ : Uvrat k A d → RatFunc k) :
    Uvrat k A d → RatFunc k := fun x =>
  Δ ((List.ofFn fun n : Fin iu.length => Uvrat.dividedPower k A d (.E iu[n])
      (∑ j, A.wordCoroot iu n j * l j).toNat).reverse.prod * x *
    (List.ofFn fun n : Fin jv.length => Uvrat.dividedPower k A d (.F jv[n])
      (∑ j, A.wordCoroot jv n j * l j).toNat).prod)

def doubleBruhatIdeal (u v : R.weylGroup hA) : Submodule k (matrixCoefficientSpan A d q) :=
  ⨅ x ∈ UqAt.doubleBruhatSubspace A d q R hA u v,
    LinearMap.ker ((LinearMap.proj (R := k) (φ := fun _ : UqAt A d q => k) x).comp
      (matrixCoefficientSpan A d q).subtype)

abbrev ClosedDoubleBruhatCell (u v : R.weylGroup hA) : Type _ :=
  matrixCoefficientSpan A d q ⧸ doubleBruhatIdeal A d q R hA u v

def closedDoubleBruhatProj (u v : R.weylGroup hA) :
    matrixCoefficientSpan A d q →ₗ[k] ClosedDoubleBruhatCell A d q R hA u v :=
  Submodule.mkQ _

end Cell
end QuantumGroup
