import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Data.List.Chain
import Mathlib.RingTheory.Localization.FractionRing

open MvPolynomial

namespace ClusterAlgebra

class CoefficientSemifield (P : Type*) extends CommGroup P, AddCommSemigroup P where
  add_mul : ∀ a b c : P, (a + b) * c = a * c + b * c

instance {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] :
    CoefficientSemifield (Tropical R) :=
  { (inferInstance : CommGroup (Tropical R)), (inferInstance : AddCommSemigroup (Tropical R)) with
    add_mul := fun a b c => _root_.add_mul a b c }

instance {ι : Type*} {P : ι → Type*} [∀ i, CoefficientSemifield (P i)] :
    CoefficientSemifield (∀ i, P i) :=
  { (inferInstance : CommGroup (∀ i, P i)), (inferInstance : AddCommSemigroup (∀ i, P i)) with
    add_mul := fun a b c => funext fun i => CoefficientSemifield.add_mul (a i) (b i) (c i) }

abbrev TropicalSemifield (I : Type*) : Type _ := I → Tropical ℤ

def TropicalSemifield.gen {I : Type*} [DecidableEq I] (i : I) : TropicalSemifield I :=
  Pi.mulSingle i (Tropical.trop 1)

abbrev FreeTropicalSemifield (I : Type*) : Type _ := Multiplicative (I →₀ ℤ)

noncomputable def FreeTropicalSemifield.generator {I : Type*} (i : I) :
    FreeTropicalSemifield I :=
  Multiplicative.ofAdd (Finsupp.single i 1)

noncomputable instance FreeTropicalSemifield.instCoefficientSemifield (I : Type*) :
    CoefficientSemifield (FreeTropicalSemifield I) :=
  { (inferInstance : CommGroup (Multiplicative (I →₀ ℤ))) with
    add := fun a b => Multiplicative.ofAdd (Multiplicative.toAdd a ⊓ Multiplicative.toAdd b)
    add_assoc := fun a b c => congrArg Multiplicative.ofAdd (inf_assoc _ _ _)
    add_comm := fun a b => congrArg Multiplicative.ofAdd (inf_comm _ _)
    add_mul := fun a b c => by
      ext i
      exact (min_add_add_right (α := ℤ) _ _ _).symm }

def RegularTree (I : Type*) : Type _ := {w : List I // w.IsChain (· ≠ ·)}

def RegularTree.root {I : Type*} : RegularTree I := ⟨[], List.isChain_nil⟩

def RegularTree.step {I : Type*} [DecidableEq I] (i : I) : RegularTree I → RegularTree I
  | ⟨[], _⟩ => ⟨[i], List.isChain_singleton i⟩
  | ⟨j :: w, h⟩ =>
    if hj : j = i then ⟨w, h.tail⟩ else ⟨i :: j :: w, List.isChain_cons_cons.2 ⟨Ne.symm hj, h⟩⟩

@[ext] structure ExchangeMonomial (P I : Type*) where
  coeff : P
  exp : I →₀ ℕ

def flipFamily {P I : Type*} [DecidableEq I] (M : RegularTree I → I → ExchangeMonomial P I) :
    RegularTree I → I → ExchangeMonomial P I :=
  fun t j => M (t.step j) j

variable {P I : Type*} [CommGroup P]

noncomputable def ExchangeMonomial.toMvPolynomial (m : ExchangeMonomial P I) :
    MvPolynomial I (MonoidAlgebra ℤ P) :=
  monomial m.exp (MonoidAlgebra.of ℤ P m.coeff)

variable (P I) in
abbrev AmbientField : Type _ := FractionRing (MvPolynomial I (MonoidAlgebra ℤ P))

noncomputable def AmbientField.var (i : I) : AmbientField P I :=
  algebraMap (MvPolynomial I (MonoidAlgebra ℤ P)) _ (X i)

variable [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

variable (P I) in
structure ExchangePattern where
  mono : RegularTree I → I → ExchangeMonomial P I
  exp_self : ∀ t j, (mono t j).exp j = 0
  exp_step : ∀ t j i, (mono t j).exp i ≠ 0 → (mono (t.step j) j).exp i = 0
  exp_iff : ∀ t i j, (mono t i).exp j ≠ 0 ↔ (mono (t.step i) j).exp i ≠ 0
  ratio : ∀ (t₁ : RegularTree I) (i j : I), i ≠ j →
    let t₂ := t₁.step i; let t₃ := t₂.step j; let t₄ := t₃.step i
    let x : I → AmbientField P I := AmbientField.var
    let M₀ := aeval (Function.update x i 0)
      ((mono t₂ j).toMvPolynomial + (mono t₃ j).toMvPolynomial)
    let σ := aeval (Function.update x j (M₀ / x j))
    aeval x (mono t₃ i).toMvPolynomial / aeval x (mono t₄ i).toMvPolynomial =
      σ (mono t₂ i).toMvPolynomial / σ (mono t₁ i).toMvPolynomial

namespace ExchangePattern

noncomputable def exchangePolynomial (M : ExchangePattern P I) (t : RegularTree I) (k : I) :
    MvPolynomial I (MonoidAlgebra ℤ P) :=
  (M.mono t k).toMvPolynomial + (M.mono (t.step k) k).toMvPolynomial

noncomputable def transition (M : ExchangePattern P I) (t : RegularTree I) (k : I) :
    MvPolynomial I (MonoidAlgebra ℤ P) →ₐ[MonoidAlgebra ℤ P] AmbientField P I :=
  aeval (Function.update AmbientField.var k
    (aeval AmbientField.var (M.exchangePolynomial t k) / AmbientField.var k))

noncomputable def clusterAux (M : ExchangePattern P I) :
    (w : List I) → w.IsChain (· ≠ ·) → I → AmbientField P I
  | [], _ => AmbientField.var
  | k :: w, h =>
    let x := clusterAux M w h.tail
    Function.update x k (aeval x (M.exchangePolynomial ⟨w, h.tail⟩ k) / x k)

noncomputable def cluster (M : ExchangePattern P I) (t : RegularTree I) : I → AmbientField P I :=
  M.clusterAux t.1 t.2

noncomputable def clusterAlgebra (M : ExchangePattern P I) (A : Subring (MonoidAlgebra ℤ P))
    (_hA : ∀ t j, MonoidAlgebra.of ℤ P (M.mono t j).coeff ∈ A) : Subring (AmbientField P I) :=
  Subring.closure (algebraMap _ _ '' (A : Set (MonoidAlgebra ℤ P)) ∪ ⋃ t, Set.range (M.cluster t))

end ExchangePattern

end ClusterAlgebra

namespace ClusterAlgebra.ExchangePattern

variable {P I : Type*} [CoefficientSemifield P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

def IsNormalized (M : ExchangePattern P I) : Prop :=
  ∀ t j, (M.mono t j).coeff + (M.mono (t.step j) j).coeff = 1

end ClusterAlgebra.ExchangePattern
