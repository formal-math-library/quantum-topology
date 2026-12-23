import Canon.RingTheory.ClusterAlgebra.CompatiblePair
import Canon.Skein.QuantumTorus.Based

/-!
# Mutation maps of quantum tori

The grading of a quantum torus by the pairing with a lattice vector, the products of binomials
in the monomial of that vector, and the mutation and transvection maps built from them.
-/

noncomputable section

open LinearMap.BilinForm Matrix

namespace LinearMap.BilinForm

variable {L : Type*} [AddCommGroup L]

def minPosPairing (Λ : LinearMap.BilinForm ℤ L) (b : L) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ e, Λ b e = n}

def pairingDegree (Λ : LinearMap.BilinForm ℤ L) (b e : L) : ℤ :=
  Λ b e / Λ.minPosPairing b

end LinearMap.BilinForm

namespace LinearMap.BilinForm.QuantumTorus

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L]

def degreePiece (ω : Rˣ) (β : LinearMap.BilinForm ℤ L) (b : L) (_hb : β b ≠ 0) (r : ℤ) :
    Submodule R (QuantumTorus R ω β) :=
  Submodule.span R (basis ω β '' {e | β.pairingDegree b e = r})

def mutationFactor (ω : Rˣ) (β : LinearMap.BilinForm ℤ L) (r : ℕ) (b : L) (ε : ℤˣ) :
    QuantumTorus R ω β :=
  ((List.range r).map fun p => 1 + algebraMap R _ ↑(ω ^ ((ε : ℤ) * (2 * p + 1) *
    β.minPosPairing b)) * monomial R ω β ((ε : ℤ) • b)).prod

def mutationMap {ω : Rˣ} {β : LinearMap.BilinForm ℤ L} {K : Type*} [Ring K] [Algebra R K]
    (ι : QuantumTorus R ω β →ₐ[R] K) (b : L) (_hb : β b ≠ 0) (ε : ℤˣ) :
    QuantumTorus R ω β →ₗ[R] K :=
  (basis ω β).constr R fun e =>
    if β.pairingDegree b e ≤ 0 then
      ι (mutationFactor ω β (-β.pairingDegree b e).toNat b ε) * ι (monomial R ω β e)
    else Ring.inverse (ι (mutationFactor ω β (β.pairingDegree b e).toNat (-b) (-ε))) *
      ι (monomial R ω β e)

def transvectionMap (ω : Rˣ) (β : LinearMap.BilinForm ℤ L) (b : L) (_hb : β b ≠ 0) (ε : ℤˣ) :
    QuantumTorus R ω β →ₗ[R] QuantumTorus R ω β :=
  (basis ω β).constr R fun e => monomial R ω β (e - ((ε : ℤ) * β.pairingDegree b e) • b)

end LinearMap.BilinForm.QuantumTorus
