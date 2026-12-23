import Canon.Skein.Stated.Bigon
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

noncomputable section

open Set unitInterval
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

def stateInversions {P : Type*} [LinearOrder P] [Fintype P] (s : P → ℤˣ) : Finset (P × P) :=
  Finset.univ.filter fun x => x.1 < x.2 ∧ s x.1 = 1 ∧ s x.2 = -1

def stateInversionNumber {P : Type*} [LinearOrder P] [Fintype P] (s : P → ℤˣ) : ℕ :=
  (stateInversions s).card

def statePlusCount {P : Type*} [Fintype P] (s : P → ℤˣ) : ℕ :=
  (Finset.univ.filter fun x => s x = 1).card

def Matrix.quantumDet {k R : Type*} [CommRing k] [Ring R] [Algebra k R] (q : kˣ)
    (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 * M 1 1 - ((q⁻¹ : kˣ) : k) • (M 0 1 * M 1 0)

namespace Kauffman

structure BiangleTraceParameters (R : Type*) [CommRing R] where
  A : Rˣ
  α : R
  β : R
  sq_add_sq : α ^ 2 + β ^ 2 = (A : R) ^ 5 + A
  mul_eq : α * β = -(A : R) ^ 3

inductive BiangleSlab
  | strands
  | cap (j : ℕ)
  | cup (j : ℕ)
  | crossing (j : ℕ) (over : Bool)

variable {R : Type*} [CommRing R] (P : BiangleTraceParameters R)

def BiangleTraceParameters.capValue (ε ε' : ℤˣ) : R :=
  if ε = -1 ∧ ε' = 1 then P.α else if ε = 1 ∧ ε' = -1 then P.β else 0

def BiangleTraceParameters.capMap (j : ℕ) : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R) :=
  Finsupp.linearCombination R fun ℓ => match ℓ.drop j with
    | ε₁ :: ε₂ :: rest => P.capValue ε₁ ε₂ • Finsupp.single (ℓ.take j ++ rest) 1
    | _ => 0

def BiangleTraceParameters.cupMap (j : ℕ) : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R) :=
  Finsupp.linearCombination R fun ℓ => if j ≤ ℓ.length then ∑ ε : ℤˣ × ℤˣ,
    (-((P.A⁻¹ : Rˣ) : R) ^ 3 * P.capValue ε.1 ε.2) • Finsupp.single (ℓ.take j ++
      ε.1 :: ε.2 :: ℓ.drop j) 1 else 0

def BiangleSlab.transfer : BiangleSlab → (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)
  | .strands => LinearMap.id
  | .cap j => P.capMap j
  | .cup j => P.cupMap j
  | .crossing j over => ((cond over P.A P.A⁻¹ : Rˣ) : R) • (P.cupMap j ∘ₗ P.capMap j) +
      ((cond over P.A⁻¹ P.A : Rˣ) : R) • LinearMap.id

def biangleStateSum (w : List BiangleSlab) (u v : List ℤˣ) : R :=
  (w.foldl (fun f s => s.transfer P ∘ₗ f) LinearMap.id) (Finsupp.single u 1) v

end Kauffman

namespace ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {eL eR : S.Edge}

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
def Tangle.sweepExtrema (L : S.Tangle) (f : C(F, I)) (max : Bool) : Set (F × Icc (-1 : ℝ) 1) :=
  {p | (∃ a t, 0 < t ∧ t < 1 ∧ L.arc a (½, t, ½) = p ∧
      let g := fun t => f (L.arc a (½, t, ½)).1; cond max (IsLocalMax g t) (IsLocalMin g t)) ∨
    ∃ k θ, L.link.toFun k (θ, ½, ½) = p ∧
      let g := fun θ => f (L.link.toFun k (θ, ½, ½)).1; cond max (IsLocalMax g θ) (IsLocalMin g θ)}

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
open Classical in
def StatedTangle.edgeStateSum (L : S.StatedTangle) (b : S.Edge) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : L.κ × Bool => (L.arc x.1 (½, cond x.2 1 0, ½)).1 ∈
    range (S.edge b)), (L.state x.1 x.2 : ℤ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
def StatedTangle.IsBalanced (L : S.StatedTangle) (eL eR : S.Edge) : Prop :=
  L.edgeStateSum eL = L.edgeStateSum eR

inductive BiangleArcType
  | across
  | turnLeft
  | turnRight

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
def StatedTangle.arcTypeCount (L : S.StatedTangle) (eL eR : S.Edge) (τ : BiangleArcType)
    (ε₁ ε₂ : ℤˣ) : ℕ :=
  Nat.card {a : L.κ // ∃ e : Bool, L.state a e = ε₁ ∧ L.state a (!e) = ε₂ ∧
    let x := fun e => (L.arc a (½, cond e 1 0, ½)).1
    let h := fun e => ((L.arc a (½, cond e 1 0, ½)).2 : ℝ)
    match τ with
    | .across => x e ∈ range (S.edge eL) ∧ x (!e) ∈ range (S.edge eR)
    | .turnLeft => x e ∈ range (S.edge eL) ∧ x (!e) ∈ range (S.edge eL) ∧ h (!e) < h e
    | .turnRight => x e ∈ range (S.edge eR) ∧ x (!e) ∈ range (S.edge eR) ∧ h (!e) < h e}

variable {F₁ F₂ : Type*} [TopologicalSpace F₁] [ChartedSpace H F₁] [TopologicalSpace F₂]
  [ChartedSpace H F₂] {S₁ : ArcMarkedSurface 𝓝 F₁} {S₂ : ArcMarkedSurface 𝓝 F₂}

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
def Tangle.coreCrossings (L : S.Tangle) : Set (F × Icc (-1 : ℝ) 1) :=
  {p | p ∈ L.coreSet ∧ ∃ p' ∈ L.coreSet, p' ≠ p ∧ p'.1 = p.1}

end ArcMarkedSurface
