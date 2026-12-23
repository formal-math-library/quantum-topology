import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Canon.Topology.Knot.Tangle.Category


namespace TuraevBraid

open TensorProduct

section Braids

def wordProd (n : ℕ) (w : List (Fin (n - 1) × Bool)) : BraidGroup n :=
  (w.map fun a => if a.2 then BraidGroup.sigma (n := n) a.1
    else (BraidGroup.sigma (n := n) a.1)⁻¹).prod

def WritheDescendsStatement (n : ℕ) : Prop :=
  ∃ wr : BraidGroup n →* Multiplicative ℤ, ∀ w : List (Fin (n - 1) × Bool),
    wr (wordProd n w) = Multiplicative.ofAdd (GeometricBraid.wordWrithe w)

end Braids

section General

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

def IsYangBaxter (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) : Prop :=
  (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) * c.toLinearMap.lTensor W *
      (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) =
    c.toLinearMap.lTensor W * (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) *
      c.toLinearMap.lTensor W

def YangBaxterArtinStatement (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) : Prop :=
  IsYangBaxter c → ∀ m : ℕ, ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet,
    QuantumGroup.braidWordHom c m r = 1

end General

section Operator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def ArtinRelatorsActTrivially (S : EnhancedYangBaxterOperator K V) (n : ℕ) : Prop :=
  ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
    QuantumGroup.braidWordHom S.R n r = 1

def BraidRelationsStatement (S : EnhancedYangBaxterOperator K V) : Prop :=
  ∀ n : ℕ, ArtinRelatorsActTrivially S n

noncomputable def braidGroupRep (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h : ArtinRelatorsActTrivially S n) : BraidGroup n →* (⨂[K]^n V ≃ₗ[K] ⨂[K]^n V) :=
  QuantumGroup.braidGroupRepresentation S.R n h

noncomputable def braidTrace (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h : ArtinRelatorsActTrivially S n) (β : BraidGroup n) : K :=
  LinearMap.trace K (⨂[K]^n V) ((braidGroupRep S n h β).toLinearMap ∘ₗ
    PiTensorProduct.map fun _ => S.μ.toLinearMap)

def ConjugationStatement (S : EnhancedYangBaxterOperator K V) : Prop :=
  ∀ (n : ℕ) (h : ArtinRelatorsActTrivially S n) (α β : BraidGroup n),
    braidTrace S n h (α * β * α⁻¹) = braidTrace S n h β

def StabilizationStatement (S : EnhancedYangBaxterOperator K V) : Prop :=
  ∀ (n : ℕ) (h₁ : ArtinRelatorsActTrivially S (n + 1)) (h₂ : ArtinRelatorsActTrivially S (n + 2))
    (β : BraidGroup (n + 1)) (ε : ℤˣ),
    braidTrace S (n + 2) h₂
        (BraidGroup.addStrand n β * BraidGroup.sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)) =
      ((S.a ^ (ε : ℤ) * S.b : Kˣ) : K) * braidTrace S (n + 1) h₁ β

def MarkovInvariantStatement (S : EnhancedYangBaxterOperator K V) : Prop :=
  ∃ T : (Σ n, BraidGroup n) → K,
    (∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)), T ⟨n, wordProd n w⟩ = S.turaevInvariant n w) ∧
      ∀ x y, BraidGroup.MarkovMove x y → T x = T y

end Operator

end TuraevBraid
