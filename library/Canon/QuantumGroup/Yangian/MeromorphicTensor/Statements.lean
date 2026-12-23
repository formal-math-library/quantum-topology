/-
Meromorphic tensor structures on the functor of Gautam and Toledano Laredo.
-/
import Canon.QuantumGroup.QuantumAffine.CommutativeRMatrix
import Canon.QuantumGroup.Yangian.CommutativeRMatrix
import Canon.QuantumGroup.Yangian.MeromorphicTensor
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements.AbelianQKZ
import Canon.RootSystem.Basic
import Canon.StatementNotions.GTLFunctor
import Canon.StatementNotions.ShiftAutomorphism

/-!
# The meromorphic tensor structure of the functor of Gautam and Toledano Laredo
-/

open CategoryTheory Filter FurtherNotions StatementNotions TensorProduct
open scoped ModuleCat

namespace QuantumGroup.Yangian

open scoped Pointwise in
/-- The functor `Γ` of Gautam and Toledano Laredo, with any admissible constants, is defined on
non-congruent modules.  Let `σ(V)` be the set of the poles of a module `V` and `σ_i^±(V)` that of
`x^±_i(u)` alone.  For non-congruent `V`, `W` and every `s` outside the discrete set
`σ(W) - σ(V) + ℤ` the tensor product `V ⊗_s W` exists and is non-congruent; where it exists it is
so exactly when `s ∉ σ_i^±(W) - σ_i^±(V) + ℤ` for each node `i` and sign.  For generic `s` the
tensor products of their images exist; iterated tensor products of either algebra agree by the
associativity of `⊗`; and `Γ` has a meromorphic tensor structure that is the identity when a factor
is trivial.

Convention: equalities of meromorphic functions are equalities outside discrete sets; read with `σ` counting all poles, non-congruence of `V ⊗_s W` would require `s ∉ σ(W) - σ(V) + ℤ`, which fails, as `σ` also counts the zeros of `ξ_i(u)` (for `sl₂` and `V = W = ℂ²` take `s = ħ + 1`), and is stated here with the poles of `x^±_i(u)`.

Catalogue: qt-thm-w-meromorphic-tensor-structure-on-the-gautamtoleda
First proved or stated (we believe): Gautam–Toledano Laredo (2014), Meromorphic tensor equivalence for Yangians and quantum loop algebras; Gautam–Toledano Laredo (2013), Yangians, quantum loop algebras and abelian difference equations; Hernandez (2007), Drinfeld coproduct, quantum fusion tensor category and applications. -/
theorem exists_meromorphicTensorStructure {I : Type} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ħ : ℂ) (hħ : ∀ r : ℚ, ħ ≠ r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (c : Bool → I → ℂ)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    let NC : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun V => IsNonCongruentModule C ħ V
    let ζ : ℂ → ℂˣ := fun s =>
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)
    (∀ V, NC V → ∃ (G : ModuleCat.{0} (QuantumAffine C q)) (g : V ≃ₗ[ℂ] G),
      IsGTLAction (q := q) C ħ c g) ∧
    (∀ V W, NC V → NC W →
      (∀ᶠ s in codiscrete ℂ, s ∉ poleSet C ħ W - poleSet C ħ V + Set.range ((↑) : ℤ → ℂ)) ∧
      (∀ s ∉ poleSet C ħ W - poleSet C ħ V + Set.range ((↑) : ℤ → ℂ),
        ∃ (U : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
          IsDrinfeldTensor C ħ s e ∧ NC U) ∧
      (∀ (s : ℂ) (U : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
        IsDrinfeldTensor C ħ s e →
        (NC U ↔ ∀ σ i, s ∉ xPoles C ħ W σ i - xPoles C ħ V σ i + Set.range ((↑) : ℤ → ℂ))) ∧
      ∀ᶠ s in codiscrete ℂ,
        ∀ (GV GW : ModuleCat.{0} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW),
          IsGTLAction (q := q) C ħ c gV → IsGTLAction (q := q) C ħ c gW →
          ∃ (T : ModuleCat.{0} (QuantumAffine C q)) (t : GV ⊗[ℂ] GW ≃ₗ[ℂ] T),
            QuantumAffine.IsDrinfeldTensor C q (ζ s) t) ∧
    (∀ U V W, NC U → NC V → NC W → ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ,
      (∀ (A B L R : ModuleCat.{0} (Yangian C ħ)) (t₁ : U ⊗[ℂ] V ≃ₗ[ℂ] A)
          (t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B) (l : A ⊗[ℂ] W ≃ₗ[ℂ] L) (r : U ⊗[ℂ] B ≃ₗ[ℂ] R),
        IsDrinfeldTensor C ħ s₁ t₁ → IsDrinfeldTensor C ħ s₂ t₂ → IsDrinfeldTensor C ħ s₂ l →
        IsDrinfeldTensor C ħ (s₁ + s₂) r → ∀ (a : Yangian C ħ) (x : (U ⊗[ℂ] V) ⊗[ℂ] W),
          r.symm (a • r (TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ U V W x))) =
            TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ U V W
              ((TensorProduct.congr t₁ (LinearEquiv.refl ℂ W)).symm
                (l.symm (a • l (TensorProduct.map t₁ LinearMap.id x)))))) ∧
      ∀ (GU GV GW A B L R : ModuleCat.{0} (QuantumAffine C q)) (gU : U ≃ₗ[ℂ] GU)
          (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW) (t₁ : GU ⊗[ℂ] GV ≃ₗ[ℂ] A)
          (t₂ : GV ⊗[ℂ] GW ≃ₗ[ℂ] B) (l : A ⊗[ℂ] GW ≃ₗ[ℂ] L) (r : GU ⊗[ℂ] B ≃ₗ[ℂ] R),
        IsGTLAction (q := q) C ħ c gU → IsGTLAction (q := q) C ħ c gV →
        IsGTLAction (q := q) C ħ c gW → QuantumAffine.IsDrinfeldTensor C q (ζ s₁) t₁ →
        QuantumAffine.IsDrinfeldTensor C q (ζ s₂) t₂ →
        QuantumAffine.IsDrinfeldTensor C q (ζ s₂) l →
        QuantumAffine.IsDrinfeldTensor C q (ζ (s₁ + s₂)) r →
        ∀ (a : QuantumAffine C q) (x : (GU ⊗[ℂ] GV) ⊗[ℂ] GW),
          r.symm (a • r (TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ GU GV GW x))) =
            TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ GU GV GW
              ((TensorProduct.congr t₁ (LinearEquiv.refl ℂ GW)).symm
                (l.symm (a • l (TensorProduct.map t₁ LinearMap.id x)))))) ∧
    ∃ J, IsMeromorphicTensorStructure C ħ q c J ∧
      ∀ V W, NC V → NC W → IsTrivialModule C ħ V ∨ IsTrivialModule C ħ W → ∀ s, J V W s = 1 := sorry

/-- The monodromy of the abelian qKZ equations of the Yangian is the commutative R-matrix of the
quantum loop algebra, when `ħ` is not real, so that `|q| ≠ 1`; let `ε = +` if `|q| < 1` and `ε = -`
otherwise.  For non-congruent modules `V_1, …, V_n`, the functor `Φ` of Gautam and Toledano Laredo
with any admissible constants and every permutation `σ`, the equations determined by `R^{0,ε}` on
`V_1 ⊗ ⋯ ⊗ V_n` have one canonical fundamental solution `Φ_σ`, and
`Φ_σ(s)⁻¹ Φ_{(i j)σ}(s) = R^U_{ij}(ζ_i / ζ_j)`, `ζ_k = exp(2πis_k)`, for the R-matrix `R^U` of the
quantum loop algebra on `Φ(V_i) ⊗ Φ(V_j)`, if `i < j` and `j` follows `i` in the order
`σ(1), …, σ(n)`.

So `Φ` respects the commutative R-matrices.  There are two meromorphic tensor structures `J^±` on `Φ`
with `P R^Y(s) J^ε_{V,W}(s) = J^{-ε}_{W,V}(-s) P R^U(exp(2πis))` for the flip `P`, the commutative
R-matrix `R^Y = R^{0,ε}` of the Yangian on `V ⊗ W` and `R^U` on `Φ(V) ⊗ Φ(W)`.

All objects of this identity exist and have the properties that it needs.  For generic `s` two
finite-dimensional modules over the Yangian have a product `V ⊗_s W`, non-congruent if `V` and `W`
are, and two of type `1` over the quantum loop algebra have a product `V ⊗_ζ W`, `ζ = exp(2πis)`;
a shift or a rotation of both factors is one of the product.  There `P R^{0,±}(s)` is a map of
modules `V ⊗_s W → (W ⊗_{-s} V)(s)`, and `P R^U(ζ)` one `V ⊗_ζ W → (W ⊗_{ζ⁻¹} V)(ζ)`.  The functor
satisfies `Φ(V(a)) = Φ(V)(exp(2πia))`.

First proved or stated (we believe): Gautam–Toledano Laredo (2014), Meromorphic tensor equivalence for Yangians and quantum loop algebras; Gautam–Toledano Laredo (2013), Yangians, quantum loop algebras and abelian difference equations; Hernandez (2007), Drinfeld coproduct, quantum fusion tensor category and applications.
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.31
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.41
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.11
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.42
Convention: read literally with σ⁻¹(i) < σ⁻¹(i+1) alone, the claim for (i i+1) fails unless i+1 follows i: for n = 3, σ = (2 3), i = 1 the solutions differ by three R-matrices; Φ depends on constants with c_i^+ c_i^- = d_i Γ(ħ d_i)² (p.31), here any; non-congruent is meant as there (poles of each x^±_i(u)), which a condition on the poles of all ξ_i(u) implies; identities of meromorphic functions hold off discrete sets, in n variables almost everywhere.

Catalogue: qt-thm-w-gautamtoledano-laredo-the-meromorphic-tensor-equ -/
theorem exists_tensorStructures_rMatrix {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ħ : ℂ) (hħ : ħ.im ≠ 0) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (c : Bool → I → ℂ)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    let ζ : ℂ → ℂˣ := fun s =>
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)
    let ε : Bool := decide (‖(q : ℂ)‖ < 1)
    let Y := ModuleCat.{0} (Yangian C ħ)
    let L := ModuleCat.{0} (QuantumAffine C q)
    let shift := fun a => (shiftedModule.{0} C ħ a).obj
    let rotate := fun α => (rotatedModule.{0} C q α).obj
    let NC : ObjectProperty Y := fun V => IsNonCongruentModule C ħ V
    let poles := fun V : Y => ⋃ i, xiPoles C ħ V i
    let o := NC.ι.obj
    (∀ V : Y, FiniteDimensional ℂ V → Complex.IsNonCongruent (poles V) → NC V) ∧
    (∃ (l : ℕ) (b : I → I → LaurentPolynomial ℤ), C.IsTCartanInverse l b) ∧
    ∀ (l : ℕ) (b : I → I → LaurentPolynomial ℤ), C.IsTCartanInverse l b →
    (∀ V W : Y, FiniteDimensional ℂ V → FiniteDimensional ℂ W →
      (∀ᶠ s in codiscrete ℂ, ∃ (U : Y) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
        IsDrinfeldTensor C ħ s e ∧ (NC V → NC W → NC U) ∧
        (Complex.IsNonCongruent (poles V) → Complex.IsNonCongruent (poles W) →
          Complex.IsNonCongruent (poles U)) ∧
        ∀ a, ∃ e' : shift a V ⊗[ℂ] shift a W ≃ₗ[ℂ] shift a U,
          IsDrinfeldTensor C ħ s e' ∧ ∀ (v : V) (w : W), e' (v ⊗ₜ w) = e (v ⊗ₜ w)) ∧
      ∀ σ, ∃ R : ℂ → Module.End ℂ (V ⊗[ℂ] W),
        IsCommutativeRMatrix C ħ l b σ R ∧ ∀ᶠ s in codiscrete ℂ,
          ∀ (U U' : Y) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) (e' : W ⊗[ℂ] V ≃ₗ[ℂ] U'),
            IsDrinfeldTensor C ħ s e → IsDrinfeldTensor C ħ (-s) e' →
            ∃ f : U ⟶ shift s U', ∀ x, f (e x) = e' (TensorProduct.comm ℂ V W (R s x))) ∧
    (∀ V W : L, FiniteDimensional ℂ V → FiniteDimensional ℂ W →
      QuantumAffine.IsTypeOne C q V → QuantumAffine.IsTypeOne C q W →
      (∀ᶠ s in codiscrete ℂ, ∃ (U : L) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
        QuantumAffine.IsDrinfeldTensor C q (ζ s) e ∧
        ∀ α, ∃ e' : rotate α V ⊗[ℂ] rotate α W ≃ₗ[ℂ] rotate α U,
          QuantumAffine.IsDrinfeldTensor C q (ζ s) e' ∧
            ∀ (v : V) (w : W), e' (v ⊗ₜ w) = e (v ⊗ₜ w)) ∧
      ∃ R : ℂ → Module.End ℂ (V ⊗[ℂ] W),
        QuantumAffine.IsCommutativeRMatrix C q ħ l b R ∧ ∀ᶠ s in codiscrete ℂ,
          ∀ (U U' : L) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) (e' : W ⊗[ℂ] V ≃ₗ[ℂ] U'),
            QuantumAffine.IsDrinfeldTensor C q (ζ s) e →
            QuantumAffine.IsDrinfeldTensor C q (ζ s)⁻¹ e' →
            ∃ f : U ⟶ rotate (ζ s) U',
              ∀ x, f (e x) = e' (TensorProduct.comm ℂ V W (R (ζ s) x))) ∧
    ∃ (Φ : NC.FullSubcategory ⥤ L) (g : ∀ V, o V ≃ₗ[ℂ] Φ.obj V)
      (J : Bool → ∀ V W : Y, ℂ → Module.End ℂ (V ⊗[ℂ] W)),
      IsGTLFunctor C ħ c g ∧
      (∀ V, QuantumAffine.IsTypeOne C q (Φ.obj V)) ∧
      (∀ a V, ∃ (h : NC (shift a (o V))) (k : Φ.obj ⟨_, h⟩ ≅ rotate (ζ a) (Φ.obj V)),
        ∀ v, k.hom (g ⟨_, h⟩ v) = g V v) ∧
      (∀ σ, IsMeromorphicTensorStructure C ħ q c (J σ)) ∧
      (∀ V W (RY : ℂ → Module.End ℂ (o V ⊗[ℂ] o W)) (RU : ℂ → Module.End ℂ (Φ.obj V ⊗[ℂ] Φ.obj W)),
        IsCommutativeRMatrix C ħ l b ε RY → QuantumAffine.IsCommutativeRMatrix C q ħ l b RU →
        ∀ᶠ s in codiscrete ℂ,
          (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ RY s ∘ₗ J ε (o V) (o W) s =
            J (!ε) (o W) (o V) (-s) ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ
              (TensorProduct.congr (g V) (g W)).symm.conj (RU (ζ s))) ∧
      ∀ n (V : Fin n → NC.FullSubcategory),
        ∃ F : Equiv.Perm (Fin n) → (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, o (V k)),
          (∀ σ, IsCanonicalQKZSolution C ħ l b ε σ (F σ) ∧
            ∀ G, IsCanonicalQKZSolution C ħ l b ε σ G → G =ᵐ[MeasureTheory.volume] F σ) ∧
          ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n) (h : i < j)
            (R : ℂ → Module.End ℂ (Φ.obj (V i) ⊗[ℂ] Φ.obj (V j))),
            (σ.symm j : ℕ) = σ.symm i + 1 → QuantumAffine.IsCommutativeRMatrix C q ħ l b R →
            ∀ᵐ s, Ring.inverse (F σ s) * F (Equiv.swap i j * σ) s =
              onFactors (V := fun k => o (V k)) h.ne
                ((TensorProduct.congr (g (V i)) (g (V j))).symm.conj (R (ζ (s i - s j)))) := sorry

end QuantumGroup.Yangian
