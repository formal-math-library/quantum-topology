import Canon.RepresentationTheory.Soergel.HodgeTheory.LinearAlgebra
import Canon.RepresentationTheory.Soergel.HodgeTheory.BottSamelson

open Module CategoryTheory
open scoped TensorProduct

/-- `⟨-, L^i -⟩` is `(-1)^{(n-i)/2}`-definite on `P_L^{-i}`, `i ≥ 0` (`P_L^{-i} = 0`, `n - i` odd):
Theorem 1.4 (`n = ℓ(x)`), `HR(x,s)` (`n = ℓ(x)+1`), and a further case of the source
(`n = m - j`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.1, unnumbered.
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em. -/
def LinearMap.BilinForm.IsSignedHodgeRiemann {H : Type*} [AddCommGroup H] [Module ℝ H]
    (B : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H) (L : Module.End ℝ H) (n : ℤ) : Prop :=
  ∀ i : ℕ, (Even (n - i) → (((-1 : ℝ) ^ ((n - i) / 2).natAbs) • LinearMap.BilinMap.toQuadraticMap
      (LinearMap.BilinForm.restrict (B.lefschetzForm 𝒢 L i) (L.primitiveSubspace 𝒢 i))).PosDef) ∧
    (Odd (n - i) → L.primitiveSubspace 𝒢 i = ⊥)

namespace CoxeterMatrix.Realization
variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- `ρ ∈ 𝔥^*` (degree two) is strictly positive on every simple coroot: `ρ(α_s^∨) > 0` for all
`s ∈ S`, i.e. `ρ` is strictly dominant.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered.
Catalogue: rt-def-fixed-degree-two-element-rho. -/
def IsStrictlyDominant [PartialOrder k] (ρ : Dual k h) : Prop := ∀ s, 0 < ρ (P.coroot s)

local notation "ι" => SymmetricAlgebra.ι k (Dual k h)
local notation "𝓡" => SymmetricAlgebra k (Dual k h)
/-- `BS(x)` is a `k`-algebra, as a quotient of `R^{⊗(m+1)}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
noncomputable instance (x : List B) : Algebra k (P.BottSamelson cs x) :=
  inferInstanceAs (Algebra k (_ ⧸ P.bottSamelsonIdeal cs x))

namespace BottSamelsonSum
variable {P cs} (X : P.BottSamelsonSum cs)

/-- `X R₊ ⊂ X = ⨁ₐ BS(xₐ)`: the families with `bₐ ∈ BS(xₐ) R₊`, `R₊ = 𝔥^* R` acting on the right.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
noncomputable def rightPositive : Submodule k X.Carrier :=
  Submodule.pi Set.univ fun a ↦ (Ideal.span (Set.range fun ξ : Dual k h ↦
    P.bottSamelsonSingle cs (X.word a) (Fin.last _) (ι ξ))).restrictScalars k

/-- `X̄ = X ⊗_R k = X / X R₊`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
abbrev Bar : Type _ := X.Carrier ⧸ X.rightPositive

/-- The piece `B̄^i ⊂ X̄` of the summand `B = N ⊂⊕ X`: the span of the image of `N ∩ Xᵢ`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
noncomputable def barGrading (N : Set X.Carrier) (i : ℤ) : Submodule k X.Bar :=
  Submodule.span k (X.rightPositive.mkQ '' (N ∩ X.grading i))

/-- Left multiplication by `c = (cₐ)ₐ` on `X̄` (it preserves `X R₊`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
noncomputable def barMul (c : X.Carrier) : Module.End k X.Bar :=
  X.rightPositive.mapQ X.rightPositive (LinearMap.mulLeft k c) fun _ hb ↦
    Submodule.mem_pi.2 fun a _ ↦ Ideal.mul_mem_left _ (c a) (Submodule.mem_pi.1 hb a trivial)

/-- The Lefschetz operator `ρ · -` on `X̄`: left multiplication by `ρ ⊗ 1 ⊗ ⋯ ⊗ 1`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
noncomputable def lefschetzOperator (ρ : Dual k h) : Module.End k X.Bar :=
  X.barMul fun a ↦ P.bottSamelsonSingle cs (X.word a) 0 (ι ρ)

open Classical in
/-- The form on `X̄` induced by `⟨b, b'⟩_λ = Σₐ λₐ Tr_R(bₐ b'ₐ)`: the bilinear form through which
it factors (unique, `X → X̄` being onto), and `0` if it does not factor.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
noncomputable def barIntersectionForm (c : X.ι → k) : LinearMap.BilinForm k X.Bar :=
  if hφ : ∃ F : LinearMap.BilinForm k X.Bar, ∀ p q, F (X.rightPositive.mkQ p)
      (X.rightPositive.mkQ q) = SymmetricAlgebra.algebraMapInv (P.rescaledIntersectionForm cs
        X.word c p q) then hφ.choose else 0

/-- The Lefschetz form `(p, q)^{-i}_ρ = Tr_R(ρ^i (p q))` on `B̄^{-i}`, `B = N ⊂⊕ X`, `i ≥ 0`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
noncomputable def lefschetzFormSummand (ρ : Dual k h) (c : X.ι → k) (N : Set X.Carrier) (i : ℕ) :
    LinearMap.BilinForm k (X.barGrading N (-(i : ℤ))) :=
  (X.barIntersectionForm c).lefschetzForm (X.barGrading N) (X.lefschetzOperator ρ) i

end BottSamelsonSum

/-- `b ↦ b ⊗ 1`, `BS(x̲) → BS(x̲)B_s = BS(x̲s)`: the tensor factor `j` of `BS(x̲)` goes to the
factor `j` of `BS(x̲s)` (the last one to the factor `ℓ(x̲)` shared with `B_s`). A ring map and left
`R`-linear; `R` acts on the right of `BS(x̲s)` through `B_s`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.3, unnumbered.
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs, rt-not-hodge-riemann-relations-hr-bxbs. -/
noncomputable def bottSamelsonAppend (x : List B) (s : B) :
    P.BottSamelson cs x →ₐ[k] P.BottSamelson cs (x ++ [s]) :=
  let g (j : Fin (x.length + 1)) : 𝓡 →ₐ[k] P.BottSamelson cs (x ++ [s]) :=
    (Ideal.Quotient.mkₐ k (P.bottSamelsonIdeal cs (x ++ [s]))).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡)
        ⟨j, by simp only [List.length_append, List.length_singleton]; omega⟩)
  let T : (⨂[k] _ : Fin (x.length + 1), 𝓡) →ₐ[k] P.BottSamelson cs (x ++ [s]) :=
    PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra k _ _).compLinearMap
      fun j ↦ (g j).toLinearMap)
      (by simp only [MultilinearMap.compLinearMap_apply, Pi.one_apply, AlgHom.toLinearMap_apply,
        map_one, MultilinearMap.mkPiAlgebra_apply, Finset.prod_const_one])
      (fun a b ↦ by simp only [MultilinearMap.compLinearMap_apply, Pi.mul_apply,
        AlgHom.toLinearMap_apply, map_mul, MultilinearMap.mkPiAlgebra_apply,
        Finset.prod_mul_distrib])
  have hT (j : Fin (x.length + 1)) (f : 𝓡) :
      T (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) j f) = g j f := by
    rw [PiTensorProduct.singleAlgHom_apply]
    change PiTensorProduct.lift _ (PiTensorProduct.tprod k _) = _
    rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Finset.prod_eq_single j (fun i _ hi ↦ by
        rw [AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi,
          map_one])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), AlgHom.toLinearMap_apply,
      MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  Ideal.Quotient.liftₐ _ T fun a ha ↦ by
    refine (Ideal.span_le.2 ?_ : P.bottSamelsonIdeal cs x ≤ RingHom.ker T.toRingHom) ha
    rintro _ ⟨i, f, hf, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hT,
      hT, sub_eq_zero]
    refine Ideal.Quotient.eq.2 (Ideal.subset_span
      ⟨⟨i, by simp only [List.length_append, List.length_singleton]; omega⟩, f, ?_, rfl⟩)
    rw [Fin.getElem_fin, List.getElem_append_left i.isLt]
    exact hf

/-- `B_xB_s ⊂⊕ BS(x̲s)` for `B_x = im e ⊂⊕ BS(x̲)`: the image of `e ⊗ id_{B_s}`, the `R ⊗ R`-span of
the `b ⊗ 1`, `b ∈ im e` (`e` right `R`-linear).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.3, unnumbered.
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs, rt-not-hodge-riemann-relations-hr-bxbs. -/
noncomputable def tensorSimpleSummand (x : List B) (s : B)
    (e : P.bottSamelsonObj cs x ⟶ P.bottSamelsonObj cs x) :
    Submodule (𝓡 ⊗[k] 𝓡) (P.bottSamelsonObj cs (x ++ [s])).Carrier :=
  Submodule.span _ ((fun b _ ↦ P.bottSamelsonAppend cs x s (b ())) '' Set.range e.1)

/-- `ρ ⊗ 1 ⊗ ⋯ ⊗ 1 + ζ (1 ⊗ ⋯ ⊗ 1 ⊗ ρ ⊗ 1) ∈ BS(x̲s)`: `ρ` in the tensor factor `0`, `ζρ` in the
factor `ℓ(x̲)` shared by `BS(x̲)` and `B_s`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.4, unnumbered.
Catalogue: rt-con-deformed-lefschetz-operator-l-zeta, rt-con-family-lefschetz-operators-l-bbs. -/
noncomputable def deformedLefschetzElement (ρ : Dual k h) (ζ : k) (x : List B) (s : B) :
    P.BottSamelson cs (x ++ [s]) :=
  P.bottSamelsonSingle cs (x ++ [s]) 0 (ι ρ) +
    ζ • P.bottSamelsonSingle cs (x ++ [s])
      ⟨x.length, by simp only [List.length_append, List.length_singleton]; omega⟩ (ι ρ)

/-- `L_ζ = (ρ·-) ⊗ id_{B_s} + id ⊗ (ζρ·-)` on `BS(x̲)B_s = BS(x̲s)`: multiplication by
`deformedLefschetzElement`, an `R`-bimodule endomorphism (`BS(x̲s)` is commutative); it maps `BB_s`
into itself for every sub-bimodule `B ⊂ BS(x̲)`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.4, unnumbered.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-con-deformed-lefschetz-operator-l-zeta, rt-con-family-lefschetz-operators-l-bbs. -/
noncomputable def deformedLefschetzMul (ρ : Dual k h) (ζ : k) (x : List B) (s : B) :
    Module.End (𝓡 ⊗[k] 𝓡) (P.bottSamelsonObj cs (x ++ [s])).Carrier where
  toFun b := (show (P.bottSamelsonObj cs (x ++ [s])).Carrier from
    fun _ ↦ P.deformedLefschetzElement cs ρ ζ x s) * b
  map_add' := mul_add _
  map_smul' _ _ := funext fun _ ↦ by
    change (_ : P.BottSamelson cs (x ++ [s])) * ((_ : P.BottSamelson cs (x ++ [s])) * _) =
      (_ : P.BottSamelson cs (x ++ [s])) * ((_ : P.BottSamelson cs (x ++ [s])) * _)
    exact mul_left_comm _ _ _

/-- `L_ζ` on `B̄S(x̲s) = BS(x̲s) ⊗_R k`: the descent of `deformedLefschetzMul` through `barMul`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.4, unnumbered.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §5, unnumbered (p. 25).
Catalogue: rt-con-deformed-lefschetz-operator-l-zeta, rt-con-family-lefschetz-operators-l-bbs. -/
noncomputable def deformedLefschetzOperator (ρ : Dual k h) (ζ : k) (x : List B) (s : B) :
    Module.End k (P.bottSamelsonObj cs (x ++ [s])).Bar :=
  (P.bottSamelsonObj cs (x ++ [s])).barMul fun _ ↦ P.deformedLefschetzElement cs ρ ζ x s

section Real
variable {h : Type*} [AddCommGroup h] [Module ℝ h] [Module.Free ℝ h] [Module.Finite ℝ h]
  (P : M.Realization ℝ h) (ρ : Dual ℝ h)

local notation "𝔹[" y "]" => P.bottSamelsonObj cs y
/-- `hL(x)`: `ρ^i : B̄_x^{-i} → B̄_x^i` is bijective for all `i ≥ 0`, for every `B_x ⊂⊕ BS(x̲)`,
`x̲` a reduced expression of `x` (`IsIndecomposableProjector` asks that the word be reduced).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.1, unnumbered.
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
def IsHardLefschetzAt (x : W) : Prop :=
  ∀ (y : List B) (e : 𝔹[y] ⟶ 𝔹[y]), P.IsIndecomposableProjector cs y e → cs.wordProd y = x →
    (𝔹[y].lefschetzOperator ρ).IsHardLefschetz (𝔹[y].barGrading (Set.range e.1))

/-- `HR̄(x)` for `B_x = im e ⊂⊕ BS(x̲)`: Theorem 1.4's conclusion for the restricted form.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.1, unnumbered.
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em. -/
def IsHodgeRiemannBar (y : List B) (e : 𝔹[y] ⟶ 𝔹[y]) : Prop :=
  (𝔹[y].barIntersectionForm 1).IsSignedHodgeRiemann (𝔹[y].barGrading (Set.range e.1))
    (𝔹[y].lefschetzOperator ρ) y.length

variable (y : List B) (s : B) (ζ : ℝ)

/-- `hL(x,s)_ζ`: `L_ζ^i : (B̄_xB_s)^{-i} → (B̄_xB_s)^i` is bijective for `i ≥ 0`, where
`B_xB_s = im(e ⊗ id) ⊂⊕ BS(x̲s)`, `B_x = im e ⊂⊕ BS(x̲)`; `hL(x,s)` is `ζ = 0` (`L_0 = ρ · -`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.3, unnumbered.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.4, unnumbered.
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs, rt-not-zeta-deformed-hard-lefschetz-hl-zeta. -/
def IsHardLefschetzTensor (e : 𝔹[y] ⟶ 𝔹[y]) : Prop :=
  (P.deformedLefschetzOperator cs ρ ζ y s).IsHardLefschetz
    (𝔹[y ++ [s]].barGrading (P.tensorSimpleSummand cs y s e))

/-- `HR(x,s)_ζ`: `⟨α, L_ζ^i β⟩` is `(-1)^{(ℓ(x)+1-i)/2}`-definite on `ker L_ζ^{i+1}` in
`(B̄_xB_s)^{-i}`, `B_xB_s = im(e ⊗ id)`; `HR(x,s)` is `ζ = 0`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.3, unnumbered.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.4, unnumbered.
Catalogue: rt-not-hodge-riemann-relations-hr-bxbs,
rt-not-zeta-deformed-hodge-riemann-relations-hr-zeta. -/
def IsHodgeRiemannTensor (e : 𝔹[y] ⟶ 𝔹[y]) : Prop :=
  (𝔹[y ++ [s]].barIntersectionForm 1).IsSignedHodgeRiemann
    (𝔹[y ++ [s]].barGrading (P.tensorSimpleSummand cs y s e))
    (P.deformedLefschetzOperator cs ρ ζ y s) (y.length + 1)

/-- `HR̄(x,s)_ζ`: `HR(x,s)_ζ` for every `B_x = im e ⊂⊕ BS(x̲)`, `x̲` a reduced expression of `x`
(`IsIndecomposableProjector` asks that the word be reduced); `HR̄(x,s)` is `ζ = 0`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.3, unnumbered.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.4, unnumbered.
Catalogue: rt-not-hr-bar-hr-all-reduced-expressions,
rt-not-hr-bar-zeta-hr-zeta-all-reduced-expressions. -/
def IsHodgeRiemannTensorBar (x : W) : Prop :=
  ∀ (y : List B) (e : 𝔹[y] ⟶ 𝔹[y]), P.IsIndecomposableProjector cs y e → cs.wordProd y = x →
    P.IsHodgeRiemannTensor cs ρ y s ζ e

end Real

end CoxeterMatrix.Realization
