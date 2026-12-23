/-
Twisted transfer matrices of modules over the Borel algebra.
-/
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Canon.QuantumGroup.QuantumAffineQCharacter
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Twisted transfer matrices

The universal R-matrix of a quantum loop algebra is `Θ q^{-t}`: `q^{-t}` acts on vectors of
weights `λ ⊗ ν` as `q^{-(λ,ν)}`, and `Θ = ∑_β Θ_β` over the positive elements `β` of the affine
root lattice, with `Θ_β ∈ U^+_β ⊗ U^-_{-β}`, is determined by `Θ_0 = 1` and the commutation with
the `e_i`.  In the trace over a weight space of a module with spectral parameter `z` only the
`Θ_{mδ}` enter, with the power `z^m`.

## Main definitions

* `QuantumAffine.IsNodeZeroPair`, `QuantumAffine.IsQuasiRMatrix`: the quasi-R-matrix `Θ`.
* `QuantumAffine.IsRMatrixFamily`: the universal R-matrix `Θ q^{-t}` as a family of operators.
* `FurtherTheory.oppositeBorel`, `FurtherTheory.BorelSeries`: the algebra `U_q(𝔟⁻)` and the formal
  series in `z` and the `u_i^{±1}` over it.
* `QuantumAffine.transferCoefficient`, `QuantumAffine.transferMatrix`,
  `QuantumAffine.transferSeriesMatrix`: twisted transfer matrices of the universal R-matrix at
  `q = exp h`; their argument is a proof that `exp h = q`.
* `QuantumAffine.quantumCartanMatrix`, `QuantumAffine.baxterSeries`: the series `f_i`.
* `QuantumAffine.IsTensorOfSimples`: tensor products of simple type 1 modules.
* `QuantumAffine.IsHighestMonomial`: the highest weight and highest ℓ-weight of such a product.
-/

namespace QuantumGroup

open TensorProduct
open scoped ModuleCat

namespace QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The Drinfeld–Jimbo generators `e_0`, `f_0` of the node `0`: nonzero multiples of Beck's
brackets with `(q_0 - q_0⁻¹) [e_0, f_0] = k_0 - k_0⁻¹`, where `q_0 = q^{(θ,θ)/2}`.  An isomorphism
of the algebra with the generators and relations of the page with the quantum loop algebra takes
`c e_0` and `c⁻¹ f_0` to them (`FurtherNotions.IsUntwistedAffine.exists_algEquiv_isNodeZeroPair_iff`).

See more: frenkel-hernandez-baxter-s-relations p.7
Convention: `f_0` is fixed by `e_0`; rescaling `e_0` by `c` and `f_0` by `c⁻¹` keeps the R-matrix. The page's relation is multiplied by `q_0 - q_0⁻¹`, which is not `0` in its setting, `C` indecomposable of finite type and `q` no root of unity; without a path to a highest root there is no pair. -/
def IsNodeZeroPair (e₀ : borel C q) (f₀ : QuantumLoop C q) : Prop :=
  ∃ l j, IsHighestRootPath C l j ∧
    (∃ c : ℂˣ, (e₀ : QuantumLoop C q) = (c : ℂ) • toLoop C q (eZero C q l j)) ∧
    (∃ c : ℂˣ, f₀ = (c : ℂ) • toLoop C q (fZero C q l j)) ∧
    (((q ^ (C.rootNorm C.highestRoot / 2) : ℂˣ) : ℂ) -
          ((q ^ (C.rootNorm C.highestRoot / 2))⁻¹ : ℂˣ)) •
        ((e₀ : QuantumLoop C q) * f₀ - f₀ * e₀) =
      (Borel.kZero C q 1 : QuantumLoop C q) - (Borel.kZero C q (-1) : QuantumLoop C q)

/-- The generator `e_o` of a node of the affine diagram, `none` being the node `0`. -/
noncomputable def nodeE (e₀ : borel C q) : Option I → borel C q
  | none => e₀
  | some i => Borel.e C q i

/-- The generator `f_o` of a node of the affine diagram. -/
noncomputable def nodeF (f₀ : QuantumLoop C q) : Option I → QuantumLoop C q
  | none => f₀
  | some i => toLoop C q (x C q (-1) i 0)

/-- The generator `k_o^s` of a node of the affine diagram. -/
noncomputable def nodeK (s : ℤˣ) : Option I → borel C q
  | none => Borel.kZero C q s
  | some i => Borel.k C q s i

/-- The component of degree `β` of `R Δ(e_o) = Δ'(e_o) R` for `R = (∑_β Θ_β) q^{-t}` and
`Δ e = e ⊗ 1 + k ⊗ e`:
`Θ_β (1 ⊗ e_o) + Θ_{β-α_o} (e_o ⊗ k_o⁻¹) = (1 ⊗ e_o) Θ_β + (e_o ⊗ k_o) Θ_{β-α_o}`. -/
def IntertwinesCoproduct (e₀ : borel C q)
    (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (β : Option I → ℕ) (o : Option I) :
    Prop :=
  Θ β * ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) +
      (if β o = 0 then 0 else Θ (β - Pi.single o 1)) *
        (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q (-1) o : QuantumLoop C q)) =
    ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) * Θ β +
      (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q 1 o : QuantumLoop C q)) *
        (if β o = 0 then 0 else Θ (β - Pi.single o 1))

/-- The combinations of tensors of a monomial in the `e_o` and one in the `f_o`, both of degree
`β`: the space `U^+_β ⊗ U^-_{-β}`. -/
noncomputable def degreePart (e₀ : borel C q) (f₀ : QuantumLoop C q) (β : Option I → ℕ) :
    Submodule ℂ (borel C q ⊗[ℂ] QuantumLoop C q) :=
  Submodule.span ℂ {t | ∃ l l' : List (Option I),
    (∀ o, l.count o = β o) ∧ (∀ o, l'.count o = β o) ∧
      t = (l.map (nodeE C q e₀)).prod ⊗ₜ[ℂ] (l'.map (nodeF C q f₀)).prod}

/-- The component of degree `β` of `R Δ(f_o) = Δ'(f_o) R` for `R = (∑_β Θ_β) q^{-t}` and
`Δ f = f ⊗ k⁻¹ + 1 ⊗ f`, read in `U_q(g) ⊗ U_q(g)`:
`Θ_β (f_o ⊗ 1) + Θ_{β-α_o} (k_o ⊗ f_o) = (f_o ⊗ 1) Θ_β + (k_o⁻¹ ⊗ f_o) Θ_{β-α_o}`. -/
def IntertwinesCoproductLowering (f₀ : QuantumLoop C q)
    (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (β : Option I → ℕ) (o : Option I) :
    Prop :=
  let ι := Algebra.TensorProduct.map (borel C q).val (AlgHom.id ℂ (QuantumLoop C q))
  ι (Θ β) * (nodeF C q f₀ o ⊗ₜ[ℂ] (1 : QuantumLoop C q)) +
      (if β o = 0 then 0 else ι (Θ (β - Pi.single o 1))) *
        ((nodeK C q 1 o : QuantumLoop C q) ⊗ₜ[ℂ] nodeF C q f₀ o) =
    (nodeF C q f₀ o ⊗ₜ[ℂ] (1 : QuantumLoop C q)) * ι (Θ β) +
      ((nodeK C q (-1) o : QuantumLoop C q) ⊗ₜ[ℂ] nodeF C q f₀ o) *
        (if β o = 0 then 0 else ι (Θ (β - Pi.single o 1)))

/-- The quasi-R-matrix `Θ = ∑_β Θ_β` of the quantum loop algebra, by its homogeneous components:
for Drinfeld–Jimbo generators `e_0`, `f_0` of the node `0` and those of the other nodes,
`Θ_0 = 1`, `Θ_β ∈ U^+_β ⊗ U^-_{-β}`, and the relations that are `R Δ(x) = Δ'(x) R` for
`R = Θ q^{-t}` hold for every Chevalley generator `x = e_o, f_o`.  The Cartan part is no part of
`Θ`; the universal R-matrix is `IsRMatrixFamily`.

The `Θ_β` are the canonical elements of the pairing of the two Borel algebras: for `C` of finite
type and `q` not a root of unity, a family `Θ` has this property iff every `Θ_β` is the sum over
dual bases of `U^-_{-β}` and `U^+_β`, the factor of `U^+_β` written first
(`FurtherNotions.QuasiRMatrix.IsPairing.isQuasiRMatrix_iff`).

See more: standard textbooks
See more: balagovic-kolb-universal-k-matrix p.17
Convention: Lusztig's quasi-R-matrix of the affine algebra in the loop algebra, factors in the order U⁺ ⊗ U⁻ (R ∈ U_q(b) ⊗ U_q(b⁻)); Δe = e⊗1 + k⊗e, Δf = f⊗k⁻¹ + 1⊗f. Δ(ū)R = R bar(Δu), Δ flipped alike, is stated at u = e_o, f_o; at k_o it is the weight of Θ_β. Any normalised node-0 pair: one Θ in all (proved). -/
def IsQuasiRMatrix (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) : Prop :=
  ∃ e₀ f₀, IsNodeZeroPair C q e₀ f₀ ∧ Θ 0 = 1 ∧ (∀ β, Θ β ∈ degreePart C q e₀ f₀ β) ∧
    ∀ β o, IntertwinesCoproduct C q e₀ Θ β o ∧ IntertwinesCoproductLowering C q f₀ Θ β o

/-- The quasi-R-matrix, and `0` where there is none. -/
noncomputable def quasiRMatrix : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q :=
  open Classical in if h : ∃ Θ, IsQuasiRMatrix C q Θ then h.choose else 0

/-- The element `m δ` of the affine root lattice, `δ = α_0 + θ`. -/
noncomputable def imaginaryDegree (m : ℕ) : Option I → ℕ
  | none => m
  | some i => m * (C.highestRoot i).toNat

/-- The projection to the `i`-th of a family of subspaces along the sum of the others, and zero
where they are not complementary. -/
noncomputable def componentProjection {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : ι → Submodule ℂ V) (i : ι) : V →ₗ[ℂ] p i :=
  open Classical in
  if h : IsCompl (p i) (⨆ j ≠ i, p j) then (p i).projectionOnto (⨆ j ≠ i, p j) h else 0

/-- The trace of an element on the weight space of weight `y`, through the projection to it. -/
noncomputable def weightTrace (V : ModuleCat.{0} (borel C q)) (y : I → ℤ) : borel C q →ₗ[ℂ] ℂ where
  toFun x := LinearMap.trace ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y))
    (componentProjection (Borel.weightSpace C q V) (Borel.weightCharacter C q y) ∘ₗ
      Algebra.lsmul ℂ ℂ V x ∘ₗ (Borel.weightSpace C q V (Borel.weightCharacter C q y)).subtype)
  map_add' x x' := by simp [LinearMap.comp_add, LinearMap.add_comp]
  map_smul' c x := by simp [LinearMap.comp_smul, LinearMap.smul_comp]

/-- The invariant form `(λ, ν)` of two weights in fundamental coordinates: the `ℚ`-bilinear
extension to the weight lattice of the form on the root lattice with `(α_i, α_j) = d_i C_ij`.

See more: frenkel-hernandez-baxter-s-relations p.7
See more: standard textbooks
Convention: the page gives the form on `Q`; it is used on `P`, as in `q^{-t}`, through `ν ↦ ∑_i (C⁻¹ ν)_i α_i`. This needs an invertible Cartan matrix, as for the simple Lie algebra of the source; for a singular one the value is `0`. -/
noncomputable def weightPairing (y z : I → ℤ) : ℚ :=
  ∑ i, (C.d i : ℚ) * ((C.cartan.map (Int.castRingHom ℚ))⁻¹.mulVec fun j => (y j : ℚ)) i * (z i : ℚ)

/-- The operator `q^{-(λ, ·)}` on a type 1 module, `q^r` being `exp (h r)`. -/
noncomputable def cartanFactor (h : ℂ) (y : I → ℤ) (W : TypeOneModule C q) : Module.End ℂ W :=
  ∑ᶠ z : I → ℤ, Complex.exp (-h * (weightPairing C y z : ℂ)) •
    ((weightSpace C q W z).subtype ∘ₗ componentProjection (weightSpace C q W) z)

/-- The universal R-matrix `R = Θ q^{-t}` of the quantum loop algebra at `q = exp h`, Cartan part
included, as it acts on the representations considered: its component of degree `β` takes `v ⊗ w`,
`v` of weight `λ`, to `Θ_β (v ⊗ q^{-(λ,·)} w)`, where `q^{-(λ,·)}` is `exp (-h (λ,ν))` on the vectors
of weight `ν` and `Θ` is the quasi-R-matrix, the sum over dual bases of the two Borel algebras.
There is exactly one: `QuantumGroup.QuantumAffine.existsUnique_isRMatrixFamily`.

See more: frenkel-hernandez-baxter-s-relations p.17
See more: frenkel-hernandez-baxter-s-relations p.31
Convention: an element of the completion is given by its action, degree by degree, as the page says the completed algebras act: V is a module over U_q(b) spanned by vectors of weights in P, W one of type 1; q^{-t}, t the canonical element of the invariant form, is the Cartan part, q^r = exp(hr). -/
def IsRMatrixFamily (h : ℂ)
    (R : ∀ V : ModuleCat.{0} (borel C q),
      (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤ →
        ∀ W : TypeOneModule C q, (Option I → ℕ) → Module.End ℂ (V ⊗[ℂ] W)) : Prop :=
  Complex.exp h = q ∧ ∃ Θ, IsQuasiRMatrix C q Θ ∧
    ∀ (V : ModuleCat.{0} (borel C q))
      (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
      (W : TypeOneModule C q) (β : Option I → ℕ) (y : I → ℤ),
      ∀ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y), ∀ w : W,
        R V hV W β (v ⊗ₜ w) =
          Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
            (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) W.loopEnd (Θ β))
            (v ⊗ₜ cartanFactor C q h y W w)

/-- The trace over the weight space of weight `y` of the first factor of `Θ_{mδ} q^{-t}`. -/
noncomputable def twistedTrace (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q)
    (h : ℂ) (V : ModuleCat.{0} (borel C q)) (W : TypeOneModule C q) (m : ℕ) (y : I → ℤ) :
    Module.End ℂ W :=
  TensorProduct.lift
      ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂ (weightTrace C q V y) W.loopEnd.toLinearMap)
      (Θ (imaginaryDegree C m)) *
    cartanFactor C q h y W

/-- The sum `∑_λ u^λ T_λ` at a point `u` of the torus, `u_i` the value of `ω_i`. -/
noncomputable def torusSum {M : Type*} [AddCommGroup M] [Module ℂ M] (T : (I → ℤ) → M)
    (u : I → ℂˣ) : M :=
  ∑ᶠ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • T y

/-- The matrix over `ℂ⟦y_i⟧`, `y_i = u^{-α_i}`, of the series `∑_λ u^λ T_λ` of operators with `λ`
in `-Q^+`. -/
noncomputable def loweringSeries {M : Type*} [AddCommGroup M] [Module ℂ M] {D : ℕ}
    (b : Module.Basis (Fin D) ℂ M) (T : (I → ℤ) → Module.End ℂ M) :
    Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ) :=
  fun r c => fun n : I →₀ ℕ => b.repr (T (fun j => -∑ i, C.cartan j i * (n i : ℤ)) (b c)) r

/-- The coefficient of `u^λ z^m` of the twisted transfer matrix `t_V(z, u)` of a module `V` over
the Borel algebra, on a type 1 module `W`: the trace over the weight space `V_λ` of the first
factor of the universal R-matrix `R = Θ q^{-t}`, `q = exp h`, in degree `m`, `Θ` the quasi-R-matrix
(`IsQuasiRMatrix`).  On all `W` it is the action of one element of `U_q(𝔟⁻)` times `q^{-(λ, ·)}`
(`FurtherTheory.exists_transferCoefficient_eq`).

See more: frenkel-hernandez-baxter-s-relations p.18
Convention: the element of U_q(b⁻) acts on type 1 modules W; R = Θ q^{-t}, Θ the quasi-R-matrix, existent and unique (proved) in the source's setting, 0 only outside it; q^r = exp(hr) by `hh`; Θ_β off ℕδ have no trace; V is diagonalisable with finite-dimensional weight spaces, else 0. -/
noncomputable def transferCoefficient {h : ℂ} (_hh : Complex.exp h = q)
    (V : ModuleCat.{0} (borel C q)) (W : TypeOneModule C q) (m : ℕ) (y : I → ℤ) :
    Module.End ℂ W :=
  twistedTrace C q (quasiRMatrix C q) h V W m y

end QuantumAffine

end QuantumGroup

namespace FurtherTheory

open QuantumGroup QuantumGroup.QuantumAffine TensorProduct
open scoped ModuleCat

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The opposite Borel algebra `U_q(𝔟⁻)`: the subalgebra of the quantum loop algebra generated by
the Drinfeld–Jimbo generators `f_i`, `k_i^{±1}`, `0 ≤ i ≤ n`.

See more: frenkel-hernandez-baxter-s-relations p.13
Convention: meant, as on the page, for `C` indecomposable of finite type and `q` no root of unity, where a pair `e_0`, `f_0` exists and any two `f_0` are proportional, so that all of them generate the same algebra as one (proved). -/
noncomputable def oppositeBorel : Subalgebra ℂ (QuantumLoop C q) :=
  Algebra.adjoin ℂ {a | (∃ s o, a = nodeK C q s o) ∨
    ∃ e₀ f₀ o, IsNodeZeroPair C q e₀ f₀ ∧ a = nodeF C q f₀ o}

/-- The completion of `U_q(𝔟⁻)` by the elements `e^{hω}`, `ω ∈ P ⊗ ℂ`: the algebra of operators on
all type 1 modules that is generated by `U_q(𝔟⁻)` and by the `e^{cλ}`, `c ∈ ℂ`, `λ ∈ P`, whose
products are all the `e^{hω}`; `e^{cλ}` multiplies a vector of weight `ν` by `exp (c (λ, ν))`.
Type 1 modules separate the elements of `U_q(𝔟⁻)`: `FurtherTheory.eq_of_mem_oppositeBorel`.

See more: frenkel-hernandez-baxter-s-relations p.17
Convention: the completed algebra is given by its action on the type 1 modules, which is faithful on `U_q(𝔟⁻)` (proved); on the page it acts on the representations considered. -/
noncomputable def completedBorel : Subalgebra ℂ (∀ W : TypeOneModule C q, Module.End ℂ W) :=
  (oppositeBorel C q).map (AlgHom.pi fun W => W.loopEnd) ⊔
    Algebra.adjoin ℂ {T | ∃ (c : ℂ) (y : I → ℤ), ∀ (W : TypeOneModule C q) (z : I → ℤ),
      ∀ w ∈ weightSpace C q W z, T W w = Complex.exp (c * (weightPairing C y z : ℂ)) • w}

/-- An element `∑ X_{m,λ} z^m u^λ` of `U_q(𝔟⁻)[[z, u_i^{±1}]]`, with `m ≥ 0`, `λ ∈ P` and
`u^λ = ∏ u_i^{λ_i}`.

See more: frenkel-hernandez-baxter-s-relations p.18
See more: frenkel-hernandez-baxter-s-relations p.13
See more: frenkel-hernandez-baxter-s-relations p.17
Convention: `U_q(𝔟⁻)` is completed by the `e^{hω}`, `ω ∈ P ⊗ ℂ`, as on p.17, and given by its action on the type 1 modules, which is faithful on `U_q(𝔟⁻)` (proved). -/
@[ext]
structure BorelSeries where
  /-- The coefficient of `z^m u^λ`. -/
  coeff : ℕ → (I → ℤ) → completedBorel C q

variable {C q}

/-- The value of a series at a point `u` of the torus, `u_i ≠ 0`, in `U_q(𝔟⁻)[[z]]`: the coefficient
of `z^m`, a finite sum `∑_λ u^λ X_{m,λ}`, with these values of the variables `u_i`.

See more: frenkel-hernandez-baxter-s-relations p.18
Convention: `U_q(𝔟⁻)` is completed as for `BorelSeries`. Where the coefficient of `z^m` has infinitely many terms, outside the page's setting, its value is `0`. -/
noncomputable def BorelSeries.eval (T : BorelSeries C q) (u : I → ℂˣ) (m : ℕ) :
    completedBorel C q :=
  torusSum (T.coeff m) u

noncomputable instance : CoeFun (BorelSeries C q) fun _ => (I → ℂˣ) → ℕ → completedBorel C q :=
  ⟨BorelSeries.eval⟩

/-- The operators `q^{-(λ, ·)}` are among those added to `U_q(𝔟⁻)`, or zero for `q` a root of
unity. -/
theorem cartanFactor_mem_completedBorel (h : ℂ) (y : I → ℤ) :
    cartanFactor C q h y ∈ completedBorel C q := by
  refine (le_sup_right : _ ≤ completedBorel C q) ?_
  by_cases hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)
  · refine Algebra.subset_adjoin ⟨-h, y, fun W z w hw => ?_⟩
    have hind := iSupIndep_weightSpace (C := C) (V := W) hq
    have hc (x) : IsCompl (weightSpace C q W x) (⨆ j ≠ x, weightSpace C q W j) :=
      ⟨hind x, codisjoint_iff.2 ((iSup_split_single _ x).symm.trans W.typeOne.2)⟩
    have h0 {x : I → ℤ} (hx : x ≠ z) : componentProjection (weightSpace C q W) x w = 0 := by
      rw [componentProjection, dif_pos (hc x)]
      exact (Submodule.projectionOnto_apply_eq_zero_iff _).2
        (Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hx.symm hw))
    rw [cartanFactor, ← LinearMap.applyₗ_apply_apply w, map_finsum _ ?_, finsum_eq_single _ z ?_]
    · simp [componentProjection, hc, Submodule.projectionOnto_apply_left _ ⟨w, hw⟩]
    · exact fun x hx => by simp [h0 hx]
    · refine (WellFoundedGT.finite_ne_bot_of_iSupIndep hind).subset fun x hx hbot => hx ?_
      have := Submodule.subsingleton_iff_eq_bot.2 hbot
      exact LinearMap.ext fun u => by simp [Subsingleton.elim (componentProjection _ x u) 0]
  · obtain ⟨i, hi⟩ := not_forall_not.1 hq
    obtain ⟨n, hn, hi⟩ := hi.exists_pow_eq_one
    rw [show cartanFactor C q h y = 0 from funext fun W => finsum_eq_zero_of_forall_eq_zero
      fun x => ?_]
    · exact zero_mem _
    rw [componentProjection]
    split_ifs with hx
    · have hle : weightSpace C q W x ≤ ⨆ j ≠ x, weightSpace C q W j := by
        refine le_iSup₂_of_le (x + Pi.single i (n : ℤ)) (by simp [hn.ne']) fun w hw j => ?_
        rw [hw j]
        obtain rfl | h := eq_or_ne j i
        · simp [zpow_add, hi]
        · simp [h]
      have := Submodule.subsingleton_iff_eq_bot.2 (disjoint_self.1 (hx.disjoint.mono_right hle))
      exact LinearMap.ext fun u => by simp [Subsingleton.elim (Submodule.projectionOnto _ _ hx u) 0]
    · simp

/-- A functional of the first factor takes the quasi-R-matrix into `U_q(𝔟⁻)`. -/
theorem lift_quasiRMatrix_mem_oppositeBorel (φ : borel C q →ₗ[ℂ] ℂ) (β : Option I → ℕ) :
    TensorProduct.lift ((LinearMap.lsmul ℂ (QuantumLoop C q)).comp φ) (quasiRMatrix C q β) ∈
      oppositeBorel C q := by
  have hΘ : quasiRMatrix C q = 0 ∨ IsQuasiRMatrix C q (quasiRMatrix C q) := by
    rw [quasiRMatrix]
    split_ifs with h <;> first | exact .inl rfl | exact .inr h.choose_spec
  obtain h0 | ⟨e₀, f₀, hp, h⟩ := hΘ
  · rw [h0, Pi.zero_apply, map_zero]
    exact zero_mem _
  · have hdeg : ∀ β, quasiRMatrix C q β ∈ degreePart C q e₀ f₀ β := by tauto
    refine (Submodule.span_le (p := (oppositeBorel C q).toSubmodule.comap _)).2 ?_ (hdeg β)
    rintro _ ⟨l, l', -, -, rfl⟩
    show φ _ • _ ∈ oppositeBorel C q
    refine Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun a ha => ?_) _
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 ha
    exact Algebra.subset_adjoin (.inr ⟨e₀, f₀, o, hp, rfl⟩)

/-- A coefficient of the transfer matrix is the action of an element of `U_q(𝔟⁻)` times a `q^λ`. -/
theorem exists_transferCoefficient_eq {h : ℂ} (hh : Complex.exp h = q)
    (V : ModuleCat.{0} (borel C q)) (m : ℕ) (y : I → ℤ) :
    ∃ X ∈ oppositeBorel C q, ∀ W : TypeOneModule C q,
      transferCoefficient C q hh V W m y = W.loopEnd X * cartanFactor C q h y W := by
  have key : ∀ (W : TypeOneModule C q) (t : borel C q ⊗[ℂ] QuantumLoop C q),
      TensorProduct.lift ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂ (weightTrace C q V y)
        W.loopEnd.toLinearMap) t = W.loopEnd (TensorProduct.lift
          ((LinearMap.lsmul ℂ (QuantumLoop C q)).comp (weightTrace C q V y)) t) := fun W t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  simp only [transferCoefficient, twistedTrace, key]
  exact ⟨_, lift_quasiRMatrix_mem_oppositeBorel _ _, fun _ => rfl⟩

/-- The coefficients of the transfer matrices lie in `U_q(𝔟⁻)`, with the `e^{hω}` added. -/
theorem transferCoefficient_mem_completedBorel {h : ℂ} (hh : Complex.exp h = q)
    (V : ModuleCat.{0} (borel C q)) (m : ℕ) (y : I → ℤ) :
    (fun W => transferCoefficient C q hh V W m y) ∈ completedBorel C q := by
  obtain ⟨X, hX, hW⟩ := exists_transferCoefficient_eq hh V m y
  rw [funext hW]
  exact mul_mem ((le_sup_left : _ ≤ completedBorel C q) ⟨X, by simp [hX], rfl⟩)
    (cartanFactor_mem_completedBorel h y)

end FurtherTheory

namespace QuantumGroup

open TensorProduct
open scoped ModuleCat

namespace QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The twisted transfer matrix `t_V(z, u)` of a module `V` over the Borel algebra, a formal series
over `U_q(𝔟⁻)`: its coefficient of `z^m u^λ` acts on every type 1 module as `transferCoefficient`,
the trace over the weight space `V_λ` of the first factor of the universal R-matrix in degree `m`.

See more: frenkel-hernandez-baxter-s-relations p.18
See more: frenkel-hernandez-baxter-s-relations p.20
See more: frenkel-hernandez-baxter-s-relations p.24
Convention: the coefficients, in U_q(b⁻) completed as on p.17, are read in End W, W of type 1 (p.20, p.24); the action on all W determines t_V (proved). Weights outside P̄ do not count; non-diagonalisable V gives 0, and so does a root of unity q. -/
noncomputable def transferMatrix {h : ℂ} (hh : Complex.exp h = q) (V : ModuleCat.{0} (borel C q)) :
    FurtherTheory.BorelSeries C q where
  coeff m y := ⟨fun W => transferCoefficient C q hh V W m y,
    FurtherTheory.transferCoefficient_mem_completedBorel hh V m y⟩

/-- The image in `(End W)[[v]][[z]]` of the twisted transfer matrix of a module `V` whose weights
all lie in `s Q^+`, `s = ±1`, as those of the positive prefundamental modules do (`R^+_{i,a}` in
the category `O^*` with `s = 1`, `L^+_{i,a}` in the category `O` with `s = -1`), which makes it a
series in `z` and `v_i = u^{s α_i}`: the coefficient of `z^m`, an operator on `W` written as a
matrix over `ℂ⟦v_i⟧` in a basis of `W`.  Its coefficients are those of `t_V`, which has no others
(`Checks.map_coeff_transferSeriesMatrix`).

See more: frenkel-hernandez-baxter-s-relations p.20
See more: frenkel-hernandez-baxter-s-relations p.18
See more: frenkel-hernandez-baxter-s-relations p.24
Convention: the action of t_V on W, W of type 1, as in the theorem of p.20, in the special setting of the p.18 note, not all of O*: hV puts the weights of V in s Q⁺ (V = R⁺), so t_V is a series in v; at n the coefficient of z^m u^λ, λ = s ∑ n_i α_i, in a basis of W. s = -1: v_i⁻¹, category O (p.19). -/
noncomputable def transferSeriesMatrix {h : ℂ} (hh : Complex.exp h = q) (s : ℤˣ)
    (V : ModuleCat.{0} (borel C q))
    (_hV : ∀ ω, Borel.weightSpace C q V ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = Borel.weightCharacter C q fun j => (s : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    (W : TypeOneModule C q) {D : ℕ} (b : Module.Basis (Fin D) ℂ W) (m : ℕ) :
    Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ) :=
  loweringSeries C b fun y => transferCoefficient C q hh V W m fun j => -(s : ℤ) * y j

/-- The quantum Cartan matrix `C(q)`: `[2]_{q_i}` on the diagonal and `[C_ij]_q` off it.

See more: frenkel-hernandez-baxter-s-relations p.7 -/
noncomputable def quantumCartanMatrix (v : ℂˣ) : Matrix I I ℂ :=
  fun i j => if i = j then qInt (v ^ C.d i) 2 else qInt v (C.cartan i j)

/-- The series `f_i(z) = ∏ exp (u_{j,b} ∑_{r>0} (z/b)^r C̃_{ij}(q^r) / r)` of a monomial
`∏ Y_{j,b}^{u_{j,b}}`, `C̃` the inverse of the quantum Cartan matrix. It is the eigenvalue of the
series `T_i(z)` on a highest weight vector of a tensor product of simple modules, with this monomial
as its highest ℓ-weight (`Checks.QuantumAffine.cartanSeries_smul_highest`).

See more: frenkel-hernandez-baxter-s-relations p.19
Convention: q is no root of unity, so every `C(q^r)` is invertible; otherwise Mathlib's inverse of a singular matrix is `0`. -/
noncomputable def baxterSeries (top : I × ℂˣ →₀ ℤ) (i : I) : PowerSeries ℂ :=
  PowerSeries.mk (expCoeff fun r : ℕ => (r : ℂ)⁻¹ * top.sum fun x e =>
    (e : ℂ) * ((x.2⁻¹ ^ r : ℂˣ) : ℂ) * (quantumCartanMatrix C (q ^ r))⁻¹ i x.1)

/-- A tensor product of finitely many simple finite-dimensional type 1 modules. The opposite
coproduct, that of the source, gives the same modules: `Checks.QuantumAffine.isTensorOfSimples_iff`.

See more: frenkel-hernandez-baxter-s-relations p.20
Convention: for the coproduct of `IsTensorProduct`, opposite to the page's; reversing the factors gives the same class of modules. -/
inductive IsTensorOfSimples : TypeOneModule C q → Prop
  | simple (S : TypeOneModule C q) (hS : IsSimpleModule (QuantumAffine C q) S) :
      IsTensorOfSimples S
  | tensor (W S T : TypeOneModule C q) (hW : IsTensorOfSimples W)
      (hS : IsSimpleModule (QuantumAffine C q) S) (hT : IsTensorProduct C q W S T) :
      IsTensorOfSimples T

/-- `ω` and `top` are the highest weight and the highest ℓ-weight of `W`, the latter written as a
monomial `∏ Y_{i,a}^{u_{i,a}}`: `ω` is a weight, every weight is `ω` minus a sum of simple roots,
and `top` is an ℓ-weight of weight `∑ u_{i,a} ω_i = ω`. A tensor product of simple modules has
exactly one such pair, by `GarsideBaxter.Transfer.existsUnique_isHighestMonomial`.

See more: frenkel-hernandez-baxter-s-relations p.20
Convention: a property; that a tensor product of simple modules has exactly one such pair is a theorem. -/
def IsHighestMonomial (W : TypeOneModule C q) (ω : I → ℤ) (top : I × ℂˣ →₀ ℤ) : Prop :=
  weightSpace C q W ω ≠ ⊥ ∧
    (∀ y : I → ℤ, weightSpace C q W y ≠ ⊥ →
      ∃ ht : I → ℕ, ∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) ∧
    lWeightSpace C q W top ≠ ⊥ ∧
    ∀ i, (top.sum fun x e => if x.1 = i then e else 0) = ω i

end QuantumAffine

end QuantumGroup
