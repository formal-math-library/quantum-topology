/-
Ribbon structures on a Hopf algebra whose universal R-matrix lies in a completion of the tensor
square.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.Hopf.Representation
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion.ActOn

/-!
# Ribbon Hopf algebras with the R-matrix in a completion

For a Hopf algebra `U` the universal R-matrix is often not an element of `U ⊗ U`, but it acts on the
tensor product of any two finite-dimensional modules of a fixed class.
`Hopf.RibbonCompletion k U` records such an R-matrix together with a ribbon element: an operator `R`
on `V ⊗ W` for all modules `V`, `W` of the class, and the action of the ribbon element on every
module of the class.

For some modules `M` that are not finite-dimensional one also needs `R` on `V ⊗ M`.  It is given by
the L-operators `(ρ_V ⊗ id) R` in `End V ⊗ U`, where these exist
(`Hopf.RibbonCompletion.LOperators`).

## Main definitions

* `Hopf.RibbonCompletion`: the structure.
* `Hopf.RibbonCompletion.braiding`: the braiding `τ ∘ R`.
* `Hopf.RibbonCompletion.HasEnoughModules`: the modules of the class separate the elements of `U`.
* `Hopf.RibbonCompletion.LOperators`: the L-operators.
-/

universe u v w

open TensorProduct

noncomputable section

namespace Hopf

section Legs

variable (k : Type u) [CommRing k] (V : Type*) (W : Type*) [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (X : Type*) [Ring X] [Algebra k X]

/-- An element of `End V ⊗ X` placed in the first of the two factors of `End (V ⊗ W) ⊗ X`. -/
def firstLeg : Module.End k V ⊗[k] X →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] X :=
  Algebra.TensorProduct.map
    ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      (Algebra.TensorProduct.includeLeft (S := k))) (AlgHom.id k X)

/-- An element of `End W ⊗ X` placed in the second of the two factors of `End (V ⊗ W) ⊗ X`. -/
def secondLeg : Module.End k W ⊗[k] X →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] X :=
  Algebra.TensorProduct.map
    ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      Algebra.TensorProduct.includeRight) (AlgHom.id k X)

end Legs

variable (k : Type u) (U : Type v) [Field k] [Ring U] [HopfAlgebra k U]

/-- A universal R-matrix and a ribbon element for `U` in completions, relative to a class
`category` of finite-dimensional modules that contains the trivial one and is closed under tensor
products, duals, direct sums and submodules: what makes the class a ribbon category by `τ ∘ R`.

* `rMatrix V W` is the action of `R` on `V ⊗ W`, for modules `V` and `W` of the class. These
  operators are invertible and natural in both modules, so that together they are an element of the
  completed tensor square of `U`;
* they satisfy the axioms of a universal R-matrix, `R Δ(x) = Δᵒᵖ(x) R`, `(Δ ⊗ id) R = R₁₃ R₂₃`
  and `(id ⊗ Δ) R = R₁₃ R₁₂`;
* `ribbon W`, the action of the ribbon element `ν`, is a natural automorphism of the modules with
  `Δ(ν) R₂₁ R = ν ⊗ ν` and `S ν = ν`. The source's laws `ν² = u S(u)` and `ε(ν) = 1` follow.

The class is a parameter: the structure sees of `U` what its modules see. Whether they see all of
`U` (Jordan's "enough finite-dimensional representations") is a separate condition. For
finite-dimensional `U`, a structure on the class of all modules is exactly a universal R-matrix in
`U ⊗ U` with a ribbon element; for quantum groups, at a parameter that is not a root of unity, the
class is that of the modules of type 1.

See more: bzbj-integrating-quantum-groups p.42
See more: jordan-quantum-d-modules p.6
See more: habiro-le-unified-simple-lie p.15
Convention: R, ν act on a class C of f.d. modules (data; all for f.d. U, type 1 for U_t), which they make a braided (ribbon) category. That C separate points is Jordan's separate condition (p.7, "enough representations"), not built in. ν as in Habiro–Le: ν⁻¹ is the twist of τ ∘ R; ν² = u S(u), ε(ν) = 1 follow. -/
structure RibbonCompletion where
  /-- The class of finite-dimensional modules. -/
  category : FDRep k U → Prop
  /-- The trivial module is in the class. -/
  trivial_mem : category (FDRep.trivial k U)
  /-- The class is closed under tensor products. -/
  tensor_mem : ∀ V W, category V → category W → category (V.tensor W)
  /-- The class is closed under duals. -/
  dual_mem : ∀ V, category V → category V.dual
  /-- The class is closed under direct sums. -/
  prod_mem : ∀ V W : FDRep k U, category V → category W →
    category ⟨V.V × W.V, prodRep V.ρ W.ρ⟩
  /-- The class is closed under submodules. -/
  sub_mem : ∀ (V W : FDRep k U) (f : V.V →ₗ[k] W.V), IsRepHom V.ρ W.ρ f → Function.Injective f →
    category W → category V
  /-- The action of the universal R-matrix `R` on `V ⊗ W`. -/
  rMatrix : ∀ V W, category V → category W → (Module.End k (V.V ⊗[k] W.V))ˣ
  /-- The action of the ribbon element `ν`. -/
  ribbon : ∀ W, category W → (Module.End k W.V)ˣ
  /-- `R` is natural in both modules. -/
  rMatrix_natural : ∀ (V W V' W' : FDRep k U) (hV : category V) (hW : category W)
    (hV' : category V') (hW' : category W') (f : V.V →ₗ[k] V'.V) (g : W.V →ₗ[k] W'.V),
    IsRepHom V.ρ V'.ρ f → IsRepHom W.ρ W'.ρ g →
      TensorProduct.map f g ∘ₗ (rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
        (rMatrix V' W' hV' hW' : Module.End k (V'.V ⊗[k] W'.V)) ∘ₗ TensorProduct.map f g
  /-- `R Δ(x) = Δᵒᵖ(x) R`. -/
  rMatrix_comul : ∀ (V W : FDRep k U) (hV : category V) (hW : category W) (x : U),
    (rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) * tensorRep V.ρ W.ρ x =
      actOn k V.V U W.ρ (Algebra.TensorProduct.map V.ρ (AlgHom.id k U)
          (TensorProduct.comm k U U (Coalgebra.comul x))) *
        (rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V))
  /-- `(Δ ⊗ id) R = R₁₃ R₂₃`. -/
  rMatrix_tensor_left : ∀ (V V' W : FDRep k U) (hV : category V) (hV' : category V')
    (hW : category W),
    (rMatrix (V.tensor V') W (tensor_mem V V' hV hV') hW :
        Module.End k ((V.V ⊗[k] V'.V) ⊗[k] W.V)) =
      (TensorProduct.rightComm k V.V W.V V'.V).conj
          ((rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)).rTensor V'.V) *
        (TensorProduct.assoc k V.V V'.V W.V).symm.conj
          ((rMatrix V' W hV' hW : Module.End k (V'.V ⊗[k] W.V)).lTensor V.V)
  /-- `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
  rMatrix_tensor_right : ∀ (V W W' : FDRep k U) (hV : category V) (hW : category W)
    (hW' : category W'),
    (rMatrix V (W.tensor W') hV (tensor_mem W W' hW hW') :
        Module.End k (V.V ⊗[k] (W.V ⊗[k] W'.V))) =
      (TensorProduct.leftComm k W.V V.V W'.V).conj
          ((rMatrix V W' hV hW' : Module.End k (V.V ⊗[k] W'.V)).lTensor W.V) *
        (TensorProduct.assoc k V.V W.V W'.V).conj
          ((rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)).rTensor W'.V)
  /-- The ribbon element is central. -/
  ribbon_isRepHom : ∀ V (hV : category V), IsRepHom V.ρ V.ρ (ribbon V hV : Module.End k V.V)
  /-- The ribbon element is natural. -/
  ribbon_natural : ∀ V W (hV : category V) (hW : category W) (f : V.V →ₗ[k] W.V),
    IsRepHom V.ρ W.ρ f →
      f ∘ₗ (ribbon V hV : Module.End k V.V) = (ribbon W hW : Module.End k W.V) ∘ₗ f
  /-- `Δ(ν) R₂₁ R = ν ⊗ ν`. -/
  ribbon_tensor : ∀ V W (hV : category V) (hW : category W),
    (ribbon (V.tensor W) (tensor_mem V W hV hW) : Module.End k (V.V ⊗[k] W.V)) *
        ((TensorProduct.comm k W.V V.V).conj
            (rMatrix W V hW hV : Module.End k (W.V ⊗[k] V.V)) *
          (rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V))) =
      TensorProduct.map (ribbon V hV : Module.End k V.V) (ribbon W hW : Module.End k W.V)
  /-- `S ν = ν`. -/
  ribbon_dual : ∀ V (hV : category V),
    (ribbon V.dual (dual_mem V hV) : Module.End k (Module.Dual k V.V)) =
      (ribbon V hV : Module.End k V.V).dualMap

namespace RibbonCompletion

variable {k U} (𝓡 : RibbonCompletion k U)

/-- The operator of `R₂₁` on `V ⊗ W`: that of `R` on `W ⊗ V`, carried over by the flip. -/
def rMatrixSwap (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (Module.End k (V.V ⊗[k] W.V))ˣ :=
  Units.map ((TensorProduct.comm k W.V V.V).conjAlgEquiv k).toAlgHom.toMonoidHom
    (𝓡.rMatrix W V hW hV)

/-- The braiding `c_{V,W} = τ ∘ R` of two modules of the class.

See more: jordan-quantum-d-modules p.5 -/
def braiding (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    V.V ⊗[k] W.V →ₗ[k] W.V ⊗[k] V.V :=
  (TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ
    (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V))

/-- `U` has enough finite-dimensional modules in the class: the common annihilator of the modules of
the class is zero.

See more: jordan-quantum-d-modules p.7
Convention: a finite-dimensional representation is here, as everywhere in a ribbon completion, a module of the class on which R acts: any one if R lies in U ⊗ U, one of type 1 for U_t. For the class of all of them this is word for word the source's notion. -/
def HasEnoughModules : Prop :=
  ∀ x : U, (∀ W, 𝓡.category W → W.ρ x = 0) → x = 0

/-- The L-operators of the universal R-matrix: for every module `V` of the class the elements
`lPlus V = (ρ_V ⊗ id) R` and `lMinus V = (ρ_V ⊗ id) R₂₁` of `End V ⊗ U`, that is the elements that
act as `R` and as `R₂₁` on `V ⊗ W` for every module `W` of the class. One leg of `R` is applied to
`V`, and the other stays in `U`, so that `R` acts on `V ⊗ M` for every module `M` over `U`,
finite-dimensional or not.

They exist if `R` lies in `U ⊗ U` and the modules of the class separate the elements of `U`, and for
the quantum group of `sl_N` at a generic parameter, if it contains an element `K_λ` for every weight
`λ`.

See more: frenkel-reshetikhin-q-characters-representations p.10 ; frenkel-reshetikhin-q-characters-representations p.31
See more: jordan-quantum-d-modules p.6
See more: alekseev-schomerus-representation-theory-chern p.21
Convention: finite type, no spectral parameter. R lies in a completion and is known by its action, so (ρ_V ⊗ id)R means the element of End V ⊗ U that acts as R; were it not the only one, this would mean nothing (Jordan, p.7). lMinus, the leg of σ(R) = R₂₁, is the M₊ of Alekseev–Schomerus, lPlus their M₋⁻¹; FRT's L⁻ is lMinus⁻¹. In full: were it not the only one, this would mean nothing (Jordan assumes it: p.7, enough modules). lMinus is the leg of σ(R) = R₂₁; FRT's L⁻ is its inverse. -/
class LOperators where
  /-- The element `(ρ_V ⊗ id) R`. -/
  lPlus : ∀ V, 𝓡.category V → (Module.End k V.V ⊗[k] U)ˣ
  /-- The element `(ρ_V ⊗ id) R₂₁`. -/
  lMinus : ∀ V, 𝓡.category V → (Module.End k V.V ⊗[k] U)ˣ
  /-- `lPlus V` is the element that acts as `R`. -/
  eq_lPlus_iff : ∀ V (hV : 𝓡.category V) (t : Module.End k V.V ⊗[k] U),
    t = lPlus V hV ↔ ∀ W hW, actOn k V.V U W.ρ t = 𝓡.rMatrix V W hV hW
  /-- `lMinus V` is the element that acts as `R₂₁`. -/
  eq_lMinus_iff : ∀ V (hV : 𝓡.category V) (t : Module.End k V.V ⊗[k] U),
    t = lMinus V hV ↔ ∀ W hW, actOn k V.V U W.ρ t = 𝓡.rMatrixSwap V W hV hW

variable [h : 𝓡.LOperators]

/-- The element `(ρ_V ⊗ id) R` of `End V ⊗ U`. -/
abbrev lPlus (V : FDRep k U) (hV : 𝓡.category V) : (Module.End k V.V ⊗[k] U)ˣ := h.lPlus V hV

/-- The element `(ρ_V ⊗ id) R₂₁` of `End V ⊗ U`. -/
abbrev lMinus (V : FDRep k U) (hV : 𝓡.category V) : (Module.End k V.V ⊗[k] U)ˣ := h.lMinus V hV

/-- The element `(ρ_W ⊗ id) (R₂₁ R)` of `End W ⊗ U`: the matrix of L-operators whose entries are
the values of Rosso's map on the matrix coefficients of `W`. On `W ⊗ M`, for a module `M` over `U`,
it acts as the double braiding.

See more: bzbj-integrating-quantum-groups p.43
See more: jordan-quantum-d-modules p.12
Convention: of the two sources, Jordan's setting: U is ribbon and its modules separate its elements (p.7, p.11). The ribbon element is not used. If R lies in U ⊗ U, nothing else is assumed; if R lies in a completion, its legs at W must lie in U (L-operators). -/
def monodromy (W : FDRep k U) (hW : 𝓡.category W) : Module.End k W.V ⊗[k] U :=
  (𝓡.lMinus W hW : Module.End k W.V ⊗[k] U) * (𝓡.lPlus W hW : Module.End k W.V ⊗[k] U)

end RibbonCompletion

end Hopf

end
