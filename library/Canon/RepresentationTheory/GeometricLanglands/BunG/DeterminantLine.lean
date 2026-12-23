import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Canon.CategoryTheory.Presentable.DGCategory.Cont
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.ComplementaryLemmas.ConnectedComodule
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Coalgebra.Convolution

noncomputable section

universe u v w w'

open CategoryTheory Limits MonoidalCategory Opposite Pseudofunctor TensorProduct

attribute [-instance] CoGrothendieck.categoryStruct
attribute [local instance 100] LieRing.ofAssociativeRing

namespace AlgebraicGeometry

section Jouanolou

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The ideal of Jouanolou's device in `R[e_ij]`: `tr e - 1`, the entries of `e² - e` and the
`2 × 2` minors `e_ik e_jl - e_il e_jk` of the generic matrix `e = (e_ij)`.
See more: beilinson-drinfeld-hitchin, p. 60, prose, within the proof of Proposition 2.12.6.
Catalogue: rt-con-jouanolou-s-device. -/
def jouanolouIdeal : Ideal (MvPolynomial (Fin (n + 1) × Fin (n + 1)) R) :=
  let e : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) R) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  Ideal.span ({e.trace - 1} ∪ Set.range (fun ij : Fin (n + 1) × Fin (n + 1) ↦
    (e * e - e) ij.1 ij.2) ∪ Set.range fun q : (Fin (n + 1) × Fin (n + 1)) × (Fin (n + 1) ×
      Fin (n + 1)) ↦ e q.1.1 q.2.1 * e q.1.2 q.2.2 - e q.1.1 q.2.2 * e q.1.2 q.2.1)

/-- Jouanolou's device `U = (ℙⁿ × ℙⁿ*) ∖ Z` over `Spec R`, `Z` the incidence correspondence: the
affine scheme of rank-one projectors, `Spec R[e_ij]/(e² = e, tr e = 1, 2 × 2 minors)`.
See more: beilinson-drinfeld-hitchin, p. 60, prose, within the proof of Proposition 2.12.6.
Catalogue: rt-con-jouanolou-s-device. -/
def jouanolouDevice : Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R
    (MvPolynomial (Fin (n + 1) × Fin (n + 1)) R ⧸ jouanolouIdeal R n))))

/-- An `A`-point of Jouanolou's device: a rank-one projector on `Aⁿ⁺¹`, i.e. `e² = e`, `tr e = 1`
and every `2 × 2` minor of `e` vanishes. Its image is the line, its kernel the hyperplane.
See more: beilinson-drinfeld-hitchin, p. 60, prose, within the proof of Proposition 2.12.6.
Catalogue: rt-con-jouanolou-s-device. -/
structure JouanolouPoint (A : Type v) [CommRing A] where
  /-- The projector `e`. -/
  mat : Matrix (Fin (n + 1)) (Fin (n + 1)) A
  idem : mat * mat = mat
  trace_eq : mat.trace = 1
  minor (i j k l : Fin (n + 1)) : mat i k * mat j l = mat i l * mat j k

variable {n} {A : Type v} [CommRing A]

/-- The projection `U → ℙⁿ`: the line `im e ⊆ Aⁿ⁺¹`.
See more: beilinson-drinfeld-hitchin, p. 60, prose, within the proof of Proposition 2.12.6.
Catalogue: rt-con-jouanolou-s-device. -/
def JouanolouPoint.line (x : JouanolouPoint n A) : Submodule A (Fin (n + 1) → A) :=
  LinearMap.range x.mat.mulVecLin

/-- The projection `U → ℙⁿ*`: the hyperplane `ker e ⊆ Aⁿ⁺¹`.
See more: beilinson-drinfeld-hitchin, p. 60, prose, within the proof of Proposition 2.12.6.
Catalogue: rt-con-jouanolou-s-device. -/
def JouanolouPoint.hyperplane (x : JouanolouPoint n A) : Submodule A (Fin (n + 1) → A) :=
  LinearMap.ker x.mat.mulVecLin

end Jouanolou

section Crystals

variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- The reduction `T_red → S` of an `S`-scheme `T` (Mathlib's nilradical subscheme).
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
def reductionOver (T : Over S) : Over S := Over.mk (T.left.nilradical.subschemeι ≫ T.hom)

/-- The closed immersion `T_red → T` over `S`.
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
def reductionOverι (T : Over S) : reductionOver T ⟶ T := Over.homMk T.left.nilradical.subschemeι

/-- The de Rham stack `Bun_𝒢^dR`: pairs `(T, P)`, `P` a `𝒢`-torsor on `X ×_S T_red`.
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
structure Bun.DeRham where
  /-- The test scheme `T → S`. -/
  base : Over S
  /-- The torsor on `X ×_S T_red`. -/
  torsor : Scheme.Torsor 𝒢 ((Over.pullback p).obj (reductionOver base))

namespace Bun.DeRham

variable {p 𝒢}

/-- A morphism of `Bun_𝒢^dR` over `f : T' → T`: the induced `T'_red → T_red` and a cartesian
equivariant square of torsors over it.
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
@[ext]
structure Hom (a b : Bun.DeRham p 𝒢) where
  /-- The map of test schemes. -/
  base : a.base ⟶ b.base
  /-- The map of reductions (unique, `T_red → T` being a monomorphism). -/
  red : reductionOver a.base ⟶ reductionOver b.base
  red_comm : red ≫ reductionOverι b.base = reductionOverι a.base ≫ base
  /-- The map of total spaces. -/
  tot : a.torsor.tot ⟶ b.torsor.tot
  [isModHom : IsModHom 𝒢 tot]
  isPullback : IsPullback tot a.torsor.proj b.torsor.proj ((Over.pullback p).map red)
attribute [instance] Hom.isModHom

/-- `Bun_𝒢^dR` as a category fibred over `Sch/S`.
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
instance : Category (Bun.DeRham p 𝒢) where
  Hom := Hom
  id a := { base := 𝟙 _, red := 𝟙 _
            red_comm := by simp only [Category.id_comp, Category.comp_id], tot := 𝟙 _
            isPullback := by rw [CategoryTheory.Functor.map_id]; exact IsPullback.id_horiz _ }
  comp f g := { base := f.base ≫ g.base, red := f.red ≫ g.red
                red_comm := by rw [Category.assoc, g.red_comm, reassoc_of% f.red_comm]
                tot := f.tot ≫ g.tot
                isPullback := by
                  rw [CategoryTheory.Functor.map_comp]
                  exact f.isPullback.paste_horiz g.isPullback }
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The structure functor `Bun_𝒢^dR → Sch/S`, `(T, P) ↦ T`.
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
def toBase : Bun.DeRham p 𝒢 ⥤ Over S where
  obj a := a.base
  map f := Hom.base f

end Bun.DeRham

/-- A cartesian module on a category `Y` fibred over `Sch/S` by `π`: for every `y` an
`O_{π y}`-module, for every `y' → y` over `f` an isomorphism `M_{y'} ≅ f^* M_y`, functorially.
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
structure CartesianModule {Y : Type*} [Category Y] (π : Y ⥤ Over S) where
  /-- The section `y ↦ (π y, M_y)`. -/
  functor : Y ⥤ CoGrothendieck (relativeModules (𝟙 S))
  functor_forget : functor ⋙ CoGrothendieck.forget _ = π
  cartesian {a b : Y} (f : a ⟶ b) : relativeModules.cartesian (𝟙 S) (functor.map f)

/-- A crystal of quasi-coherent modules on `Bun_𝒢` (an object of the heart of `D-mod(Bun_G)`): a
cartesian module on `Bun_𝒢^dR` with quasi-coherent values.
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
structure Bun.Crystal extends CartesianModule (Bun.DeRham.toBase (p := p) (𝒢 := 𝒢)) where
  isQuasicoherent (a : Bun.DeRham p 𝒢) : SheafOfModules.IsQuasicoherent
    (R := ((Over.pullback (𝟙 S)).obj (functor.obj a).base).left.ringCatSheaf) (functor.obj a).fiber

namespace Bun.Crystal

variable {p 𝒢}

/-- A morphism of crystals on `Bun_𝒢`: maps `M_a → N_a` of modules over the identity of each test
scheme, natural in `a ∈ Bun_𝒢^dR`.
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
@[ext]
structure Hom (M N : Bun.Crystal p 𝒢) where
  /-- The natural maps `M_a → N_a`. -/
  hom : M.functor ⟶ N.functor
  over : Functor.whiskerRight hom (CoGrothendieck.forget _) =
    eqToHom (M.functor_forget.trans N.functor_forget.symm)

/-- The category of crystals of quasi-coherent modules on `Bun_𝒢` (the heart of `D-mod(Bun_G)`).
See more: gaitsgory-outline-gl2, §0.2.1, unnumbered.
Catalogue: rt-def-d-modules-bun-g. -/
instance : Category (Bun.Crystal p 𝒢) where
  Hom := Hom
  id M := ⟨𝟙 _, by rw [Functor.whiskerRight_id']; exact (eqToHom_refl _ _).symm⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Functor.whiskerRight_comp, f.over, g.over, eqToHom_trans]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

end Bun.Crystal

variable {p 𝒢} {Y : Type*} [Category Y] {π : Y ⥤ Over S}

/-- The object `(S, line)` of `∫ᶜ (T ↦ Mod(T))`: a module `line` on the terminal `S`-scheme.
See more: glc-i-construction-functor, §1.3.1, unnumbered.
See more: glc-ii-kac-moody-fle, §9.2.1.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
def CartesianModule.constObj (line : (relativeModules (𝟙 S)).obj ⟨op (Over.mk (𝟙 S))⟩) :
    CoGrothendieck (relativeModules (𝟙 S)) :=
  ⟨Over.mk (𝟙 S), line⟩

/-- The constant section `y ↦ (S, line)` of `∫ᶜ (T ↦ Mod(T))` over `Y`. A definition, so that
the kernel compares two constant sections through their lines and never unfolds the identities
of `∫ᶜ` (the pullback pseudofunctor at `𝟙 S`).
See more: glc-i-construction-functor, §1.3.1, unnumbered.
See more: glc-ii-kac-moody-fle, §9.2.1.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
def CartesianModule.constFunctor (Y : Type*) [Category Y]
    (line : (relativeModules (𝟙 S)).obj ⟨op (Over.mk (𝟙 S))⟩) :
    Y ⥤ CoGrothendieck (relativeModules (𝟙 S)) :=
  (Functor.const Y).obj (CartesianModule.constObj line)

/-- The base of `(S, line)` is the terminal `S`-scheme.
See more: glc-i-construction-functor, §1.3.1, unnumbered.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
@[simp]
theorem CartesianModule.constObj_base
    (line : (relativeModules (𝟙 S)).obj ⟨op (Over.mk (𝟙 S))⟩) :
    (CartesianModule.constObj line).base = Over.mk (𝟙 S) :=
  rfl

/-- The fibre of `(S, line)` is `line`.
See more: glc-i-construction-functor, §1.3.1, unnumbered.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
@[simp]
theorem CartesianModule.constObj_fiber
    (line : (relativeModules (𝟙 S)).obj ⟨op (Over.mk (𝟙 S))⟩) :
    (CartesianModule.constObj line).fiber = line :=
  rfl

/-- The constant section takes the value `(S, line)` at every `y`.
See more: glc-i-construction-functor, §1.3.1, unnumbered.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
@[simp]
theorem CartesianModule.constFunctor_obj
    (line : (relativeModules (𝟙 S)).obj ⟨op (Over.mk (𝟙 S))⟩) (y : Y) :
    (CartesianModule.constFunctor Y line).obj y = CartesianModule.constObj line :=
  rfl

/-- The constant section sends every map to the identity of `(S, line)`.
See more: glc-i-construction-functor, §1.3.1, unnumbered.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
@[simp]
theorem CartesianModule.constFunctor_map
    (line : (relativeModules (𝟙 S)).obj ⟨op (Over.mk (𝟙 S))⟩) {y y' : Y} (f : y ⟶ y') :
    (CartesianModule.constFunctor Y line).map f = 𝟙 (CartesianModule.constObj line) :=
  rfl

/-- A constant value of a cartesian module `M`: a module `line` on `S` with cartesian maps
`M_y → line` over `π y → S`, natural in `y`, so that `M_y ≅ (π y)^* line`.
See more: glc-i-construction-functor, §1.3.1, unnumbered.
See more: glc-ii-kac-moody-fle, §9.2.1.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
structure CartesianModule.Constant (M : CartesianModule π) where
  /-- The constant value, a module on `S`. -/
  line : (relativeModules (𝟙 S)).obj ⟨op (Over.mk (𝟙 S))⟩
  /-- The maps `M_y → line`. -/
  toConst : M.functor ⟶ CartesianModule.constFunctor Y line
  cartesian (y : Y) : relativeModules.cartesian (𝟙 S) (toConst.app y)

end Crystals

end AlgebraicGeometry

section HarishChandra

open Coalgebra WithConv

variable (k : Type u) [Field k] (H : Type v) [CommRing H] [HopfAlgebra k H]
  (𝔤 : Type w) [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- `Lie K` for `K = Spec H`: the `ε`-derivations `ξ : H → k`, `ξ(ab) = ε(a)ξ(b) + ξ(a)ε(b)`.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
def HopfAlgebra.epsDerivations : Submodule k (H →ₗ[k] k) where
  carrier := {ξ | ∀ a b, ξ (a * b) = counit (R := k) a * ξ b + ξ a * counit (R := k) b}
  add_mem' {ξ η} hξ hη a b := by simp only [LinearMap.add_apply, hξ a b, hη a b]; ring
  zero_mem' a b := by simp only [LinearMap.zero_apply, mul_zero, zero_mul, add_zero]
  smul_mem' c ξ hξ a b := by simp only [LinearMap.smul_apply, smul_eq_mul, hξ a b]; ring

variable {k H}

namespace HopfAlgebra

/-- Auxiliary to the bracket of `Lie K`. The convolution `ξ * η = (ξ ⊗ η) ∘ Δ` of two
`ε`-derivations on a product:
`(ξ * η)(ab) = ε(a)(ξ * η)(b) + η(a)ξ(b) + ξ(a)η(b) + (ξ * η)(a)ε(b)`.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
private theorem convMul_apply_mul_of_mem_epsDerivations {ξ η : H →ₗ[k] k}
    (hξ : ξ ∈ epsDerivations k H) (hη : η ∈ epsDerivations k H) (a b : H) :
    (toConv ξ * toConv η) (a * b) = counit (R := k) a * (toConv ξ * toConv η) b +
      η a * ξ b + ξ a * η b + (toConv ξ * toConv η) a * counit (R := k) b := by
  have hl (f : H →ₗ[k] k) (c : H) : ∑ i ∈ (ℛ k c).index,
      counit (R := k) ((ℛ k c).left i) * f ((ℛ k c).right i) = f c := by
    have h := congr(LinearMap.mul' k k $(sum_counit_tmul_map_eq (R := k) f c (repr := ℛ k c)))
    simpa only [map_sum, LinearMap.mul'_apply, one_mul] using h
  have hr (f : H →ₗ[k] k) (c : H) : ∑ i ∈ (ℛ k c).index,
      f ((ℛ k c).left i) * counit (R := k) ((ℛ k c).right i) = f c := by
    have h := congr(LinearMap.mul' k k $(sum_map_tmul_counit_eq (R := k) f c (repr := ℛ k c)))
    simpa only [map_sum, LinearMap.mul'_apply, mul_one] using h
  have hc : comul (R := k) (a * b) = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      ((ℛ k a).left i * (ℛ k b).left j) ⊗ₜ[k] ((ℛ k a).right i * (ℛ k b).right j) := by
    rw [Bialgebra.comul_mul, ← (ℛ k a).eq, ← (ℛ k b).eq, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  rw [LinearMap.convMul_apply, hc]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, hξ _ _, hη _ _]
  rw [← hl (counit (R := k)) a, ← hl η a, ← hr ξ a, ← hr (counit (R := k)) b, ← hr ξ b,
    ← hl η b, (ℛ k a).convMul_apply, (ℛ k b).convMul_apply]
  simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Auxiliary to the bracket of `Lie K`. `Lie K` is closed under the commutator `ξ * η - η * ξ`
of the convolution ring `WithConv (H →ₗ[k] k)`.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
private theorem convCommutator_mem_epsDerivations {ξ η : H →ₗ[k] k} (hξ : ξ ∈ epsDerivations k H)
    (hη : η ∈ epsDerivations k H) :
    (toConv ξ * toConv η - toConv η * toConv ξ).ofConv ∈ epsDerivations k H := by
  intro a b
  change (toConv ξ * toConv η) (a * b) - (toConv η * toConv ξ) (a * b) =
    counit (R := k) a * ((toConv ξ * toConv η) b - (toConv η * toConv ξ) b) +
      ((toConv ξ * toConv η) a - (toConv η * toConv ξ) a) * counit (R := k) b
  rw [convMul_apply_mul_of_mem_epsDerivations hξ hη, convMul_apply_mul_of_mem_epsDerivations hη hξ]
  ring

namespace epsDerivations

/-- The bracket of `Lie K`: the commutator in the convolution ring `WithConv (H →ₗ[k] k)`.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
instance : Bracket (epsDerivations k H) (epsDerivations k H) where
  bracket ξ η := ⟨(toConv (ξ : H →ₗ[k] k) * toConv (η : H →ₗ[k] k) -
    toConv (η : H →ₗ[k] k) * toConv (ξ : H →ₗ[k] k)).ofConv,
    convCommutator_mem_epsDerivations ξ.2 η.2⟩

/-- The bracket of `Lie K` is the ring commutator of the convolution ring.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem toConv_lie (ξ η : epsDerivations k H) :
    toConv ((⁅ξ, η⁆ : epsDerivations k H) : H →ₗ[k] k) =
      ⁅toConv (ξ : H →ₗ[k] k), toConv (η : H →ₗ[k] k)⁆ := by
  rw [Ring.lie_def]; rfl

/-- `toConv` is additive on `Lie K`.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem toConv_add (ξ η : epsDerivations k H) :
    toConv ((ξ + η : epsDerivations k H) : H →ₗ[k] k) =
      toConv (ξ : H →ₗ[k] k) + toConv (η : H →ₗ[k] k) := rfl

/-- `toConv` is `k`-linear on `Lie K`.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem toConv_smul (c : k) (ξ : epsDerivations k H) :
    toConv ((c • ξ : epsDerivations k H) : H →ₗ[k] k) = c • toConv (ξ : H →ₗ[k] k) := rfl

/-- `Lie K` is a Lie ring under the convolution commutator.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
instance : LieRing (epsDerivations k H) where
  add_lie ξ η ζ := Subtype.ext <| toConv_injective <| by
    simp only [toConv_lie, toConv_add]; exact add_lie (toConv (ξ : H →ₗ[k] k)) _ _
  lie_add ξ η ζ := Subtype.ext <| toConv_injective <| by
    simp only [toConv_lie, toConv_add]; exact lie_add (toConv (ξ : H →ₗ[k] k)) _ _
  lie_self ξ := Subtype.ext <| toConv_injective <| by
    simp only [toConv_lie]; exact lie_self (toConv (ξ : H →ₗ[k] k))
  leibniz_lie ξ η ζ := Subtype.ext <| toConv_injective <| by
    simp only [toConv_lie, toConv_add]; exact leibniz_lie (toConv (ξ : H →ₗ[k] k)) _ _

/-- `Lie K` is a Lie algebra over `k`.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
instance : LieAlgebra k (epsDerivations k H) where
  lie_smul c ξ η := Subtype.ext <| toConv_injective <| by
    simp only [toConv_lie, toConv_smul, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

end epsDerivations

end HopfAlgebra

variable {𝔤}

/-- The `𝔤`-action `𝔤 ⊗ M → M` is a map of right `H`-comodules (`H`-coaction `ad` on `𝔤`).
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
def RightComodule.IsLieEquivariant (ad : RightComodule k H 𝔤) {M : Type*} [AddCommGroup M]
    [Module k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M] (ρ : RightComodule k H M) : Prop :=
  ρ.coact ∘ₗ (LieModule.toModuleHom k 𝔤 M : 𝔤 ⊗[k] M →ₗ[k] M) =
    TensorProduct.map (LieModule.toModuleHom k 𝔤 M : 𝔤 ⊗[k] M →ₗ[k] M) (LinearMap.mul' k H) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k 𝔤 H M H : _ →ₗ[k] _) ∘ₗ
        TensorProduct.map ad.coact ρ.coact

variable (k H 𝔤)

namespace HopfAlgebra

/-- The point derivations of `H` in their two forms: as linear forms and as the official Lie algebra
of `K`. -/
def epsDerivations.equivPointDerivation : epsDerivations k H ≃ₗ⁅k⁆ PointDerivation k H where
  toFun ξ := .mk ξ ξ.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {ξ η} := Subtype.ext (epsDerivations.toConv_lie ξ η)
  invFun ξ := ⟨PointDerivation.toForm k H ξ, PointDerivation.toForm_mul ξ⟩
  left_inv _ := rfl
  right_inv _ := rfl

end HopfAlgebra

end HarishChandra

section HarishChandraPair

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] (𝔤 : Type w) [LieRing 𝔤]
  [LieAlgebra k 𝔤]

namespace HopfAlgebra

/-- A pair `(𝔤, K)` with all properties of a Harish-Chandra pair except that `ι` need not commute
with `K`. -/
structure PreHarishChandraPair where
  /-- The action of the algebraic group `K` on `𝔤`. -/
  ad : RightComodule k H 𝔤
  /-- The group acts by automorphisms of the Lie algebra. -/
  ad_bracket : ad.IsLieEquivariant ad
  /-- The map `Lie K → 𝔤` of Lie algebras. -/
  ι : HopfAlgebra.epsDerivations k H →ₗ⁅k⁆ 𝔤
  /-- The derivative of the action of `K` is the bracket. -/
  bracket_ι (ξ : HopfAlgebra.epsDerivations k H) (x : 𝔤) :
    ⁅ι ξ, x⁆ = TensorProduct.rid k 𝔤 ((ξ : H →ₗ[k] k).lTensor 𝔤 (ad.coact x))

variable {k H 𝔤}

namespace PreHarishChandraPair

variable [Algebra.FiniteType k H] (P : PreHarishChandraPair k H 𝔤)

/-- The map `ι` commutes with `K`, which acts on `Lie K` by the adjoint representation. -/
def IsEquivariant : Prop :=
  ∀ ξ, P.ad.coact (P.ι ξ) =
    (P.ι.comp (epsDerivations.equivPointDerivation k H).symm.toLieHom :
      PointDerivation k H →ₗ[k] 𝔤).rTensor H
        (adjointCoact k H (epsDerivations.equivPointDerivation k H ξ))

/-- For connected `K` in characteristic zero `ι` commutes with `K`. -/
theorem isEquivariant [CharZero k] [IsDomain H] : P.IsEquivariant := fun ξ =>
  ComplementaryLemmas.coact_eq_rTensor_adjointCoact
    (ι := P.ι.comp (epsDerivations.equivPointDerivation k H).symm.toLieHom) (fun _ => P.bracket_ι _)
    (epsDerivations.equivPointDerivation k H ξ)

end PreHarishChandraPair

variable (k H 𝔤)

/-- A Harish-Chandra pair `(𝔤, K)`: an algebraic group `K = Spec H` that acts on the Lie algebra `𝔤`
by automorphisms, and a `K`-equivariant map of Lie algebras `ι : Lie K → 𝔤`, such that the
derivative of the action of `K` is the bracket with the image of `ι`. The map `ι` need not be
injective, and `𝔤` may have infinite dimension.

In `LieAlgebra.HarishChandraPair` the group is an abstract one.

See more: ben-zvi-nadler-betti p.28
Catalogue: rt-def-category-harish-chandra-modules. -/
structure HarishChandraPair [Algebra.FiniteType k H] extends PreHarishChandraPair k H 𝔤 where
  /-- The map `ι` commutes with `K`. For connected `K` in characteristic zero this is automatic. -/
  isEquivariant : toPreHarishChandraPair.IsEquivariant := by
    exact HopfAlgebra.PreHarishChandraPair.isEquivariant _

variable {k H 𝔤} [Algebra.FiniteType k H]

/-- A Harish-Chandra `(𝔤, K)`-module structure on a `𝔤`-module `M`: an algebraic `K`-action (a
right `H`-coaction) for which `𝔤 ⊗ M → M` is equivariant, with differential the `𝔤`-action on
`Lie K`. No finiteness is imposed (unlike `LieAlgebra.HarishChandraPair.HarishChandraModule`).
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
structure HarishChandraPair.ModuleStr (P : HarishChandraPair k H 𝔤) (M : Type*) [AddCommGroup M]
    [Module k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M] where
  /-- The `K`-action. -/
  coact : RightComodule k H M
  equivariant : P.ad.IsLieEquivariant coact
  act_ι (ξ : HopfAlgebra.epsDerivations k H) (m : M) :
    ⁅P.ι ξ, m⁆ = TensorProduct.rid k M ((ξ : H →ₗ[k] k).lTensor M (coact.coact m))

end HopfAlgebra

variable {H}

/-- The augmentation `U(𝔤) → k`, `x ↦ 0` on `𝔤`: the central character of the trivial module.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
def UniversalEnvelopingAlgebra.trivialAugmentation : UniversalEnvelopingAlgebra k 𝔤 →ₐ[k] k :=
  UniversalEnvelopingAlgebra.lift k 0

/-- `M` has trivial infinitesimal character: `z ∈ Z(𝔤)` acts by the scalar `augmentation z`.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
def LieModule.HasTrivialInfinitesimalCharacter (M : Type*) [AddCommGroup M] [Module k M]
    [LieRingModule 𝔤 M] [LieModule k 𝔤 M] : Prop :=
  ∀ z ∈ Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤),
    UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k 𝔤 M) z =
      algebraMap k (Module.End k M) (UniversalEnvelopingAlgebra.trivialAugmentation k 𝔤 z)

/-- `M` has generalised trivial infinitesimal character: every `m` is killed by a power of the
kernel `J ⊆ Z(𝔤)` of the augmentation.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
def LieModule.HasGeneralizedTrivialInfinitesimalCharacter (M : Type*) [AddCommGroup M]
    [Module k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M] : Prop :=
  ∀ m : M, ∃ N : ℕ, ∀ z ∈ RingHom.ker ((UniversalEnvelopingAlgebra.trivialAugmentation k 𝔤).comp
    (Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)).val) ^ N,
      UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k 𝔤 M) z m = 0

variable {k 𝔤} [Algebra.FiniteType k H]

namespace HopfAlgebra

/-- A Harish-Chandra `(𝔤, K)`-module, bundled: a `𝔤`-module with a Harish-Chandra module
structure.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
structure HarishChandraModuleCat (P : HarishChandraPair k H 𝔤) where
  /-- The underlying vector space. -/
  carrier : Type w'
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module k carrier]
  [isLieRingModule : LieRingModule 𝔤 carrier]
  [isLieModule : LieModule k 𝔤 carrier]
  /-- The `K`-action. -/
  str : P.ModuleStr carrier

attribute [instance] HarishChandraModuleCat.isAddCommGroup HarishChandraModuleCat.isModule
  HarishChandraModuleCat.isLieRingModule HarishChandraModuleCat.isLieModule

namespace HarishChandraModuleCat

variable {P : HarishChandraPair k H 𝔤}

/-- A Harish-Chandra module coerces to its underlying vector space.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
instance : CoeSort (HarishChandraModuleCat.{u, w, w'} P) (Type w') := ⟨carrier⟩

/-- A morphism of Harish-Chandra modules: a `𝔤`-linear map `M → N` that is a map of
`H`-comodules (`K`-equivariant).
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
@[ext]
structure Hom (M N : HarishChandraModuleCat.{u, w, w'} P) where
  /-- The `𝔤`-linear map. -/
  hom : M →ₗ⁅k,𝔤⁆ N
  comm : N.str.coact.coact ∘ₗ (hom : M →ₗ[k] N) =
    (hom : M →ₗ[k] N).rTensor H ∘ₗ M.str.coact.coact

/-- The abelian category of Harish-Chandra `(𝔤, K)`-modules.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
instance : Category (HarishChandraModuleCat.{u, w, w'} P) where
  Hom := Hom
  id M := ⟨LieModuleHom.id, by
    rw [show ((LieModuleHom.id : M →ₗ⁅k,𝔤⁆ M) : M →ₗ[k] M) = LinearMap.id from rfl,
      LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]⟩
  comp f g := ⟨g.hom.comp f.hom, by
    rw [LieModuleHom.toLinearMap_comp, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc,
      f.comm, ← LinearMap.comp_assoc, LinearMap.rTensor_comp]⟩
  id_comp f := Hom.ext rfl
  comp_id f := Hom.ext rfl
  assoc f g h := Hom.ext rfl

variable (P)

/-- `Rep_0(𝔤, K)`: the Harish-Chandra modules with trivial infinitesimal character.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
def trivialInfinitesimalCharacter : ObjectProperty (HarishChandraModuleCat.{u, w, w'} P) :=
  fun M ↦ LieModule.HasTrivialInfinitesimalCharacter k 𝔤 M

/-- `Rep_0̂(𝔤, K)`: the Harish-Chandra modules with generalised trivial infinitesimal character.
See more: ben-zvi-nadler-betti, §4.9.1, unnumbered.
Catalogue: rt-def-category-harish-chandra-modules. -/
def generalizedTrivialInfinitesimalCharacter :
    ObjectProperty (HarishChandraModuleCat.{u, w, w'} P) :=
  fun M ↦ LieModule.HasGeneralizedTrivialInfinitesimalCharacter k 𝔤 M

end HarishChandraModuleCat

end HopfAlgebra

end HarishChandraPair
