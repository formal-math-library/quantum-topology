import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.CategoryTheory.Presentable.DGCategory.Graded
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic

noncomputable section

universe u w

open CategoryTheory Limits TensorProduct

namespace Rep

variable (k : Type u) [Field k]

/-- *Shearing* `M ↦ M♯ = ⊕_n M_n[n]` of `𝔾_m`-equivariant complexes, an autoequivalence of
`Rep(𝔾_m)`: the weight-`n` piece is shifted cohomologically by `n`. Its inverse is *unshearing*
`N ↦ N♭ = ⊕_n N_n[-n]`. Version (a) of the two shearing equivalences.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.1, unnumbered
(displayed formulas).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.7.2.
Catalogue: rt-def-shearing, rt-con-two-shearing-equivalences-rep-rep-rep-rep-super. -/
def GmCochain.shear : GmCochain k ≌ GmCochain k :=
  Equivalence.pi fun n => shiftEquiv (CochainComplex (ModuleCat.{u} k) ℤ) n

/-- `Rep^super(𝔾_m)` at chain level: `𝔾_m`-equivariant complexes of super vector spaces, a cochain
complex `M n p` for each weight `n` and parity `p` (the differential is even).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.1, unnumbered.
Catalogue: rt-def-parity-corrected-shearing-super-graded-vector-spaces. -/
abbrev GmSuperCochain : Type (u + 1) :=
  ℤ → ZMod 2 → CochainComplex (ModuleCat.{u} k) ℤ

/-- *Parity-corrected shearing* on `Rep^super(𝔾_m)`: `M ↦ ⊕_n Π^n M_n[n]`, so
`(M♮)_{n,p} = (M_{n,p+n})⟦n⟧`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.1, unnumbered.
Catalogue: rt-def-parity-corrected-shearing-super-graded-vector-spaces. -/
def parityShear : GmSuperCochain k ≌ GmSuperCochain k :=
  Equivalence.pi fun n =>
    (Pi.equivalenceOfEquiv (fun _ : ZMod 2 => CochainComplex (ModuleCat.{u} k) ℤ)
      (Equiv.addRight (n : ZMod 2))).symm.trans
      (Equivalence.pi fun _ => shiftEquiv (CochainComplex (ModuleCat.{u} k) ℤ) n)

/-- Forgetting the super structure, `Rep^super(𝔾_m) → Rep(𝔾_m)`: the weight-`n` complex is the
direct sum `M n 0 ⊞ M n 1` of the even and the odd part.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5.7, equation (2.6).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.7.2.
Catalogue: rt-con-shearing-graded-complex,
rt-con-two-shearing-equivalences-rep-rep-rep-rep-super. -/
def GmSuperCochain.forget : GmSuperCochain k ⥤ GmCochain k where
  obj M n := M n 0 ⊞ M n 1
  map f n := biprod.map (f n 0) (f n 1)
  map_id M := by
    funext n
    apply biprod.hom_ext <;>
      simp only [Pi.id_apply, biprod.map_fst, biprod.map_snd, Category.comp_id, Category.id_comp]
  map_comp f g := by
    funext n
    apply biprod.hom_ext <;>
      simp only [Pi.comp_apply, biprod.map_fst, biprod.map_snd, Category.assoc,
        biprod.map_fst_assoc, biprod.map_snd_assoc]

/-- A `𝔾_m`-equivariant complex of vector spaces as a purely even super complex.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5.7, equation (2.6).
Catalogue: rt-con-shearing-graded-complex. -/
def GmCochain.toSuper : GmCochain k ⥤ GmSuperCochain k :=
  Functor.pi fun _ => GradedObject.single (0 : ZMod 2)

/-- The *shear* `N ↦ N♮ = ⊕_i Π^i N_i[i]` of a `𝔾_m`-equivariant complex of vector spaces, a
`𝔾_m`-equivariant complex of super vector spaces.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5.7, equation (2.6).
Catalogue: rt-con-shearing-graded-complex. -/
def shearToSuper : GmCochain k ⥤ GmSuperCochain k :=
  GmCochain.toSuper k ⋙ (parityShear k).functor

/-- `Rep^super_ε(𝔾_m)`: the `𝔾_m`-equivariant super complexes whose parity is the action of
`-1 ∈ 𝔾_m`, i.e. whose weight-`n` piece is concentrated in parity `n mod 2`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.7.2.
Catalogue: rt-con-two-shearing-equivalences-rep-rep-rep-rep-super. -/
def GmSuperCochain.parityIsWeight : ObjectProperty (GmSuperCochain k) := fun M =>
  ∀ (n : ℤ) (p : ZMod 2), p ≠ n → IsZero (M n p)

/-- Version (b) of the shearing equivalences, `Rep(𝔾_m) → Rep^super_ε(𝔾_m)`, `N ↦ N♮`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.7.2.
Catalogue: rt-con-two-shearing-equivalences-rep-rep-rep-rep-super. -/
def shearSuperEps : GmCochain k ⥤ (GmSuperCochain.parityIsWeight k).FullSubcategory :=
  ObjectProperty.lift _ (shearToSuper k) fun _ n p hp => by
    have h : p + (n : ZMod 2) ≠ 0 := by
      revert hp; generalize (n : ZMod 2) = m; revert p m; decide
    show IsZero ((shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (_ : ℤ)).obj
      ((GradedObject.single (C := CochainComplex (ModuleCat.{u} k) ℤ) (0 : ZMod 2)).obj _ (p + n)))
    exact Functor.map_isZero _ (GradedObject.isInitialSingleObjApply _ _ _ h).isZero

end Rep

/-- A complex of `k`-vector spaces with a Frobenius action: a cochain complex with an action of
the infinite cyclic group `Multiplicative ℤ` (Mathlib's `Action`), the Frobenius `F` acting as the
generator.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5.2.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
abbrev FrobeniusComplex (k : Type u) [Field k] : Type (u + 1) :=
  Action (CochainComplex (ModuleCat.{u} k) ℤ) (Multiplicative ℤ)

namespace FrobeniusComplex

variable {k : Type u} [Field k]

/-- The complex `X` with Frobenius `F` generated by an automorphism `F : X ≅ X`: `m ↦ F^m`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5.2.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
def ofIso {X : CochainComplex (ModuleCat.{u} k) ℤ} (F : X ≅ X) : FrobeniusComplex k :=
  ⟨X, (Aut.toEnd X).comp (zpowersHom (Aut X) F)⟩

/-- The Frobenius `F` of `V`: the action of the generator `1 ∈ ℤ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5.2.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
def frob (V : FrobeniusComplex k) : V.V ≅ V.V :=
  V.ρAut (Multiplicative.ofAdd 1)

/-- `V(a,b] = V[b] ⊗ k(a)` for `a = n/2`: the shift `V⟦b⟧` with Frobenius twisted by `q^{-a}`,
i.e. generated by `s^{-n} • F[b]` for the fixed square root `s = √q`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5.2.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
def twistShift (V : FrobeniusComplex k) (s : kˣ) (n b : ℤ) : FrobeniusComplex k :=
  ofIso (X := V.V⟦b⟧)
    { hom := ((s ^ (-n) : kˣ) : k) • (shiftFunctor _ b).map V.frob.hom
      inv := (((s ^ (-n))⁻¹ : kˣ) : k) • (shiftFunctor _ b).map V.frob.inv
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← CategoryTheory.Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_smul] }

end FrobeniusComplex

/-- The *grading group* `G_gr`. Following §2.8 it is the multiplicative group, modelled here by
its functor of points `R ↦ Rˣ` on commutative `k`-algebras. This is the library's
`AlgebraicGeometry.AffineGroupScheme.multiplicativeGroup`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.4, unnumbered, prose.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.8, prose.
Catalogue: rt-not-grading-group-ggr-2. -/
abbrev CommAlgCat.gradingGroup (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  AlgebraicGeometry.AffineGroupScheme.multiplicativeGroup k

/-- An object of `Rep_{2ρ}(Ǧ)♮`: a finite-dimensional comodule `V` over `H = k[Ǧ]` with a
`ℤ`-grading `V = ⊕ V_n` equal to the action of the cocharacter `ρ = 2ρ : 𝔾_m → Ǧ`, i.e.
`(id ⊗ ρ)(δ v) = v ⊗ Tⁿ` for `v ∈ V_n`; `V_n` sits in cohomological degree `-n` after shearing
(`M♯ = ⊕ M_n[n]`, as in (6.11)), and in degree `n` after unshearing.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.5.3, p. 137.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
structure HopfAlgebra.CocharacterGradedComodule {k : Type u} [Field k] {H : Type*} [CommRing H]
    [HopfAlgebra k H] (ρ : H →ₐc[k] LaurentPolynomial k) (V : Type*) [AddCommGroup V]
    [Module k V] extends RightComodule k H V where
  /-- `V` is finite-dimensional. -/
  finiteDimensional : FiniteDimensional k V
  /-- The grading `n ↦ V_n`. -/
  grading : ℤ → Submodule k V
  /-- `V` is the internal direct sum `⊕_n V_n` of its graded pieces. -/
  isInternal : DirectSum.IsInternal grading
  /-- The grading is the `ρ`-weight grading: `(id ⊗ ρ)(δ v) = v ⊗ Tⁿ` for `v ∈ V_n`. -/
  weight (n : ℤ) (v : V) : v ∈ grading n →
    ρ.toLinearMap.lTensor V (coact v) = v ⊗ₜ LaurentPolynomial.T n

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  (ρ : H →ₐc[k] LaurentPolynomial k)

/-- `Rep_{2ρ}(Ǧ)♮`, bundled: a `k`-vector space `V` with the structure of a finite-dimensional
`H`-comodule graded by its `ρ`-weights.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.5.3, p. 137.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
structure CocharacterGradedComodCat where
  /-- The underlying vector space `V`. -/
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module k carrier]
  /-- The graded comodule structure on `V`. -/
  str : CocharacterGradedComodule ρ carrier

attribute [instance] CocharacterGradedComodCat.isAddCommGroup
  CocharacterGradedComodCat.isModule

namespace CocharacterGradedComodCat

variable {ρ}

/-- A morphism of `Rep_{2ρ}(Ǧ)♮`: a `k`-linear map `f : V → W` commuting with the coactions and
sending `V_n` into `W_n`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.5.3, p. 137.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
@[ext]
structure Hom (X Y : CocharacterGradedComodCat.{u, w} ρ) where
  /-- The underlying `k`-linear map `f`. -/
  toLinearMap : X.carrier →ₗ[k] Y.carrier
  /-- `f` is a comodule map: `δ_W ∘ f = (f ⊗ id) ∘ δ_V`. -/
  coact_comp : Y.str.coact ∘ₗ toLinearMap = toLinearMap.rTensor H ∘ₗ X.str.coact
  /-- `f` preserves the grading: `f(V_n) ⊆ W_n`. -/
  map_grading (n : ℤ) : X.str.grading n ≤ (Y.str.grading n).comap toLinearMap

/-- The category `Rep_{2ρ}(Ǧ)♮` of graded comodules and graded comodule maps.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.5.3, p. 137.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
instance : Category (CocharacterGradedComodCat.{u, w} ρ) where
  Hom := Hom
  id X := ⟨LinearMap.id, by rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id],
    fun _ => le_refl _⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, by
    rw [LinearMap.rTensor_comp, ← LinearMap.comp_assoc, g.coact_comp, LinearMap.comp_assoc,
      f.coact_comp, LinearMap.comp_assoc],
    fun n => (f.map_grading n).trans (Submodule.comap_mono (g.map_grading n))⟩

end CocharacterGradedComodCat

end HopfAlgebra
