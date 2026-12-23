import Canon.GroupTheory.Coxeter.Parabolic
import Canon.RepresentationTheory.Soergel.PolynomialRing
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.GradedMulAction
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

open CategoryTheory DirectSum
open scoped TensorProduct

universe w

/-- An object of the combinatorial category `K(Ω,A)` (§14.5), without its finiteness conditions:
`A^∅`-modules `M(λ)` (`A`-modules on which each `h_γ` is bijective) and `A^β`-submodules
`M(λ,β) ⊂ M(λ) ⊕ M(β↑λ)` (`h_γ M(λ,β) = M(λ,β)` for `γ ≠ β`), inside `M(λ) ⊕ 0` when `β↑λ = λ`.
`K(Ω,A)` itself is `CombinatorialCategory`, the full subcategory of the finite objects (`IsFinite`):
almost all `M(λ)` zero, each `M(λ)` and `M(λ,β)` finitely generated over `A^∅` and `A^β`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2, unnumbered.
Catalogue: rt-def-graded-combinatorial-category-k. -/
structure CombinatorialObject {Ω Φ : Type*} (A : Type*) [CommRing A] (h : Φ → A)
    (up : Φ → Ω → Ω) where
  /-- The module `M(λ)`. -/
  obj : Ω → Type w
  /-- The additive groups `M(λ)`. -/
  [addCommGroup : ∀ l, AddCommGroup (obj l)]
  /-- The `A`-modules `M(λ)`. -/
  [module : ∀ l, Module A (obj l)]
  /-- `M(λ)` is an `A^∅`-module: each `h_γ` acts bijectively. -/
  bijective_smul : ∀ l γ, Function.Bijective (h γ • LinearMap.id : obj l →ₗ[A] obj l)
  /-- The submodule `M(λ,β) ⊂ M(λ) ⊕ M(β↑λ)`. -/
  sub : ∀ l β, Submodule A (obj l × obj (up β l))
  /-- `M(λ,β)` is an `A^β`-submodule: `h_γ M(λ,β) = M(λ,β)` for `γ ≠ β`. -/
  map_smul_sub : ∀ l β γ, γ ≠ β → (sub l β).map (h γ • LinearMap.id) = sub l β
  /-- If `β↑λ = λ`, then `M(λ,β) ⊂ M(λ) ⊕ 0`. -/
  sub_le_ker_snd : ∀ l β, up β l = l → sub l β ≤ LinearMap.ker (LinearMap.snd A _ _)

namespace CombinatorialObject

attribute [instance] addCommGroup module

variable {Ω Φ A : Type*} [CommRing A] {h : Φ → A} {up : Φ → Ω → Ω}

/-- A morphism of `K(Ω,A)`: `A`-linear (hence `A^∅`-linear) maps `φ_λ : M(λ) → N(λ)` with
`(φ_λ ⊕ φ_{β↑λ})(M(λ,β)) ⊂ N(λ,β)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2, unnumbered.
Catalogue: rt-def-graded-combinatorial-category-k. -/
@[ext] structure Hom (M N : CombinatorialObject.{w} A h up) where
  /-- The component `φ_λ`. -/
  app : ∀ l, M.obj l →ₗ[A] N.obj l
  /-- `(φ_λ ⊕ φ_{β↑λ})(M(λ,β)) ⊂ N(λ,β)`. -/
  map_sub : ∀ l β, ∀ x ∈ M.sub l β, (app l x.1, app (up β l) x.2) ∈ N.sub l β

/-- The category of these objects, composition componentwise; `K(Ω,A)` is its full subcategory of
finite objects.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2, unnumbered.
Catalogue: rt-def-graded-combinatorial-category-k. -/
instance category : Category (CombinatorialObject.{w} A h up) where
  Hom := Hom
  id _ := ⟨fun _ => LinearMap.id, fun _ _ _ hx => hx⟩
  comp f g := ⟨fun l => g.app l ∘ₗ f.app l, fun l β x hx => g.map_sub l β _ (f.map_sub l β x hx)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `Hom_{K(Ω,A)}(M,N)` inside `∏_λ Hom_A(M(λ),N(λ))`: the `A`-submodule of families `(φ_λ)` with
`(φ_λ ⊕ φ_{β↑λ})(M(λ,β)) ⊂ N(λ,β)` (each `N(λ,β)` is a submodule).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.8, eq. (4).
Catalogue: rt-def-graded-combinatorial-category-k. -/
def homSubmodule (M N : CombinatorialObject.{w} A h up) :
    Submodule A (∀ l, M.obj l →ₗ[A] N.obj l) where
  carrier := {φ | ∀ l β, ∀ x ∈ M.sub l β, (φ l x.1, φ (up β l) x.2) ∈ N.sub l β}
  add_mem' hφ hψ l β x hx := (N.sub l β).add_mem (hφ l β x hx) (hψ l β x hx)
  zero_mem' l β _ _ := (N.sub l β).zero_mem
  smul_mem' a _ hφ l β x hx := (N.sub l β).smul_mem a (hφ l β x hx)

/-- A morphism `M ⟶ N` of `K(Ω,A)` is its family `(φ_λ) ∈ homSubmodule M N`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.8, eq. (4).
Catalogue: rt-def-graded-combinatorial-category-k. -/
def homEquiv (M N : CombinatorialObject.{w} A h up) : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.app, f.map_sub⟩
  invFun φ := ⟨φ.1, φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Hom_{K(Ω,A)}(M,N)` is an additive group: `(φ + ψ)_λ = φ_λ + ψ_λ`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.8, eq. (4).
Catalogue: rt-def-graded-combinatorial-category-k. -/
instance homAddCommGroup (M N : CombinatorialObject.{w} A h up) : AddCommGroup (M ⟶ N) :=
  (homEquiv M N).addCommGroup

/-- `Hom_{K(Ω,A)}(M,N)` is an `A`-module: `(a • φ)_λ = a • φ_λ`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.8, eq. (4).
Catalogue: rt-def-graded-combinatorial-category-k. -/
instance homModule (M N : CombinatorialObject.{w} A h up) : Module A (M ⟶ N) :=
  (homEquiv M N).module A

/-- `K(Ω,A)` is preadditive, sums of morphisms componentwise.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.8, eq. (4).
Catalogue: rt-def-graded-combinatorial-category-k. -/
instance preadditive : Preadditive (CombinatorialObject.{w} A h up) where
  add_comp _ _ _ f f' g :=
    Hom.ext (funext fun l => LinearMap.comp_add (f.app l) (f'.app l) (g.app l))
  comp_add _ _ _ f g g' :=
    Hom.ext (funext fun l => LinearMap.add_comp (f.app l) (g'.app l) (g.app l))

/-- `K(Ω,A)` is `A`-linear, scalars acting componentwise.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.8, eq. (4).
Catalogue: rt-def-graded-combinatorial-category-k. -/
instance linear : Linear A (CombinatorialObject.{w} A h up) where
  homModule := homModule
  smul_comp _ _ _ a f g := Hom.ext (funext fun l => LinearMap.comp_smul (g.app l) a (f.app l))
  comp_smul _ _ _ f a g := Hom.ext (funext fun l => LinearMap.smul_comp a (g.app l) (f.app l))

variable (A' : Type w) [CommRing A'] [Algebra A A']

/-- Extension of scalars `M ↦ M_{A'}`: `M_{A'}(λ) = A' ⊗_A M(λ)`, and `M_{A'}(λ,β)` the image of
`A' ⊗_A M(λ,β)`, i.e. the `A'`-span of the `(1 ⊗ x, 1 ⊗ y)`, `(x, y) ∈ M(λ,β)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.8, eq. (1).
Catalogue: rt-con-extension-scalars-functor-k-k. -/
@[reducible] noncomputable def baseChange (M : CombinatorialObject.{w} A h up) :
    CombinatorialObject.{w} A' (algebraMap A A' ∘ h) up where
  obj l := A' ⊗[A] M.obj l
  bijective_smul l γ := by
    convert ((LinearEquiv.ofBijective _ (M.bijective_smul l γ)).baseChange A A' _ _).bijective
      using 1
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a m => simp only [Function.comp_apply, algebraMap_smul, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, LinearEquiv.baseChange_tmul, LinearEquiv.ofBijective_apply,
        TensorProduct.tmul_smul]
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  sub l β := Submodule.span A' ((fun x : M.obj l × M.obj (up β l) =>
    ((1 : A') ⊗ₜ[A] x.1, (1 : A') ⊗ₜ[A] x.2)) '' M.sub l β)
  map_smul_sub l β γ hγ := by
    rw [Submodule.map_span, Set.image_image]
    conv_rhs => rw [← M.map_smul_sub l β γ hγ, Submodule.map_coe, Set.image_image]
    exact congrArg _ (Set.image_congr fun x _ => by
      simp only [Function.comp_apply, algebraMap_smul, LinearMap.smul_apply, LinearMap.id_coe,
        id_eq, Prod.smul_mk, Prod.smul_fst, TensorProduct.tmul_smul, Prod.smul_snd])
  sub_le_ker_snd l β hl := Submodule.span_le.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    have : x.2 = 0 := by
      simpa only [LinearMap.mem_ker, LinearMap.snd_apply] using M.sub_le_ker_snd l β hl hx
    simp only [this, TensorProduct.tmul_zero, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.snd_apply]

/-- The extension-of-scalars functor `K(Ω,A) → K(Ω,A')`, `φ ↦ (id ⊗ φ_λ)_λ`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.8, eq. (1).
Catalogue: rt-con-extension-scalars-functor-k-k. -/
noncomputable def baseChangeFunctor :
    CombinatorialObject.{w} A h up ⥤ CombinatorialObject.{w} A' (algebraMap A A' ∘ h) up where
  obj M := M.baseChange A'
  map {M N} f := ⟨fun l => (f.app l).baseChange A', fun l β x hx => by
    refine (Submodule.span_le.2 ?_ : _ ≤ ((N.baseChange A').sub l β).comap
      (((f.app l).baseChange A').prodMap ((f.app (up β l)).baseChange A'))) hx
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, f.map_sub l β y hy, by
      simp only [LinearMap.prodMap_apply, LinearMap.baseChange_tmul]⟩)⟩
  map_id _ := Hom.ext (funext fun _ => LinearMap.baseChange_id)
  map_comp _ _ := Hom.ext (funext fun _ => LinearMap.baseChange_comp ..)

/-- The compatible subobject of `M` on a family of `A^∅`-submodules `N(λ) ⊂ M(λ)`:
`N(λ,β) = M(λ,β) ∩ (N(λ) ⊕ N(β↑λ))`, the kernel of `M(λ,β) → (M(λ) ⊕ M(β↑λ))/(N(λ) ⊕ N(β↑λ))`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.11, unnumbered.
Catalogue: rt-con-compatible-subobjects-quotients-inverse-images-k-general. -/
@[reducible] def compatibleSubobject (M : CombinatorialObject.{w} A h up)
    (N : ∀ l, Submodule A (M.obj l))
    (hN : ∀ l γ, (N l).map (h γ • LinearMap.id) = N l) : CombinatorialObject.{w} A h up where
  obj l := N l
  bijective_smul l γ := ⟨fun x y hxy => Subtype.ext ((M.bijective_smul l γ).1
      (congrArg Subtype.val hxy)), fun y => by
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 ((hN l γ).ge y.2)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  sub l β := (M.sub l β).comap ((N l).subtype.prodMap (N (up β l)).subtype)
  map_smul_sub l β γ hγ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => ?_) fun x hx => ?_
    · rw [Submodule.mem_comap, ← M.map_smul_sub l β γ hγ]; exact ⟨_, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 ((M.map_smul_sub l β γ hγ).ge hx)
    have key : ∀ l' (y : M.obj l'), h γ • y ∈ N l' → y ∈ N l' := fun l' y hy => by
      obtain ⟨a, ha, e⟩ := Submodule.mem_map.1 ((hN l' γ).ge hy)
      exact (M.bijective_smul l' γ).1
        (by simpa only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] using e) ▸ ha
    have e1 : h γ • z.1 = x.1 := by
      simpa only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, Prod.smul_fst,
        LinearMap.prodMap_apply, Submodule.subtype_apply] using congrArg Prod.fst hzx
    have e2 : h γ • z.2 = x.2 := by
      simpa only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, Prod.smul_snd,
        LinearMap.prodMap_apply, Submodule.subtype_apply] using congrArg Prod.snd hzx
    exact ⟨(⟨z.1, key _ _ (e1 ▸ x.1.2)⟩, ⟨z.2, key _ _ (e2 ▸ x.2.2)⟩), hz,
      Prod.ext
        (Subtype.ext (by simpa only [LinearMap.smul_apply, LinearMap.id_coe, id_eq,
          Prod.smul_mk, SetLike.mk_smul_mk] using e1))
        (Subtype.ext (by simpa only [LinearMap.smul_apply, LinearMap.id_coe, id_eq,
          Prod.smul_mk, SetLike.mk_smul_mk] using e2))⟩
  sub_le_ker_snd l β hl x hx := by
    have : (x.2 : M.obj (up β l)) = 0 := by
      simpa only [ZeroMemClass.coe_eq_zero, LinearMap.prodMap_apply, Submodule.subtype_apply,
        LinearMap.mem_ker, LinearMap.snd_apply] using M.sub_le_ker_snd l β hl hx
    rw [LinearMap.mem_ker, LinearMap.snd_apply]; exact Subtype.ext this

/-- The quotient `M/N` by the compatible subobject on `N`: `(M/N)(λ) = M(λ)/N(λ)`, and
`(M/N)(λ,β)` the image of `M(λ,β)`. The inverse image of a compatible subobject of `M/N` on a
family `N'` is `compatibleSubobject` on the preimages of `N'`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.11, unnumbered.
Catalogue: rt-con-compatible-subobjects-quotients-inverse-images-k-general. -/
@[reducible] def quotient (M : CombinatorialObject.{w} A h up) (N : ∀ l, Submodule A (M.obj l))
    (hN : ∀ l γ, (N l).map (h γ • LinearMap.id) = N l) : CombinatorialObject.{w} A h up where
  obj l := M.obj l ⧸ N l
  bijective_smul l γ := by
    convert (Submodule.Quotient.equiv (N l) (N l)
      (LinearEquiv.ofBijective _ (M.bijective_smul l γ)) (hN l γ)).bijective using 1
    funext x
    induction x using Submodule.Quotient.induction_on
    rfl
  sub l β := (M.sub l β).map ((N l).mkQ.prodMap (N (up β l)).mkQ)
  map_smul_sub l β γ hγ := by
    conv_rhs => rw [← M.map_smul_sub l β γ hγ, ← Submodule.map_comp]
    rw [← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext fun x => by
      simp only [LinearMap.coe_comp, LinearMap.coe_smul, LinearMap.id_coe, Function.comp_apply,
        LinearMap.prodMap_apply, Submodule.mkQ_apply, Pi.smul_apply, id_eq, Prod.smul_mk,
        map_smul])
  sub_le_ker_snd l β hl := Submodule.map_le_iff_le_comap.2 fun x hx => by
    have : x.2 = 0 := by
      simpa only [LinearMap.mem_ker, LinearMap.snd_apply] using M.sub_le_ker_snd l β hl hx
    simp only [Submodule.mem_comap, LinearMap.prodMap_apply, Submodule.mkQ_apply, this,
      Submodule.Quotient.mk_zero, LinearMap.mem_ker, LinearMap.snd_apply]

/-- An `S_k`-form of `M ∈ K(Ω,A(k))` (`S_k → A(k)` is `A → A'`): `M' ∈ K(Ω,S_k)` with a fixed
isomorphism `M'_{A(k)} ≅ M`. Finiteness of `M'` is not part of the structure.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.5.
Catalogue: rt-def-s-k-form-graded-s-k-form-object-k. -/
structure Form (h : Φ → A) (M : CombinatorialObject.{w} A' (algebraMap A A' ∘ h) up) where
  /-- The object `M'` of `K(Ω,S_k)`. -/
  obj : CombinatorialObject.{w} A h up
  /-- The fixed isomorphism `M'_{A(k)} ≅ M`. -/
  iso : obj.baseChange A' ≅ M

/-- `Z_λ := Z^1_λ`, for a family `Z^w_λ` (`w ∈ W`, `λ ∈ X`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.4, unnumbered (formula (1)).
Catalogue: rt-not-abbreviated-notation-z-extreme-cases-w-1-w-w0. -/
abbrev zOne {W X C : Type*} [One W] (Z : W → X → C) (l : X) : C := Z 1 l

/-- `Ž_λ := Z^{w₀}_λ`, where `w₀` is the longest element of the Coxeter group `W` of `cs`
(`CoxeterSystem.parabolicLongestElement` for `J = S`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.4, unnumbered (formula (1)).
Catalogue: rt-not-abbreviated-notation-z-extreme-cases-w-1-w-w0. -/
noncomputable abbrev zLongest {B W X C : Type*} [Group W] [Finite W] {cm : CoxeterMatrix B}
    (cs : CoxeterSystem cm W) (Z : W → X → C) (l : X) : C :=
  Z (cs.parabolicLongestElement Set.univ inferInstance) l

end CombinatorialObject

/-- An object of `K̃(Ω,A)` (`A` graded by `𝒜`), without its finiteness conditions: an object `M` over
`Ω` and `A` as in `CombinatorialObject`, with gradings `M(λ) = ⊕_i M(λ)_i` making `M(λ)` a graded
`A`-module (then graded over `A^∅`), each `M(λ,β)` homogeneous for the grading
`(M(λ) ⊕ M(β↑λ))_i = M(λ)_i ⊕ M(β↑λ)_i`. `K̃(Ω,A)` itself is `GradedCombinatorialCategory`, the full
subcategory of the graded objects whose underlying object is finite.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2, unnumbered.
Catalogue: rt-def-graded-combinatorial-category-k. -/
structure GradedCombinatorialObject {Ω Φ A σA : Type*} [CommRing A] [SetLike σA A]
    (𝒜 : ℤ → σA) (h : Φ → A) (up : Φ → Ω → Ω) extends CombinatorialObject.{w} A h up where
  /-- The pieces `M(λ)_i`. -/
  grading : ∀ l, ℤ → AddSubgroup (obj l)
  /-- `M(λ) = ⊕_i M(λ)_i`. -/
  [decomposition : ∀ l, Decomposition (grading l)]
  /-- `A_j M(λ)_i ⊂ M(λ)_{j+i}`. -/
  [gradedSMul : ∀ l, SetLike.GradedSMul 𝒜 (grading l)]
  /-- `M(λ,β)` contains the degree-`i` components `(x_i, y_i)` of its elements `(x, y)`. -/
  homogeneous_sub : ∀ l β, ∀ x ∈ sub l β, ∀ i : ℤ,
    ((decompose (grading l) x.1 i : obj l),
      (decompose (grading (up β l)) x.2 i : obj (up β l))) ∈ sub l β

namespace GradedCombinatorialObject

attribute [instance] decomposition gradedSMul

variable {Ω Φ A σA : Type*} [CommRing A] [SetLike σA A] {𝒜 : ℤ → σA} {h : Φ → A}
  {up : Φ → Ω → Ω}

/-- A morphism of `K̃(Ω,A)`: a morphism of `K(Ω,A)` with `φ(M(λ)_i) ⊂ N(λ)_i`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2, unnumbered.
Catalogue: rt-def-graded-combinatorial-category-k. -/
@[ext] structure Hom (M N : GradedCombinatorialObject.{w} 𝒜 h up) where
  /-- The underlying morphism of `K(Ω,A)`. -/
  toHom : M.toCombinatorialObject ⟶ N.toCombinatorialObject
  /-- `φ(M(λ)_i) ⊂ N(λ)_i`. -/
  map_grading : ∀ l i, ∀ x ∈ M.grading l i, toHom.app l x ∈ N.grading l i

/-- The category of the graded objects; `K̃(Ω,A)` is its full subcategory of finite objects.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2, unnumbered.
Catalogue: rt-def-graded-combinatorial-category-k. -/
instance category : Category (GradedCombinatorialObject.{w} 𝒜 h up) where
  Hom := Hom
  id M := ⟨𝟙 M.toCombinatorialObject, fun _ _ _ hx => hx⟩
  comp f g := ⟨f.toHom ≫ g.toHom, fun l i x hx => g.map_grading l i _ (f.map_grading l i x hx)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The forgetful functor `K̃(Ω,A) → K(Ω,A)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2, unnumbered.
Catalogue: rt-def-graded-combinatorial-category-k. -/
def forget : GradedCombinatorialObject.{w} 𝒜 h up ⥤ CombinatorialObject.{w} A h up where
  obj M := M.toCombinatorialObject
  map f := f.toHom

/-- The grading shift `M(r)` (convention of E.1(1), `(M(μ))_ν = M_{ν−μ}`): the same object of
`K(Ω,A)`, graded by `M(r)(λ)_i = M(λ)_{i−r}`, so that `Hom(M(r),N)` is `Hom(M,N)_r` (§15.2(3)).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.5 (shift convention of E.1(1)).
Catalogue: rt-def-s-k-form-graded-s-k-form-object-k. -/
noncomputable def shift (M : GradedCombinatorialObject.{w} 𝒜 h up) (r : ℤ) :
    GradedCombinatorialObject.{w} 𝒜 h up :=
  let e : ℤ ≃ ℤ := ⟨fun i => i + r, fun i => i - r,
    fun i => show i + r - r = i from add_sub_cancel_right i r,
    fun i => show i - r + r = i from sub_add_cancel i r⟩
  have hc : ∀ l (y : ⨁ i, M.grading l i),
      (DirectSum.coeAddMonoidHom (fun i => M.grading l (i - r)) (equivCongrLeft e y) : M.obj l) =
        DirectSum.coeAddMonoidHom (M.grading l) y := by
    intro l y
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of i x =>
      obtain ⟨i, rfl⟩ := e.symm.surjective i
      rw [equivCongrLeft_of (β := fun i => M.grading l i) e i x]
      exact (coeAddMonoidHom_of (fun i => M.grading l (i - r)) i x).trans
        (coeAddMonoidHom_of (M.grading l) (e.symm i) x).symm
    | add y y' hy hy' => simp only [map_add, hy, hy']
  { toCombinatorialObject := M.toCombinatorialObject
    grading := fun l i => M.grading l (i - r)
    decomposition := fun l =>
      { decompose' := fun x => equivCongrLeft e (decompose (M.grading l) x)
        left_inv := fun x => (hc l _).trans ((M.decomposition l).left_inv x)
        right_inv := fun y => by
          obtain ⟨z, rfl⟩ := (equivCongrLeft (β := fun i => M.grading l i) e).surjective y
          exact (congrArg (fun x => equivCongrLeft e (decompose (M.grading l) x)) (hc l z)).trans
            (congrArg (equivCongrLeft e) ((M.decomposition l).right_inv z)) }
    gradedSMul := fun l => ⟨fun j i _ _ ha hx => by
      have := SetLike.GradedSMul.smul_mem ha hx
      simpa only [vadd_eq_add, add_sub_assoc] using this⟩
    homogeneous_sub := fun l β x hx i => M.homogeneous_sub l β x hx (i - r) }

/-- The grading of `M_{A'}(λ) = A' ⊗_A M(λ)` for a graded `A`-algebra `(A', 𝒜')`: degree `n` is
spanned by the `b ⊗ x`, `b ∈ A'_j`, `x ∈ M(λ)_i`, `i + j = n`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2(6).
Catalogue: rt-con-graded-extension-scalars-functor-k-k. -/
def baseChangeGrading {A' σA' : Type*} [CommRing A'] [Algebra A A'] [SetLike σA' A']
    (𝒜' : ℤ → σA') (M : GradedCombinatorialObject.{w} 𝒜 h up) (l : Ω) (n : ℤ) :
    AddSubgroup (A' ⊗[A] M.obj l) :=
  AddSubgroup.closure {t | ∃ i j, ∃ b ∈ 𝒜' j, ∃ x ∈ M.grading l i, i + j = n ∧ b ⊗ₜ[A] x = t}

section BaseChange

variable [AddSubmonoidClass σA A] [GradedRing 𝒜] {A' : Type w} [CommRing A'] [Algebra A A']
  {σA' : Type*} [SetLike σA' A'] [AddSubmonoidClass σA' A'] (𝒜' : ℤ → σA') [GradedRing 𝒜']
  (h𝒜 : ∀ i, ∀ a ∈ 𝒜 i, algebraMap A A' a ∈ 𝒜' i)

/-- The decomposition `A' ⊗_A M(λ) = ⊕_n M_{A'}(λ)_n` by the pieces of `baseChangeGrading`, for `A`
and `A'` graded rings and `A → A'` of degree `0` (`A_i → A'_i`): `b ⊗ x ↦ Σ b_j ⊗ x_i` in degree
`i + j`. The grading of `A` is needed: without it the pieces need not be independent.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2(6).
Catalogue: rt-con-graded-extension-scalars-functor-k-k. -/
@[instance_reducible] noncomputable def baseChangeDecomposition
    (M : GradedCombinatorialObject.{w} 𝒜 h up) (l : Ω) :
    Decomposition (baseChangeGrading 𝒜' M l) :=
  let P := baseChangeGrading 𝒜' M l
  let g : ∀ j i, M.grading l i →+ 𝒜' j →+ ⨁ n, P n := fun j i =>
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun b => of (fun n => P n) (i + j)
      ⟨(b : A') ⊗ₜ[A] (x : M.obj l),
        AddSubgroup.subset_closure ⟨i, j, b, b.2, x, x.2, rfl, rfl⟩⟩) fun b b' => by
      rw [← map_add]; exact congrArg _ (Subtype.ext (TensorProduct.add_tmul _ _ _)))
    fun x x' => by
      refine AddMonoidHom.ext fun b => ?_
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, ← map_add]
      exact congrArg _ (Subtype.ext (TensorProduct.tmul_add _ _ _))
  let ψ : A' →+ M.obj l →+ ⨁ n, P n :=
    ((toAddMonoid fun j => (toAddMonoid fun i => g j i).flip).comp
      (decomposeAddEquiv 𝒜').toAddMonoidHom).compl₂
        (decomposeAddEquiv (M.grading l)).toAddMonoidHom
  have ofc : ∀ n n' (e : n = n') (t t' : A' ⊗[A] M.obj l) (et : t = t') (ht : t ∈ P n)
      (ht' : t' ∈ P n'), of (fun n => P n) n ⟨t, ht⟩ = of (fun n => P n) n' ⟨t', ht'⟩ := by
    rintro n _ rfl t _ rfl _ _; rfl
  have key : ∀ {i j} {b : A'} (hb : b ∈ 𝒜' j) {x : M.obj l} (hx : x ∈ M.grading l i),
      ψ b x = of (fun n => P n) (i + j)
        ⟨b ⊗ₜ[A] x, AddSubgroup.subset_closure ⟨i, j, b, hb, x, hx, rfl, rfl⟩⟩ := by
    intro i j b hb x hx
    simp only [ψ, g, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, decomposeAddEquiv_apply, decompose_of_mem _ hb,
      decompose_of_mem _ hx, toAddMonoid_of, AddMonoidHom.flip_apply, AddMonoidHom.mk'_apply]
  have hψ : ∀ (r : A) (b : A') (x : M.obj l), ψ (r • b) x = ψ b (r • x) := by
    intro r
    induction r using Decomposition.inductionOn 𝒜 with
    | zero => intro b x; simp only [zero_smul, map_zero, AddMonoidHom.zero_apply]
    | @homogeneous k r =>
      intro b
      induction b using Decomposition.inductionOn 𝒜' with
      | zero => intro x; simp only [smul_zero, map_zero, AddMonoidHom.zero_apply]
      | @homogeneous j b =>
        intro x
        induction x using Decomposition.inductionOn (M.grading l) with
        | zero => simp only [smul_zero, map_zero]
        | @homogeneous i x =>
          have hrb : (r : A) • (b : A') ∈ 𝒜' (k + j) := by
            rw [Algebra.smul_def]; exact SetLike.GradedMul.mul_mem (h𝒜 k r r.2) b.2
          have hrx : (r : A) • (x : M.obj l) ∈ M.grading l (k + i) :=
            SetLike.GradedSMul.smul_mem r.2 x.2
          rw [key hrb x.2, key b.2 hrx]
          exact ofc _ _ (by ring) _ _ (TensorProduct.smul_tmul _ _ _) _ _
        | add x x' hx hx' => simp only [smul_add, map_add, hx, hx']
      | add b b' hb hb' => intro x; simp only [smul_add, map_add, AddMonoidHom.add_apply, hb, hb']
    | add r s hr hs =>
      intro b x; simp only [add_smul, map_add, AddMonoidHom.add_apply, hr, hs]
  { decompose' := TensorProduct.liftAddHom ψ hψ
    left_inv := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b x =>
        rw [TensorProduct.liftAddHom_tmul]
        induction b using Decomposition.inductionOn 𝒜' with
        | zero => simp only [map_zero, AddMonoidHom.zero_apply, TensorProduct.zero_tmul]
        | @homogeneous j b =>
          induction x using Decomposition.inductionOn (M.grading l) with
          | zero => simp only [map_zero, TensorProduct.tmul_zero]
          | @homogeneous i x => rw [key b.2 x.2, coeAddMonoidHom_of]
          | add x x' hx hx' => simp only [map_add, hx, hx', TensorProduct.tmul_add]
        | add b b' hb hb' =>
          simp only [map_add, AddMonoidHom.add_apply, hb, hb', TensorProduct.add_tmul]
      | add t t' ht ht' => simp only [map_add, ht, ht']
    right_inv := fun y => by
      induction y using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | of n t =>
        obtain ⟨t, ht⟩ := t
        rw [coeAddMonoidHom_of]
        induction ht using AddSubgroup.closure_induction with
        | mem t ht =>
          obtain ⟨i, j, b, hb, x, hx, hij, rfl⟩ := ht
          rw [TensorProduct.liftAddHom_tmul, key hb hx]; exact ofc _ _ hij _ _ rfl _ _
        | zero => exact (map_zero _).trans (map_zero (of (fun n => P n) n)).symm
        | add t t' ht ht' e e' =>
          rw [map_add, e, e', ← map_add]; rfl
        | neg t ht e => rw [map_neg, e, ← map_neg]; rfl
      | add y y' hy hy' => simp only [map_add, hy, hy'] }

/-- Graded extension of scalars `M ↦ M_{A'}` (§15.2(6)): the object `M_{A'}` of `K(Ω,A')` (§14.8)
with `b ⊗ x` (`b ∈ A'_j`, `x ∈ M(λ)_i`) in degree `i + j`, an object of `K̃(Ω,A')`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2(6).
Catalogue: rt-con-graded-extension-scalars-functor-k-k. -/
noncomputable def baseChange (M : GradedCombinatorialObject.{w} 𝒜 h up) :
    GradedCombinatorialObject.{w} 𝒜' (algebraMap A A' ∘ h) up :=
  letI := fun l => baseChangeDecomposition 𝒜' h𝒜 M l
  have hsmul : ∀ l {j n} {c : A'} {t : A' ⊗[A] M.obj l}, c ∈ 𝒜' j →
      t ∈ baseChangeGrading 𝒜' M l n → c • t ∈ baseChangeGrading 𝒜' M l (j + n) := by
    intro l j n c t hc ht
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      obtain ⟨i, j', b, hb, x, hx, rfl, rfl⟩ := ht
      rw [TensorProduct.smul_tmul']
      exact AddSubgroup.subset_closure
        ⟨i, j + j', c • b, SetLike.GradedMul.mul_mem hc hb, x, hx, by ring, rfl⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add t t' _ _ e e' => rw [smul_add]; exact add_mem e e'
    | neg t _ e => rw [smul_neg]; exact neg_mem e
  have hdsmul : ∀ l {j} {c : A'} (hc : c ∈ 𝒜' j) (t : A' ⊗[A] M.obj l) (n : ℤ),
      (decompose (baseChangeGrading 𝒜' M l) (c • t) n : A' ⊗[A] M.obj l) =
        c • (decompose (baseChangeGrading 𝒜' M l) t (n - j) : A' ⊗[A] M.obj l) := by
    intro l j c hc t n
    induction t using Decomposition.inductionOn (baseChangeGrading 𝒜' M l) with
    | zero => simp only [smul_zero, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    | @homogeneous i t =>
      by_cases hn : j + i = n
      · subst hn
        rw [decompose_of_mem_same _ (hsmul l hc t.2), add_sub_cancel_left,
          decompose_of_mem_same _ t.2]
      · rw [decompose_of_mem_ne _ (hsmul l hc t.2) hn,
          decompose_of_mem_ne _ t.2 (by omega), smul_zero]
    | add t t' e e' =>
      simp only [smul_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add, e, e']
  have hone : ∀ l (y : M.obj l) (n : ℤ),
      (decompose (baseChangeGrading 𝒜' M l) ((1 : A') ⊗ₜ[A] y) n : A' ⊗[A] M.obj l) =
        (1 : A') ⊗ₜ[A] (decompose (M.grading l) y n : M.obj l) := by
    intro l y n
    induction y using Decomposition.inductionOn (M.grading l) with
    | zero => simp only [TensorProduct.tmul_zero, decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero]
    | @homogeneous i y =>
      have hy : (1 : A') ⊗ₜ[A] (y : M.obj l) ∈ baseChangeGrading 𝒜' M l i :=
        AddSubgroup.subset_closure ⟨i, 0, 1, SetLike.GradedOne.one_mem, y, y.2, add_zero i, rfl⟩
      by_cases hn : i = n
      · subst hn; rw [decompose_of_mem_same _ hy, decompose_of_mem_same _ y.2]
      · rw [decompose_of_mem_ne _ hy hn, decompose_of_mem_ne _ y.2 hn, TensorProduct.tmul_zero]
    | add y y' e e' =>
      simp only [TensorProduct.tmul_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
        e, e']
  { toCombinatorialObject := M.toCombinatorialObject.baseChange A'
    grading := baseChangeGrading 𝒜' M
    decomposition := fun l => baseChangeDecomposition 𝒜' h𝒜 M l
    gradedSMul := fun l => ⟨fun _ _ _ _ hc ht => hsmul l hc ht⟩
    homogeneous_sub := fun l β x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        intro n
        rw [hone, hone]
        exact Submodule.subset_span ⟨_, M.homogeneous_sub l β y hy n, rfl⟩
      | zero =>
        intro n
        simp only [Prod.fst_zero, Prod.snd_zero, decompose_zero, DirectSum.zero_apply,
          ZeroMemClass.coe_zero]
        exact zero_mem _
      | add x x' _ _ e e' =>
        intro n
        simp only [Prod.fst_add, Prod.snd_add, decompose_add, DirectSum.add_apply,
          AddMemClass.coe_add]
        exact add_mem (e n) (e' n)
      | smul c x _ e =>
        induction c using Decomposition.inductionOn 𝒜' with
        | zero =>
          intro n
          simp only [zero_smul, Prod.fst_zero, Prod.snd_zero, decompose_zero, DirectSum.zero_apply,
            ZeroMemClass.coe_zero]
          exact zero_mem _
        | @homogeneous j c =>
          intro n
          simp only [Prod.smul_fst, Prod.smul_snd, hdsmul _ c.2]
          exact Submodule.smul_mem _ _ (e (n - j))
        | add c c' ec ec' =>
          intro n
          simp only [add_smul, Prod.fst_add, Prod.snd_add, decompose_add, DirectSum.add_apply,
            AddMemClass.coe_add]
          exact add_mem (ec n) (ec' n) }

/-- The graded extension-of-scalars functor `K̃(Ω,A) → K̃(Ω,A')`, lifting
`CombinatorialObject.baseChangeFunctor` through `forget`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.2(6).
Catalogue: rt-con-graded-extension-scalars-functor-k-k. -/
noncomputable def baseChangeFunctor :
    GradedCombinatorialObject.{w} 𝒜 h up ⥤
      GradedCombinatorialObject.{w} 𝒜' (algebraMap A A' ∘ h) up where
  obj M := M.baseChange 𝒜' h𝒜
  map {M N} f := ⟨(CombinatorialObject.baseChangeFunctor A').map f.toHom,
    fun l n (t : A' ⊗[A] M.obj l) ht => by
    change (f.toHom.app l).baseChange A' t ∈ baseChangeGrading 𝒜' N l n
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      obtain ⟨i, j, b, hb, x, hx, hij, rfl⟩ := ht
      exact AddSubgroup.subset_closure ⟨i, j, b, hb, _, f.map_grading l i x hx, hij, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add t t' _ _ e e' => rw [map_add]; exact add_mem e e'
    | neg t _ e => rw [map_neg]; exact neg_mem e⟩
  map_id M := Hom.ext ((CombinatorialObject.baseChangeFunctor A').map_id _)
  map_comp f g := Hom.ext ((CombinatorialObject.baseChangeFunctor A').map_comp f.toHom g.toHom)

end BaseChange

end GradedCombinatorialObject

/-- A graded `S_k`-form of `M ∈ K(Ω,A(k))`: `M̃ ∈ K̃(Ω,S_k)` with a fixed `M̃_{A(k)} ≅ M`.
Finiteness of `M̃` is not part of the structure.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.5.
Catalogue: rt-def-s-k-form-graded-s-k-form-object-k. -/
structure CombinatorialObject.GradedForm {Ω Φ A σA : Type*} [CommRing A] [SetLike σA A]
    {h : Φ → A} {up : Φ → Ω → Ω} (A' : Type w) [CommRing A'] [Algebra A A'] (𝒜 : ℤ → σA)
    (M : CombinatorialObject.{w} A' (algebraMap A A' ∘ h) up) where
  /-- The graded object `M̃`. -/
  obj : GradedCombinatorialObject.{w} 𝒜 h up
  /-- The fixed isomorphism `M̃_{A(k)} ≅ M`. -/
  iso : obj.toCombinatorialObject.baseChange A' ≅ M

/-- The objects of the `ℤ`-graded category `K(Ω,S)`, `S = S_k(V)` with `deg h_α = 2`
(`h_α = root α ∈ V`), without the finiteness conditions of `GradedCombinatorialCategory`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, p. 181, prose.
Catalogue: rt-def-z-graded-combinatorial-categories-k-k. -/
abbrev SymmetricAlgebra.GradedCombinatorialObject (k V : Type*) [CommRing k] [AddCommGroup V]
    [Module k V] {Ω Φ : Type*} (root : Φ → V) (up : Φ → Ω → Ω) : Type _ :=
  _root_.GradedCombinatorialObject.{w} (doubledIntGrading k V) (fun α => ι k V (root α)) up

namespace CombinatorialObject.GradedForm

variable {Ω Φ A σA : Type*} [CommRing A] [SetLike σA A] {𝒜 : ℤ → σA} {h : Φ → A}
  {up : Φ → Ω → Ω} {A' : Type w} [CommRing A'] [Algebra A A']
  {M : CombinatorialObject.{w} A' (algebraMap A A' ∘ h) up}

/-- A permissible filtration `0 = M̃_0 ⊂ ⋯ ⊂ M̃_r = M̃` of a graded form `F` of `M = V_Ω M°`:
homogeneous compatible subobjects `M̃_i` (families of homogeneous `A^∅`-submodules) whose images
`(M̃_i)_{A(k)}` in `M` lie in `adm`, the families `V_Ω M°_i` for `M°_i ⊂ M°` with `M°/M°_i` flat.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.9.
Catalogue: rt-def-permissible-filtration-graded-s-k-form. -/
structure PermissibleFiltration (F : GradedForm A' 𝒜 M) (adm : Set (∀ l, Submodule A' (M.obj l)))
    (r : ℕ) where
  /-- The term `M̃_i`: submodules `M̃_i(λ) ⊂ M̃(λ)`. -/
  term : Fin (r + 1) → ∀ l, Submodule A (F.obj.obj l)
  /-- `M̃_i ⊂ M̃_j` for `i ≤ j`. -/
  mono : Monotone term
  /-- `M̃_0 = 0`. -/
  term_zero : term 0 = ⊥
  /-- `M̃_r = M̃`. -/
  term_last : term (Fin.last r) = ⊤
  /-- Each `M̃_i(λ)` is an `A^∅`-submodule. -/
  map_smul_term : ∀ i l γ, (term i l).map (h γ • LinearMap.id) = term i l
  /-- Each `M̃_i(λ)` is homogeneous. -/
  isHomogeneous : ∀ i l, (term i l).IsHomogeneous (F.obj.grading l)
  /-- `(M̃_i)_{A(k)} = V_Ω M°_i` for an admissible `M°_i`. -/
  mem_adm : ∀ i, (fun l => ((term i l).baseChange A').map (F.iso.hom.app l)) ∈ adm

/-- A permissible `Z`-filtration (`Z'`-filtration for `Z = Z̃'`): each `M̃_i/M̃_{i-1}`, the
compatible subobject on `M̃_i/M̃_{i-1}` of `M̃/M̃_{i-1}`, is isomorphic in `K(Ω,S_k)` to some `Z̃_μ`
(the source's equivalent ungraded form; the shifts `m_i` are then determined).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.9.
Catalogue: rt-def-permissible-z-filtration-permissible-z-filtration. -/
def PermissibleFiltration.IsZFiltration {F : GradedForm A' 𝒜 M} {adm} {r : ℕ}
    (P : PermissibleFiltration F adm r) {X : Type*} (Z : X → GradedCombinatorialObject.{w} 𝒜 h up) :
    Prop :=
  ∀ i : Fin r, ∃ μ, Nonempty (((F.obj.toCombinatorialObject.quotient (P.term i.castSucc)
    (P.map_smul_term i.castSucc)).compatibleSubobject
    (fun l => (P.term i.succ l).map (P.term i.castSucc l).mkQ) fun l γ => by
      conv_rhs => rw [← P.map_smul_term i.succ l γ, ← Submodule.map_comp]
      rw [← Submodule.map_comp]
      exact congrArg (Submodule.map · _) (LinearMap.ext fun x => by
        simp only [LinearMap.coe_comp, LinearMap.coe_smul, LinearMap.id_coe, Function.comp_apply,
          Submodule.mkQ_apply, Pi.smul_apply, id_eq, map_smul])) ≅
    (Z μ).toCombinatorialObject)

end CombinatorialObject.GradedForm
