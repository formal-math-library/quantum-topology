import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RepresentationTheory.Basic

universe u w w' w''

open CategoryTheory Opposite

namespace LieAlgebra

variable (k : Type*) {L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- Jacobson's sum `Σ_{i=1}^{p-1} sᵢ(x,y)`, where `i·sᵢ(x,y)` is the coefficient of `t^{i-1}` in
`ad(tx+y)^{p-1}(x)`: the sum over words `u ∈ {x,y}^{p-1}` (`true` for `x`) of
`(1 + #x(u))⁻¹ · ad u₁ ⋯ ad u_{p-1} (x)`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), Introduction, unnumbered.
Catalogue: rt-def-restricted-lie-algebra. -/
noncomputable def jacobsonSum (p : ℕ) (x y : L) : L :=
  ∑ w : Fin (p - 1) → Bool, (((List.ofFn w).count true + 1 : ℕ) : k)⁻¹ •
    (List.ofFn w).foldr (fun b z => ⁅if b then x else y, z⁆) x

/-- A p-map `x ↦ x^[p]` (restricted, or p-Lie algebra, structure in Jacobson's sense) on a Lie
algebra `L` over a field `k` of prime characteristic `p`; a restricted Lie algebra is `L` with a
p-map. For `𝔤_k = Lie(G_k)` it is the p-th power of derivations.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), Introduction, unnumbered.
Catalogue: rt-def-restricted-lie-algebra. -/
structure PMap (L : Type*) [LieRing L] [LieAlgebra k L] (p : ℕ) [Fact p.Prime] [CharP k p] where
  /-- The p-map `x ↦ x^[p]`. -/
  toFun : L → L
  /-- p-semilinearity: `(c x)^[p] = cᵖ x^[p]`. -/
  map_smul' : ∀ (c : k) (x : L), toFun (c • x) = c ^ p • toFun x
  /-- `ad (x^[p]) = (ad x)ᵖ`. -/
  ad_map' : ∀ x : L, ad k L (toFun x) = ad k L x ^ p
  /-- Jacobson's formula `(x+y)^[p] = x^[p] + y^[p] + Σᵢ sᵢ(x,y)`. -/
  map_add' : ∀ x y : L, toFun (x + y) = toFun x + toFun y + jacobsonSum k p x y

end LieAlgebra

namespace Algebra

/-- The classical divided power `E^{(m)} = Eᵐ/m!` of an element `E` (a root vector `E_α`) of a
`k`-algebra, `k` a field of characteristic `p`, for `0 ≤ m < p` (AJS's Case 1).
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §5.1, unnumbered.
Catalogue: rt-def-divided-power. -/
noncomputable def dividedPow (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] (p : ℕ)
    [Fact p.Prime] [CharP k p] (a : A) (m : Fin p) : A :=
  ((m : ℕ).factorial : k)⁻¹ • a ^ (m : ℕ)

end Algebra

namespace Representation

/-- `G_ss`: the set of elements `g` of `G` with `ρ g` a semisimple endomorphism, for an arbitrary
representation `ρ` (not assumed faithful, rational or finite-dimensional); the set is relative to
`ρ`. When `G` is a linear algebraic group and `ρ` is faithful and rational it is the set `G_ss` of
semisimple elements of `G`.
See more: Cabanes–Späth, The McKay conjecture on character degrees, §3.B, unnumbered, p. 18.
Catalogue: rt-not-notation-g-ss-h-ss-sets-semisimple-elements. -/
def semisimpleElements {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Set G :=
  {g | Module.End.IsSemisimple (ρ g)}

end Representation

namespace BottSamelson

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- The diagonal embedding `Δ : ⊕_{γ∈I(s')} R → ⊕_{σ∈I(s)} R` for `s` of length `n + 1` and its
truncation `s'`: `(Δ z)_σ = z_γ` for `σ ∈ {γ, γ s_l}`, i.e. `z` at the truncation of `σ`
(`R = S_T`, and `R = Q_T` for its extension).
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character formula,
§6.1, unnumbered.
Catalogue: rt-con-diagonal-embedding. -/
def diagonal : ((Fin n → Bool) → R) →ₐ[R] ((Fin (n + 1) → Bool) → R) :=
  AlgHom.pi fun σ => Pi.evalAlgHom R (fun _ => R) (Fin.init σ)

/-- The fixed-point-free involution `ι` of `I(s)` interchanging `γ` and `γ s_l` for `γ ∈ I(s')`:
it toggles the last letter.
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character formula,
§6.1, unnumbered.
Catalogue: rt-con-fixed-point-free-involution-i. -/
def subwordInvolution : Equiv.Perm (Fin (n + 1) → Bool) :=
  Function.Involutive.toPerm (fun σ => Function.update σ (Fin.last n) (!σ (Fin.last n)))
    fun σ => by
      ext i
      by_cases h : i = Fin.last n
      · subst h; simp only [Function.update_self, Bool.not_not]
      · simp only [Function.update_self, Bool.not_not, Function.update_of_ne h]

/-- The algebra automorphism `ι` of `⊕_{σ∈I(s)} R`, `(ι z)_σ = z_{ι(σ)}`.
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character formula,
§6.1, unnumbered.
Catalogue: rt-con-fixed-point-free-involution-i. -/
def involutionAlgEquiv : ((Fin (n + 1) → Bool) → R) ≃ₐ[R] ((Fin (n + 1) → Bool) → R) :=
  AlgEquiv.piCongrLeft R (fun _ => R) (subwordInvolution n)

end BottSamelson

namespace SheafOfModules

variable {X : Type u} [TopologicalSpace X] {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {U : Type u} [Ring U]

/-- The global sections functor `Γ_𝒟 : mod(𝒟) → mod(Ũ)`, `M ↦ Γ(X, M)`, for a sheaf of rings `𝒟`
on `X` and a ring map `φ : Ũ → Γ(X, 𝒟)` (`Ũ → Γ(D̃)` from the `G × H`-action on `B̃`; for
`Γ_{D^λ}`, `U^λ → Γ(D^λ)`).
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §3.1.9, unnumbered.
Catalogue: rt-con-derived-global-sections-functor-r-d-d-modules-modules. -/
noncomputable def globalSections (φ : U →+* R.obj.obj (op ⊤)) :
    SheafOfModules.{u} R ⥤ ModuleCat.{u} U :=
  evaluation R (op ⊤) ⋙ ModuleCat.restrictScalars φ

/-- `Γ_𝒟` is additive (evaluation at `X` and restriction of scalars are).
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §3.1.9, unnumbered.
Catalogue: rt-con-derived-global-sections-functor-r-d-d-modules-modules. -/
instance globalSections_additive (φ : U →+* R.obj.obj (op ⊤)) : (globalSections φ).Additive :=
  inferInstanceAs ((forget R ⋙ PresheafOfModules.evaluation _ (op ⊤)) ⋙
    ModuleCat.restrictScalars φ).Additive

/-- The derived global sections functor `RΓ_𝒟 : D⁺(mod(𝒟)) → D(mod(Ũ))`, the total right derived
functor of `Γ_𝒟` with respect to quasi-isomorphisms (`RΓ_{D̃}`, and `RΓ_{D^λ}` for
`U^λ → Γ(D^λ)`).
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §3.1.9, unnumbered.
Catalogue: rt-con-derived-global-sections-functor-r-d-d-modules-modules. -/
noncomputable def derivedGlobalSectionsAlong (φ : U →+* R.obj.obj (op ⊤))
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} U)]
    [EnoughInjectives (SheafOfModules.{u} R)] :
    DerivedCategory.Plus (SheafOfModules.{u} R) ⥤ DerivedCategory (ModuleCat.{u} U) :=
  haveI := (HomotopyCategory.Plus.localizerMorphism_derives
    ((globalSections φ).mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι _ ⋙
      DerivedCategory.Qh)).hasPointwiseRightDerivedFunctor
  ((globalSections φ).mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι _ ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso _)

/-- The specialized global sections functor `Γ_{D̃,λ} : mod^c_λ(D̃) → mod^{fg}_λ(U)`: `Γ_𝒟`
restricted to full subcategories `P` of `𝒟`-modules and `Q` of `Ũ`-modules with `Γ_𝒟(P) ⊆ Q`;
composed with the inclusion of `Q` it is `Γ_𝒟` on `P`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §3.1.9, unnumbered.
Catalogue: rt-con-specialized-global-section-functors-d-d-their-derived-versio. -/
noncomputable def globalSectionsLift (φ : U →+* R.obj.obj (op ⊤))
    (P : ObjectProperty (SheafOfModules.{u} R)) (Q : ObjectProperty (ModuleCat.{u} U))
    (h : ∀ M, P M → Q ((globalSections φ).obj M)) : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ globalSections φ) fun M => h M.obj M.property

/-- The specialized derived global sections functor
`RΓ_{D̃,λ} : D^b(mod^c_λ(D̃)) → D^b(mod^{fg}_λ(U))`, parametric in a full subcategory `P` of
`𝒟`-modules closed under kernels, cokernels and finite products (so `P` is abelian and its
inclusion is exact): the functor `D⁺(P) → D⁺(mod(𝒟))` induced by the inclusion, followed by
`RΓ_𝒟`. It is compatible with the forgetful functors by
construction; for `P = mod^c_λ(D̃)` it lands in `D^b(mod^{fg}_λ(U))`, a theorem not imposed here.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §3.1.9, unnumbered.
Catalogue: rt-con-specialized-global-section-functors-d-d-their-derived-versio. -/
noncomputable def derivedGlobalSectionsLift (φ : U →+* R.obj.obj (op ⊤))
    (P : ObjectProperty (SheafOfModules.{u} R)) [P.ContainsZero] [P.IsClosedUnderKernels]
    [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
    [HasDerivedCategory.{w''} P.FullSubcategory]
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} U)]
    [EnoughInjectives (SheafOfModules.{u} R)] :
    DerivedCategory.Plus P.FullSubcategory ⥤ DerivedCategory (ModuleCat.{u} U) :=
  Localization.lift (W := HomotopyCategory.Plus.quasiIso P.FullSubcategory)
    (P.ι.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) (by
    intro K L f hf
    have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), Limits.PreservesLimit
        (Limits.parallelPair f 0) P.ι := fun f => P.preservesKernels_ι f
    have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), Limits.PreservesColimit
        (Limits.parallelPair f 0) P.ι := fun f => P.preservesCokernels_ι f
    have := Functor.preservesFiniteLimits_of_preservesKernels P.ι
    have := Functor.preservesFiniteColimits_of_preservesCokernels P.ι
    have : IsIso (DerivedCategory.Qh.map f.hom) :=
      Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ _) _ hf
    have h : IsIso (DerivedCategory.Qh.map
        ((P.ι.mapHomotopyCategory (ComplexShape.up ℤ)).map f.hom)) :=
      (NatIso.isIso_map_iff P.ι.mapDerivedCategoryFactorsh f.hom).mp
        (show IsIso (P.ι.mapDerivedCategory.map (DerivedCategory.Qh.map f.hom)) from
          inferInstance)
    have : IsIso (DerivedCategory.Plus.ι.map
        ((P.ι.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map f)) := h
    exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι) DerivedCategory.Plus.Qh ⋙
    derivedGlobalSectionsAlong.{u, w, w'} φ

end SheafOfModules
