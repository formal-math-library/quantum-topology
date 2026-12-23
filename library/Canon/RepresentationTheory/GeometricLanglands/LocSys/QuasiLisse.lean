import Canon.AlgebraicGeometry.Perverse.Lisse
import Canon.RepresentationTheory.GeometricLanglands.LocSys.Lisse
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.RepresentationTheory.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace CategoryTheory

open AlgebraicGeometry

/-- A `π`-adic sheaf in Frenkel's sense (ℓ-adic: `R = ℤ_ℓ`, `π = ℓ`): for one finite partition of
`X` into locally closed strata `Xᵢ`, every level of `F|_{Xᵢ}` is locally constant of finite type,
i.e. each `F|_{Xᵢ}` is an ℓ-adic local system. The stratification serves all levels at once.
See more: frenkel-lectures-langlands-cft, §3.3, p. 37, prose, footnote 27.
Catalogue: rt-def-adic-sheaf. -/
def AdicSheaf.IsStratifiedLisse {X : Scheme.{u}} {R : Type u} [CommRing R] {π : R}
    (F : AdicSheaf X.smallEtaleTopology R π) : Prop :=
  ∃ S : Scheme.EtaleStratification X, ∀ s n,
    ∃ (G : Sheaf (S.stratum s).smallEtaleTopology (ModuleCat.{u} R)) (η : _),
      Scheme.IsEtaleInverseImage (S.incl s) (F.level n) G η ∧ G.IsLocallyConstantFinite

end CategoryTheory

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The `n`-th cohomology object `H^n(F) = (τ^{≥n} τ^{≤n} F)[n]` of `F` for `t`, an
object of the heart.
See more: agkrrv-restricted-variation, §1.2.1, eq. (1.1).
Catalogue: rt-def-local-system-3. -/
def cohomologyObj (n : ℤ) (F : C) : C := ((t.truncGELE n n).obj F)⟦n⟧

end CategoryTheory.Triangulated.TStructure

namespace AlgebraicGeometry

namespace MicrolocalSheafTheory

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k)

section

variable (X : Over (Spec (.of k))) (t : Triangulated.TStructure (P.Shv X))
  [MonoidalCategory (P.Shv X)]

/-- `Lisse(X)^♥ ⊆ Shv(X)^constr`: the constructible (compact) objects in the heart of the usual
t-structure `t` that are dualizable for `⊗*`, with a constructible dual.
See more: agkrrv-restricted-variation, §1.2.1, unnumbered.
Catalogue: rt-def-local-system-heart. -/
def lisseHeart : ObjectProperty (P.Shv X) := fun F =>
  IsHomCoproductCompact F ∧ t.heart F ∧
    ∃ G : P.Shv X, IsHomCoproductCompact G ∧ Nonempty (ExactPairing F G)

/-- `Lisse(X) ⊆ Shv(X)^constr`: the constructible objects all of whose cohomologies
`H^n(F)` for the usual t-structure lie in `Lisse(X)^♥`.
See more: agkrrv-restricted-variation, §1.2.1, eq. (1.1).
Catalogue: rt-def-local-system-3. -/
def lisseByCohomology : ObjectProperty (P.Shv X) := fun F =>
  IsHomCoproductCompact F ∧ ∀ n : ℤ, P.lisseHeart X t (t.cohomologyObj n F)

/-- `QLisse(X)^♥ ⊆ Shv(X)`, the objects of the heart that are filtered colimits, in the
heart, of objects of `Lisse(X)^♥`.
See more: agkrrv-restricted-variation, Definition 1.2.6.
Catalogue: rt-def-qlisse-central-category-quasi-lisse-sheaves. -/
def qlisseHeart : ObjectProperty (P.Shv X) := fun F =>
  ∃ (hF : t.heart F) (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J)
    (D : J ⥤ t.heart.FullSubcategory) (c : Cocone D),
    (∀ j, P.lisseHeart X t (D.obj j).obj) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ ⟨F, hF⟩)

/-- `QLisse(X) ⊆ Shv(X)`, the central category of quasi-lisse sheaves: the objects all of whose
cohomologies `H^n(F)` for the usual t-structure lie in `QLisse(X)^♥`.
See more: agkrrv-restricted-variation, Definition 1.2.6.
Catalogue: rt-def-qlisse-central-category-quasi-lisse-sheaves. -/
def qlisse : ObjectProperty (P.Shv X) := fun F =>
  ∀ n : ℤ, P.qlisseHeart X t (t.cohomologyObj n F)

/-- A simple (irreducible) lisse sheaf: an object of `Lisse(X)^♥` that is nonzero and has no
lisse sub-sheaf other than `0` and itself (Mathlib's `Simple` in the category `Lisse(X)^♥`).
See more: deligne-1980-weil-ii, (1.1.6), p. 150.
Catalogue: rt-def-irreducible-local-system. -/
def irreducibleLisse : ObjectProperty (P.Shv X) := fun F =>
  ∃ hF : P.lisseHeart X t F, Simple (C := (P.lisseHeart X t).FullSubcategory) ⟨F, hF⟩

end

/-- `Loc(X^I)`, the category `Lisse(X^I)^♥` on the power `X^I = X × ⋯ × X` of a scheme over `k`, for
any sheaf theory `P` and the usual t-structure `t` and `⊗*` on `Shv(X^I)`. At the ℓ-adic theory
these are the `Q̄_ℓ`-local systems on `X^I`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 81).
Catalogue: rt-not-loc-category-q-local-systems-x-i. -/
abbrev Loc (X : Over (Spec (.of k))) (I : Type) [Finite I]
    (t : Triangulated.TStructure (P.Shv (∏ᶜ fun _ : I => X)))
    [MonoidalCategory (P.Shv (∏ᶜ fun _ : I => X))] : Type w :=
  (P.lisseHeart (∏ᶜ fun _ : I => X) t).FullSubcategory

end MicrolocalSheafTheory

end AlgebraicGeometry

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A representation is *simple* in Simpson's sense (`H^0(X, Ad ρ) = 0`): it is nonzero and every
endomorphism of `ρ` (a linear map commuting with every `ρ g`) is a scalar.
See more: simpson-moduli-ii, p. 74, prose (in the proof preceding Corollary 11.6).
Catalogue: rt-def-simple-object-5. -/
def IsSchurian (ρ : Representation k G V) : Prop :=
  Nontrivial V ∧ ∀ f : V →ₗ[k] V, (∀ g, f ∘ₗ ρ g = ρ g ∘ₗ f) → ∃ c : k, f = c • LinearMap.id

end Representation
