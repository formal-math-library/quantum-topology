import Canon.Topology.Knot.Khovanov.GradedRing
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Abelian.Basic

universe v u

namespace Khovanov.KomWidening

open CategoryTheory CategoryTheory.Limits

/-- The property of a `ℤ`-module of being nontrivial; its full subcategory of `ModuleCat ℤ` is a
preadditive category (Mathlib's instance for full subcategories) that is not abelian.

See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
def nontrivialModule : ObjectProperty (ModuleCat.{0} ℤ) := fun M => Nontrivial M

/-- The object `ℤ` of the category of nontrivial abelian groups.

See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
def intObj : nontrivialModule.FullSubcategory :=
  ⟨ModuleCat.of ℤ ℤ, (inferInstance : Nontrivial ℤ)⟩

/-- Multiplication by `2` on `ℤ`, a morphism of the category of nontrivial abelian groups.

See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
def two : intObj ⟶ intObj :=
  nontrivialModule.homMk (ModuleCat.ofHom ((2 : ℤ) • LinearMap.id))

/-- Multiplication by `2` on `ℤ` is not the zero morphism: it sends `1` to `2`.
See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
theorem two_ne_zero : two ≠ 0 := fun h => by
  have h1 : two.hom.hom (1 : ℤ) = (0 : intObj ⟶ intObj).hom.hom (1 : ℤ) := by rw [h]
  have h2 : (2 : ℤ) * 1 = 0 := h1
  norm_num at h2

/-- Our reading of the source's standing assumption fails in Lean: the category of nontrivial abelian groups, which has
zero morphisms, carries no abelian structure. A terminal object `T` would be nontrivial, so some
`z ≠ 0` lies in `T`, and the identity of `T` and the zero map `T → T`, which differ at `z`, would
agree.
The source assumes that the category it works in is abelian.
See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
theorem isEmpty_abelian : IsEmpty (Abelian nontrivialModule.FullSubcategory) := by
  refine ⟨fun inst => ?_⟩
  have key : ∀ T : nontrivialModule.FullSubcategory, Subsingleton (T ⟶ T) → False := by
    intro T hs
    have : Nontrivial T.obj := T.property
    obtain ⟨z, hz⟩ := exists_ne (0 : T.obj)
    have h1 := congrArg (fun φ : T ⟶ T => φ.hom.hom z) (hs.elim (𝟙 T) 0)
    simp at h1
    exact hz h1
  exact key (⊤_ _) ⟨fun f g => terminal.hom_ext f g⟩

/-- A complex over the non-abelian category of nontrivial abelian groups: `ℤ` in every degree,
with `d^i = 2` for `i` even and `d^i = 0` for `i` odd, so that `d^{i+1} d^i = 0`.
See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
def twoComplex : CochainComplex nontrivialModule.FullSubcategory ℤ :=
  CochainComplex.of (fun _ => intObj) (fun i => if Even i then two else 0) fun i => by
    by_cases h : Even i
    · have h' : ¬ Even (i + 1) := fun h'' => Int.even_add_one.1 h'' h
      rw [if_pos h, if_neg h', comp_zero]
    · rw [if_neg h, zero_comp]

/-- The witness is not degenerate: the differential `d^0 : ℤ → ℤ` of `twoComplex` is
multiplication by `2`, not zero.
See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
theorem twoComplex_d_zero_one : twoComplex.d 0 1 = two ∧ twoComplex.d 0 1 ≠ 0 := by
  have h : twoComplex.d 0 1 = two := by
    exact (CochainComplex.of_d (fun _ : ℤ => intObj) (fun i => if Even i then two else 0) 0).trans
      (if_pos (show Even (0 : ℤ) from ⟨0, rfl⟩))
  exact ⟨h, h ▸ two_ne_zero⟩

/-- The declaration admits a category that the print excludes: `CochainComplex B ℤ` is inhabited by
a complex with a nonzero differential over a category `B` with no abelian structure.
The source takes `B` to be abelian.
See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
theorem exists_complex_over_nonabelian :
    IsEmpty (Abelian nontrivialModule.FullSubcategory) ∧
      ∃ K : CochainComplex nontrivialModule.FullSubcategory ℤ, K.d 0 1 ≠ 0 :=
  ⟨isEmpty_abelian, twoComplex, twoComplex_d_zero_one.2⟩

/-- The printed case: over an abelian category `B`, an object `N` of `CochainComplex B ℤ` has
`d^{i+1} d^i = 0`, and a morphism `f : M → N` has `f^{i+1} d^i = d^i f^i`. These are the two
conditions of the source's definition of the category of cochain complexes over `B`.
See more: Khovanov, A categorification of the Jones polynomial, §3.1, unnumbered, pdf p. 9.
Catalogue: qt-def-category-of-cochain-complexes. -/
theorem printed_case {B : Type u} [Category.{v} B] [Abelian B] {M N : CochainComplex B ℤ}
    (f : M ⟶ N) (i : ℤ) :
    N.d i (i + 1) ≫ N.d (i + 1) (i + 1 + 1) = 0 ∧
      M.d i (i + 1) ≫ f.f (i + 1) = f.f i ≫ N.d i (i + 1) :=
  ⟨N.d_comp_d _ _ _, (f.comm i (i + 1)).symm⟩

end Khovanov.KomWidening
