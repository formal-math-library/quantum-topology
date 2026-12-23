import Canon.TensorCat.DualCoend
import Canon.Lemmas.Hopf.FDRepDualCoend
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.TensorCat.DualCoend
import Canon.Lemmas.TensorCat.PointedDualCoend

/-!
# Tests for the coend of `X ⊗ X∨`

`TensorCat.IsDualCoend ι F i` says that the object `F` of the target of `ι : C ⥤ D`, with the
morphisms `i_L : ι (L ⊗ L∨) ⟶ F`, is the coend `∫^{X ∈ C} X ⊗ X∨`.

General properties: the morphisms `i_L` are jointly epimorphic; the coend is unique up to a
unique isomorphism and every object isomorphic to it is a coend; the coends are the universal
cowedges of Mathlib, so Mathlib's coend is one whenever it exists; in a preadditive category
with the two direct sums they are the cokernels of the morphism of the exact sequence that
presents the coend.

Examples: the pointed category of a bicharacter on a group `G` with scalars in `R`, whose
coend in `R`-modules is the free module on `G`, of rank `2` for `G = ℤ/2`; a larger free
module and a module with torsion that receive the same morphisms and are not the coend; the set
of degrees, which is not the coend of a constant functor, as its morphisms `i_L` are not dinatural;
the coend does not exist inside the pointed category.  For the finite-dimensional representations
of a finite-dimensional Hopf algebra `A` with a universal R-matrix, the coend is the dual
space `A*` with the coadjoint action `(h • ψ) x = ∑ ψ (S h₂ x h₁)`, the morphisms `i_L` being
the matrix coefficients `l ⊗ φ ↦ (x ↦ φ (x • l))`; their multiples `dim L • i_L`, compatible
with endomorphisms only, are not a coend; for Sweedler's Hopf algebra the coend has dimension
`4`, and the group-like generator acts on it by conjugation, not trivially.
-/

namespace TensorCat

namespace DualCoendSanity

open CategoryTheory MonoidalCategory Limits Pointed

universe v₁ v₂ u₁ u₂ u

/-! ### General properties -/

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] {ι : C ⥤ D} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- The morphisms `i_L` of a coend are jointly epimorphic: two morphisms out of `F` that agree
after every `i_L` are equal. -/
theorem hom_ext_of_isDualCoend (h : IsDualCoend ι F i) {Z : D} {a b : F ⟶ Z}
    (hab : ∀ L : C, i L ≫ a = i L ≫ b) : a = b :=
  h.hom_ext hab

/-- The coend is unique up to a unique isomorphism: two coends are isomorphic by exactly one
isomorphism that carries the morphisms `i_L` of the first to those of the second. -/
theorem existsUnique_iso_of_isDualCoend (h : IsDualCoend ι F i) {F' : D}
    {i' : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F'} (h' : IsDualCoend ι F' i') :
    ∃! e : F ≅ F', ∀ L : C, i L ≫ e.hom = i' L :=
  h.existsUnique_iso h'

/-- An object isomorphic to a coend is a coend, with the morphisms carried along. -/
theorem isDualCoend_comp_iso (h : IsDualCoend ι F i) {F' : D} (e : F ≅ F') :
    IsDualCoend ι F' fun L => i L ≫ e.hom :=
  h.of_iso e

/-- The coends are the universal cowedges, in Mathlib's sense, of the bifunctor
`(B, A) ↦ ι (A ⊗ B∨)`. -/
theorem isDualCoend_iff_isColimit_cowedge
    (c : Cowedge (leftDualBifunctor C ⋙ (Functor.whiskeringRight C C D).obj ι)) :
    IsDualCoend ι c.pt (fun L => c.π L) ↔ Nonempty (IsColimit c) :=
  isDualCoend_iff_isColimit c

/-- When Mathlib's coend of the bifunctor `(B, A) ↦ ι (A ⊗ B∨)` exists, it is the coend
`∫^{X ∈ C} X ⊗ X∨`, with its inclusions as the morphisms `i_L`. -/
theorem isDualCoend_coend
    [HasCoend (leftDualBifunctor C ⋙ (Functor.whiskeringRight C C D).obj ι)] :
    IsDualCoend ι (coend (leftDualBifunctor C ⋙ (Functor.whiskeringRight C C D).obj ι))
      fun L => coend.ι (leftDualBifunctor C ⋙ (Functor.whiskeringRight C C D).obj ι) L :=
  (isDualCoend_iff_isColimit _).mpr ⟨colimit.isColimit _⟩

/-- For the identity functor, the coends are the universal cowedges of the bifunctor
`(B, A) ↦ A ⊗ B∨` of `C`. -/
theorem isDualCoend_id_iff_isColimit_cowedge (c : Cowedge (leftDualBifunctor C)) :
    IsDualCoend (𝟭 C) c.pt (fun L => c.π L) ↔ Nonempty (IsColimit c) :=
  isDualCoend_id_iff_isColimit c

/-- The exact sequence that presents the coend: in a preadditive category with the two direct
sums, `F` with the morphisms `i_L` is the coend exactly when the morphism
`⊕_L L ⊗ L∨ ⟶ F` with components `i_L` is a cokernel of the morphism
`⊕_{f : A ⟶ B} A ⊗ B∨ ⟶ ⊕_L L ⊗ L∨` that is `f ⊗ B∨ - A ⊗ f^t` on the summand of `f`. -/
theorem isDualCoend_iff_cokernel [Preadditive D]
    [HasCoproduct fun f : Arrow C => ι.obj (f.left ⊗ (ᘁf.right : C))]
    [HasCoproduct fun L : C => ι.obj (L ⊗ (ᘁL : C))] :
    IsDualCoend ι F i ↔ ∃ w : dualCoendDiff ι ≫ Sigma.desc i = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (Sigma.desc i) w)) :=
  isDualCoend_iff_isColimit_cokernelCofork i

/-- The first map of the exact sequence on the summand of a morphism `f : A ⟶ B`: it is
`f ⊗ B∨`, into the summand of `B`, minus `A ⊗ f^t`, into the summand of `A`. -/
theorem ι_dualCoendDiff [Preadditive D]
    [HasCoproduct fun f : Arrow C => ι.obj (f.left ⊗ (ᘁf.right : C))]
    [HasCoproduct fun L : C => ι.obj (L ⊗ (ᘁL : C))] {A B : C} (f : A ⟶ B) :
    Sigma.ι (fun f : Arrow C => ι.obj (f.left ⊗ (ᘁf.right : C))) (Arrow.mk f) ≫
        dualCoendDiff ι =
      ι.map (f ▷ (ᘁB : C)) ≫ Sigma.ι (fun L : C => ι.obj (L ⊗ (ᘁL : C))) B -
        ι.map (A ◁ (ᘁf)) ≫ Sigma.ι (fun L : C => ι.obj (L ⊗ (ᘁL : C))) A :=
  Sigma.ι_desc _ _

end General

/-! ### The pointed category of a bicharacter -/

section PointedModel

attribute [local instance] Pointed.rigidCategory

variable {G R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In `R`-modules the coend of the pointed category of a bicharacter on `G` is the free
module on `G`: one copy of `R` for each object, with `i_L` the basis vector of the degree of
`L`. -/
theorem isDualCoend_fiber_free :
    IsDualCoend (fiber b) (ModuleCat.of R (G →₀ R))
      fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg) :=
  isDualCoend_fiber

/-- For the trivial bicharacter on `ℤ/2` with values in `ℤ/7`, the coend in modules is
`(ℤ/7)²`, with `i_L` the basis vector of the degree of `L`. -/
theorem isDualCoend_fiber_bicharTwo :
    IsDualCoend (fiber bicharTwo) (ModuleCat.of (ZMod 7) (ZMod 2 →₀ ZMod 7))
      fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg) :=
  isDualCoend_fiber

/-- The coend of the pointed category of `ℤ/2` over `ℤ/7` has rank `2`, the number of
objects. -/
theorem finrank_coend_bicharTwo : Module.finrank (ZMod 7) (ZMod 2 →₀ ZMod 7) = 2 := by
  have : Nontrivial (ZMod 7) := ZMod.nontrivial_iff.mpr (by decide)
  rw [Module.finrank_finsupp_self]
  rfl

/-- A larger free module that receives the same morphisms is not the coend: with one more
basis vector, which no `i_L` reaches, the morphisms `i_L` are not jointly epimorphic. -/
theorem not_isDualCoend_fiber_option :
    ¬ IsDualCoend (fiber bicharTwo) (ModuleCat.of (ZMod 7) (Option (ZMod 2) →₀ ZMod 7))
      fun L => ModuleCat.ofHom (Finsupp.lsingle (some L.deg)) := by
  intro h
  have h0 : ModuleCat.ofHom (Finsupp.lapply (R := ZMod 7) (M := ZMod 7) (none : Option (ZMod 2))) =
      ModuleCat.ofHom 0 := by
    refine h.hom_ext fun L => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change (Finsupp.single (some L.deg) r : Option (ZMod 2) →₀ ZMod 7) none = 0
    exact Finsupp.single_eq_of_ne (by simp)
  have h1 := congrArg (fun p : ModuleCat.of (ZMod 7) (Option (ZMod 2) →₀ ZMod 7) ⟶
    ModuleCat.of (ZMod 7) (ZMod 7) => p.hom (Finsupp.single none 1)) h0
  change (Finsupp.single (none : Option (ZMod 2)) (1 : ZMod 7)) none = 0 at h1
  rw [Finsupp.single_eq_same] at h1
  exact absurd h1 (by decide)

/-- A module with torsion is not the coend: for the trivial bicharacter on `ℤ/2` with values
in `ℤ`, the module `ℤ² × ℤ/2` receives the basis vectors of `ℤ²`, and every linear map from it
to `ℤ` is determined by them, but the projection to `ℤ/2` is not.  The universal property of
the coend is tested on all modules, not only on those that come from the category. -/
theorem not_isDualCoend_fiber_torsion :
    ¬ IsDualCoend (fiber (trivialBicharacter (ZMod 2) ℤ))
      (ModuleCat.of ℤ ((ZMod 2 →₀ ℤ) × ZMod 2))
      fun L => ModuleCat.ofHom (LinearMap.inl ℤ (ZMod 2 →₀ ℤ) (ZMod 2) ∘ₗ
        Finsupp.lsingle L.deg) := by
  intro h
  have h0 : ModuleCat.ofHom (LinearMap.snd ℤ (ZMod 2 →₀ ℤ) (ZMod 2)) = ModuleCat.ofHom 0 :=
    h.hom_ext fun L => ModuleCat.hom_ext (LinearMap.ext fun r => rfl)
  have h1 := congrArg (fun p : ModuleCat.of ℤ ((ZMod 2 →₀ ℤ) × ZMod 2) ⟶
    ModuleCat.of ℤ (ZMod 2) => p.hom (0, 1)) h0
  exact absurd h1 (by decide)

/-- The morphisms `i_L` of a coend are themselves dinatural: for the functor that sends every object
to a point, the set of the two degrees is not the coend, although every dinatural family of maps
from the point extends to it in exactly one way.  The maps `i_L` to the degrees of the objects are
not compatible with the zero morphism between the two objects. -/
theorem not_isDualCoend_const_deg :
    ¬ IsDualCoend ((Functor.const (Pointed bicharTwo)).obj PUnit) (ZMod 2)
      fun L => ↾fun _ => L.deg := by
  intro h
  have h0 := ConcreteCategory.congr_hom
    (h.1 (⟨0, fun _ => rfl⟩ : (⟨0⟩ : Pointed bicharTwo) ⟶ ⟨1⟩)) PUnit.unit
  exact absurd h0 (by decide)

/-- The coend does not exist inside the pointed category of `ℤ/2`: no object with any family
of morphisms is the coend, which is why it is taken in a larger category. -/
theorem not_isDualCoend_id_bicharTwo (F : Pointed bicharTwo)
    (i : ∀ L : Pointed bicharTwo,
      (𝟭 (Pointed bicharTwo)).obj (L ⊗ (ᘁL : Pointed bicharTwo)) ⟶ F) :
    ¬ IsDualCoend (𝟭 (Pointed bicharTwo)) F i :=
  haveI : Nontrivial (ZMod 7) := ZMod.nontrivial_iff.mpr (by decide)
  not_isDualCoend_id (x := 0) (y := 1) (by decide) F i

end PointedModel

/-! ### The representations of a finite-dimensional quasitriangular Hopf algebra -/

section HopfModules

open Hopf Hopf.FDRep TensorProduct

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- The example of the source: for a finite-dimensional Hopf algebra `A` with a universal
R-matrix `R`, the coend of the category of finite-dimensional representations, taken in that
category itself, is the dual space `A*` with the coadjoint action
`(h • ψ) x = ∑ ψ (S bᵢ * x * aᵢ)` for `Δ h = ∑ aᵢ ⊗ bᵢ`, and the morphism `i_L` sends `l ⊗ φ`
to the matrix coefficient `x ↦ φ (x • l)`.  The dual `L∨` is the dual space with the action
through the antipode, a left dual of `L` through the braiding of `R`. -/
theorem isDualCoend_coadjoint_fdRep {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    @IsDualCoend (Hopf.FDRep k A) _ _
        (@BraidedCategory.leftRigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _
          (braidedCategory hR) _)
        (Hopf.FDRep k A) _ (𝟭 (Hopf.FDRep k A)) (coadjoint k A) (fun L => coendLeg L) ∧
      (∀ (L : Hopf.FDRep k A) (l : L.V) (φ : Module.Dual k L.V) (x : A),
        (coendLeg L).1 (l ⊗ₜ[k] φ) x = φ (L.ρ x l)) ∧
      ∀ (h : A) (s : Finset ℕ) (a b : ℕ → A),
        Coalgebra.comul (R := k) h = ∑ i ∈ s, a i ⊗ₜ[k] b i → ∀ (ψ : Module.Dual k A) (x : A),
          (coadjoint k A).ρ h ψ x = ∑ i ∈ s, ψ (HopfAlgebra.antipode k (b i) * x * a i) := by
  let _ := braidedCategory hR
  refine ⟨⟨fun L M f => ?_, fun Z g hg => existsUnique_coendLeg_comp g fun L M f => ?_⟩,
    coendLeg_val_tmul_apply, fun h s a b hh => coadjointRep_apply_of_comul_eq hh⟩
  · have h := whiskerRight_comp_coendLeg f
    rw [← leftAdjointMate_eq_rightAdjointMate_of_braidedDuals f] at h
    exact h
  · have h := hg f
    rw [leftAdjointMate_eq_rightAdjointMate_of_braidedDuals f] at h
    exact h

/-- Compatibility with the endomorphisms of each object is not dinaturality: the multiples
`dim L • i_L` of the matrix coefficients are compatible with every endomorphism `f : L ⟶ L`,
but when `dim A ≠ 1` in `k` they do not make `A*` a coend.  The counit is a matrix coefficient
of the unit object and of the left regular representation, of dimensions `1` and `dim A`. -/
theorem not_isDualCoend_finrank_smul_coendLeg {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (hA : (Module.finrank k A : k) ≠ 1) :
    (¬ @IsDualCoend (Hopf.FDRep k A) _ _
        (@BraidedCategory.leftRigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _
          (braidedCategory hR) _)
        (Hopf.FDRep k A) _ (𝟭 (Hopf.FDRep k A)) (coadjoint k A)
        (fun L => (Module.finrank k L.V : k) • coendLeg L)) ∧
      ∀ (L : Hopf.FDRep k A) (f : L ⟶ L),
        f ▷ (Lᘁ : Hopf.FDRep k A) ≫ ((Module.finrank k L.V : k) • coendLeg L) =
          L ◁ fᘁ ≫ ((Module.finrank k L.V : k) • coendLeg L) := by
  refine ⟨fun H => ?_, fun L f => ?_⟩
  · obtain ⟨h, hh, -⟩ := (isDualCoend_coadjoint_fdRep hR).1.2 _ H.1
    exact Hopf.FDRep.not_exists_coendLeg_comp_eq_finrank_smul hA ⟨h, hh⟩
  · rw [Linear.comp_smul, Linear.comp_smul, whiskerRight_comp_coendLeg]

/-- Sweedler's four-dimensional Hopf algebra over `ℚ` with its triangular structure `R_0`:
the coend of its finite-dimensional representations is its dual space with the coadjoint
action, of dimension `4`; the action is not trivial, since the group-like generator `g` sends
the coordinate along `x` to its negative, as `g x g = -x`. -/
theorem isDualCoend_coadjoint_sweedler :
    @IsDualCoend (Hopf.FDRep ℚ (Sweedler ℚ)) _ _
        (@BraidedCategory.leftRigidCategoryOfRightRigidCategory (Hopf.FDRep ℚ (Sweedler ℚ)) _ _
          (braidedCategory (R := Sweedler.rMatrix (1 / 2 : ℚ) 0)
            (Sweedler.isTriangular_rMatrix (by norm_num) 0).toIsUniversalRMatrix) _)
        (Hopf.FDRep ℚ (Sweedler ℚ)) _ (𝟭 (Hopf.FDRep ℚ (Sweedler ℚ)))
        (coadjoint ℚ (Sweedler ℚ)) (fun L => coendLeg L) ∧
      Module.finrank ℚ (coadjoint ℚ (Sweedler ℚ)).V = 4 ∧
      (coadjoint ℚ (Sweedler ℚ)).ρ Sweedler.g Sweedler.coeffXLin = -Sweedler.coeffXLin := by
  refine ⟨(isDualCoend_coadjoint_fdRep _).1, ?_, ?_⟩
  · rw [show Module.finrank ℚ (coadjoint ℚ (Sweedler ℚ)).V = Module.finrank ℚ (Sweedler ℚ) from
      Subspace.dual_finrank_eq, Module.finrank_eq_card_basis Sweedler.basis, Fintype.card_fin]
  · refine Sweedler.linearMap_ext ?_ ?_ ?_ ?_ <;>
      rw [coadjointRep_apply_of_comul_eq_tmul Sweedler.isGroupLikeElem_g.comul_eq_tmul_self] <;>
      simp [Sweedler.coeffXLin]

end HopfModules

end DualCoendSanity

end TensorCat
