import Canon.NumberTheory.ModularForms.ModularGroup
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

open Matrix CategoryTheory
open scoped MatrixGroups

universe w w'

noncomputable section

namespace OnePoint

/-- The action of `PSL(2, ℤ)` on the Riemann sphere `ℂ̂ = OnePoint ℂ` by fractional linear (Möbius)
transformations: the class `±(a b; c d)` sends `z ∈ ℂ` to `(a z + b) / (c z + d)` (to `∞` when
`c z + d = 0`) and `∞` to `a / c` (to `∞` when `c = 0`). It is the action of `SL(2, ℤ)` through
`GL(2, ℂ)` on `ℙ¹(ℂ) ≃ ℂ̂`, which is trivial on the centre `{±1}` and so descends to the quotient.
See more: egno-tensor-categories, §8.16, unnumbered.
Catalogue: qt-con-fractional-linear-mobius-transformation-action-of-psl2-z. -/
instance pslAction : MulAction PSL(2, ℤ) (OnePoint ℂ) :=
  MulAction.compHom (OnePoint ℂ) <|
    QuotientGroup.lift _ (MulAction.toPermHom SL(2, ℤ) (OnePoint ℂ)) fun γ hγ => by
      obtain ⟨r, hr, hγ⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hγ
      have hr : (r : ℂ) ^ 2 = 1 := by
        exact_mod_cast (by simpa only [Fintype.card_fin] using hr : r ^ 2 = 1)
      have hr0 : (r : ℂ) ≠ 0 := fun h => by
        simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_ne_one] at hr
      have he : ∀ i j, (Matrix.SpecialLinearGroup.mapGL ℂ γ : Matrix (Fin 2) (Fin 2) ℂ) i j =
          if i = j then (r : ℂ) else 0 := fun i j => by
        rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
          RingHom.mapMatrix_apply, Matrix.map_apply, ← hγ, Matrix.scalar_apply,
          Matrix.diagonal_apply]
        split_ifs <;> simp only [algebraMap_int_eq, eq_intCast, Int.cast_zero]
      refine MonoidHom.mem_ker.mpr (Equiv.ext fun x => ?_)
      change Matrix.SpecialLinearGroup.mapGL ℂ γ • x = x
      cases x with
      | infty => simp only [smul_infty_eq_ite, Fin.isValue, he, one_ne_zero, ↓reduceIte]
      | coe z =>
        rw [smul_some_eq_ite]
        simp only [Fin.isValue, he, one_ne_zero, ↓reduceIte, zero_mul, zero_add, hr0,
          zero_ne_one, add_zero, ne_eq, not_false_eq_true, mul_div_cancel_left₀]

/-- The class of `γ ∈ SL(2, ℤ)` in `PSL(2, ℤ)` acts on `ℂ̂` as `γ` does.
See more: egno-tensor-categories, §8.16, unnumbered.
Catalogue: qt-con-fractional-linear-mobius-transformation-action-of-psl2-z. -/
@[simp]
theorem psl_mk_smul (γ : SL(2, ℤ)) (z : OnePoint ℂ) :
    (QuotientGroup.mk γ : PSL(2, ℤ)) • z = γ • z :=
  rfl

end OnePoint

namespace Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The action of `G` on the exterior algebra `ΛV` of a representation `ρ : G → End V` by algebra
automorphisms: `g` acts by `Λ(ρ g)`, the unique algebra map extending `ρ g` on `V ⊆ ΛV`, so
`g (v₁ ∧ ⋯ ∧ vₖ) = ρ g v₁ ∧ ⋯ ∧ ρ g vₖ`. In the source `G = Map(K)` and `ρ` is faithful, whence
so is this action (⸢the cheat⸣).
See more: khovanov-functor-valued-tangles, §6.5, footnote 2.
Catalogue: qt-con-exterior-algebra-cheat-action-of-a-mapping-class-group. -/
def exteriorAlgebra (ρ : Representation R G V) :
    G →* (ExteriorAlgebra R V ≃ₐ[R] ExteriorAlgebra R V) :=
  (AlgEquiv.algHomUnitsEquiv R (ExteriorAlgebra R V)).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun g => ExteriorAlgebra.map (ρ g)
      map_one' := by rw [map_one]; exact ExteriorAlgebra.map_id
      map_mul' := fun g h => by
        rw [map_mul]; exact (ExteriorAlgebra.map_comp_map (ρ h) (ρ g)).symm }

/-- The action of `g ∈ G` on the category of `ΛV`-modules induced by `ρ.exteriorAlgebra`: a module
`M` goes to `M` with `a ∈ ΛV` acting as `Λ(ρ g⁻¹) a` does on `M` (restriction of scalars along
`Λ(ρ g⁻¹)`), so that twisting by `h` and then by `g` is twisting by `g h`.
See more: khovanov-functor-valued-tangles, §6.5, footnote 2.
Catalogue: qt-con-exterior-algebra-cheat-action-of-a-mapping-class-group. -/
def exteriorAlgebraTwist (ρ : Representation R G V) (g : G) :
    ModuleCat.{w} (ExteriorAlgebra R V) ⥤ ModuleCat.{w} (ExteriorAlgebra R V) :=
  ModuleCat.restrictScalars (ρ.exteriorAlgebra g⁻¹).toRingEquiv.toRingHom

/-- The twist by `g` is an equivalence of `ΛV-Mod` (restriction of scalars along the algebra
automorphism `Λ(ρ g⁻¹)`), as `Functor.mapDerivedCategory` requires of an exact functor.
See more: khovanov-functor-valued-tangles, §6.5, footnote 2.
Catalogue: qt-con-exterior-algebra-cheat-action-of-a-mapping-class-group. -/
instance exteriorAlgebraTwist_isEquivalence (ρ : Representation R G V) (g : G) :
    (ρ.exteriorAlgebraTwist.{w} g).IsEquivalence :=
  ModuleCat.restrictScalars_isEquivalence_of_ringEquiv _

/-- The twist by `g` is an additive functor of `ΛV-Mod`, as `Functor.mapDerivedCategory`
requires.
See more: khovanov-functor-valued-tangles, §6.5, footnote 2.
Catalogue: qt-con-exterior-algebra-cheat-action-of-a-mapping-class-group. -/
instance exteriorAlgebraTwist_additive (ρ : Representation R G V) (g : G) :
    (ρ.exteriorAlgebraTwist.{w} g).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars _).Additive

variable [HasDerivedCategory.{w'} (ModuleCat.{w} (ExteriorAlgebra R V))]

/-- The action of `g ∈ G` on the derived category `D(ΛV-Mod)`: the functor induced by the exact
twist `ρ.exteriorAlgebraTwist g` (restriction of scalars along `Λ(ρ g⁻¹)`) on complexes, applied
termwise, which preserves quasi-isomorphisms.
See more: khovanov-functor-valued-tangles, §6.5, footnote 2.
Catalogue: qt-con-exterior-algebra-cheat-action-of-a-mapping-class-group. -/
def exteriorAlgebraDerivedTwist (ρ : Representation R G V) (g : G) :
    DerivedCategory (ModuleCat.{w} (ExteriorAlgebra R V)) ⥤
      DerivedCategory (ModuleCat.{w} (ExteriorAlgebra R V)) :=
  (ρ.exteriorAlgebraTwist g).mapDerivedCategory

/-- The action of `g ∈ G` on the bounded derived category `D^b(ΛV-Mod)`: the derived twist
`ρ.exteriorAlgebraDerivedTwist g` restricted to Mathlib's `DerivedCategory.Bounded`, which it
preserves (a bounded complex twisted termwise is bounded in the same degrees). The source's
`D^b(ΛV-mod)` is of finitely generated `ΛV`-modules; this functor acts on `D^b` of all
`ΛV`-modules, which contains `D^b(ΛV-mod)` as the full subcategory of objects with finitely
generated cohomology (for `ΛV` noetherian), and the twist preserves that subcategory (it is exact,
and restriction of scalars along an automorphism preserves finite generation).
See more: khovanov-functor-valued-tangles, §6.5, footnote 2.
Catalogue: qt-con-exterior-algebra-cheat-action-of-a-mapping-class-group. -/
def exteriorAlgebraBoundedTwist (ρ : Representation R G V) (g : G) :
    DerivedCategory.Bounded (ModuleCat.{w} (ExteriorAlgebra R V)) ⥤
      DerivedCategory.Bounded (ModuleCat.{w} (ExteriorAlgebra R V)) :=
  ObjectProperty.lift _ (DerivedCategory.Bounded.ι ⋙ ρ.exteriorAlgebraDerivedTwist g)
    fun X => by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.property
      obtain ⟨K, _, _, ⟨e⟩⟩ := X.obj.exists_iso_Q_obj_of_isGE_of_isLE a b
      let F := ρ.exteriorAlgebraTwist.{w} g
      have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj K) a :=
        (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ a).mpr inferInstance
      have : CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex (.up ℤ)).obj K) b :=
        (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff _ _ b).mpr inferInstance
      let e' : DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K) ≅
          (ρ.exteriorAlgebraDerivedTwist g).obj X.obj :=
        (F.mapDerivedCategoryFactors.app K).symm ≪≫ (ρ.exteriorAlgebraDerivedTwist g).mapIso e.symm
      exact ⟨⟨a, DerivedCategory.TStructure.t.isGE_of_iso e' a⟩,
        ⟨b, DerivedCategory.TStructure.t.isLE_of_iso e' b⟩⟩

end Representation
