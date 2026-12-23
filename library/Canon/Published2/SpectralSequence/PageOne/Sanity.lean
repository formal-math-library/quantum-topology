import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic
import Canon.Published2.SpectralSequence.PageOne
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests for the first page of a spectral sequence

The isomorphism sends the class of an element to its class.  For a filtered chain complex the graded
pieces with their maps are the associated graded complex of the library, so the first page is its
homology.
-/

namespace Published2.SpectralSequence.PageOneSanity

open FilteredComplex

section Modules

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B}
  {FC : ℤ → Submodule R C}

/-- The class of an element of `F^p B` goes to its class in the graded piece. -/
theorem pageOneEquiv_mk (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (hA : ∀ p, FA p ≤ (FB p).comap dIn)
    (hB : ∀ p, FB p ≤ (FC p).comap dOut) (p : ℤ) (z : cycles dOut FB FC 1 p)
    (hz : Submodule.Quotient.mk ⟨z, z.2.1⟩ ∈ LinearMap.ker (gradedMap dOut hB p)) :
    pageOneEquiv dIn dOut hA hB p (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, hz⟩ :=
  rfl

/-- The class of one in the first page of the integers, in degree zero of a filtration with a single
step. -/
theorem pageOneEquiv_one (F : ℤ → Submodule ℤ ℤ) (_ : F 0 = ⊤) (_ : F 1 = ⊥)
    (hF : ∀ p, F p ≤ (F p).comap (0 : ℤ →ₗ[ℤ] ℤ)) (h : (1 : ℤ) ∈ cycles 0 F F 1 0)
    (h' : Submodule.Quotient.mk ⟨1, h.1⟩ ∈ LinearMap.ker (gradedMap 0 hF 0)) :
    pageOneEquiv 0 0 hF hF 0 (Submodule.Quotient.mk ⟨1, h⟩) = Submodule.Quotient.mk ⟨_, h'⟩ :=
  rfl

end Modules

section Complex

open CategoryTheory

universe u v

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{v} R) ℤ} (F : A.Filtration)

/-- The decreasing family of submodules that an increasing filtration of a chain complex gives in
each degree. -/
def piece (n p : ℤ) : Submodule R (A.X n) := F.piece (-p) n

theorem piece_le_comap (i j p : ℤ) : piece F i p ≤ (piece F j p).comap (A.d i j).hom :=
  F.map_d (-p) i j

/-- The graded pieces are the terms of the associated graded complex. -/
noncomputable def gradedIso (n p : ℤ) :
    ModuleCat.of R (piece F n p ⧸ (piece F n (p + 1)).submoduleOf (piece F n p)) ≅
      (F.gr (-p)).X n :=
  (Submodule.quotEquivOfEq _ _ <| by
    change (F.piece (-(p + 1)) n).submoduleOf _ = _
    rw [neg_add']
    rfl).toModuleIso

theorem gradedMap_comp_gradedIso (i j p : ℤ) :
    ModuleCat.ofHom (gradedMap (A.d i j).hom (piece_le_comap F i j) p) ≫ (gradedIso F j p).hom =
      (gradedIso F i p).hom ≫ (F.gr (-p)).d i j := by
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
  rfl

/-- The first page of a filtered chain complex is the homology of the associated graded complex. -/
theorem nonempty_page_one_equiv_homology (i j k p : ℤ) (hi : (ComplexShape.down ℤ).prev j = i)
    (hk : (ComplexShape.down ℤ).next j = k) :
    Nonempty (page (A.d i j).hom (A.d j k).hom (piece F i) (piece F j) (piece F k) 1 p ≃ₗ[R]
      (F.gr (-p)).homology j) := by
  let S : ShortComplex (ModuleCat.{v} R) :=
    .mk (ModuleCat.ofHom (gradedMap (A.d i j).hom (piece_le_comap F i j) p))
      (ModuleCat.ofHom (gradedMap (A.d j k).hom (piece_le_comap F j k) p)) <| by
        rw [← cancel_mono (gradedIso F k p).hom, Category.assoc, gradedMap_comp_gradedIso,
          ← Category.assoc, gradedMap_comp_gradedIso, Category.assoc, HomologicalComplex.d_comp_d,
          Limits.comp_zero, Limits.zero_comp]
  have e : S ≅ (F.gr (-p)).sc' i j k :=
    ShortComplex.isoMk (gradedIso F i p) (gradedIso F j p) (gradedIso F k p)
      (gradedMap_comp_gradedIso F i j p).symm (gradedMap_comp_gradedIso F j k p).symm
  exact ⟨(pageOneEquiv _ _ (piece_le_comap F i j) (piece_le_comap F j k) p).trans <|
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _).symm).trans
      (S.moduleCatHomologyIso.symm ≪≫ ShortComplex.homologyMapIso e ≪≫
        ((F.gr (-p)).homologyIsoSc' i j k hi hk).symm).toLinearEquiv⟩

end Complex

end Published2.SpectralSequence.PageOneSanity
