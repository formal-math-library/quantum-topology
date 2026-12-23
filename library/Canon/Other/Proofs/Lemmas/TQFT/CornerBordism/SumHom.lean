import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Sum
import Canon.Other.Proofs.TQFT.CornerBordism.Category

/-!
# Disjoint union on classes of bordisms with corners

Disjoint union descends to classes, is functorial for both compositions and sends the isomorphisms
of diffeomorphisms relative to the boundary to those of their disjoint unions.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CornerBordism

variable {d : ℕ} {X Y Z X' Y' Z' : ClosedOrientedManifold d} {W W' W'' : Bordism X Y}
  {V V' V'' : Bordism X' Y'}

/-- Disjoint union of classes. -/
def sumHom (η : W ⟶ W') (θ : V ⟶ V') : W.sum V ⟶ W'.sum V' :=
  Quotient.map₂ CornerBordism.sum (fun _ _ h _ _ h' ↦ sum_congr h h') η θ

/-- Disjoint union of classes is the class of the disjoint union. -/
theorem sumHom_homMk (M : CornerBordism W W') (N : CornerBordism V V') :
    sumHom (homMk M) (homMk N) = homMk (M.sum N) :=
  rfl

/-- Disjoint union respects vertical composition. -/
theorem sumHom_comp (η : W ⟶ W') (η' : W' ⟶ W'') (θ : V ⟶ V') (θ' : V' ⟶ V'') :
    sumHom (η ≫ η') (θ ≫ θ') = sumHom η θ ≫ sumHom η' θ' := by
  obtain ⟨M₁, rfl⟩ := homMk_surjective η
  obtain ⟨M₂, rfl⟩ := homMk_surjective η'
  obtain ⟨N₁, rfl⟩ := homMk_surjective θ
  obtain ⟨N₂, rfl⟩ := homMk_surjective θ'
  exact homMk_sound (vcomp_sum_vcomp M₁ M₂ N₁ N₂)

/-- Disjoint union respects identities. -/
theorem sumHom_id (W : Bordism X Y) (V : Bordism X' Y') :
    sumHom (𝟙 W) (𝟙 V) = 𝟙 (W.sum V) :=
  homMk_sound (refl_sum_refl W V)

/-- Disjoint union respects the classes of diffeomorphisms. -/
theorem sumHom_toCategoryIso (φ : Bordism.Iso W W') (ψ : Bordism.Iso V V') :
    sumHom φ.toCategoryIso.hom ψ.toCategoryIso.hom = (φ.sum ψ).toCategoryIso.hom :=
  homMk_sound (sum_mappingCylinder φ ψ)

/-- Disjoint union commutes with horizontal composition, along the identification of a composite
of disjoint unions with the disjoint union of the composites. -/
theorem sumHom_hcompHom {U U' : Bordism Y Z} {R R' : Bordism Y' Z'} (η : W ⟶ W') (η' : U ⟶ U')
    (θ : V ⟶ V') (θ' : R ⟶ R') :
    sumHom (hcompHom η η') (hcompHom θ θ') ≫
        (Bordism.Iso.sumCompSum W' U' V' R').toCategoryIso.hom =
      (Bordism.Iso.sumCompSum W U V R).toCategoryIso.hom ≫
        hcompHom (sumHom η θ) (sumHom η' θ') := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨N, rfl⟩ := homMk_surjective η'
  obtain ⟨M', rfl⟩ := homMk_surjective θ
  obtain ⟨N', rfl⟩ := homMk_surjective θ'
  rw [← Iso.eq_comp_inv, Category.assoc, sumHom_homMk M M', sumHom_homMk N N', hcompHom_homMk,
    hcompHom_homMk, hcompHom_homMk, sumHom_homMk, ← Category.assoc,
    Bordism.Iso.hom_comp_homMk]
  refine Eq.trans ?_ (Bordism.Iso.homMk_comp_hom _ (Bordism.Iso.sumCompSum W' U' V' R').symm).symm
  exact homMk_sound (hcomp_sum_hcomp M M' N N')

end Canon.CornerBordism

end
