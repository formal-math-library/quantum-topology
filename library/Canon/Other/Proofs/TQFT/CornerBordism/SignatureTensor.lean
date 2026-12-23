import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureZero
import Canon.Other.Proofs.TQFT.CornerBordism.Tensor

/-!
# Disjoint union on the componentwise signature bordism bicategory

Disjoint union of one-manifolds, of surfaces with a Lagrangian for each component and of classes
of three-manifolds with an integer for each component is a pseudofunctor in two variables.

## Main definitions

* `Canon.SignatureBordismBicategory.tensor`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

namespace SignatureCornerBordism

variable {X Y : ClosedOrientedManifold 1}

/-- A diffeomorphism onto a surface without non-zero interior classes matches the Lagrangians. -/
theorem matchesLagrangians_of_eq_zero {A B : SignatureBordism X Y}
    (φ : Bordism.Iso A.bordism B.bordism) (h : ∀ v : B.bordism.interiorCohomology, v = 0) :
    MatchesLagrangians A B φ := fun v ↦ by
  rw [h v, map_zero]
  exact iff_of_true (zero_mem _) (zero_mem _)

end SignatureCornerBordism

namespace SignatureBordismBicategory

open SignatureCornerBordism SignatureBordism

/-- Disjoint union of the two identities is the identity of the disjoint union. -/
abbrev sumIdIso (X Y : ClosedOrientedManifold 1) :
    (SignatureBordism.id X).sum (SignatureBordism.id Y) ≅
      SignatureBordism.id (X.disjointUnion Y) :=
  zeroIso (A := (SignatureBordism.id X).sum (SignatureBordism.id Y))
    (B := SignatureBordism.id (X.disjointUnion Y))
    ((BordismBicategory.tensor (d := 1)).mapId (⟨X⟩, ⟨Y⟩))
    ⟨(Bordism.Iso.idCylinderSum X Y).symm,
      matchesLagrangians_of_eq_zero _ eq_zero_of_mem_interiorCohomology_idCylinder, rfl⟩

/-- A composite of disjoint unions is the disjoint union of the composites. -/
abbrev sumCompIso {X Y Z X' Y' Z' : SignatureBordismBicategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    (SignatureBordism.comp f g).sum (SignatureBordism.comp f' g') ≅
      (SignatureBordism.sum f f').comp (SignatureBordism.sum g g') :=
  zeroIso (A := (SignatureBordism.comp f g).sum (SignatureBordism.comp f' g'))
    (B := (SignatureBordism.sum f f').comp (SignatureBordism.sum g g'))
    ((BordismBicategory.tensor (d := 1)).mapComp (a := (⟨X.manifold⟩, ⟨X'.manifold⟩))
      (b := (⟨Y.manifold⟩, ⟨Y'.manifold⟩)) (c := (⟨Z.manifold⟩, ⟨Z'.manifold⟩))
      (f.bordism, f'.bordism) (g.bordism, g'.bordism))
    ⟨_, matchesLagrangians_sumCompSum f g f' g', rfl⟩

instance isStructural_sumCompIso {X Y Z X' Y' Z' : SignatureBordismBicategory} (f : X ⟶ Y)
    (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    IsStructural (X := ⟨X.manifold.disjointUnion X'.manifold⟩)
      (Y := ⟨Z.manifold.disjointUnion Z'.manifold⟩) (sumCompIso f g f' g').hom :=
  IsStructural.zeroIso _ _

instance isStructural_sumIdIso (X Y : SignatureBordismBicategory) :
    IsStructural (X := ⟨X.manifold.disjointUnion Y.manifold⟩)
      (Y := ⟨X.manifold.disjointUnion Y.manifold⟩) (sumIdIso X.manifold Y.manifold).hom :=
  IsStructural.zeroIso _ _

/-- The tensor product of the componentwise signature bordism bicategory: disjoint union of
one-manifolds, of surfaces with their Lagrangians and of classes of three-manifolds with their
integers, a pseudofunctor in two variables. Its constraints are the cylinders with signature zero
of those of the disjoint union of bordisms with corners.


-/
def tensor :
    Pseudofunctor (SignatureBordismBicategory × SignatureBordismBicategory)
      SignatureBordismBicategory where
  obj p := ⟨p.1.manifold.disjointUnion p.2.manifold⟩
  map f := SignatureBordism.sum f.1 f.2
  map₂ η := sumHom η.1 η.2
  map₂_id f := sumHom_id f.1 f.2
  map₂_comp η θ := sumHom_comp η.1 θ.1 η.2 θ.2
  mapId p := sumIdIso p.1.manifold p.2.manifold
  mapComp f g := sumCompIso f.1 g.1 f.2 g.2
  map₂_whisker_left {a b c} f {g h} η := by
    change sumHom (hcompHom (𝟙 f.1) η.1) (hcompHom (𝟙 f.2) η.2) =
      (sumCompSumIso f.1 g.1 f.2 g.2).hom ≫
        hcompHom (𝟙 (SignatureBordism.sum f.1 f.2)) (sumHom η.1 η.2) ≫
          (sumCompSumIso f.1 h.1 f.2 h.2).inv
    rw [← Category.assoc, Iso.eq_comp_inv, ← sumHom_id]
    exact sumHom_hcompHom _ _ _ _
  map₂_whisker_right {a b c f g} η h := by
    change sumHom (hcompHom η.1 (𝟙 h.1)) (hcompHom η.2 (𝟙 h.2)) =
      (sumCompSumIso f.1 h.1 f.2 h.2).hom ≫
        hcompHom (sumHom η.1 η.2) (𝟙 (SignatureBordism.sum h.1 h.2)) ≫
          (sumCompSumIso g.1 h.1 g.2 h.2).inv
    rw [← Category.assoc, Iso.eq_comp_inv, ← sumHom_id]
    exact sumHom_hcompHom _ _ _ _
  map₂_associator {a b c e} f g h := by
    refine @IsStructural.eq _ _ _ _ _ _
      ⟨_, _, sumHom_isoOfDiffeomorph (matchesLagrangians_assoc f.1 g.1 h.1)
        (matchesLagrangians_assoc f.2 g.2 h.2)⟩ ?_ ?_
    · infer_instance
    · exact (BordismBicategory.tensor (d := 1)).map₂_associator
        (a := (⟨a.1.manifold⟩, ⟨a.2.manifold⟩)) (b := (⟨b.1.manifold⟩, ⟨b.2.manifold⟩))
        (c := (⟨c.1.manifold⟩, ⟨c.2.manifold⟩)) (d := (⟨e.1.manifold⟩, ⟨e.2.manifold⟩))
        (f.1.bordism, f.2.bordism) (g.1.bordism, g.2.bordism) (h.1.bordism, h.2.bordism)
  map₂_left_unitor {a b} f := by
    refine @IsStructural.eq _ _ _ _ _ _
      ⟨_, _, sumHom_isoOfDiffeomorph (matchesLagrangians_leftUnit f.1)
        (matchesLagrangians_leftUnit f.2)⟩ ?_ ?_
    · infer_instance
    · exact (BordismBicategory.tensor (d := 1)).map₂_left_unitor
        (a := (⟨a.1.manifold⟩, ⟨a.2.manifold⟩)) (b := (⟨b.1.manifold⟩, ⟨b.2.manifold⟩))
        (f.1.bordism, f.2.bordism)
  map₂_right_unitor {a b} f := by
    refine @IsStructural.eq _ _ _ _ _ _
      ⟨_, _, sumHom_isoOfDiffeomorph (matchesLagrangians_rightUnit f.1)
        (matchesLagrangians_rightUnit f.2)⟩ ?_ ?_
    · infer_instance
    · exact (BordismBicategory.tensor (d := 1)).map₂_right_unitor
        (a := (⟨a.1.manifold⟩, ⟨a.2.manifold⟩)) (b := (⟨b.1.manifold⟩, ⟨b.2.manifold⟩))
        (f.1.bordism, f.2.bordism)

end SignatureBordismBicategory

end Canon

end
