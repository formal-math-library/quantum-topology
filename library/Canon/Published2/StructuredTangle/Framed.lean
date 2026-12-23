import Canon.Published2.StructuredTangle.Space
import Mathlib.Topology.CompactOpen

/-!
# Framed tangles as tangles with a structure

A framing of a tangle is a nullhomotopy of its Gauss map: a path of planes for each of its points,
from the normal plane to the base plane.  So it is a lift of the normal planes to the space of all
paths in the Grassmannian that end at the base plane.

## Main definitions

* `Published2.StructuredTangle.pathStart r e n`: the space of paths over the Grassmannian.
* `Published2.StructuredTangle.framedIso r e n`: the isomorphism of the space of framed tangles with
  the space of tangles with this structure.
-/

open CategoryTheory HigherBord HigherTangle

namespace Published2.StructuredTangle

/-- The first plane of a path in the Grassmannian that ends at the base plane `ℝ^r × ℝ^e × 0`. -/
noncomputable def pathStart (r e n : ℕ) :
    C({γ : C(unitInterval, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) //
      (γ 1).toSubmodule = basePlane r e n},
        RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) :=
  ⟨fun γ => γ.1 0, by fun_prop⟩

/-- The isomorphism of the space of **framed tangles with the space of tangles with a structure**
for the paths in the Grassmannian that end at the base plane: the framing of a tangle gives, for
each of its points, the path of planes from the normal plane to the base plane.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: paths have the compact-open topology, and lie over their first point. -/
noncomputable def framedIso (r e n : ℕ) : Tang r e n ≅ space (pathStart r e n) where
  hom :=
    { app K :=
        { app L := TypeCat.ofHom fun σ : TangSimplex r e n (fun i => (K.unop i).len) L.unop.len =>
            { toPBordSimplex := σ.toPBordSimplex
              struct s :=
                { isSubmanifold := (σ.framing s).isSubmanifold
                  lift := ⟨fun x => ⟨⟨(σ.framing s).toFun x, (σ.framing s).continuous_toFun.comp
                    (continuous_const.prodMk continuous_id)⟩, (σ.framing s).map_one x⟩,
                      (ContinuousMap.continuous_of_continuous_uncurry _
                        (σ.framing s).continuous_toFun).subtype_mk _⟩
                  lift_gauss := (σ.framing s).map_zero }
              continuous_struct := (ContinuousMap.continuous_of_continuous_uncurry _
                σ.continuous_framing).subtype_mk _ }
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  inv :=
    { app K :=
        { app L := TypeCat.ofHom fun σ :
              Simplex (pathStart r e n) (fun i => (K.unop i).len) L.unop.len =>
            { toPBordSimplex := σ.toPBordSimplex
              framing s :=
                { isSubmanifold := (σ.struct s).isSubmanifold
                  toFun x := ((σ.struct s).lift x).1
                  continuous_toFun := by fun_prop
                  map_zero := (σ.struct s).lift_gauss
                  map_one x := ((σ.struct s).lift x).2 }
              continuous_framing := (continuous_subtype_val.comp
                (σ.continuous_struct.comp continuous_fst)).eval continuous_snd }
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Published2.StructuredTangle
