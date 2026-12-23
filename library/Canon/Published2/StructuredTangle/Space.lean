import Canon.Lemmas.Links2.StructuredTangle.Simplex
import Canon.Tangle.Higher.Tang

/-!
# Spaces of tangles with a tangential structure

The tangles in `ℝ^r × ℝ^e × ℝ^n` with a `(P, θ)`-structure form an `(e+n)`-uple simplicial space, as
framed tangles do: families are pulled back along maps of simplices and cut down to the part over
selected intervals, and their members keep their lifts.

## Main definitions

* `Published2.StructuredTangle.Simplex.spatial`, `Published2.StructuredTangle.Simplex.reindex`: the
  structure maps.
* `Published2.StructuredTangle.space θ`: the `(e+n)`-uple simplicial space of tangles with a
  `(P, θ)`-structure.
-/

open CategoryTheory HigherBord HigherTangle

namespace Published2.StructuredTangle

variable {r e n : ℕ} {P : Type} [TopologicalSpace P]
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- The pullback of a family of tangles along the map of extended simplices given by a map `f` of
vertices; a member of the new family is a member of the old one, with its lift. -/
noncomputable def Simplex.spatial {l m : ℕ} {k : Fin (e + n) → ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (σ : Simplex θ k l) : Simplex θ k m where
  toPBordSimplex := σ.toPBordSimplex.spatial f
  struct s := σ.struct (ExtSimplex.map f s)
  continuous_struct := σ.continuous_struct.comp
    (((continuous_fst.comp continuous_subtype_val).prodMk ((ExtSimplex.continuous_map f).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk fun p => p.2)

/-- The part of a family of tangles over the box of the intervals selected by the maps `g i`, with
the restricted lifts. -/
noncomputable def Simplex.reindex {l : ℕ} {k k' : Fin (e + n) → ℕ}
    (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1)) (σ : Simplex θ k l) :
    Simplex θ k' l where
  toPBordSimplex := σ.toPBordSimplex.reindex g
  struct s := (σ.struct s).restrict
    (isOpen_setOf_mem_boxFamily r (fun i => (σ.I i).reindex (g i)) s)
  continuous_struct := σ.continuous_struct.comp
    (continuous_subtype_val.subtype_mk fun p => p.2.1)

variable (θ) in
/-- The **`(e+n)`-uple simplicial space of tangles with a `(P, θ)`-structure** in `ℝ^r × ℝ^e × ℝ^n`.
The `l`-simplices of its level `(k_1, …, k_(e+n))` are the families over the extended `l`-simplex of
tangles with `k_i + 1` intervals in the `i`-th direction and a lift of their normal planes to `P`.
Maps of simplices pull families back, and maps of indices select intervals and keep the part of a
tangle over the box that they span, with its lift.

See more: lurie-classification-tft-cobordism-hypothesis p.109
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
See more: schommer-pries-invertible-tft p.21
Convention: tangles, intervals and the first `e` directions are as for the framed tangles of the library; the space is not completed. -/
noncomputable def space : (Fin (e + n) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj L := Simplex θ (fun i => (K.unop i).len) L.unop.len
      map f := TypeCat.ofHom (Simplex.spatial f.unop.toOrderHom)
      map_id L := by
        ext σ : 3
        exact Simplex.ext_lift (PBordSimplex.spatial_id _) fun s v _ _ =>
          σ.lift_congr (ExtSimplex.map_id s) v _ _
      map_comp f g := by
        ext σ : 3
        exact Simplex.ext_lift (PBordSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom _)
          fun s v _ _ => σ.lift_congr (ExtSimplex.map_comp g.unop.toOrderHom f.unop.toOrderHom s) v
            _ _ }
  map g :=
    { app L := TypeCat.ofHom (Simplex.reindex fun i => (g.unop i).toOrderHom)
      naturality L L' f := by
        ext σ : 3
        exact Simplex.ext_lift (PBordSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) σ.toPBordSimplex).symm fun _ _ _ _ => rfl }
  map_id K := by
    ext L σ : 4
    exact Simplex.ext_lift (PBordSimplex.reindex_id _) fun _ _ _ _ => rfl
  map_comp g h := by
    ext L σ : 4
    exact Simplex.ext_lift (PBordSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) σ.toPBordSimplex).symm fun _ _ _ _ => rfl

end Published2.StructuredTangle
