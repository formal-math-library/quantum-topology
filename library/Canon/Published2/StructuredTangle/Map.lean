import Canon.Published2.StructuredTangle.Space

/-!
# Changing the structure of tangles

A map of spaces over the Grassmannian carries lifts of the normal planes to lifts.

## Main definitions

* `Published2.StructuredTangle.map g hg`: the map of spaces of tangles given by a map `g` over the
  Grassmannian.
-/

open CategoryTheory HigherBord HigherTangle

namespace Published2.StructuredTangle

variable {r e n : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {θ' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- The **change of the structure** of tangles along a map `g` from `P` to `P'` over the
Grassmannian: a tangle keeps its manifold and its intervals, and the lifts of its normal planes to
`P` are followed by `g`.

See more: schommer-pries-invertible-tft p.21
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: the triangle of g and the two maps to the Grassmannian commutes strictly. -/
noncomputable def map (g : C(P, P')) (hg : θ'.comp g = θ) : space θ ⟶ space θ' where
  app K :=
    { app L := TypeCat.ofHom fun σ : Simplex θ (fun i => (K.unop i).len) L.unop.len =>
        { toPBordSimplex := σ.toPBordSimplex
          struct s :=
            { isSubmanifold := (σ.struct s).isSubmanifold
              lift := g.comp (σ.struct s).lift
              lift_gauss x := (congrArg RealGrassmannian.toSubmodule
                (DFunLike.congr_fun hg ((σ.struct s).lift x))).trans ((σ.struct s).lift_gauss x) }
          continuous_struct := g.continuous.comp σ.continuous_struct }
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

end Published2.StructuredTangle
