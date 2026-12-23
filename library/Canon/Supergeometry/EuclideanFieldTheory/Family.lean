/-
Families of super Euclidean manifolds of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.OddLine

/-!
# Families of odd lines

A family of super Euclidean manifolds of dimension `0|1` over a supermanifold `S` is built from open
pieces of `S × ℝ^{0|1}` by isometries that depend on the parameters.

## Main definitions

* `Supermanifold.OddChart M`: open sets of a supermanifold with an odd coordinate.
* `Supermanifold.OddFamily S`: the families over `S`, with their isometries `OddFamily.Isometry`.
* `Supermanifold.OddFamily.line S`: the family `S × ℝ^{0|1}`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

variable {M N S S' S'' : Supermanifold.{u}}

/-- An open set of a supermanifold with an odd function on it, the coordinate. -/
abbrev OddChart (M : Supermanifold.{u}) : Type u :=
  Σ U : Opens M.space, (M.functions U).oddPart

namespace OddChart

/-- The open set. -/
abbrev domain (c : OddChart M) : Opens M.space :=
  c.1

/-- The coordinate. -/
abbrev coord (c : OddChart M) : M.functions c.domain :=
  c.2.1

/-- The coordinate composed with a morphism. -/
def pullback (c : OddChart N) (f : Hom M N) : OddChart M :=
  ⟨Opens.comap f.toContinuousMap c.domain, f.pullback c.domain c.coord,
    ((f.pullback c.domain).map_parity _).symm.trans
      ((congrArg (f.pullback c.domain).toAlgHom c.2.2).trans (map_neg _ _))⟩

/-- The projection to `S` and the coordinate identify the domain of `c` with an open part of
`S × ℝ^{0|1}`: the projection embeds the domain as an open subset, and for every supermanifold `T` a
morphism from `T` to this subset and an odd function on `T` come from exactly one morphism of `T` to
the domain. -/
def IsOpenEmbedding (p : Hom M S) (c : OddChart M) : Prop :=
  Topology.IsOpenEmbedding (fun y : c.domain => p.toContinuousMap y.1) ∧
    ∀ (T : Supermanifold.{u}) (f : Hom T S) (η : (T.functions ⊤).oddPart),
      (∀ t, f.toContinuousMap t ∈ p.toContinuousMap '' c.domain) →
      ∃! g : Hom T M, (∀ t, g.toContinuousMap t ∈ c.domain) ∧ p.comp g = f ∧
        (c.pullback g).coord = T.restrict le_top η.1

/-- Near the point `y` an isometry over the parameter space sends the coordinate `c` to `c'`. -/
def IsometricAt (p : Hom M S) (c c' : OddChart M) (y : M.space) : Prop :=
  ∃ (V : Opens S.space) (g : OddIsometry (S.functions V)) (W : Opens M.space) (h : W ≤ c.domain)
    (h' : W ≤ c'.domain) (hV : W ≤ Opens.comap p.toContinuousMap V),
    y ∈ W ∧ M.restrict h' c'.coord =
      M.restrict hV (p.pullback V g.translation) +
        M.restrict hV (p.pullback V g.sign) * M.restrict h c.coord

/-- Charts that agree near a point are isometric there. -/
theorem isometricAt_of_eq (p : Hom M S) {c c' : OddChart M} {W : Opens M.space} (h : W ≤ c.domain)
    (h' : W ≤ c'.domain) {y : M.space} (hy : y ∈ W)
    (e : M.restrict h' c'.coord = M.restrict h c.coord) : c.IsometricAt p c' y := by
  refine ⟨⊤, 1, W, h, h', le_top, hy, e.trans (Eq.symm ?_)⟩
  refine (congrArg₂ (fun a b => M.restrict le_top a + M.restrict le_top b * _)
    (map_zero (p.pullback ⊤).toAlgHom) (map_one (p.pullback ⊤).toAlgHom)).trans ?_
  exact (congrArg₂ (fun a b => a + b * _) (map_zero (M.restrict le_top).toAlgHom)
    (map_one (M.restrict le_top).toAlgHom)).trans ((zero_add _).trans (one_mul _))

end OddChart

/-- A family of super Euclidean manifolds of dimension `0|1` over a supermanifold `S`: a
supermanifold over `S` with an atlas of charts, which identify open sets with open parts of
`S × ℝ^{0|1}` and differ, near each point, by an isometry of the odd line that depends on the
parameters.

See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: an atlas stands for the maximal one that contains it; the isometries between charts are asked for near each point of the overlap, where the charts determine them, and are no further data. -/
structure OddFamily (S : Supermanifold.{u}) : Type (u + 1) where
  /-- The total space. -/
  total : Supermanifold.{u}
  /-- The projection to the parameters. -/
  proj : Hom total S
  /-- The charts. -/
  atlas : Set (OddChart total)
  isOpenEmbedding : ∀ c ∈ atlas, c.IsOpenEmbedding proj
  exists_chart : ∀ y, ∃ c ∈ atlas, y ∈ c.domain
  isometricAt : ∀ c ∈ atlas, ∀ c' ∈ atlas, ∀ y ∈ c.domain, y ∈ c'.domain →
    OddChart.IsometricAt proj c c' y

namespace OddFamily

/-- An isometry of families of super Euclidean manifolds of dimension `0|1` over a morphism
`f : S' → S` of parameter spaces: a morphism of the total spaces over `f` that in charts is, near
each point, an isometry of the odd line depending on the parameters. On the overlap of two charts
exactly one isometry of the odd line describes the morphism:
`Supermanifold.OddFamily.exists_isometry_iff`.

See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: the morphisms over a given map of the parameters; the isometries of the odd line that describe the morphism in charts are asked for near each point, where the morphism determines them, and are no further data. -/
@[ext]
structure Isometry (f : Hom S' S) (Y' : OddFamily S') (Y : OddFamily S) where
  /-- The morphism of the total spaces. -/
  map : Hom Y'.total Y.total
  proj_comp : Y.proj.comp map = f.comp Y'.proj
  isometricAt : ∀ c' ∈ Y'.atlas, ∀ c ∈ Y.atlas, ∀ y ∈ c'.domain,
    map.toContinuousMap y ∈ c.domain → OddChart.IsometricAt Y'.proj c' (c.pullback map) y

/-- The family `S × ℝ^{0|1}`. -/
def line (S : Supermanifold.{u}) : OddFamily S where
  total := oddLine S
  proj := oddLineProj S
  atlas := {⟨⊤, oddTheta ⊤, oddTheta_mem ⊤⟩}
  isOpenEmbedding := by
    rintro _ rfl
    refine ⟨(Opens.isOpenEmbedding' _), fun T f η _ => ⟨toOddLine f η, ⟨fun _ => trivial,
      oddLineProj_comp_toOddLine f η, toOddLine_pullback_theta f η ⊤⟩, fun g hg => ?_⟩⟩
    refine oddLine_hom_ext (hg.2.1.trans (oddLineProj_comp_toOddLine f η).symm) ?_
    exact congrArg (T.restrict _) (hg.2.2.trans (toOddLine_pullback_theta f η ⊤).symm)
  exists_chart y := ⟨⟨⊤, _, oddTheta_mem ⊤⟩, rfl, trivial⟩
  isometricAt := by
    rintro _ rfl _ rfl y - -
    exact OddChart.isometricAt_of_eq _ le_rfl le_rfl trivial rfl

end OddFamily

end Supermanifold

end
