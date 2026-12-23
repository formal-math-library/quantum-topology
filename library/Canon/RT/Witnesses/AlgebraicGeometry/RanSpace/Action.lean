import Canon.AlgebraicGeometry.RanSpace.Action
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Data.Finsupp.Basic

universe u

open CategoryTheory

namespace RT.Witnesses.AlgebraicGeometry.RanSpace.Action

open _root_.AlgebraicGeometry

/-- The divisors supported on a configuration: `(x, D)` with `x` a finite non-empty subset of
`T` and `D = Σ_a n_a [a]` an integral divisor with support in `x`. -/
abbrev DivPoints (T : Type u) : Type u :=
  {p : RanPoints T × (T →₀ ℤ) // (p.2.support : Set T) ⊆ p.1.1}

namespace DivPoints

variable {T T' T'' : Type u}

/-- The support of `mapDomain f D` lies in the image of the support of `D`. -/
theorem support_mapDomain_subset (f : T → T') (D : T →₀ ℤ) :
    ((Finsupp.mapDomain f D).support : Set T') ⊆ f '' (D.support : Set T) := by
  classical
  intro b hb
  have := Finsupp.mapDomain_support (f := f) (s := D) hb
  simpa using this

/-- Base change `(x, Σ n_a [a]) ↦ (f x, Σ n_a [f a])`. -/
noncomputable def map (f : T → T') (p : DivPoints T) : DivPoints T' :=
  ⟨(RanPoints.map f p.1.1, Finsupp.mapDomain f p.1.2),
    (support_mapDomain_subset f p.1.2).trans (Set.image_mono p.2)⟩

theorem map_id (p : DivPoints T) : map id p = p :=
  Subtype.ext (Prod.ext (Subtype.ext (Set.image_id _)) Finsupp.mapDomain_id)

theorem map_comp (f : T → T') (g : T' → T'') (p : DivPoints T) :
    map (g ∘ f) p = map g (map f p) :=
  Subtype.ext (Prod.ext (Subtype.ext (Set.image_comp g f _)) Finsupp.mapDomain_comp)

end DivPoints

variable {C : Type*} [Category C] (X : C ⥤ Type u)

/-- The prestack `R ↦ {(x, D)}` of divisors supported on `R`-points of `Ran X`. -/
noncomputable def divTotal : C ⥤ Type u where
  obj R := DivPoints (X.obj R)
  map f := TypeCat.ofHom (DivPoints.map (X.map f))
  map_id R := ConcreteCategory.hom_ext _ _ fun p => by
    change DivPoints.map (X.map (𝟙 R)) p = p
    rw [X.map_id]
    exact DivPoints.map_id p
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => by
    change DivPoints.map (X.map (f ≫ g)) p = DivPoints.map (X.map g) (DivPoints.map (X.map f) p)
    rw [X.map_comp]
    exact DivPoints.map_comp (X.map f) (X.map g) p

/-- The lattice part of `Gr_{𝔾_m,Ran}` over a prestack `X`: the pairs `(x, D)` with `D` supported
on `x`, mapping to `(x, O(D), 1_D)` in `Gr_{𝔾_m,Ran}` (for `X = 𝔸¹` injective on `R`-points for
`R` a domain, not in general, so not a sub-prestack); `point (x, D) = x`, and enlarging `x ⊆ y`
restricts the trivialisation, keeping `D`. -/
noncomputable def gmLatticeGrassmannian : RanRestrictionData X where
  total := divTotal X
  point g := g.1.1
  point_map _ _ := rfl
  enlarge g y h := ⟨(y, g.1.2), g.2.trans h⟩
  point_enlarge _ _ _ := rfl
  enlarge_self _ _ := rfl
  enlarge_enlarge _ _ _ _ _ _ := rfl
  map_enlarge _ _ _ _ _ := rfl

/-- The affine line `𝔸¹_ℤ` as a prestack on test rings: `R ↦ R`. -/
abbrev affineLine : CommRingCat.{0} ⥤ Type := forget CommRingCat

/-- The lattice part of the Beilinson–Drinfeld Grassmannian `Gr_{𝔾_m,Ran}` of the affine line
`𝔸¹_ℤ` (Zhu, §3.3, Def. 3.3.2, for `G = 𝔾_m`): `(x, Σ n_a [a])` over `x ∈ Ran(𝔸¹)(R)`, mapping
to `(x, O(Σ n_a Γ_a), 1)`. -/
noncomputable def gmGrassmannianAffineLine : RanRestrictionData affineLine :=
  gmLatticeGrassmannian affineLine

/-- Non-degeneracy: over the configuration `{0}` of `𝔸¹(ℤ)` the divisors `0` and `[0]` give two
distinct points of `Gr_{𝔾_m,Ran}(ℤ)`, so the model is not `Ran` itself. -/
theorem gmGrassmannianAffineLine_fibre_nontrivial :
    ∃ g g' : gmGrassmannianAffineLine.total.obj (CommRingCat.of ℤ),
      gmGrassmannianAffineLine.point g = gmGrassmannianAffineLine.point g' ∧ g ≠ g' := by
  refine ⟨⟨(RanPoints.singleton (0 : ℤ), 0), by simp⟩,
    ⟨(RanPoints.singleton (0 : ℤ), Finsupp.single 0 1), ?_⟩, rfl, fun h => ?_⟩
  · intro a ha
    have : a = 0 := by simpa using ha
    exact this
  · have := congrArg (fun g : DivPoints ℤ => g.1.2 0) h
    simp at this

end RT.Witnesses.AlgebraicGeometry.RanSpace.Action
