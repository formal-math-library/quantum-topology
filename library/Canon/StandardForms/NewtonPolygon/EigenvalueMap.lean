/-
The eigenvalue map of the peripheral elements on a curve of representations, and the map of
points of smooth projective models that it induces.
-/
import Canon.CharacterVariety.IdealPoint
import Canon.StandardForms.NewtonPolygon

/-!
# The eigenvalue map

For two elements `ℓ`, `μ` of a group `G`, the representations in `SL₂(ℂ)` for which `(1, 0)` is a
common eigenvector of the two images go to the torus `ℂˣ × ℂˣ` by the two eigenvalues on it.

## Main definitions

* `StandardForms.NewtonPolygon.eigenvalueMap ℓ μ`: this map.
* `StandardForms.NewtonPolygon.MapsDominantlyOnto ℓ μ D L`: it takes the curve `D` of
  representations into the curve `L` of a zero locus in the torus, with dense image.
* `StandardForms.NewtonPolygon.IsImagePlace ℓ μ D y L x`: the point `x` of the smooth projective
  model of `L` is the image of the point `y` of that of `D`.
-/

open Matrix
open scoped Topology

namespace StandardForms.NewtonPolygon

variable {G : Type*} [Group G]

/-- The representations that send `ℓ` and `μ` to upper triangular matrices, those with `(1, 0)` as
a common eigenvector of the two images. -/
def eigenLineSet (ℓ μ : G) : Set (G →* SpecialLinearGroup (Fin 2) ℂ) :=
  {ρ | (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0}

/-- An upper triangular matrix of determinant one has non-zero upper left entry. -/
theorem entry_ne_zero_of_lower_left_eq_zero {A : SpecialLinearGroup (Fin 2) ℂ}
    (hA : A.1 1 0 = 0) : A.1 0 0 ≠ 0 := fun h => by
  have hdet := A.2
  rw [Matrix.det_fin_two, hA, h] at hdet
  simp at hdet

/-- The *eigenvalue map* of the pair `(ℓ, μ)`: a representation for which `(1, 0)` is a common
eigenvector of the images of `ℓ` and `μ` goes to the pair of their eigenvalues on that vector,
a point of the torus `ℂˣ × ℂˣ`.

See more: gukov-a-polynomial p.15
See more: gukov-a-polynomial p.16
Convention: coordinate `0` is the eigenvalue `l` of `ℓ`, coordinate `1` the eigenvalue `m` of `μ`; the common eigenvector is brought to `(1, 0)` by conjugation, so the map is taken on representations upper triangular on both elements and its values are their upper left entries. -/
noncomputable def eigenvalueMap (ℓ μ : G) (ρ : eigenLineSet ℓ μ) : Fin 2 → ℂˣ :=
  ![Units.mk0 _ (entry_ne_zero_of_lower_left_eq_zero ρ.2.1),
    Units.mk0 _ (entry_ne_zero_of_lower_left_eq_zero ρ.2.2)]

/-- The eigenvalue map of `(ℓ, μ)` sends the curve `D` of representations *dominantly* to the
curve `L` in the zero locus of `A` in the torus: it is defined on all of `D`, it takes every
point of `D` into `L`, and the closure of the image in the Zariski topology of the zero locus is
`L`.

See more: standard textbooks
Convention: dominant means with Zariski dense image, not onto; `D` consists of representations upper triangular on `ℓ` and `μ`, where the eigenvalue map is defined. -/
def MapsDominantlyOnto (ℓ μ : G) (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
    {A : MvPolynomial (Fin 2) ℤ}
    (L : AlgebraicSet.Curve (torusZeroLocus A).regularFunctions) : Prop :=
  ∃ h : D.carrier ⊆ eigenLineSet ℓ μ,
    (∀ ρ : D.carrier, ∃ z ∈ L.carrier, z.1 = eigenvalueMap ℓ μ ⟨ρ.1, h ρ.2⟩) ∧
    closure[AlgebraicSet.zariskiTopology (torusZeroLocus A).regularFunctions]
        {z | ∃ ρ : D.carrier, z.1 = eigenvalueMap ℓ μ ⟨ρ.1, h ρ.2⟩} = L.carrier

/-- The point `x` of the smooth projective model of `L` is the *image* of the point `y` of that of
`D` under the map that the eigenvalue map induces: `D` maps dominantly onto `L`, and for the
pull-back of rational functions along this map, which takes the coordinates `l` and `m` to the
upper left entries of the tautological matrices of `ℓ` and `μ`, the functions regular at `x` are
those whose pull-back is regular at `y`.

See more: standard textbooks
Convention: points of smooth projective models are places of function fields; the induced map on them takes a valuation ring to its preimage under the pull-back of rational functions. -/
def IsImagePlace (ℓ μ : G) (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
    (y : AlgebraicSet.Place ℂ D.functionField) {A : MvPolynomial (Fin 2) ℤ}
    (L : AlgebraicSet.Curve (torusZeroLocus A).regularFunctions)
    (x : AlgebraicSet.Place ℂ L.functionField) : Prop :=
  MapsDominantlyOnto ℓ μ D L ∧
    ∃ φ : L.functionField →ₐ[ℂ] D.functionField,
      φ (L.restrict (torusZeroLocus.coord A 0)) =
          (CharacterVariety.curveTautologicalRep D ℓ).1 0 0 ∧
        φ (L.restrict (torusZeroLocus.coord A 1)) =
          (CharacterVariety.curveTautologicalRep D μ).1 0 0 ∧
        x.ring = y.ring.comap φ.toRingHom

end StandardForms.NewtonPolygon
