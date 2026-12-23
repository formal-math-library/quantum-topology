import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.Links3.SingularHomology.SpherePoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The local degree of a map of spheres

Let `f` be a continuous map of the sphere `Sᵐ`, `m > 0`, to itself, and let `x` be a point that has
an open neighbourhood `U` in which no other point goes to `f x`. Let `V` be an open neighbourhood of
`f x` with `f(U) ⊆ V`. The groups `H_m(U, U ∖ x; ℤ)` and `H_m(V, V ∖ f(x); ℤ)` are identified with
`H_m(Sᵐ; ℤ)` by excision and the exact sequences of the pairs `(Sᵐ, Sᵐ ∖ x)` and `(Sᵐ, Sᵐ ∖ f(x))`.
Under these identifications the map `f_*` of the first to the second is the multiplication by an
integer, the local degree of `f` at `x`. Here `m = n + 1`.

## Main definitions

* `Published3.LocalDegreeData f x`: the neighbourhoods `U` and `V`.
* `Published3.LocalDegreeData.HasLocalDegree D d`: the local degree, taken in them, is `d`.
* `Published3.LocalDegreeData.localDegree D`: the local degree.
-/

open CategoryTheory Metric AlgebraicTopology

namespace Published3

variable {n : ℕ}

/-- The neighbourhoods in which the local degree at a point `x` of a continuous map `f` of the
sphere `Sⁿ⁺¹` to itself is taken: an open neighbourhood `U` of `x` and an open neighbourhood `V` of
`f x` such that `f` carries `U` into `V` and no point of `U` but `x` to `f x`.

See more: Friedl, Algebraic Topology I–VI, §45.6, Definitions (nice neighborhood, local degree), Lemma
45.20
Convention: the dimension of the sphere is written `n + 1`, so that it is positive. -/
structure LocalDegreeData (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) where
  /-- The neighbourhood `U` of `x`. -/
  source : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
  /-- The neighbourhood `V` of `f x`. -/
  target : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  mem_source : x ∈ source
  mapsTo : Set.MapsTo f source target
  eq_of_apply_eq : ∀ y ∈ source, f y = f x → y = x

namespace LocalDegreeData

variable {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
  {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1} (D : LocalDegreeData f x)

/-- The map `f` carries the pair `(U, U ∖ x)` into the pair `(V, V ∖ f(x))`. -/
theorem mapsTo_sdiff : Set.MapsTo f (D.source \ {x}) (D.target \ {f x}) :=
  fun y hy => ⟨D.mapsTo hy.1, fun h => hy.2 (D.eq_of_apply_eq y hy.1 h)⟩

/-- The map `f` **has the local degree** `d` at `x`, taken in the neighbourhoods `U` and `V`: if the
classes `α` of `H_{n+1}(U, U ∖ x; ℤ)` and `γ` of `H_{n+1}(Sⁿ⁺¹; ℤ)` agree in
`H_{n+1}(Sⁿ⁺¹, Sⁿ⁺¹ ∖ x; ℤ)`, then the class `f_* α` of `H_{n+1}(V, V ∖ f(x); ℤ)` and `d γ` agree in
`H_{n+1}(Sⁿ⁺¹, Sⁿ⁺¹ ∖ f(x); ℤ)`. All these groups are identified with `H_{n+1}(Sⁿ⁺¹; ℤ)` by the
maps between them, so this says that `f_*` becomes the multiplication by `d`.

See more: Friedl, Algebraic Topology I–VI, §45.6, Definitions (nice neighborhood, local degree), Lemma
45.20
Convention: the dimension of the sphere is written `n + 1`, so that it is positive. -/
def HasLocalDegree (d : ℤ) : Prop :=
  ∀ (α : relativeHomology ℤ D.source (D.source \ {x}) Set.sdiff_subset (n + 1))
    (γ : (singularChainComplexB ℤ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).homology (n + 1)),
    (relativeHomology.map ℤ (ContinuousMap.id _) _ (Set.subset_univ {x}ᶜ)
      (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)).hom α =
        (relativeHomology.fromAbsolute ℤ Set.univ {x}ᶜ (Set.subset_univ _) (n + 1)).hom γ →
    (relativeHomology.map ℤ (ContinuousMap.id _) _ (Set.subset_univ {f x}ᶜ)
      (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)).hom
        ((relativeHomology.map ℤ f _ Set.sdiff_subset D.mapsTo D.mapsTo_sdiff (n + 1)).hom α) =
      d • (relativeHomology.fromAbsolute ℤ Set.univ {f x}ᶜ (Set.subset_univ _) (n + 1)).hom γ

/-- There is a local degree, because `H_{n+1}(Sⁿ⁺¹; ℤ)` is infinite cyclic. -/
theorem exists_hasLocalDegree : ∃ d, D.HasLocalDegree d := by
  obtain ⟨e⟩ := SpherePoint.nonempty_homology_univ_addEquiv (n := n)
  have := isAddCyclic_of_surjective e.symm e.symm.surjective
  let i := relativeHomology.map ℤ (ContinuousMap.id _) (Set.sdiff_subset : D.source \ {x} ⊆ _)
    (Set.subset_univ {x}ᶜ) (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)
  let j (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    relativeHomology.fromAbsolute ℤ Set.univ {y}ᶜ (Set.subset_univ _) (n + 1)
  let k := relativeHomology.map ℤ f Set.sdiff_subset Set.sdiff_subset D.mapsTo D.mapsTo_sdiff
    (n + 1) ≫ relativeHomology.map ℤ (ContinuousMap.id _) _ (Set.subset_univ {f x}ᶜ)
      (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)
  exact SpherePoint.exists_forall_eq_zsmul (i := i.hom.toAddMonoidHom) (j x).hom.toAddMonoidHom
    k.hom.toAddMonoidHom (j' := (j (f x)).hom.toAddMonoidHom)
    (SpherePoint.bijective_map_of_isOpen x D.isOpen_source D.mem_source _ _)
    (SpherePoint.bijective_fromAbsolute (f x))

/-- The **local degree** of the map `f` at `x`: the integer `d` such that the map `f_*` of
`H_{n+1}(U, U ∖ x; ℤ)` to `H_{n+1}(V, V ∖ f(x); ℤ)` becomes the multiplication by `d` when the two
groups are identified with `H_{n+1}(Sⁿ⁺¹; ℤ)`.

See more: Friedl, Algebraic Topology I–VI, §45.6, Definitions (nice neighborhood, local degree), Lemma
45.20
Convention: the dimension of the sphere is written `n + 1`, so that it is positive. -/
noncomputable def localDegree : ℤ :=
  D.exists_hasLocalDegree.choose

end LocalDegreeData

end Published3
