/-
Tests for relative fundamental classes.
-/
import Canon.TopManifold.RelativeFundamentalClass
import Canon.TopManifold.Orientation
import Canon.TopManifold.ROrientation.Sanity
import Canon.Lemmas.TopManifold.RelativeFundamentalClassSum
import Canon.Lemmas.Manifold3.DehnFillingManifold

/-!
# Tests for `TopManifold.IsRelativeFundamentalClass`

* The boundary `TopManifold.manifoldBoundary n M` is empty in dimension `0` and is
  `TopManifold.boundary n M` in positive dimension; its complement is the interior
  `TopManifold.manifoldInterior n M` (`manifoldBoundary_zero`, `manifoldBoundary_eq_boundary`,
  `manifoldInterior_eq_compl_manifoldBoundary`).
* The negative of a relative fundamental class is a relative fundamental class for the negative
  orientation, and likewise for the multiples by a scalar (`isRelativeFundamentalClass_neg`,
  `isRelativeFundamentalClass_smul`).
* In a manifold the boundary is closed, and then the comparison map
  `H_n(M ∖ ∂M | x; R) → H_n(M | x; R)` of the definition is bijective
  (`bijective_map_val_interior`, `bijective_map_val_interior_of_isClosed`), so the definition
  says that the class restricts to `μ_x` under the inverse of this bijection
  (`isRelativeFundamentalClass_iff_symm_apply`).
* A relative fundamental class restricts to a generator at every interior point
  (`IsRelativeFundamentalClass.span_map_eq_top`); it determines the orientation
  (`IsRelativeFundamentalClass.orientation_eq`), and on a regular space a class which restricts
  to generators at the interior points is a relative fundamental class for exactly one
  orientation (`existsUnique_isRelativeFundamentalClass_of_span_eq_top`).
* Without boundary, a relative fundamental class is an `R`-fundamental class of `M` at `M`
  (`IsRelativeFundamentalClass.span_restrict_eq_top_of_boundary_eq_empty`).
* The zero class is no relative fundamental class over a nontrivial ring, and with integer
  coefficients the negative of a relative fundamental class is none for the same orientation
  (`not_isRelativeFundamentalClass_zero`, `not_isRelativeFundamentalClass_neg`).
* In dimension `0`, the one-point space has an `R`-orientation with a relative fundamental
  class, a free generator of `H_0(pt; R)` (`exists_isRelativeFundamentalClass_punit`).
* The unit interval: its interior is `R`-orientable, every `R`-orientation has exactly one
  relative fundamental class, and this class is a free generator of `H_1(I, ∂I; R)`
  (`nonempty_rOrientation_interior_unitInterval`,
  `existsUnique_isRelativeFundamentalClass_unitInterval`,
  `IsRelativeFundamentalClass.bijective_smul_unitInterval`).
* The disjoint union of two intervals has a relative fundamental class, the sum of the classes
  of its components, and the class of one component alone is none
  (`exists_isRelativeFundamentalClass_sum_unitInterval`,
  `not_isRelativeFundamentalClass_map_inl`).
* The closed half-space, which is not compact, has no relative fundamental class
  (`not_isRelativeFundamentalClass_halfSpace`).
-/

namespace TopManifold

open AlgebraicTopology Set

section Boundary

variable (n : ℕ) (M : Type) [TopologicalSpace M]

/-- **Value.**  In dimension `0` the boundary is empty. -/
theorem manifoldBoundary_zero : manifoldBoundary 0 M = ∅ :=
  rfl

/-- **Value.**  In positive dimension the boundary is the set `TopManifold.boundary n M` of the
boundary points of `M`. -/
theorem manifoldBoundary_eq_boundary [NeZero n] : manifoldBoundary n M = boundary n M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rfl

/-- **Link.**  The complement of the boundary is the interior `TopManifold.manifoldInterior n M`
on which the orientations of `M` live, in every dimension. -/
theorem manifoldInterior_eq_compl_manifoldBoundary :
    manifoldInterior n M = (manifoldBoundary n M)ᶜ := by
  cases n with
  | zero =>
    ext x
    exact ⟨fun _ hx => hx, fun _ inst => absurd rfl (@NeZero.ne ℕ _ 0 inst)⟩
  | succ m =>
    ext x
    exact ⟨fun h => h, fun h _ => h⟩

end Boundary

section General

variable {R : Type} [CommRing R] {n : ℕ} {M : Type} [TopologicalSpace M]

/-- **Property.**  The multiple of a relative fundamental class by a scalar `a` is a relative
fundamental class for the orientation `x ↦ a μ_x`, when this is an orientation. -/
theorem isRelativeFundamentalClass_smul (a : R) {μ ν : ROrientation R n ↥(manifoldBoundary n M)ᶜ}
    (hν : ∀ x, (ν.toFun x).val = a • (μ.toFun x).val)
    {z : relativeHomology R (univ : Set M) (manifoldBoundary n M) (subset_univ _) n}
    (hz : IsRelativeFundamentalClass μ z) : IsRelativeFundamentalClass ν (a • z) := by
  intro x
  rw [LinearMap.map_smul, hz x, hν x, LinearMap.map_smul]

/-- **Property.**  The negative of a relative fundamental class is a relative fundamental class
for the negative orientation. -/
theorem isRelativeFundamentalClass_neg {μ ν : ROrientation R n ↥(manifoldBoundary n M)ᶜ}
    (hν : ∀ x, (ν.toFun x).val = -(μ.toFun x).val)
    {z : relativeHomology R (univ : Set M) (manifoldBoundary n M) (subset_univ _) n}
    (hz : IsRelativeFundamentalClass μ z) : IsRelativeFundamentalClass ν (-z) := by
  intro x
  rw [map_neg, hz x, hν x, map_neg]

end General

section Closed

variable {R : Type} [CommRing R] {n : ℕ} {M : Type} [TopologicalSpace M] [T1Space M]
  (hB : IsClosed (manifoldBoundary n M))

include hB

/-- **Excision.**  When the boundary is closed, the map
`H_i(M ∖ ∂M | x; R) → H_i(M | x; R)` induced by the inclusion of the interior is bijective at
every interior point `x`. -/
theorem bijective_map_val_interior_of_isClosed (R : Type) [CommRing R]
    (x : ↥(manifoldBoundary n M)ᶜ) (i : ℕ) :
    Function.Bijective (relativeHomology.map R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary n M)ᶜ, M))
      (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary n M)ᶜ)) (subset_univ ({(x : M)}ᶜ : Set M))
      (mapsTo_univ _ _) (mapsTo_val_compl_singleton x) i).hom :=
  relativeHomology.bijective_map_val_compl_singleton R hB x isClosed_singleton i

/-- **The definition in the form of the source.**  When the boundary is closed, a class `z` is a
relative fundamental class for `μ` exactly when, at every interior point `x`, the image of `z` in
`H_n(M | x; R)` corresponds to `μ_x` under the excision isomorphism
`H_n(M ∖ ∂M | x; R) ≃ H_n(M | x; R)`. -/
theorem isRelativeFundamentalClass_iff_symm_apply (μ : ROrientation R n ↥(manifoldBoundary n M)ᶜ)
    (z : relativeHomology R (univ : Set M) (manifoldBoundary n M) (subset_univ _) n) :
    IsRelativeFundamentalClass μ z ↔ ∀ x : ↥(manifoldBoundary n M)ᶜ,
      (LinearEquiv.ofBijective _
        (relativeHomology.bijective_map_val_compl_singleton R hB x isClosed_singleton n)).symm
        ((relativeHomology.map R (ContinuousMap.id M) (subset_univ (manifoldBoundary n M))
          (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) n).hom z) = (μ.toFun x).val := by
  refine forall_congr' fun x => ?_
  rw [LinearEquiv.symm_apply_eq]
  rfl

/-- **Property.**  When the boundary is closed, a relative fundamental class restricts to a
generator of `H_n(M | x; R)` at every interior point `x`. -/
theorem IsRelativeFundamentalClass.span_map_eq_top {μ : ROrientation R n ↥(manifoldBoundary n M)ᶜ}
    {z : relativeHomology R (univ : Set M) (manifoldBoundary n M) (subset_univ _) n}
    (hz : IsRelativeFundamentalClass μ z) (x : ↥(manifoldBoundary n M)ᶜ) :
    Submodule.span R {(relativeHomology.map R (ContinuousMap.id M)
      (subset_univ (manifoldBoundary n M)) (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x) n).hom z} = ⊤ := by
  rw [hz x]
  exact LinearMap.span_singleton_apply_eq_top _
    (relativeHomology.bijective_map_val_compl_singleton R hB x isClosed_singleton n).2
    (μ.toFun x).span_eq_top

/-- **Property.**  When the boundary is closed, a relative fundamental class determines the
orientation. -/
theorem IsRelativeFundamentalClass.orientation_eq {μ μ' : ROrientation R n ↥(manifoldBoundary n M)ᶜ}
    {z : relativeHomology R (univ : Set M) (manifoldBoundary n M) (subset_univ _) n}
    (hz : IsRelativeFundamentalClass μ z) (hz' : IsRelativeFundamentalClass μ' z) : μ = μ' :=
  (rOrientation_eq_iff μ μ').2 fun x =>
    (relativeHomology.bijective_map_val_compl_singleton R hB x isClosed_singleton n).1
      ((hz x).symm.trans (hz' x))

/-- **Property.**  On a regular space with closed boundary, a class of `H_n(M, ∂M; R)` which
restricts to a generator of `H_n(M | x; R)` at every interior point `x` is a relative fundamental
class for exactly one `R`-orientation of the interior. -/
theorem existsUnique_isRelativeFundamentalClass_of_span_eq_top [RegularSpace M]
    (z : relativeHomology R (univ : Set M) (manifoldBoundary n M) (subset_univ _) n)
    (hz : ∀ x : ↥(manifoldBoundary n M)ᶜ, Submodule.span R {(relativeHomology.map R
      (ContinuousMap.id M) (subset_univ (manifoldBoundary n M))
      (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x) n).hom z} = ⊤) :
    ∃! μ : ROrientation R n ↥(manifoldBoundary n M)ᶜ, IsRelativeFundamentalClass μ z := by
  obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top hB z hz
  exact ⟨μ, fun x => (hμ x).symm,
    fun μ' hμ' => IsRelativeFundamentalClass.orientation_eq hB hμ' fun x => (hμ x).symm⟩

/-- **Non-example.**  Over a nontrivial ring the zero class is no relative fundamental class of a
space with closed boundary which has an interior point in the domain of a chart. -/
theorem not_isRelativeFundamentalClass_zero [NeZero n] [Nontrivial R]
    (x₀ : ↥(manifoldBoundary n M)ᶜ) (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (hx₀ : (x₀ : M) ∈ Φ.source) (μ : ROrientation R n ↥(manifoldBoundary n M)ᶜ) :
    ¬ IsRelativeFundamentalClass μ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro h
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph ↥(manifoldBoundary (m + 1) M)ᶜ
      (EuclideanSpace ℝ (Fin (m + 1))), x₀ ∈ e.source :=
    exists_chart_compl_boundary (n := m + 1) hB x₀ ⟨Φ, hx₀⟩
  refine LocalOrientation.val_ne_zero e he (μ.toFun x₀)
    ((relativeHomology.bijective_map_val_compl_singleton R hB x₀ isClosed_singleton (m + 1)).1 ?_)
  rw [← h x₀, map_zero, map_zero]

/-- **Non-example.**  With integer coefficients, the negative of a relative fundamental class is
no relative fundamental class for the same orientation, in a space with closed boundary which has
an interior point in the domain of a chart. -/
theorem not_isRelativeFundamentalClass_neg [NeZero n] (x₀ : ↥(manifoldBoundary n M)ᶜ)
    (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (hx₀ : (x₀ : M) ∈ Φ.source)
    {μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ}
    {z : relativeHomology ℤ (univ : Set M) (manifoldBoundary n M) (subset_univ _) n}
    (hz : IsRelativeFundamentalClass μ z) : ¬ IsRelativeFundamentalClass μ (-z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro h
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph ↥(manifoldBoundary (m + 1) M)ᶜ
      (EuclideanSpace ℝ (Fin (m + 1))), x₀ ∈ e.source :=
    exists_chart_compl_boundary (n := m + 1) hB x₀ ⟨Φ, hx₀⟩
  refine LocalOrientation.neg_val_ne e he (μ.toFun x₀)
    ((relativeHomology.bijective_map_val_compl_singleton ℤ hB x₀ isClosed_singleton (m + 1)).1 ?_)
  rw [map_neg]
  exact (congrArg Neg.neg (hz x₀).symm).trans ((map_neg _ _).symm.trans (h x₀))

end Closed

section Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M]

/-- **Excision in a manifold.**  In a manifold `M` the map
`H_i(M ∖ ∂M | x; R) → H_i(M | x; R)` induced by the inclusion of the interior is bijective at
every interior point `x`: the identification of the definition is an isomorphism. -/
theorem bijective_map_val_interior [NeZero n] (hM : IsTopologicalManifold n M) (R : Type)
    [CommRing R] (x : ↥(manifoldBoundary n M)ᶜ) (i : ℕ) :
    Function.Bijective (relativeHomology.map R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary n M)ᶜ, M))
      (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary n M)ᶜ)) (subset_univ ({(x : M)}ᶜ : Set M))
      (mapsTo_univ _ _) (mapsTo_val_compl_singleton x) i).hom := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have := hM.t2Space
  exact bijective_map_val_interior_of_isClosed (n := m + 1) hM.isClosed_boundary R x i

/-- **The boundaryless case.**  In a space with closed points and empty boundary, the image in
`H_n(M | M; R)` of a relative fundamental class restricts to a generator of `H_n(M | x; R)` at
every point `x`: it is an `R`-fundamental class of `M` at `M`.  In dimension `0` the boundary is
always empty. -/
theorem IsRelativeFundamentalClass.span_restrict_eq_top_of_boundary_eq_empty {R : Type}
    [CommRing R] [T1Space M] (h : manifoldBoundary n M = ∅)
    {μ : ROrientation R n ↥(manifoldBoundary n M)ᶜ}
    {z : relativeHomology R (univ : Set M) (manifoldBoundary n M) (subset_univ _) n}
    (hz : IsRelativeFundamentalClass μ z) (x : M) :
    Submodule.span R {(homologyAlong.restrict R (subset_univ ({x} : Set M)) n).hom
      ((relativeHomology.map R (ContinuousMap.id M) (subset_univ (manifoldBoundary n M))
        (subset_univ (univᶜ : Set M)) (mapsTo_univ _ _)
        (fun y hy => ((Set.ext_iff.1 h y).1 hy).elim) n).hom z)} = ⊤ := by
  have hx : x ∈ (manifoldBoundary n M)ᶜ := fun hx => (Set.ext_iff.1 h x).1 hx
  have e := congrArg (fun φ => φ.hom z) (relativeHomology.map_id_comp_map_id R
    (subset_univ (manifoldBoundary n M)) (subset_univ (univᶜ : Set M))
    (subset_univ ({x}ᶜ : Set M))
    (mapsTo_univ _ _) (fun y hy => ((Set.ext_iff.1 h y).1 hy).elim) (mapsTo_univ _ _)
    (fun _ hy => compl_subset_compl.2 (subset_univ ({x} : Set M)) hy) (mapsTo_univ _ _)
    (mapsTo_id_compl_singleton_val ⟨x, hx⟩) n)
  have hspan := hz.span_map_eq_top (h ▸ isClosed_empty) ⟨x, hx⟩
  rw [← e] at hspan
  exact hspan

end Manifold

section Point

/-- **Example in dimension `0`.**  The one-point space is a compact manifold of dimension `0`,
without boundary points.  For every commutative ring `R` it has an `R`-orientation with a
relative fundamental class, and this class is a free generator of `H_0(pt; R)`. -/
theorem exists_isRelativeFundamentalClass_punit (R : Type) [CommRing R] :
    ∃ (μ : ROrientation R 0 ↥(manifoldBoundary 0 PUnit.{1})ᶜ)
      (z : relativeHomology R (univ : Set PUnit.{1}) (manifoldBoundary 0 PUnit.{1})
        (subset_univ _) 0),
      IsRelativeFundamentalClass μ z ∧ Function.Bijective fun r : R => r • z := by
  -- the chart onto `ℝ⁰` and a generator of the local homology at the point
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  let e₀ : PUnit.{1} ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R
    e₀.toOpenPartialHomeomorph (x := PUnit.unit) (mem_univ _) finrank_euclideanSpace_fin
  -- the restriction to the point is bijective: the complement of the point is empty
  have key : ∀ (B' : Set PUnit.{1}) (_ : (∅ : Set PUnit.{1}) = B')
      (hm : MapsTo (ContinuousMap.id PUnit.{1}) ∅ B'),
      Function.Bijective (relativeHomology.map R (ContinuousMap.id PUnit.{1}) (subset_univ ∅)
        (subset_univ B') (mapsTo_univ _ _) hm 0).hom := by
    rintro _ rfl hm
    rw [relativeHomology.map_id]
    exact Function.bijective_id
  have hρ : ∀ x : ↥(manifoldBoundary 0 PUnit.{1})ᶜ,
      Function.Bijective (relativeHomology.map R (ContinuousMap.id PUnit.{1})
        (subset_univ (manifoldBoundary 0 PUnit.{1}))
        (subset_univ ({(x : PUnit.{1})}ᶜ : Set PUnit.{1})) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val x) 0).hom := fun x =>
    key ({(x : PUnit.{1})}ᶜ)
      (eq_empty_iff_forall_notMem.2 fun y (hy : y ∈ ({(x : PUnit.{1})}ᶜ : Set PUnit.{1})) =>
        hy (Subsingleton.elim _ _)).symm _
  let x₀ : ↥(manifoldBoundary 0 PUnit.{1})ᶜ := ⟨PUnit.unit, fun h => h⟩
  obtain ⟨z, hz⟩ := (hρ x₀).2 μ₀
  have hspan : ∀ x : ↥(manifoldBoundary 0 PUnit.{1})ᶜ,
      Submodule.span R {(relativeHomology.map R (ContinuousMap.id PUnit.{1})
        (subset_univ (manifoldBoundary 0 PUnit.{1}))
        (subset_univ ({(x : PUnit.{1})}ᶜ : Set PUnit.{1})) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val x) 0).hom z} = ⊤ := by
    intro x
    obtain rfl : x = x₀ := Subsingleton.elim _ _
    rw [hz]
    exact (span_singleton_eq_top_iff_bijective_smul hμ₀ μ₀).2 hμ₀
  obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top
    (B := manifoldBoundary 0 PUnit.{1}) isClosed_empty z hspan
  refine ⟨μ, z, fun x => (hμ x).symm, ?_, ?_⟩
  · intro r s hrs
    refine hμ₀.1 ?_
    have h := congrArg (relativeHomology.map R (ContinuousMap.id PUnit.{1})
      (subset_univ (manifoldBoundary 0 PUnit.{1}))
      (subset_univ ({(x₀ : PUnit.{1})}ᶜ : Set PUnit.{1})) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x₀) 0).hom hrs
    rw [LinearMap.map_smul, LinearMap.map_smul, hz] at h
    exact h
  · intro w
    obtain ⟨r, hr⟩ := hμ₀.2 ((relativeHomology.map R (ContinuousMap.id PUnit.{1})
      (subset_univ (manifoldBoundary 0 PUnit.{1}))
      (subset_univ ({(x₀ : PUnit.{1})}ᶜ : Set PUnit.{1})) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x₀) 0).hom w)
    refine ⟨r, (hρ x₀).1 ?_⟩
    rw [← hr, LinearMap.map_smul, hz]

end Point

section Interval

variable {R : Type} [CommRing R]

/-- **Example.**  The interior of the unit interval is `R`-orientable, for every commutative ring
`R`. -/
theorem nonempty_rOrientation_interior_unitInterval (R : Type) [CommRing R] :
    Nonempty (ROrientation R 1 ↥(manifoldBoundary 1 unitInterval)ᶜ) := by
  obtain ⟨z₀, hz₀⟩ := relativeHomology.exists_bijective_smul_unitInterval R boundary_unitInterval
  obtain ⟨μ, -⟩ := exists_rOrientation_unitInterval_of_span_eq_top R z₀
    ((span_singleton_eq_top_iff_bijective_smul hz₀ z₀).2 hz₀)
  exact ⟨μ⟩

/-- **Example.**  The unit interval is a compact manifold of dimension one with boundary, and
for every `R`-orientation of its interior it has exactly one relative fundamental class. -/
theorem existsUnique_isRelativeFundamentalClass_unitInterval
    (μ : ROrientation R 1 ↥(manifoldBoundary 1 unitInterval)ᶜ) :
    ∃! z : relativeHomology R (univ : Set unitInterval) (manifoldBoundary 1 unitInterval)
      (subset_univ _) 1, IsRelativeFundamentalClass μ z := by
  obtain ⟨z, -, hz⟩ := exists_class_unitInterval R μ
  exact ⟨z, hz, fun z' hz' =>
    (bijective_map_id_unitInterval R ⟨_, half_mem_compl_boundary_unitInterval⟩ 1).1
      ((hz' _).trans (hz _).symm)⟩

/-- **Value.**  A relative fundamental class of the unit interval is a free generator of
`H_1(I, ∂I; R)`, a free module of rank one. -/
theorem IsRelativeFundamentalClass.bijective_smul_unitInterval
    {μ : ROrientation R 1 ↥(manifoldBoundary 1 unitInterval)ᶜ}
    {z : relativeHomology R (univ : Set unitInterval) (manifoldBoundary 1 unitInterval)
      (subset_univ _) 1} (hz : IsRelativeFundamentalClass μ z) :
    Function.Bijective fun r : R => r • z := by
  obtain ⟨z₀, hz₀⟩ := relativeHomology.exists_bijective_smul_unitInterval R boundary_unitInterval
  obtain ⟨z', hspan, hz'⟩ := exists_class_unitInterval R μ
  have hzz' : z = z' :=
    (bijective_map_id_unitInterval R ⟨_, half_mem_compl_boundary_unitInterval⟩ 1).1
      ((hz _).trans (hz' _).symm)
  rw [hzz']
  exact (span_singleton_eq_top_iff_bijective_smul hz₀ z').1 hspan

/-- **Example with boundary.**  For every commutative ring `R`, the interior of the unit interval
has an `R`-orientation with a relative fundamental class, and this class is a free generator of
`H_1(I, ∂I; R)`: the class is taken modulo the two end points. -/
theorem exists_isRelativeFundamentalClass_unitInterval (R : Type) [CommRing R] :
    ∃ (μ : ROrientation R 1 ↥(manifoldBoundary 1 unitInterval)ᶜ)
      (z : relativeHomology R (univ : Set unitInterval) (manifoldBoundary 1 unitInterval)
        (subset_univ _) 1),
      IsRelativeFundamentalClass μ z ∧ Function.Bijective fun r : R => r • z := by
  obtain ⟨μ⟩ := nonempty_rOrientation_interior_unitInterval R
  obtain ⟨z, hz, -⟩ := existsUnique_isRelativeFundamentalClass_unitInterval μ
  exact ⟨μ, z, hz, hz.bijective_smul_unitInterval⟩

end Interval

section TwoIntervals

variable {R : Type} [CommRing R]

/-- **Example.**  The disjoint union of two intervals, a compact manifold with two components,
has an `R`-orientation with a relative fundamental class: the sum of the images of a generator
of `H_1(I, ∂I; R)` under the inclusions of the two intervals. -/
theorem exists_isRelativeFundamentalClass_sum_unitInterval (R : Type) [CommRing R] :
    ∃ (μ : ROrientation R 1 ↥(manifoldBoundary 1 (unitInterval ⊕ unitInterval))ᶜ)
      (w : relativeHomology R (univ : Set unitInterval) (manifoldBoundary 1 unitInterval)
        (subset_univ _) 1),
      IsRelativeFundamentalClass μ
        ((relativeHomology.map R
          (⟨Sum.inl, continuous_inl⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
          (subset_univ (manifoldBoundary 1 unitInterval))
          (subset_univ (manifoldBoundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
          mapsTo_inl_boundary_unitInterval 1).hom w +
        (relativeHomology.map R
          (⟨Sum.inr, continuous_inr⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
          (subset_univ (manifoldBoundary 1 unitInterval))
          (subset_univ (manifoldBoundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
          mapsTo_inr_boundary_unitInterval 1).hom w) := by
  obtain ⟨μ, w, -, h, -⟩ := exists_rOrientation_sum_unitInterval R
  exact ⟨μ, w, h⟩

/-- **Non-example: a class of one component.**  In the disjoint union of two intervals, over a
nontrivial ring, the image of a class of the first interval is no relative fundamental class,
for any orientation: it restricts to zero at the interior points of the second interval, so the
condition must hold at every interior point. -/
theorem not_isRelativeFundamentalClass_map_inl [Nontrivial R]
    (μ : ROrientation R 1 ↥(manifoldBoundary 1 (unitInterval ⊕ unitInterval))ᶜ)
    (w : relativeHomology R (univ : Set unitInterval) (manifoldBoundary 1 unitInterval)
      (subset_univ _) 1) :
    ¬ IsRelativeFundamentalClass μ
      ((relativeHomology.map R
        (⟨Sum.inl, continuous_inl⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
        (subset_univ (manifoldBoundary 1 unitInterval))
        (subset_univ (manifoldBoundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
        mapsTo_inl_boundary_unitInterval 1).hom w) := by
  intro h
  obtain ⟨e, he⟩ := exists_chart_compl_boundary isClosed_boundary_sum_unitInterval
    ⟨_, inr_half_mem_compl_boundary_sum_unitInterval⟩
    (exists_halfSpace_chart_sum_unitInterval _)
  refine LocalOrientation.val_ne_zero e he
    (μ.toFun ⟨_, inr_half_mem_compl_boundary_sum_unitInterval⟩)
    ((relativeHomology.bijective_map_val_compl_singleton R isClosed_boundary_sum_unitInterval
      ⟨_, inr_half_mem_compl_boundary_sum_unitInterval⟩ isClosed_singleton 1).1 ?_)
  rw [map_zero]
  exact (h ⟨_, inr_half_mem_compl_boundary_sum_unitInterval⟩).symm.trans
    (map_id_map_inl_unitInterval_eq_zero R ⟨_, inr_half_mem_compl_boundary_sum_unitInterval⟩
      ⟨_, rfl⟩ w)

end TwoIntervals

section HalfSpace

/-- **Non-example: compactness.**  The closed half-space `Hⁿ` is a manifold with boundary which
is not compact, and over a nontrivial ring it has no relative fundamental class, for any
orientation: the module `H_n(Hⁿ, ∂Hⁿ; R)` vanishes. -/
theorem not_isRelativeFundamentalClass_halfSpace {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}
    [NeZero n] (μ : ROrientation R n ↥(manifoldBoundary n (EuclideanHalfSpace n))ᶜ)
    (z : relativeHomology R (univ : Set (EuclideanHalfSpace n))
      (manifoldBoundary n (EuclideanHalfSpace n)) (subset_univ _) n) :
    ¬ IsRelativeFundamentalClass μ z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have : T2Space (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  have hsub := ModuleCat.isZero_iff_subsingleton.1
    (isZero_relativeHomology_halfSpace_boundary R (n := m + 1) (m + 1))
  have hz : z = 0 := @Subsingleton.elim _ hsub z 0
  rw [hz]
  exact not_isRelativeFundamentalClass_zero (n := m + 1) isClosed_boundary_halfSpace
    ⟨_, single_mem_compl_boundary_halfSpace⟩ (OpenPartialHomeomorph.refl _) (mem_univ _) μ

end HalfSpace

end TopManifold
