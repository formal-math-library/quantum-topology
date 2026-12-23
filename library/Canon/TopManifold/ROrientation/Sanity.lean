/-
Tests for `R`-orientations.
-/
import Canon.TopManifold.ROrientation
import Canon.TopManifold.LocalOrientation.Sanity
import Canon.Lemmas.SingularHomology.ConsistentFamily

/-!
# Tests for `TopManifold.ROrientation`

* Two `R`-orientations are equal exactly when they agree at every point
  (`rOrientation_eq_iff`), and the `R`-orientations are the locally consistent families of
  generators: the fundamental class condition of the definition follows from the rest
  (`exists_rOrientation_of_isLocallyConsistent`, `isLocallyConsistent_val`).
* Multiplying by a unit, for instance by `-1`, gives an `R`-orientation
  (`exists_rOrientation_units_smul`, `exists_rOrientation_neg`).
* On a connected Hausdorff space with charts in `ℝⁿ`, two `R`-orientations which agree at one
  point are equal (`rOrientation_eq_of_val_eq`).
* Euclidean space `ℝⁿ` has exactly one `R`-orientation through each generator at each point
  (`existsUnique_rOrientation_euclideanSpace`); it has exactly two orientations
  (`natCard_rOrientation_int_euclideanSpace`), an orientation and its negative being different
  (`rOrientation_neg_ne`).
* A family of generators which is not locally consistent is no orientation: changing the sign of
  an orientation at a single point of a connected manifold with at least two points
  (`not_exists_rOrientation_flip`).
* Outside the domain: in a degree other than the dimension the modules vanish and the zero family
  is the only `R`-orientation (`rOrientation_val_eq_zero_of_ne`, `nonempty_rOrientation_of_ne`).
-/

namespace TopManifold

open AlgebraicTopology Set

section General

variable {R : Type} [CommRing R] {n : ℕ} {M : Type} [TopologicalSpace M]

/-- A local orientation is determined by its class. -/
theorem localOrientation_eq_of_val_eq {x : M} {a b : LocalOrientation R n M x}
    (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- **Property.**  Two `R`-orientations are equal exactly when they agree at every point. -/
theorem rOrientation_eq_iff (μ ν : ROrientation R n M) :
    μ = ν ↔ ∀ x, (μ.toFun x).val = (ν.toFun x).val := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    rcases μ with ⟨f, hf⟩
    rcases ν with ⟨g, hg⟩
    have hfg : f = g := funext fun x => localOrientation_eq_of_val_eq (h x)
    subst hfg
    rfl

/-- The classes of an `R`-orientation form a locally consistent family. -/
theorem isLocallyConsistent_val (μ : ROrientation R n M) :
    IsLocallyConsistent R n fun x => (μ.toFun x).val := by
  intro x
  obtain ⟨U, hU, hxU, z, -, hz⟩ := μ.locally_consistent x
  exact ⟨U, hU, hxU, z, hz⟩

/-- **Property.**  A locally consistent family of generators is an `R`-orientation: the classes
along the neighbourhoods are `R`-fundamental classes because they restrict to the generators. -/
theorem exists_rOrientation_of_isLocallyConsistent
    (μ : ∀ x : M, homologyAlong R ({x} : Set M) n) (hgen : ∀ x, Submodule.span R {μ x} = ⊤)
    (hμ : IsLocallyConsistent R n μ) :
    ∃ o : ROrientation R n M, ∀ x, (o.toFun x).val = μ x := by
  refine ⟨⟨fun x => ⟨μ x, hgen x⟩, fun x => ?_⟩, fun x => rfl⟩
  obtain ⟨U, hU, hxU, z, hz⟩ := hμ x
  refine ⟨U, hU, hxU, z, fun y hy => ?_, hz⟩
  rw [hz y hy]
  exact hgen y

/-- **Property.**  The multiple of an `R`-orientation by a unit of the ring is an
`R`-orientation. -/
theorem exists_rOrientation_units_smul (μ : ROrientation R n M) (u : Rˣ) :
    ∃ ν : ROrientation R n M, ∀ x, (ν.toFun x).val = (u : R) • (μ.toFun x).val := by
  refine exists_rOrientation_of_isLocallyConsistent _ (fun x => ?_)
    ((isLocallyConsistent_val μ).smul (u : R))
  rw [eq_top_iff, ← (μ.toFun x).span_eq_top, Submodule.span_singleton_le_iff_mem]
  refine Submodule.mem_span_singleton.2 ⟨((u⁻¹ : Rˣ) : R), ?_⟩
  rw [smul_smul, Units.inv_mul, one_smul]

/-- **Property.**  The negative of an `R`-orientation is an `R`-orientation. -/
theorem exists_rOrientation_neg (μ : ROrientation R n M) :
    ∃ ν : ROrientation R n M, ∀ x, (ν.toFun x).val = -(μ.toFun x).val := by
  obtain ⟨ν, hν⟩ := exists_rOrientation_units_smul μ (-1)
  refine ⟨ν, fun x => ?_⟩
  rw [hν x, Units.val_neg, Units.val_one, neg_smul, one_smul]

end General

section Chart

variable {R : Type} [CommRing R] {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]

/-- **Property.**  On a connected Hausdorff space in which every point has a chart in `ℝⁿ`, two
`R`-orientations which agree at one point are equal. -/
theorem rOrientation_eq_of_val_eq [PreconnectedSpace M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (μ ν : ROrientation R n M) {x₀ : M} (h : (μ.toFun x₀).val = (ν.toFun x₀).val) : μ = ν :=
  (rOrientation_eq_iff μ ν).2 fun x =>
    (isLocallyConsistent_val μ).eq_of_eq hchart (isLocallyConsistent_val ν) h x

/-- **Property.**  With integer coefficients, an orientation of a nonempty space with charts in
`ℝⁿ` differs from its negative. -/
theorem rOrientation_neg_ne
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (μ ν : ROrientation ℤ n M) (x₀ : M) (h : (ν.toFun x₀).val = -(μ.toFun x₀).val) : ν ≠ μ := by
  rintro rfl
  obtain ⟨e, he⟩ := hchart x₀
  exact neg_localOrientation_int_ne e he (ν.toFun x₀) h.symm

/-- **Non-example.**  On a connected Hausdorff space with charts in `ℝⁿ` and two distinct points,
the family obtained from an orientation by changing the sign at one point only is a family of
generators, but not an orientation: it is not locally consistent. -/
theorem not_exists_rOrientation_flip [PreconnectedSpace M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (μ : ROrientation ℤ n M) {x₀ x₁ : M} (h01 : x₁ ≠ x₀) :
    ¬ ∃ ν : ROrientation ℤ n M, (ν.toFun x₀).val = -(μ.toFun x₀).val ∧
      ∀ y, y ≠ x₀ → (ν.toFun y).val = (μ.toFun y).val := by
  rintro ⟨ν, h0, h1⟩
  exact rOrientation_neg_ne hchart μ ν x₀ h0 (rOrientation_eq_of_val_eq hchart ν μ (h1 x₁ h01))

end Chart

section Euclidean

/-- **Example.**  Euclidean space `ℝⁿ` has, for each generator of its local homology at a point,
exactly one `R`-orientation with this value at the point. -/
theorem existsUnique_rOrientation_euclideanSpace (R : Type) [CommRing R] (n : ℕ)
    (a : EuclideanSpace ℝ (Fin n)) (μ₀ : LocalOrientation R n (EuclideanSpace ℝ (Fin n)) a) :
    ∃! o : ROrientation R n (EuclideanSpace ℝ (Fin n)), (o.toFun a).val = μ₀.val := by
  have hchart : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        x ∈ e.source := fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩
  have h₀ := bijective_smul_localOrientation
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (mem_univ a) μ₀
  obtain ⟨μ, hμa, hμ, hb⟩ := homologyAlong.exists_isLocallyConsistent_of_singleton R a n μ₀.val
  obtain ⟨o, ho⟩ := exists_rOrientation_of_isLocallyConsistent μ
    (fun x => (span_singleton_eq_top_iff_bijective_smul (hb h₀ x) (μ x)).2 (hb h₀ x)) hμ
  refine ⟨o, (ho a).trans hμa, fun o' ho' => ?_⟩
  exact rOrientation_eq_of_val_eq hchart o' o (ho'.trans ((ho a).trans hμa).symm)

/-- **Example.**  Euclidean space `ℝⁿ` is `R`-orientable for every commutative ring `R`. -/
theorem nonempty_rOrientation_euclideanSpace (R : Type) [CommRing R] (n : ℕ) :
    Nonempty (ROrientation R n (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨μ₀⟩ := nonempty_localOrientation_of_mem_source
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) R (mem_univ 0)
  exact ⟨(existsUnique_rOrientation_euclideanSpace R n 0 μ₀).exists.choose⟩

/-- **Value.**  Euclidean space `ℝⁿ` has exactly two orientations. -/
theorem natCard_rOrientation_int_euclideanSpace (n : ℕ) :
    Nat.card (ROrientation ℤ n (EuclideanSpace ℝ (Fin n))) = 2 := by
  rw [← natCard_localOrientation_int (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))
    (mem_univ (0 : EuclideanSpace ℝ (Fin n)))]
  refine Nat.card_congr (Equiv.ofBijective (fun o => o.toFun 0) ⟨fun o o' h => ?_, fun μ₀ => ?_⟩)
  · exact rOrientation_eq_of_val_eq (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) o o'
      (congrArg LocalOrientation.val h)
  · obtain ⟨o, ho, -⟩ := existsUnique_rOrientation_euclideanSpace ℤ n 0 μ₀
    exact ⟨o, localOrientation_eq_of_val_eq ho⟩

/-- **Outside the domain: the wrong dimension.**  In a degree `m` other than the dimension the
local homology of `ℝⁿ` vanishes, and every `R`-orientation is the zero family. -/
theorem rOrientation_val_eq_zero_of_ne {R : Type} [CommRing R] {m n : ℕ} (hmn : m ≠ n)
    (o : ROrientation R m (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    (o.toFun x).val = 0 :=
  localOrientation_eq_zero_of_ne hmn x (o.toFun x)

/-- **Outside the domain: the wrong dimension.**  In a degree `m` other than the dimension the
zero family is an `R`-orientation of `ℝⁿ`. -/
theorem nonempty_rOrientation_of_ne (R : Type) [CommRing R] {m n : ℕ} (hmn : m ≠ n) :
    Nonempty (ROrientation R m (EuclideanSpace ℝ (Fin n))) := by
  have hz : ∀ x : EuclideanSpace ℝ (Fin n),
      Subsingleton (homologyAlong R ({x} : Set (EuclideanSpace ℝ (Fin n))) m) := fun x =>
    ModuleCat.isZero_iff_subsingleton.1 (homologyAlong.isZero_singleton_of_ne_finrank R x
      (by rw [finrank_euclideanSpace_fin]; exact hmn))
  obtain ⟨o, -⟩ := exists_rOrientation_of_isLocallyConsistent (R := R) (n := m)
    (M := EuclideanSpace ℝ (Fin n)) (fun _ => 0)
    (fun x => by
      have := hz x
      exact Subsingleton.elim _ _)
    (fun x => ⟨univ, isOpen_univ, mem_univ x, 0, fun y hy => map_zero _⟩)
  exact ⟨o⟩

end Euclidean

end TopManifold
