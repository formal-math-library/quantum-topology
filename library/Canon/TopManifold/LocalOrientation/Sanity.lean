/-
Tests for local orientations.
-/
import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.NormalizedRelative
import Canon.TopManifold.LocalOrientation

/-!
# Tests for `TopManifold.LocalOrientation`

At a point `x` of a space with closed points which lies in the domain of a chart with values in
`ℝⁿ`:

* a local orientation exists, and the local homology module is free of rank one on each local
  orientation (`nonempty_localOrientation_of_mem_source`, `exists_linearEquiv_localOrientation`);
* the local orientations are the multiples of one of them by the units of the ring
  (`exists_units_equiv_localOrientation`); with integer coefficients there are exactly two, a
  generator and its negative (`natCard_localOrientation_int`, `localOrientation_int_eq_or_eq_neg`,
  `neg_localOrientation_int_ne`), and they are the generators of the infinite cyclic group
  (`localOrientation_int_iff`);
* the zero class and the double of a generator are no local orientations
  (`localOrientation_ne_zero`, `not_span_two_smul_localOrientation`);
* the local orientations are those of `TopCat.LocalOrientation`, which is made of normalized
  singular chains (`exists_equiv_topCat_localOrientation`).

Outside the domain of the definition the module vanishes and the only generator is the zero
class: in the wrong dimension (`localOrientation_eq_zero_of_ne`) and at a boundary point of the
closed half space (`localOrientation_eq_zero_of_boundary`).
-/

namespace TopManifold

open AlgebraicTopology Set

section Chart

variable {R : Type} [CommRing R] {n : ℕ} {M : Type} [TopologicalSpace M] [T1Space M]
  (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {x : M}

include e

/-- At a point of a chart domain, the local homology module has a free generator. -/
theorem exists_bijective_smul_of_mem_source (R : Type) [CommRing R] (hx : x ∈ e.source) :
    ∃ μ : homologyAlong R ({x} : Set M) n, Function.Bijective fun r : R => r • μ :=
  homologyAlong.exists_bijective_smul_singleton_of_mem_source R e hx finrank_euclideanSpace_fin

/-- **Example.**  Every point of a chart domain has a local orientation, over every ring. -/
theorem nonempty_localOrientation_of_mem_source (R : Type) [CommRing R] (hx : x ∈ e.source) :
    Nonempty (LocalOrientation R n M x) := by
  obtain ⟨μ, hμ⟩ := exists_bijective_smul_of_mem_source e R hx
  exact ⟨⟨μ, (span_singleton_eq_top_iff_bijective_smul hμ μ).2 hμ⟩⟩

/-- At a point of a chart domain every class is a unique multiple of a local orientation. -/
theorem bijective_smul_localOrientation (hx : x ∈ e.source) (μ : LocalOrientation R n M x) :
    Function.Bijective fun r : R => r • μ.val := by
  obtain ⟨μ₀, hμ₀⟩ := exists_bijective_smul_of_mem_source e R hx
  exact (span_singleton_eq_top_iff_bijective_smul hμ₀ μ.val).1 μ.span_eq_top

/-- **Property.**  At a point of a chart domain the local homology module is free of rank one on
each local orientation: there is a linear isomorphism from the ring which sends `1` to it. -/
theorem exists_linearEquiv_localOrientation (hx : x ∈ e.source)
    (μ : LocalOrientation R n M x) :
    ∃ φ : R ≃ₗ[R] homologyAlong R ({x} : Set M) n, φ 1 = μ.val := by
  have hμ : Function.Bijective (LinearMap.toSpanSingleton R _ μ.val) :=
    bijective_smul_localOrientation e hx μ
  exact ⟨LinearEquiv.ofBijective _ hμ, one_smul R μ.val⟩

/-- **Property.**  At a point of a chart domain the local orientations are the multiples of one
of them by the units of the ring. -/
theorem exists_units_equiv_localOrientation (hx : x ∈ e.source)
    (μ : LocalOrientation R n M x) :
    ∃ φ : Rˣ ≃ LocalOrientation R n M x, ∀ u : Rˣ, (φ u).val = (u : R) • μ.val := by
  have hμ := bijective_smul_localOrientation e hx μ
  have hinj : ∀ ν ν' : LocalOrientation R n M x, ν.val = ν'.val → ν = ν' := by
    rintro ⟨ν, hν⟩ ⟨ν', hν'⟩ h
    cases h
    rfl
  refine ⟨Equiv.ofBijective (fun u : Rˣ => ⟨(u : R) • μ.val,
    (span_singleton_eq_top_iff_exists_units_smul hμ _).2 ⟨u, rfl⟩⟩) ⟨?_, ?_⟩, fun u => rfl⟩
  · intro u v huv
    exact Units.ext (hμ.1 (congrArg LocalOrientation.val huv))
  · intro ν
    obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul hμ ν.val).1 ν.span_eq_top
    exact ⟨u, hinj _ _ hu.symm⟩

/-- **Non-example.**  Over a nontrivial ring the zero class is not a local orientation at a point
of a chart domain. -/
theorem localOrientation_ne_zero [Nontrivial R] (hx : x ∈ e.source)
    (μ : LocalOrientation R n M x) : μ.val ≠ 0 := by
  intro h0
  refine zero_ne_one ((bijective_smul_localOrientation e hx μ).1 ?_)
  simp only [h0, smul_zero]

/-- **Value.**  With integer coefficients, a local orientation at a point of a chart domain and
its negative are the only two. -/
theorem localOrientation_int_eq_or_eq_neg (hx : x ∈ e.source)
    (μ ν : LocalOrientation ℤ n M x) : ν.val = μ.val ∨ ν.val = -μ.val := by
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul
    (bijective_smul_localOrientation e hx μ) ν.val).1 ν.span_eq_top
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl (hu.trans ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)))
  · exact Or.inr (hu.trans ((int_smul_eq_zsmul _ _ _).trans (neg_one_zsmul _)))

/-- With integer coefficients, the negative of a local orientation at a point of a chart domain
is a different class. -/
theorem neg_localOrientation_int_ne (hx : x ∈ e.source) (μ : LocalOrientation ℤ n M x) :
    -μ.val ≠ μ.val := by
  intro h
  have h2 : (-1 : ℤ) = 1 := (bijective_smul_localOrientation e hx μ).1
    (((int_smul_eq_zsmul _ _ _).trans (neg_one_zsmul _)).trans
      (h.trans ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)).symm))
  omega

/-- **Value.**  With integer coefficients there are exactly two local orientations at a point of
a chart domain. -/
theorem natCard_localOrientation_int (hx : x ∈ e.source) :
    Nat.card (LocalOrientation ℤ n M x) = 2 := by
  obtain ⟨μ⟩ := nonempty_localOrientation_of_mem_source e ℤ hx
  obtain ⟨φ, -⟩ := exists_units_equiv_localOrientation e hx μ
  rw [← Nat.card_congr φ, Nat.card_eq_fintype_card]
  rfl

/-- **Non-example.**  With integer coefficients the double of a local orientation at a point of
a chart domain is not a local orientation: it generates a proper subgroup. -/
theorem not_span_two_smul_localOrientation (hx : x ∈ e.source)
    (μ : LocalOrientation ℤ n M x) (ν : LocalOrientation ℤ n M x) :
    ν.val ≠ μ.val + μ.val := by
  intro h
  have hμ := bijective_smul_localOrientation e hx μ
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul hμ ν.val).1 ν.span_eq_top
  have h2 : (2 : ℤ) = u := hμ.1 (by
    simp only [two_smul]
    rw [← h, hu])
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp at h2
  · simp at h2

/-- **Agreement.**  At a point of a chart domain the local orientations are the free generators of
the local homology module `TopCat.LocalOrientation`, made of normalized singular chains. -/
theorem exists_equiv_topCat_localOrientation (hx : x ∈ e.source) :
    ∃ φ : LocalOrientation R n M x ≃ TopCat.LocalOrientation R (TopCat.of M) n x,
      ∀ μ, (TopCat.relativeSingularHomologyPairIso R (TopCat.of M) ({x} : Set M)ᶜ n).hom.hom
        (φ μ).1 = μ.val := by
  let i := (TopCat.relativeSingularHomologyPairIso R (TopCat.of M) ({x} : Set M)ᶜ n).toLinearEquiv
  obtain ⟨μ₀, hμ₀⟩ := exists_bijective_smul_of_mem_source e R hx
  have hi (g : homologyAlong R ({x} : Set M) n) :
      Submodule.span R {g} = ⊤ ↔ Function.Bijective (LinearMap.toSpanSingleton R _ (i.symm g)) := by
    rw [span_singleton_eq_top_iff_bijective_smul hμ₀ g, ← i.symm.bijective.of_comp_iff']
    exact iff_of_eq (congrArg _ (funext fun r => map_smul i.symm r g))
  exact ⟨{  toFun := fun μ => ⟨i.symm μ.val, (hi _).1 μ.span_eq_top⟩
            invFun := fun g => ⟨i g.1, (hi _).2 (by rw [i.symm_apply_apply]; exact g.2)⟩
            left_inv := fun ⟨_, _⟩ => by simp
            right_inv := fun g => Subtype.ext (i.symm_apply_apply g.1) },
    fun μ => i.apply_symm_apply μ.val⟩

end Chart

/-- With integer coefficients a class is a local orientation exactly when it generates the
group `H_n(M, M ∖ {x})`, as in the integral definition. -/
theorem localOrientation_int_iff {n : ℕ} {M : Type} [TopologicalSpace M] {x : M}
    (μ : homologyAlong ℤ ({x} : Set M) n) :
    (∃ ν : LocalOrientation ℤ n M x, ν.val = μ) ↔ AddSubgroup.zmultiples μ = ⊤ := by
  constructor
  · rintro ⟨ν, rfl⟩
    rw [eq_top_iff]
    intro α _
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1
      (ν.span_eq_top ▸ Submodule.mem_top : α ∈ _)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, (int_smul_eq_zsmul _ _ _).symm.trans hk⟩
  · intro h
    refine ⟨⟨μ, ?_⟩, rfl⟩
    rw [eq_top_iff]
    intro α _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top α)
    exact Submodule.mem_span_singleton.2 ⟨k, (int_smul_eq_zsmul _ _ _).trans hk⟩

/-- **Outside the domain: the wrong dimension.**  In degrees other than the dimension the local
homology of `ℝᵐ` vanishes, so the only generator is the zero class. -/
theorem localOrientation_eq_zero_of_ne {R : Type} [CommRing R] {n m : ℕ} (hnm : n ≠ m)
    (a : EuclideanSpace ℝ (Fin m)) (μ : LocalOrientation R n (EuclideanSpace ℝ (Fin m)) a) :
    μ.val = 0 := by
  have := ModuleCat.isZero_iff_subsingleton.1
    (homologyAlong.isZero_singleton_of_ne_finrank R a
      (by rw [finrank_euclideanSpace_fin]; exact hnm))
  exact Subsingleton.elim _ _

/-- **Outside the domain: a boundary point.**  At a point of the bounding hyperplane of the
closed half space the local homology vanishes, so the only generator is the zero class. -/
theorem localOrientation_eq_zero_of_boundary {R : Type} [CommRing R] {n : ℕ} [NeZero n]
    (x : EuclideanHalfSpace n) (hx : x.1 0 = 0)
    (μ : LocalOrientation R n (EuclideanHalfSpace n) x) : μ.val = 0 := by
  have : T2Space (EuclideanHalfSpace n) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have h := relativeHomology.isZero_compl_singleton_of_boundary R
    (U := (univ : Set (EuclideanHalfSpace n))) isOpen_univ (fun y => y.1)
    (Homeomorph.Set.univ (EuclideanHalfSpace n)).isOpenEmbedding ⟨x, mem_univ x⟩ hx n
  have := ModuleCat.isZero_iff_subsingleton.1 h
  exact Subsingleton.elim _ _

end TopManifold
