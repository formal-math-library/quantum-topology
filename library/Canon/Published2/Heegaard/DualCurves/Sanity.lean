/-
Tests for geometrically dual systems of curves.
-/
import Canon.Lemmas.Links2.Heegaard.CircleEmbeddings
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Published2.Heegaard.DualCurves

/-!
# Tests for `Published2.Heegaard.IsGeometricallyDual`

* Examples: the meridian and the longitude of the torus, and two pairs of circles on the torus.
* Non-examples: a meridian run twice, two curves that meet twice, two circles of the plane that
  touch, and two pairs of parallel circles.
* Properties: the order of the systems and the numbering do not matter.
* Link: the algebraic intersection numbers of two dual systems are `1` or `-1` on the diagonal and
  `0` off it.
-/

namespace Published2.Heegaard.DualCurvesSanity

open scoped Manifold ContDiff
open Set Function Module

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ι : Type*} {α β : ι → Circle → S}

/-- Property. The order of the two systems does not matter. -/
theorem isGeometricallyDual_comm : IsGeometricallyDual J α β ↔ IsGeometricallyDual J β α := by
  have key : ∀ {α β : ι → Circle → S}, IsGeometricallyDual J α β → IsGeometricallyDual J β α :=
    fun h => ⟨h.2, h.1, fun i j hij => (h.3 j i hij.symm).symm,
      fun i => by simpa only [inter_comm] using h.4 i, fun i => (h.5 i).symm⟩
  exact ⟨key, key⟩

/-- Property. A renumbering of both systems keeps them dual. -/
theorem isGeometricallyDual_comp {κ : Type*} {σ : κ → ι} (hσ : Injective σ)
    (h : IsGeometricallyDual J α β) : IsGeometricallyDual J (α ∘ σ) (β ∘ σ) :=
  ⟨fun _ => h.1 _, fun _ => h.2 _, fun _ _ hij => h.3 _ _ (hσ.ne hij), fun _ => h.4 _,
    fun _ => h.5 _⟩

/-- Link. On an oriented surface the algebraic intersection number of `α i` and `β i` is `1` or
`-1`, and that of `α i` and `β j` is `0` for `i ≠ j`. -/
theorem abs_intersectionNumber [FiniteDimensional ℝ E] [IsManifold J 1 S] [DecidableEq ι]
    (hE : finrank ℝ E = 2) (o : Manifold.Orientation J S) (h : IsGeometricallyDual J α β)
    (i j : ι) :
    |Manifold.intersectionNumber Surface.circleOrientation Surface.circleOrientation o
      (α i) (β j)| = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    obtain ⟨p, ⟨⟨a, rfl⟩, b, hb⟩, hp⟩ := h.existsUnique_mem i
    rw [Manifold.intersectionNumber_eq_single _ _ o a b fun a' b' hab =>
      ⟨(h.1 i).isEmbedding.injective (hp _ ⟨mem_range_self a', b', hab.symm⟩),
        (h.2 i).isEmbedding.injective ((hp _ ⟨⟨a', hab⟩, mem_range_self b'⟩).trans hb.symm)⟩]
    rcases (h.transverse i).intersectionSign_eq_one_or Surface.circleOrientation
      Surface.circleOrientation o (by simp [hE]) hb.symm with h1 | h1 <;> simp [h1]
  · rw [Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _ fun a b hab =>
      Set.disjoint_left.1 (h.disjoint i j hij) (mem_range_self a) ⟨b, hab.symm⟩, abs_zero]

end General

/-- Example. The meridian and the longitude of the torus are dual. -/
theorem isGeometricallyDual_torus :
    IsGeometricallyDual ((𝓡 1).prod (𝓡 1)) (fun (_ : Fin 1) (z : Circle) => (z, (1 : Circle)))
      (fun _ z => ((1 : Circle), z)) where
  isSmoothEmbedding_left _ := Torus.isSmoothEmbedding_prodMk_one
  isSmoothEmbedding_right _ := isSmoothEmbedding_longitude 1
  disjoint i j h := absurd (Subsingleton.elim i j) h
  existsUnique_mem _ := ⟨(1, 1), by simp, by
    rintro ⟨a, b⟩ ⟨⟨z, hz⟩, w, hw⟩
    simp only [Prod.mk.injEq] at hz hw
    rw [← hz.2, ← hw.1]⟩
  transverse _ := Surface.transverse_horizontal_vertical 1 1

/-- Example. Two pairs on the torus: the circles `w = 1` and `z = 1`, and the circles `z = -1` and
`w = -1`. -/
theorem isGeometricallyDual_two_pairs :
    IsGeometricallyDual ((𝓡 1).prod (𝓡 1))
      (![fun z => (z, 1), fun w => (-1, w)] : Fin 2 → Circle → Circle × Circle)
      ![fun w => (1, w), fun z => (z, -1)] where
  isSmoothEmbedding_left i := by
    fin_cases i
    exacts [Torus.isSmoothEmbedding_prodMk_const 1, isSmoothEmbedding_longitude (-1)]
  isSmoothEmbedding_right i := by
    fin_cases i
    exacts [isSmoothEmbedding_longitude 1, Torus.isSmoothEmbedding_prodMk_const (-1)]
  disjoint i j h := by
    rw [Set.disjoint_left]
    have h1 : (1 : Circle) ≠ -1 := fun h1 =>
      absurd (congrArg (Subtype.val : Circle → ℂ) h1) (by norm_num)
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    fin_cases i <;> fin_cases j <;> simp_all [h1.symm]
  existsUnique_mem i := by
    fin_cases i
    · exact ⟨(1, 1), by simp, by simp⟩
    · exact ⟨(-1, -1), by simp, by simp⟩
  transverse i := by
    fin_cases i
    exacts [Surface.transverse_horizontal_vertical 1 1,
      (Surface.transverse_horizontal_vertical (-1) (-1)).symm]

/-- The curve that runs twice round a meridian is not injective. -/
theorem not_isSmoothEmbedding_double :
    ¬ Manifold.IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞
      (fun z : Circle => (z ^ (2 : ℤ), (1 : Circle))) := by
  intro h
  have h1 := h.isEmbedding.injective
    (show ((1 : Circle) ^ (2 : ℤ), (1 : Circle)) = ((-1) ^ (2 : ℤ), 1) by simp [zpow_ofNat])
  exact absurd (congrArg (Subtype.val : Circle → ℂ) h1) (by norm_num)

/-- Non-example. A meridian run twice is no simple closed curve. -/
theorem not_isGeometricallyDual_double_left :
    ¬ IsGeometricallyDual ((𝓡 1).prod (𝓡 1))
      (fun (_ : Fin 1) (z : Circle) => (z ^ (2 : ℤ), (1 : Circle)))
      (fun _ z => ((1 : Circle), z)) := fun h =>
  not_isSmoothEmbedding_double (h.isSmoothEmbedding_left 0)

/-- Non-example. The same two curves in the other order. -/
theorem not_isGeometricallyDual_double_right :
    ¬ IsGeometricallyDual ((𝓡 1).prod (𝓡 1)) (fun (_ : Fin 1) (z : Circle) => ((1 : Circle), z))
      (fun _ z => (z ^ (2 : ℤ), (1 : Circle))) := fun h =>
  not_isSmoothEmbedding_double (h.isSmoothEmbedding_right 0)

/-- Non-example. The unit circles of the plane about `0` and `1 + i` meet twice, in `1` and `i`. -/
theorem not_isGeometricallyDual_twice :
    ¬ IsGeometricallyDual 𝓘(ℝ, ℂ) (fun (_ : Fin 1) (z : Circle) => (z : ℂ) + 0)
      (fun _ z => (z : ℂ) + (1 + Complex.I)) := by
  intro h
  have h1 := (h.existsUnique_mem 0).unique (y₁ := 1) (y₂ := Complex.I)
    ⟨⟨1, by simp⟩, ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩, by simp⟩
    ⟨⟨⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩, by simp⟩, -1, by simp⟩
  simpa using congrArg Complex.re h1

/-- Non-example. Two pairs of parallel circles of the torus: curves with different numbers meet. -/
theorem not_isGeometricallyDual_parallel :
    ¬ IsGeometricallyDual ((𝓡 1).prod (𝓡 1))
      (fun (i : Fin 2) (z : Circle) => (z, if i = 0 then (1 : Circle) else -1))
      (fun i z => (if i = 0 then (1 : Circle) else -1, z)) := fun h =>
  Set.disjoint_iff_forall_ne.1 (h.disjoint 0 1 (by decide)) (mem_range_self (-1)) (mem_range_self 1)
    (by simp)

/-- Non-example. The unit circles of the plane about `1` and `-1` have one common point, at which
they touch. -/
theorem not_isGeometricallyDual_tangent :
    ¬ IsGeometricallyDual 𝓘(ℝ, ℂ) (fun (_ : Fin 1) (z : Circle) => (z : ℂ) + 1)
      (fun _ z => (z : ℂ) + -1) := by
  intro h
  obtain ⟨⟨u, v⟩, huv⟩ := h.transverse 0 (-1) 1 (by simp) (1 : ℂ)
  have h1 := inner_mfderiv_circle_add 1 (-1) u
  rw [show ((-1 : Circle) : ℂ) = -1 from rfl, inner_neg_left, neg_eq_zero] at h1
  have h2 := congrArg (inner ℝ (1 : ℂ)) huv
  rw [Manifold.sumDeriv_apply, inner_add_right] at h2
  exact absurd ((congrArg₂ (· + ·) h1 (inner_mfderiv_circle_add (-1) 1 v)).symm.trans h2) (by simp)

end Published2.Heegaard.DualCurvesSanity
