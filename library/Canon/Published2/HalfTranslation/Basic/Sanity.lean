/-
Tests for half-translation structures.
-/
import Canon.Published2.HalfTranslation.Basic
import Canon.Lemmas.Links2.HalfTranslation.Basic
import Canon.Lemmas.Links2.HalfTranslation.Plane
import Canon.Surface.MeasuredFoliationPair.Sanity

/-!
# Tests for half-translation structures

The plane has its standard structure, and for every `p ≥ 3` one whose natural charts are the
branches of `z ^ (p / 2)`, with `p` prongs at the origin.
-/

namespace Published2.HalfTranslation.BasicSanity

open Filter Set Complex
open Links.HalfTranslation (plane ofFoliations)
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The plane has no cone points and one natural chart. -/
theorem charts_plane : plane.singular = ∅ ∧ plane.charts = {OpenPartialHomeomorph.refl ℂ} :=
  ⟨rfl, rfl⟩

/-- Natural charts avoid the cone points. -/
theorem disjoint_singular (F : FlatStructure X) (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ F.charts) : Disjoint e.source F.singular :=
  Links.HalfTranslation.disjoint_singular F e he

/-- Where the whole plane is one natural chart there are no cone points. -/
theorem singular_eq_empty (F : FlatStructure ℂ) (h : OpenPartialHomeomorph.refl ℂ ∈ F.charts) :
    F.singular = ∅ :=
  eq_empty_of_forall_notMem fun q hq => disjoint_left.1 (disjoint_singular F _ h) (mem_univ q) hq

/-- At an ordinary point there are two prongs. -/
theorem hasProngs_plane_two (q : ℂ) :
    HasProngs {OpenPartialHomeomorph.refl ℂ} (id : ℂ → ℂ) q 2 := by
  refine ⟨(Homeomorph.addRight (-q)).toOpenPartialHomeomorph, mem_univ _, by simp,
    fun e he x _ _ => ⟨q, Eventually.of_forall fun w => ?_⟩⟩
  have he : e = OpenPartialHomeomorph.refl ℂ := he
  subst he
  simp [sub_eq_add_neg]

/-- At an ordinary point there are not three prongs. -/
theorem not_hasProngs_plane_three :
    ¬ HasProngs {OpenPartialHomeomorph.refl ℂ} (id : ℂ → ℂ) 0 3 := fun h =>
  Links.HalfTranslation.notMem_source_of_hasProngs le_rfl h rfl (mem_univ (0 : ℂ))

/-- Not every point is a cone point. -/
theorem singular_ne_univ (F : FlatStructure ℂ) : F.singular ≠ univ := fun h => by
  have := (F.eventually_notMem_singular 0).mono fun y hy => hy (h ▸ mem_univ y)
  exact (this.exists).elim fun _ h => h

/-- The cone points in a compact part of the surface are finite in number. -/
theorem finite_singular_inter (F : FlatStructure X) {K : Set X} (hK : IsCompact K) :
    (F.singular ∩ K).Finite := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {y | y ≠ x → y ∉ F.singular})
    fun x _ => eventually_nhdsWithin_iff.1 (F.eventually_notMem_singular x)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy.2)
  by_cases h : y = x
  · exact h ▸ hx
  · exact absurd hy.1 (hxy h)

/-- There are natural charts. -/
theorem charts_nonempty (F : FlatStructure ℂ) : F.charts.Nonempty := by
  have := singular_ne_univ F
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 this
  obtain ⟨e, he, -⟩ := F.exists_chart x hx
  exact ⟨e, he⟩

/-- With finitely many cone points, a half-translation structure on a surface is a transverse pair
of measured foliations without marked points: both have the same cone points and natural charts. -/
theorem exists_foliations_iff {s : Set X} (hs : s.Finite) (A : Set (OpenPartialHomeomorph X ℂ)) :
    (∃ F : FlatStructure X, F.singular = s ∧ F.charts = A) ↔
      ∃ F : Surface.TransverseMeasuredFoliations (id : X → X), F.singular = s ∧ F.charts = A := by
  constructor
  · rintro ⟨F, rfl, rfl⟩
    refine ⟨{
      t2Space := F.t2Space
      isOpenEmbedding := Topology.IsOpenEmbedding.id
      finite_punctures := by simp
      singular := F.singular
      charts := F.charts
      finite_singular := hs
      disjoint_singular := disjoint_singular F
      exists_chart := F.exists_chart
      compatible := F.compatible
      prongs := fun q hq => ?_ }, rfl, rfl⟩
    obtain ⟨p, hp, h, hq⟩ := F.prongs q (by simpa using hq)
    exact ⟨p, h, by omega, fun _ => hp, hq⟩
  · rintro ⟨F, rfl, rfl⟩
    exact ⟨ofFoliations F, rfl, rfl⟩

/-- The plane with the branches of `z ^ (p / 2)` as natural charts, for `p ≥ 3`. -/
noncomputable def power (p : ℕ) (hp : 3 ≤ p) : FlatStructure ℂ :=
  ofFoliations (Surface.MeasuredFoliationSanity.powPair id Topology.IsOpenEmbedding.id {0}
    (finite_singleton 0) (fun _ => Iff.rfl) (fun q hq => absurd ⟨q, rfl⟩ hq) p (by omega)
    fun _ => hp)

/-- Every number `p ≥ 3` of prongs occurs at a cone point. -/
theorem hasProngs_power (p : ℕ) (hp : 3 ≤ p) :
    (power p hp).singular = {0} ∧ HasProngs (power p hp).charts id 0 p := by
  refine ⟨rfl, OpenPartialHomeomorph.refl ℂ, mem_univ _, rfl, fun e he x hx _ => ⟨0, ?_⟩⟩
  filter_upwards [e.open_source.mem_nhds hx] with w hw
  simpa using (he w hw).2

/-! ### Stretches -/

/-- A stretch by one is an automorphism: in natural charts it is `z ↦ ± z + c`. -/
theorem isStretch_one_iff (F : FlatStructure X) (φ : X ≃ₜ X) :
    F.IsStretch φ 1 ↔ φ '' F.singular = F.singular ∧
      ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
        ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ w in 𝓝 x, e' (φ w) = ((σ : ℤ) : ℂ) * e w + c := by
  simp [FlatStructure.IsStretch]

/-- The map `(x, y) ↦ (2 x, y / 2)` stretches the plane by two. -/
theorem isStretch_plane : plane.IsStretch Surface.MeasuredFoliationSanity.stretch 2 := by
  refine ⟨image_empty _, fun e he e' he' x _ _ => ⟨1, 0, Eventually.of_forall fun w => ?_⟩⟩
  have he : e = OpenPartialHomeomorph.refl ℂ := he
  have he' : e' = OpenPartialHomeomorph.refl ℂ := he'
  subst he he'
  refine Complex.ext ?_ ?_ <;> simp [Surface.MeasuredFoliationSanity.stretch]
  ring

/-- The map `(x, y) ↦ (2 x, y / 2)` is no automorphism of the plane. -/
theorem not_isStretch_plane_one :
    ¬ plane.IsStretch Surface.MeasuredFoliationSanity.stretch 1 := fun h => by
  obtain ⟨σ, b, hb⟩ := h.2 _ rfl _ rfl 0 (mem_univ _) (mem_univ _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hb
  have h0 := congrArg Complex.re (hball (y := 0) (by simpa using hε))
  have h1 := congrArg Complex.re (hball (y := ((ε / 2 : ℝ) : ℂ)) (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith))
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [Surface.MeasuredFoliationSanity.stretch] at h0 h1 <;> linarith

/-- The map `z ↦ 2 z` expands both foliations of the plane, and is no stretch. -/
theorem not_isStretch_mul_two (F : FlatStructure ℂ) (h : OpenPartialHomeomorph.refl ℂ ∈ F.charts) :
    ¬ F.IsStretch (Homeomorph.mulLeft₀ 2 two_ne_zero) 2 := fun hF => by
  obtain ⟨σ, b, hb⟩ := hF.2 _ h _ h 0 (mem_univ _) (mem_univ _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hb
  have h0 := congrArg Complex.im (hball (y := 0) (by simpa using hε))
  have h1 := congrArg Complex.im (hball (y := ((ε / 2 : ℝ) : ℂ) * I) (by
    rw [dist_zero_right, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith))
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h0 h1 <;> linarith

/-- A stretch multiplies the transverse measures of the two foliations by the factor and by its
inverse. -/
theorem isStretchedBy_of_isStretch {F : Surface.TransverseMeasuredFoliations (id : X → X)}
    {φ : X ≃ₜ X} {c : ℝ} (h : (ofFoliations F).IsStretch φ c) : F.IsStretchedBy φ c := by
  refine ⟨h.1, fun e he e' he' x hx hx' => ?_⟩
  obtain ⟨σ, b, hb⟩ := h.2 e he e' he' x hx hx'
  refine ⟨σ, σ, b.re, b.im, hb.mono fun w hw => ?_⟩
  rw [hw]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

end Published2.HalfTranslation.BasicSanity
