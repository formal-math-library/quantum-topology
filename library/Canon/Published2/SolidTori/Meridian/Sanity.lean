/-
Tests for the meridians of a family of disjoint solid tori.
-/
import Canon.Published2.SolidTori.Meridian
import Canon.Published2.SolidTori.Core.Sanity
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Lemmas.Surface.Circle

/-!
# Tests for meridians of solid tori

In the complement of the cores of two solid tori of revolution in three-space the meridian of the
first one is not null-homotopic, and the longitude is null-homotopic.  Every meridian bounds a disc
in its solid torus that meets the cores in one point, and the meridian of a tube of a knot in the
3-sphere is the library's meridian of the tube.
-/

namespace Published2.SolidTori.MeridianSanity

open Metric Topology CoreSanity

/-- The two solid tori of revolution, at the heights `0` and `3`, are a disjoint family. -/
theorem isDisjointFamily_pair : IsDisjointFamily revolutionPair where
  isEmbedding i := isEmbedding_revolution _
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := abs_revolution_snd_sub_le (if i then 3 else 0) p
    have h2 := abs_revolution_snd_sub_le (if j then 3 else 0) q
    have h3 : (revolution (if j then 3 else 0) q).2 = (revolution (if i then 3 else 0) p).2 :=
      congrArg Prod.snd hq
    rw [h3] at h2
    rw [abs_le] at h1 h2
    cases i <;> cases j <;> simp at h1 h2 hij <;> linarith

/-- The meridian of the first solid torus of revolution is not null-homotopic in the complement of
the two cores: it runs once around the first core. -/
theorem not_nullhomotopic_meridian_pair (z : Circle) :
    ¬ (meridian isDisjointFamily_pair false z).Nullhomotopic := by
  let a : C(coresComplement revolutionPair, {w : ℂ // w ≠ 0}) :=
    ⟨fun y => ⟨⟨‖(y : ℂ × ℝ).1‖ - 2, (y : ℂ × ℝ).2⟩, fun h => (mem_coresComplement_pair y).1 y.2
      ⟨by linarith [congrArg Complex.re h, Complex.zero_re],
        Or.inl ((congrArg Complex.im h).trans Complex.zero_im)⟩⟩, by
      refine Continuous.subtype_mk ?_ _
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun y : coresComplement revolutionPair => (‖(y : ℂ × ℝ).1‖ - 2, (y : ℂ × ℝ).2)) (by fun_prop)⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id _ (Circle.ofNonzero.comp a) fun u => ?_
  have h : a (meridian isDisjointFamily_pair false z u) = Circle.toNonzero u := by
    refine Subtype.ext (Complex.ext ?_ ?_)
    · show ‖(revolution (if false then 3 else 0) _).1‖ - 2 = (u : ℂ).re
      rw [norm_revolution_fst]
      simp
    · show (u : ℂ).im + (if false then 3 else 0) = (u : ℂ).im
      simp
  rw [ContinuousMap.comp_apply, h, Circle.ofNonzero_toNonzero]

/-- The longitude `u ↦ ν (u, 1)` of the first solid torus of revolution, in contrast, is
null-homotopic in the complement of the two cores. -/
theorem nullhomotopic_longitude_pair (l : C(Circle, coresComplement revolutionPair))
    (hl : ∀ u, (l u : ℂ × ℝ) = revolutionPair false (u, 1)) : l.Nullhomotopic := by
  let d : C(closedBall (0 : ℂ) 1, coresComplement revolutionPair) :=
    ⟨fun w => ⟨(3 * (w : ℂ), ‖(w : ℂ)‖ - 1), by
      rw [mem_coresComplement_pair]
      have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      rintro ⟨h2, h3⟩
      rw [norm_mul, Complex.norm_ofNat] at h2
      rcases h3 with h3 | h3 <;> dsimp only at h3 <;> linarith⟩, by
      refine Continuous.subtype_mk ?_ _
      fun_prop⟩
  have h : l = d.comp Circle.toClosedBall := by
    ext1 u
    refine Subtype.ext ((hl u).trans (Prod.ext ?_ ?_))
    · show ((2 + (1 : ℂ).re : ℝ) : ℂ) * u = 3 * u
      norm_num
    · show (1 : ℂ).im + (if false then 3 else 0) = ‖(u : ℂ)‖ - 1
      simp [Circle.norm_coe]
  rw [h]
  exact Circle.nullhomotopic_of_extends_closedBall d

/-- The meridian bounds a disc inside its solid torus, and that disc meets the cores in its centre
alone. -/
theorem exists_disc_meridian {X ι : Type*} [TopologicalSpace X]
    {ν : ι → Circle × closedBall (0 : ℂ) 1 → X} (h : IsDisjointFamily ν) (i : ι) (z : Circle) :
    ∃ d : closedBall (0 : ℂ) 1 → X, IsEmbedding d ∧ Set.range d ⊆ Set.range (ν i) ∧
      (∀ u, (meridian h i z u : X) = d (Circle.toClosedBall u)) ∧
      ∀ w, d w ∉ coresComplement ν ↔ w = 0 := by
  refine ⟨fun w => ν i (z, w), (h.isEmbedding i).comp (isEmbedding_prodMkRight z), ?_,
    fun u => rfl, fun w => ⟨fun hw => ?_, ?_⟩⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨_, rfl⟩
  · by_contra h0
    exact hw (h.mem_coresComplement i z h0)
  · rintro rfl hc
    exact hc (Set.mem_iUnion.2 ⟨i, z, rfl⟩)

/-- The meridian of a tube of a knot in the 3-sphere, in the library's sense, is the meridian over
the point `1` of the circle. -/
theorem meridian_knotTube {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (T : KnotTube f)
    (h : IsDisjointFamily fun _ : Unit => T.toFun) (t : unitInterval) :
    (T.meridian t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      meridian h () 1 (Circle.exp (2 * Real.pi * t)) := rfl

/-- A tube of a knot, in the library's sense, is a disjoint family with one member. -/
theorem isDisjointFamily_of_isTube {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) :
    IsDisjointFamily (fun _ : Unit => ν) :=
  ⟨fun _ => h.1, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

/-- The same solid torus taken twice is not a disjoint family. -/
theorem not_isDisjointFamily_twice {X : Type*} [TopologicalSpace X]
    (f : Circle × closedBall (0 : ℂ) 1 → X) : ¬ IsDisjointFamily (fun _ : Bool => f) := fun h =>
  Set.disjoint_left.1 (h.disjoint Bool.false_ne_true) ⟨(1, 0), rfl⟩ ⟨(1, 0), rfl⟩

/-- A constant map does not parametrise a solid torus. -/
theorem not_isDisjointFamily_const {X : Type*} [TopologicalSpace X] (x : X) :
    ¬ IsDisjointFamily (fun (_ : Unit) (_ : Circle × closedBall (0 : ℂ) 1) => x) := fun h => by
  have h1 := (h.isEmbedding ()).injective (a₁ := (1, 0)) (a₂ := (1, 1)) rfl
  exact zero_ne_one (congrArg (fun p => (p.2 : ℂ)) h1)

end Published2.SolidTori.MeridianSanity
