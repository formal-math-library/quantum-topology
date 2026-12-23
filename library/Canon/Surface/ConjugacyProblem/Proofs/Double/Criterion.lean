/-
The conjugacy criterion in the double of any compact bordered surface.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Double.Conjugacy
import Canon.Surface.ConjugacyProblem.Proofs.Double.SmoothModel

/-!
# The criterion in any model of the double

A compact connected surface with non-empty boundary has a smooth copy inside the standard surface
of the genus of its double; isotopy classes, free homotopy and the criterion move along.

* `NormalSurfaces.Conjugacy.isConj_mk_iff_double`
-/

open Set Function Topology TopManifold Homeomorph
open scoped Manifold ContDiff Real

namespace NormalSurfaces.Conjugacy

/-- Isotopic homeomorphisms stay isotopic when carried along a homeomorphism. -/
theorem mk_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {f g : X ≃ₜ X} (h : MappingClassGroup.mk f = MappingClassGroup.mk g) :
    MappingClassGroup.mk ((e.symm.trans f).trans e) =
      MappingClassGroup.mk ((e.symm.trans g).trans e) := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1
    (mk_eq_mk_iff_isotopicThrough.1 (h : (QuotientGroup.mk _ : MappingClassGroup X) = _))
  refine mk_eq_mk_iff_isotopicThrough.2 (isotopicThrough_iff.2
    ⟨⟨fun p => e (F (p.1, e.symm p.2)), by fun_prop⟩, fun y => congrArg e (h0 _),
      fun y => congrArg e (h1 _), fun t => ?_⟩)
  obtain ⟨k, -, hk⟩ := hF t
  exact ⟨(e.symm.trans k).trans e, Subgroup.mem_top _, fun y => congrArg e (hk _)⟩

/-- A conjugacy of mapping classes moves along a homeomorphism. -/
theorem mk_conj_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {f g h : X ≃ₜ X}
    (eq : MappingClassGroup.mk h * MappingClassGroup.mk f * (MappingClassGroup.mk h)⁻¹ =
      MappingClassGroup.mk g) :
    MappingClassGroup.mk ((e.symm.trans h).trans e) *
        MappingClassGroup.mk ((e.symm.trans f).trans e) *
        (MappingClassGroup.mk ((e.symm.trans h).trans e))⁻¹ =
      MappingClassGroup.mk ((e.symm.trans g).trans e) := by
  refine Eq.trans (congrArg MappingClassGroup.mk (?_ : _ = (e.symm.trans (h * f * h⁻¹)).trans e))
    (mk_congr e (f := h * f * h⁻¹) eq)
  exact Homeomorph.ext fun y => by simp

variable {X : Type*} [TopologicalSpace X] {α β γ : ℝ → X}

/-- Free homotopy up to direction is transitive. -/
theorem sign_loopHomotopic_trans
    (h : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic α fun t => β (ε * t))
    (h' : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic β fun t => γ (ε * t)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic α fun t => γ (ε * t) := by
  obtain ⟨ε, hε, hh⟩ := h
  obtain ⟨δ, hδ, hh'⟩ := h'
  refine ⟨δ * ε, ?_, ?_⟩
  · rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · simpa only [mul_assoc] using hh.trans (hh'.comp_mul hε)

/-- Free homotopy up to direction is symmetric. -/
theorem sign_loopHomotopic_symm
    (h : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic α fun t => β (ε * t)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic β fun t => α (ε * t) := by
  obtain ⟨ε, hε, hh⟩ := h
  refine ⟨ε, hε, ?_⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simpa only [← mul_assoc, hεε, one_mul] using (hh.comp_mul hε).symm

/-- A homeomorphism permutes the free classes of curves up to direction exactly when its copy
along `e` permutes those of curves homotopic to their images. -/
theorem sign_loopHomotopic_congr {Y : Type*} [TopologicalSpace Y] {k : ℕ} (e : X ≃ₜ Y)
    {α : Fin k → ℝ → X} {x : Fin k → ℝ → Y}
    (hxc : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic (x i) fun t => e (α i (ε * t)))
    (H : X ≃ₜ X) (i i' : Fin k) :
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        Surface.LoopHomotopic (fun t => e (H (e.symm (x i t)))) fun t => x i' (ε * t)) ↔
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        Surface.LoopHomotopic (fun t => H (α i t)) fun t => α i' (ε * t) := by
  have hcc : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Surface.LoopHomotopic (fun t => e.symm (x i t)) fun t => α i (ε * t) := fun i => by
    obtain ⟨ε, hε, hh⟩ := hxc i
    exact ⟨ε, hε, by simpa [comp_def] using hh.comp e.symm.continuous⟩
  obtain ⟨δ, hδ, hd⟩ := hcc i
  constructor
  · rintro ⟨ε, hε, hh⟩
    refine sign_loopHomotopic_trans (β := fun t => H (e.symm (x i t))) ?_
      (sign_loopHomotopic_trans (β := fun t => e.symm (x i' t)) ?_ (hcc i'))
    · obtain ⟨δ', hδ', hd'⟩ := sign_loopHomotopic_symm (β := α i) (hcc i)
      exact ⟨δ', hδ', hd'.comp H.continuous⟩
    · exact ⟨ε, hε, by simpa [comp_def] using hh.comp e.symm.continuous⟩
  · intro hH
    obtain ⟨ε, hε, hh⟩ := sign_loopHomotopic_trans (β := fun t => H (α i t))
      (γ := fun t => e.symm (x i' t)) ⟨δ, hδ, hd.comp H.continuous⟩
      (sign_loopHomotopic_trans (γ := fun t => e.symm (x i' t)) hH
        (sign_loopHomotopic_symm (β := α i') (hcc i')))
    exact ⟨ε, hε, by simpa [comp_def] using hh.comp e.continuous⟩

/-- Parameters of the circle with one point differ by an integer. -/
theorem exists_int_of_circleExp_eq {s t : ℝ}
    (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t)) : ∃ n : ℤ, t = s + n := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  refine ⟨-n, ?_⟩
  have : s = t + n := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [mul_add, hn]; ring)
  rw [this]
  push_cast
  ring

variable {F D : Type*} [TopologicalSpace F] [TopologicalSpace D] [CompactSpace F] {j₁ j₂ : F → D}
  {G k : ℕ}

/-- A model of the double inside the standard surface, with the circles as smooth curves. -/
theorem exists_isCutDouble (hF : IsTopologicalManifold 2 F) (hj : IsGluedDouble 2 j₁ j₂)
    (hD : Surface.IsOfType D G 0 0) (hG : 2 ≤ G) (c : Fin k → C(Circle, F))
    (hinj : ∀ i, Injective (c i))
    (hdisj : Pairwise fun i i' => Disjoint (range (c i)) (range (c i')))
    (hcov : ⋃ i, range (c i) = boundary 2 F) (hk : 0 < k) :
    ∃ (e : D ≃ₜ Surface.standard G) (P : Canon.MarkedSurface) (Φ : P.carrier ≃ₜ F)
      (x : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G))
      (a : Fin k → ℝ → P.carrier),
      IsCutDouble (e ∘ j₁ ∘ Φ) (e ∘ j₂ ∘ Φ) x a ∧
        ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic (x i).toFun
          fun t => e (j₁ (c i (Circle.exp (2 * π * (ε * t))))) := by
  obtain ⟨e, x, P, Φ, hx, -, hΦ⟩ := exists_smoothModel hF hj hD c hinj hdisj hcov
  have hmem : ∀ i t, ∃ z, e (j₁ (c i z)) = x i t := fun i t => by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (hx i).subset (mem_range_self t)
    exact ⟨z, hz⟩
  choose z hz using hmem
  refine ⟨e, P, Φ, x, fun i t => Φ.symm (c i (z i t)), ⟨hG, hk, ⟨?_, ?_, ?_, fun p q => ?_⟩,
    fun i i' hne => ?_, fun i t => by simp [hz], ?_⟩, fun i => ?_⟩
  · exact e.isClosedEmbedding.comp (hj.1.comp Φ.isClosedEmbedding)
  · exact e.isClosedEmbedding.comp (hj.2.1.comp Φ.isClosedEmbedding)
  · rw [range_comp e, range_comp e, Φ.surjective.range_comp, Φ.surjective.range_comp,
      ← image_union, hj.2.2.1, image_univ, e.surjective.range_eq]
  · rw [comp_apply, comp_apply, comp_apply, comp_apply, e.injective.eq_iff, hj.2.2.2,
      Φ.injective.eq_iff, IsCutDouble.boundary_eq, hΦ]
  · show Disjoint (x i).range (x i').range
    rw [hx, hx, range_comp j₁, range_comp j₁]
    exact disjoint_image_of_injective e.injective
      (disjoint_image_of_injective hj.1.injective (hdisj hne))
  · ext p
    rw [hΦ, ← hcov]
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨z i t, (Φ.apply_symm_apply _).symm⟩
    · rintro ⟨w, hw⟩
      obtain ⟨t, ht⟩ := (hx i).symm.subset ⟨j₁ (c i w), ⟨w, rfl⟩, rfl⟩
      refine ⟨t, Φ.injective ?_⟩
      show Φ (Φ.symm (c i (z i t))) = Φ p
      rw [Φ.apply_symm_apply, ← hw]
      exact hj.1.injective (e.injective ((hz i t).trans ht))
  · refine Surface.LoopHomotopic.of_range_subset_range (x i).contMDiff_toFun.continuous
      (x i).periodic (x i).injective_mod
      (β := fun t => e (j₁ (c i (Circle.exp (2 * π * t)))))
      (e.continuous.comp (hj.1.continuous.comp ((c i).continuous.comp (by fun_prop))))
      (fun t => by simp [mul_add, Circle.exp_add, Circle.exp_two_pi])
      (fun s t h => exists_int_of_circleExp_eq (hinj i (hj.1.injective (e.injective h)))) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := Circle.exp_surjective (z i t)
    exact ⟨s / (2 * π), by simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne', hs, hz]⟩

/-- Two homeomorphisms of a bordered surface have conjugate classes exactly when their doubles
are conjugate by a class which permutes the free classes of the boundary circles. -/
theorem isConj_mk_iff_double [ConnectedSpace F] (hF : IsTopologicalManifold 2 F)
    (hj : IsGluedDouble 2 j₁ j₂) (hD : Surface.IsOfType D G 0 0) (hG : 2 ≤ G)
    (c : Fin k → C(Circle, F))
    (hinj : ∀ i, Injective (c i))
    (hdisj : Pairwise fun i i' => Disjoint (range (c i)) (range (c i')))
    (hcov : ⋃ i, range (c i) = boundary 2 F) (hk : 0 < k) {f g : F ≃ₜ F} {Df Dg : D ≃ₜ D}
    (hf : (∀ p, Df (j₁ p) = j₁ (f p)) ∧ ∀ p, Df (j₂ p) = j₂ (f p))
    (hg : (∀ p, Dg (j₁ p) = j₁ (g p)) ∧ ∀ p, Dg (j₂ p) = j₂ (g p)) :
    IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) ↔
      ∃ H : D ≃ₜ D, MappingClassGroup.mk H * MappingClassGroup.mk Df *
          (MappingClassGroup.mk H)⁻¹ = MappingClassGroup.mk Dg ∧
        ∀ i, ∃ i', ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          Surface.LoopHomotopic (fun t => H (j₁ (c i (Circle.exp (2 * π * t)))))
            fun t => j₁ (c i' (Circle.exp (2 * π * (ε * t)))) := by
  obtain ⟨e, P, Φ, x, a, h, hxc⟩ := exists_isCutDouble hF hj hD hG c hinj hdisj hcov hk
  have := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  let J := fun u : F ≃ₜ F => (Φ.trans u).trans Φ.symm
  let T := fun U : D ≃ₜ D => (e.symm.trans U).trans e
  have hdbl : ∀ {u : F ≃ₜ F} {Du : D ≃ₜ D},
      ((∀ p, Du (j₁ p) = j₁ (u p)) ∧ ∀ p, Du (j₂ p) = j₂ (u p)) →
      (∀ y, T Du ((e ∘ j₁ ∘ Φ) y) = (e ∘ j₁ ∘ Φ) (J u y)) ∧
        ∀ y, T Du ((e ∘ j₂ ∘ Φ) y) = (e ∘ j₂ ∘ Φ) (J u y) := fun hu =>
    ⟨fun y => by simp [T, J, hu.1], fun y => by simp [T, J, hu.2]⟩
  have hback : ∀ u : F ≃ₜ F, (Φ.symm.trans (J u)).trans Φ = u := fun u =>
    Homeomorph.ext fun p => by simp [J]
  have hP : IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) ↔
      IsConj (MappingClassGroup.mk (J f)) (MappingClassGroup.mk (J g)) := by
    constructor <;> intro hc <;> obtain ⟨m, hm⟩ := isConj_iff.1 hc <;>
      obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientGroup.mk'_surjective _ m
    · exact isConj_iff.2 ⟨_, mk_conj_congr Φ.symm hm⟩
    · have := mk_conj_congr Φ hm
      rw [hback, hback] at this
      exact isConj_iff.2 ⟨_, this⟩
  rw [hP, h.isConj_mk_iff (hdbl hf) (hdbl hg)]
  have hcong := fun H i i' => sign_loopHomotopic_congr e
    (α := fun i t => j₁ (c i (Circle.exp (2 * π * t)))) (x := fun i => (x i).toFun) hxc H i i'
  constructor
  · rintro ⟨U, hU, hcurves⟩
    refine ⟨(e.trans U).trans e.symm, ?_, fun i => (hcurves i).imp fun i' hi' =>
      (hcong _ i i').1 (by simpa [comp_def] using hi')⟩
    have hid : ∀ u : D ≃ₜ D, (e.trans (T u)).trans e.symm = u := fun u =>
      Homeomorph.ext fun p => by simp [T]
    have := mk_conj_congr e.symm hU
    simp only [Homeomorph.symm_symm] at this
    rwa [hid, hid] at this
  · rintro ⟨H, hH, hcurves⟩
    exact ⟨T H, mk_conj_congr e hH, fun i => (hcurves i).imp fun i' hi' =>
      (hcong H i i').2 hi'⟩

/-- A doubled homeomorphism permutes the free classes of the circles up to direction. -/
theorem exists_loopHomotopic_circle (hF : IsTopologicalManifold 2 F) (hj : IsGluedDouble 2 j₁ j₂)
    (hD : Surface.IsOfType D G 0 0) (hG : 2 ≤ G) (c : Fin k → C(Circle, F))
    (hinj : ∀ i, Injective (c i))
    (hdisj : Pairwise fun i i' => Disjoint (range (c i)) (range (c i')))
    (hcov : ⋃ i, range (c i) = boundary 2 F) (hk : 0 < k) {f : F ≃ₜ F} {Df : D ≃ₜ D}
    (hf : ∀ p, Df (j₁ p) = j₁ (f p)) (i : Fin k) :
    ∃ i', ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Surface.LoopHomotopic (fun t => Df (j₁ (c i (Circle.exp (2 * π * t)))))
        fun t => j₁ (c i' (Circle.exp (2 * π * (ε * t)))) := by
  obtain ⟨e, P, Φ, x, a, h, hxc⟩ := exists_isCutDouble hF hj hD hG c hinj hdisj hcov hk
  obtain ⟨i', hi'⟩ := h.exists_loopHomotopic_double (u := (Φ.trans f).trans Φ.symm)
    (Du := (e.symm.trans Df).trans e) (fun y => by simp [hf]) i
  exact ⟨i', (sign_loopHomotopic_congr e
    (α := fun i t => j₁ (c i (Circle.exp (2 * π * t)))) (x := fun i => (x i).toFun) hxc Df i i').1
    hi'⟩

end NormalSurfaces.Conjugacy
