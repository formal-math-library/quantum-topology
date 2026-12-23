/-
Tests for isotopic Seifert fibrations.
-/
import Canon.Published3.Seifert.Isotopic
import Canon.Lemmas.Manifold3.SeifertFibred.Transport
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Tests for isotopic Seifert fibrations

* Isotopy is an equivalence relation, and a fibration is isotopic to its image under a homeomorphism
  that is isotopic to the identity.
* Isotopic fibrations have homeomorphic bases.
* The fibrations of the 3-torus by the circles of two of its factors are equivalent, but not
  isotopic.
-/

namespace Published3.Seifert.IsIsotopic

open Manifold3

section General

variable {M : Type*} [TopologicalSpace M] {S S' S'' : SeifertFibration M}

/-- Property. A fibration is isotopic to itself. -/
theorem refl (S : SeifertFibration M) : IsIsotopic S S :=
  ⟨1, .refl (Subgroup.mem_top _), fun _ _ => Iff.rfl⟩

/-- Property. Isotopy is symmetric. -/
theorem symm (h : IsIsotopic S S') : IsIsotopic S' S := by
  obtain ⟨f, hf, h⟩ := h
  have h1 := (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top f⁻¹)).mul hf
  rw [mul_one, inv_mul_cancel] at h1
  exact ⟨f.symm, h1.symm, fun x y => by simp [h]⟩

/-- Property. Isotopy is transitive. -/
theorem trans (h : IsIsotopic S S') (h' : IsIsotopic S' S'') : IsIsotopic S S'' := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨g * f, by simpa using hg.mul hf, fun x y => (h x y).trans (h' _ _)⟩

/-- Property. A fibration is isotopic to its image under a homeomorphism isotopic to the
identity. -/
theorem map (S : SeifertFibration M) {h : M ≃ₜ M} (hh : Homeomorph.IsotopicThrough ⊤ 1 h) :
    IsIsotopic S (S.map h) :=
  ⟨h, hh, fun x y => by
    change S.fibres x y ↔ S.fibres (h.symm (h x)) (h.symm (h y))
    rw [h.symm_apply_apply, h.symm_apply_apply]⟩

/-- Property. The bases of isotopic fibrations are homeomorphic. -/
theorem nonempty_homeomorph_base (h : IsIsotopic S S') :
    Nonempty (Quotient S.fibres ≃ₜ Quotient S'.fibres) := by
  obtain ⟨f, -, h⟩ := h
  exact SeifertFibration.nonempty_homeomorph_quotient f h

end General

/-- Example. The 3-torus has two Seifert fibrations, by the circles of its last and of its first
factor, that are equivalent by a homeomorphism but not isotopic: a homeomorphism isotopic to the
identity does not carry a circle of the last factor into a circle of the first. -/
theorem exists_equivalent_not_isIsotopic : ∃ S S' : SeifertFibration ((Circle × Circle) × Circle),
    (∃ h : (Circle × Circle) × Circle ≃ₜ (Circle × Circle) × Circle,
      ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y)) ∧ ¬ IsIsotopic S S' := by
  let h : (Circle × Circle) × Circle ≃ₜ (Circle × Circle) × Circle :=
    { toFun := fun x => ((x.2, x.1.2), x.1.1)
      invFun := fun x => ((x.2, x.1.2), x.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let S := SeifertFibration.prodCircle hasDiscNhds_circle_prod_circle isOrientableManifold_torus3
  refine ⟨S, S.map h, ⟨h, fun _ _ => Iff.rfl⟩, ?_⟩
  rintro ⟨f, ⟨F⟩, hf⟩
  let i : C(Circle, (Circle × Circle) × Circle) := ⟨fun c => ((1, 1), c), by fun_prop⟩
  let g : C(Circle, Circle) := ⟨fun c => (f ((1, 1), c)).2, by fun_prop⟩
  have h1 : (ContinuousMap.id Circle).Homotopic g :=
    (ContinuousMap.Homotopic.refl ContinuousMap.snd).comp
      (ContinuousMap.Homotopic.comp ⟨F.toHomotopy⟩ (ContinuousMap.Homotopic.refl i))
  have h2 : g = ContinuousMap.const Circle (g 1) := ContinuousMap.ext fun c =>
    congrArg Prod.fst ((hf ((1, 1), c) ((1, 1), 1)).1 rfl)
  exact Circle.not_nullhomotopic_of_odd (ContinuousMap.id Circle) (fun _ => rfl) ⟨g 1, h2 ▸ h1⟩

/-- The homeomorphism of the 3-torus that turns the first factor over the point `c` of the last
factor by the angle `t * Re c`. -/
noncomputable def turn (t : ℝ) : (Circle × Circle) × Circle ≃ₜ (Circle × Circle) × Circle where
  toFun x := ((x.1.1 * Circle.exp (t * (x.2 : ℂ).re), x.1.2), x.2)
  invFun x := ((x.1.1 / Circle.exp (t * (x.2 : ℂ).re), x.1.2), x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Example. Isotopic fibrations of the 3-torus with different fibres: the circles of the last
factor and their images under a homeomorphism that turns the first factor to and fro. -/
theorem exists_isIsotopic_ne : ∃ S S' : SeifertFibration ((Circle × Circle) × Circle),
    IsIsotopic S S' ∧ S.fibres ≠ S'.fibres := by
  let S := SeifertFibration.prodCircle hasDiscNhds_circle_prod_circle isOrientableManifold_torus3
  refine ⟨S, S.map (turn 1), map S (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => turn p.1 p.2, ?_⟩,
    fun x => ?_, fun x => rfl, fun t => ⟨turn t, Subgroup.mem_top _, fun _ => rfl⟩⟩), fun h => ?_⟩
  · change Continuous fun p : unitInterval × (Circle × Circle) × Circle =>
      ((p.2.1.1 * Circle.exp (p.1 * (p.2.2 : ℂ).re), p.2.1.2), p.2.2)
    fun_prop
  · change ((x.1.1 * Circle.exp (0 * (x.2 : ℂ).re), x.1.2), x.2) = x
    simp
  · have h0 : S.fibres ((1, 1), 1) ((1, 1), -1) := Eq.refl ((1 : Circle), (1 : Circle))
    rw [h] at h0
    have h1 : (1 : Circle) / Circle.exp (1 * ((1 : Circle) : ℂ).re) =
        1 / Circle.exp (1 * ((-1 : Circle) : ℂ).re) := congrArg Prod.fst h0
    have h2 : Circle.exp (-1) = Circle.exp 1 := by simpa using h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have h3 : (m : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have h4 : (-1 : ℝ) < m := by nlinarith [Real.pi_gt_three]
    have h5 : m < 0 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega

end Published3.Seifert.IsIsotopic
