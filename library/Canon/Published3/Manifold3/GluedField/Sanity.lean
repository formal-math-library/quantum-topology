/-
Tests for gluings of vector fields along tori.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Links3.Manifold3.CliffordSplitting
import Canon.Lemmas.Links3.Manifold3.GluedField
import Canon.Lemmas.Links3.Manifold3.OutwardLine
import Canon.Lemmas.Links3.Manifold3.SolidTorusField
import Canon.Lemmas.Manifold.TangentSection
import Canon.Published3.Manifold3.GluedField

/-!
# Tests for gluings of vector fields along tori

* Outward fields on the pieces which run straight towards the tori can be glued, for instance those
  of two solid tori on the 3-sphere.
* Two gluings of the same fields are homologous, so the gluing of Euler structures is well defined.
* The negative of a gluing is not a gluing if there is a torus.
-/

namespace Published3.TorusEndedManifold.TorusSplitting

open Set
open scoped Manifold ContDiff

universe u v w x y

section General

variable {κ : Type v} {β : Type x} {ι : β → Type w} {M : TorusEndedManifold.{u} κ} {σ : Type y}
  {Q : ∀ b, TorusEndedManifold.{u} (ι b)} {S : TorusSplitting M σ Q}
  {u : ∀ (b : β) (x : (Q b).carrier), TangentSpace (𝓡 3) x}
  {v v' : ∀ x : M.carrier, TangentSpace (𝓡 3) x}

/-- **Gluings exist.** -/
theorem exists_gluing (hu : ∀ b, (Q b).IsOutwardField (u b))
    (hu' : ∀ (b : β) (i : ι b) (p : (Circle × Circle) × ℝ), -1 ≤ p.2 →
      u b ((Q b).torusEnd i p) = (Q b).endDirection i p) : ∃ v, S.IsGluedField u v :=
  exists_isGluedField (fun _ _ => hu' _ _) hu

private theorem combination_ne_zero {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : Function.Injective L) {e w : EuclideanSpace ℝ (Fin 3)}
    (hew : ∀ a b : ℝ, a • e + b • w = 0 → a = 0 ∧ b = 0) {a b c d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hac : 0 ≤ a ∧ 0 ≤ c ∨ a ≤ 0 ∧ c ≤ 0) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h1 : L (a • e + b • w) ≠ 0) (h2 : L (c • e + d • w) ≠ 0) :
    (1 - t) • L (a • e + b • w) + t • L (c • e + d • w) ≠ 0 := by
  intro h0
  have h3 : L (((1 - t) * a + t * c) • e + ((1 - t) * b + t * d) • w) = 0 := by
    rw [← h0, ← map_smul, ← map_smul, ← map_add]
    congr 1
    module
  obtain ⟨h4, h5⟩ := hew _ _ (hL (h3.trans (map_zero L).symm))
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h6 := (add_eq_zero_iff_of_nonneg (mul_nonneg ht' hb) (mul_nonneg ht.1 hd)).1 h5
  have h7 : (1 - t) * a = 0 ∧ t * c = 0 := by
    rcases hac with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · exact (add_eq_zero_iff_of_nonneg (mul_nonneg ht' ha) (mul_nonneg ht.1 hc)).1 h4
    · have h8 := mul_nonpos_of_nonneg_of_nonpos ht' ha
      have h9 := mul_nonpos_of_nonneg_of_nonpos ht.1 hc
      exact ⟨by linarith, by linarith⟩
  rcases eq_or_ne (1 - t) 0 with h8 | h8
  · have h9 : t ≠ 0 := fun h9 => by simp [h9] at h8
    refine h2 ?_
    rw [(mul_eq_zero.1 h6.2).resolve_left h9, (mul_eq_zero.1 h7.2).resolve_left h9]
    simp
  · refine h1 ?_
    rw [(mul_eq_zero.1 h6.1).resolve_left h8, (mul_eq_zero.1 h7.1).resolve_left h8]
    simp

private theorem segment_ne_zero (h : S.IsGluedField u v) (h' : S.IsGluedField u v') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (y : M.carrier) : (1 - t) • v y + t • v' y ≠ 0 := by
  rcases S.exists_isLow y with ⟨s, p, hp, rfl⟩ | ⟨x, hx, rfl⟩
  · obtain ⟨a, b, ha, ha', hb, hv⟩ := h.exists_eq_push s p hp.le
    obtain ⟨c, d, hc, hc', hd, hv'⟩ := h'.exists_eq_push s p hp.le
    have h1 := h.isOutwardField.ne_zero (S.incl (S.sideEnd s false p))
    have h2 := h'.isOutwardField.ne_zero (S.incl (S.sideEnd s false p))
    rw [hv] at h1 ⊢
    rw [hv'] at h2 ⊢
    refine combination_ne_zero (S.push_injective _)
      (fun _ _ => smul_endDirection_add_eq_zero _) ht ?_ hb hd h1 h2
    rcases le_total p.2 0 with h3 | h3
    exacts [.inl ⟨ha h3, hc h3⟩, .inr ⟨ha' h3, hc' h3⟩]
  · rw [h.eq_push x hx, h'.eq_push x hx, ← add_smul, sub_add_cancel, one_smul, ← h.eq_push x hx]
    exact h.isOutwardField.ne_zero _

/-- **Gluings are unique** up to homology. -/
theorem homologous_of_isGluedField (h : S.IsGluedField u v) (h' : S.IsGluedField u v') :
    SmoothEulerStructure.Homologous (𝓡 3) v v' := by
  refine fun x => ⟨fun t y => (1 - t) • v y + t • v' y, ?_, fun t ht y _ => ⟨?_, fun hy => ?_⟩,
    fun y _ => ⟨by simp, by simp⟩⟩
  · exact Manifold.continuousOn_tangent_smul_add_smul
      (h.isOutwardField.contMDiff.continuous.comp continuous_snd).continuousOn
      (h'.isOutwardField.contMDiff.continuous.comp continuous_snd).continuousOn
      (continuous_const.sub continuous_fst).continuousOn continuous_fst.continuousOn
  · exact segment_ne_zero h h' ht y
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim

/-- The negative of a gluing is not a gluing of the same fields. -/
theorem not_isGluedField_neg [Nonempty M.carrier] (h : S.IsGluedField u v) :
    ¬ S.IsGluedField u fun x => -v x := by
  intro h'
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  refine segment_ne_zero h h' (t := 1 / 2) ⟨by norm_num, by norm_num⟩ y ?_
  have key (e : EuclideanSpace ℝ (Fin 3)) : (1 - 1 / 2 : ℝ) • e + (1 / 2 : ℝ) • -e = 0 := by
    module
  exact key _

end General

/-- The fields of two solid tori are glued to a field on the 3-sphere. -/
theorem exists_isGluedField_threeSphere : ∃ u v, CliffordSplitting.splitting.IsGluedField u v := by
  obtain ⟨w, h1, h2, h3⟩ := exists_field_greatCircleComplement
  exact ⟨fun _ => w, exists_gluing
    (fun _ => isOutwardField_of_eq_line h1 h2 ⟨-1, fun _ => h3⟩) fun _ _ => h3⟩

end Published3.TorusEndedManifold.TorusSplitting
