import Canon.Other.Proofs.Lemmas.Topology.DegreeObstruction
import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Homotopy.Contractible

/-!
# Homotopy classes of linear maps of spheres

The inclusion of the unit sphere in a punctured finite-dimensional space is not null-homotopic,
and the map given by an invertible linear map is homotopic to it exactly when the determinant is
positive. In particular spheres are not contractible and no reflection is homotopic to the
identity.
-/

noncomputable section

open Metric Set Filter
open scoped Topology unitInterval

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction of the punctured space onto the unit sphere. -/
def unitSphereRetraction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C({v : E // v ≠ 0}, sphere (0 : E) 1) where
  toFun v := ⟨‖(v : E)‖⁻¹ • (v : E), by simp [norm_smul, norm_ne_zero_iff.2 v.2]⟩
  continuous_toFun := (Continuous.smul ((continuous_subtype_val.norm).inv₀
    fun v ↦ norm_ne_zero_iff.2 v.2) continuous_subtype_val).subtype_mk _

@[simp]
lemma coe_unitSphereRetraction (v : {v : E // v ≠ 0}) :
    (unitSphereRetraction E v : E) = ‖(v : E)‖⁻¹ • (v : E) := rfl

/-- Maps into the punctured space with no segment through the origin are homotopic. -/
lemma homotopic_of_forall_segment {X : Type*} [TopologicalSpace X] (f g : C(X, {v : E // v ≠ 0}))
    (h : ∀ x, ∀ t : I, (1 - (t : ℝ)) • (f x : E) + (t : ℝ) • (g x : E) ≠ 0) : f.Homotopic g :=
  ⟨{ toFun := fun p ↦ ⟨_, h p.2 p.1⟩
     continuous_toFun := Continuous.subtype_mk (by fun_prop) _
     map_zero_left := fun x ↦ Subtype.ext (by simp)
     map_one_left := fun x ↦ Subtype.ext (by simp) }⟩

lemma homotopic_smul_of_pos {X : Type*} [TopologicalSpace X] (f g : C(X, {v : E // v ≠ 0}))
    (c : X → ℝ) (hc : ∀ x, 0 < c x) (hfg : ∀ x, (g x : E) = c x • (f x : E)) : f.Homotopic g := by
  refine homotopic_of_forall_segment f g fun x t ↦ ?_
  rw [hfg, smul_smul, ← add_smul]
  refine smul_ne_zero (ne_of_gt ?_) (f x).2
  rcases t.2.1.eq_or_lt with h | h
  · simp [← h]
  · linarith [mul_pos h (hc x), t.2.2]

/-- A homotopy on the unit sphere, in the punctured space, from the inclusion to `f` gives a
self-map of the whole space equal to the identity far away and to `f` on the ball, without zeros
outside the ball. -/
lemma exists_extension_of_homotopy_o (F₀ F₁ : C(sphere (0 : E) 1, {v : E // v ≠ 0}))
    (h₀ : ∀ u, (F₀ u : E) = u) (H : F₀.Homotopic F₁) {f : E → E} (hf : Continuous f)
    (h₁ : ∀ u, (F₁ u : E) = f u) :
    ∃ G : E → E, Continuous G ∧ (∀ x, 2 ≤ ‖x‖ → G x = x) ∧ (∀ x, ‖x‖ < 1 → G x = f x) ∧
      ∀ x, 1 ≤ ‖x‖ → G x ≠ 0 := by
  classical
  obtain ⟨H⟩ := H
  let g : E → E := fun x ↦ if hx : x = 0 then 0 else
    ‖x‖ • (H (Set.projIcc 0 1 zero_le_one (2 - ‖x‖), unitSphereRetraction E ⟨x, hx⟩) : E)
  have hg : ∀ x, x ≠ 0 → g x ≠ 0 := fun x hx ↦ by
    simpa [g, hx] using (H _).2
  have hgc : ContinuousOn g {x | x ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : {x : E | x ≠ 0}.domRestrict g = fun x : {x : E | x ≠ 0} ↦ ‖(x : E)‖ •
        (H (Set.projIcc 0 1 zero_le_one (2 - ‖(x : E)‖),
          unitSphereRetraction E ⟨x, x.2⟩) : E) := by
      funext x
      simp [g, show (x : E) ≠ 0 from x.2]
    rw [this]
    exact (continuous_subtype_val.norm).smul (continuous_subtype_val.comp <| H.continuous.comp <|
      ((continuous_projIcc.comp (continuous_const.sub continuous_subtype_val.norm)).prodMk
        ((unitSphereRetraction E).continuous.comp (continuous_subtype_val.subtype_mk _))))
  refine ⟨fun x ↦ if ‖x‖ ≤ 1 then f x else g x, ?_, fun x hx ↦ ?_, fun x hx ↦ by simp [hx.le],
    fun x hx ↦ ?_⟩
  · refine continuous_if_le continuous_norm continuous_const hf.continuousOn
      (hgc.mono fun x (hx : (1 : ℝ) ≤ ‖x‖) ↦ norm_pos_iff.1 (by linarith)) fun x hx ↦ ?_
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by simp [hx])
    have hproj : Set.projIcc 0 1 zero_le_one (2 - ‖x‖) = (1 : I) := by
      rw [hx]; norm_num
    simp only [g, dif_neg hx0]
    rw [hproj, H.apply_one, h₁]
    simp [hx]
  · have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
    have hproj : Set.projIcc 0 1 zero_le_one (2 - ‖x‖) = (0 : I) :=
      Set.projIcc_of_le_left _ (by linarith)
    simp [g, hx0, hproj, h₀, show ¬‖x‖ ≤ 1 by linarith, smul_smul, norm_ne_zero_iff.2 hx0]
  · by_cases hx1 : ‖x‖ ≤ 1
    · simp only [hx1, if_true]
      have hu : x ∈ sphere (0 : E) 1 := by simpa using le_antisymm hx1 hx
      exact (h₁ ⟨x, hu⟩) ▸ (F₁ ⟨x, hu⟩).2
    · simp only [hx1, if_false]
      exact hg x (norm_pos_iff.1 (by linarith))

variable [FiniteDimensional ℝ E]

lemma eventually_cocompact_eq_id {G : E → E} (hG : ∀ x, 2 ≤ ‖x‖ → G x = x) :
    ∀ᶠ x in cocompact E, G x = x :=
  Filter.mem_cocompact.2 ⟨closedBall 0 2, isCompact_closedBall 0 2,
    fun x hx ↦ hG x (le_of_lt (by simpa using hx))⟩

/-- The inclusion of the unit sphere in the punctured space is not homotopic to a constant. -/
theorem not_homotopic_const_of_coe_eq (F : C(sphere (0 : E) 1, {v : E // v ≠ 0}))
    (hF : ∀ u, (F u : E) = u) (c : {v : E // v ≠ 0}) :
    ¬ F.Homotopic (ContinuousMap.const _ c) := by
  intro h
  obtain ⟨G, hG, hid, hin, hout⟩ :=
    exists_extension_of_homotopy_o F _ hF h (f := fun _ ↦ (c : E)) continuous_const fun _ ↦ rfl
  obtain ⟨x, hx⟩ := exists_eq_zero_of_eventually_eq_id hG (eventually_cocompact_eq_id hid)
  rcases lt_or_ge ‖x‖ 1 with h1 | h1
  · exact c.2 (by rw [← hin x h1, hx])
  · exact hout x h1 hx

/-- The identity of the unit sphere of a non-trivial space is not null-homotopic. -/
theorem not_nullhomotopic_id_sphere [Nontrivial E] :
    ¬ (ContinuousMap.id (sphere (0 : E) 1)).Nullhomotopic := by
  rintro ⟨c, hc⟩
  let i : C(sphere (0 : E) 1, {v : E // v ≠ 0}) :=
    ⟨fun u ↦ ⟨u, ne_of_mem_sphere u.2 one_ne_zero⟩, continuous_subtype_val.subtype_mk _⟩
  exact not_homotopic_const_of_coe_eq i (fun _ ↦ rfl) (i c)
    (by simpa using (ContinuousMap.Homotopic.refl i).comp hc)

/-- The unit sphere is not contractible; for the trivial space it is empty. -/
theorem not_contractibleSpace_sphere : ¬ ContractibleSpace (sphere (0 : E) 1) := by
  intro h
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain ⟨u⟩ : Nonempty (sphere (0 : E) 1) := inferInstance
    exact ne_of_mem_sphere u.2 one_ne_zero (Subsingleton.elim _ _)
  · exact not_nullhomotopic_id_sphere (E := E) (id_nullhomotopic _)

/-- There is no retraction of the closed unit ball onto the unit sphere. -/
theorem exists_sphere_ne_of_continuous (g : C(closedBall (0 : E) 1, sphere (0 : E) 1)) :
    ∃ u : sphere (0 : E) 1, (g ⟨u, sphere_subset_closedBall u.2⟩ : E) ≠ u := by
  by_contra! h
  have hm : ∀ x : E, 0 < max 1 ‖x‖ := fun x ↦ lt_max_of_lt_left one_pos
  have hc : ∀ x : E, (max 1 ‖x‖)⁻¹ • x ∈ closedBall (0 : E) 1 := fun x ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hm x)), inv_mul_le_one₀ (hm x)]
    exact le_max_right _ _
  let G : E → E := fun x ↦ max 1 ‖x‖ • (g ⟨_, hc x⟩ : E)
  have hG : Continuous G := (continuous_const.max continuous_norm).smul
    (continuous_subtype_val.comp (g.continuous.comp (Continuous.subtype_mk
      (((continuous_const.max continuous_norm).inv₀ fun x ↦ (hm x).ne').smul continuous_id) hc)))
  obtain ⟨x, hx⟩ := exists_eq_zero_of_eventually_eq_id hG (eventually_cocompact_eq_id fun x hx ↦ by
    have hmax : max 1 ‖x‖ = ‖x‖ := max_eq_right (by linarith)
    have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      simp [norm_smul, show ‖x‖ ≠ 0 by linarith]
    have := h ⟨_, hu⟩
    simp only [G, hmax] at this ⊢
    rw [this, smul_smul, mul_inv_cancel₀ (by linarith), one_smul])
  exact smul_ne_zero (hm x).ne' (ne_of_mem_sphere (g _).2 one_ne_zero) hx

/-- If the map of the unit sphere given by a linear map is homotopic in the punctured space to the
inclusion, then the linear map has positive determinant. -/
theorem det_pos_of_homotopic (L : E →L[ℝ] E) (hL : ∀ v, L v = 0 → v = 0)
    (F ι : C(sphere (0 : E) 1, {v : E // v ≠ 0})) (hF : ∀ u, (F u : E) = L u)
    (hι : ∀ u, (ι u : E) = u) (h : F.Homotopic ι) : 0 < L.det := by
  obtain ⟨G, hG, hid, hin, hout⟩ :=
    exists_extension_of_homotopy_o ι F hι h.symm L.continuous hF
  refine det_pos_of_eventually_eq_id hG (eventually_cocompact_eq_id hid) ?_ fun x hx hGx ↦ ?_
  · filter_upwards [ball_mem_nhds (0 : E) one_pos] with x hx
    exact hin x (by simpa using hx)
  · rcases lt_or_ge ‖x‖ 1 with h1 | h1
    · exact hx (hL x (by rw [← hin x h1, hGx]))
    · exact hout x h1 hGx

/-- A linear map with positive determinant gives a map of the unit sphere homotopic in the
punctured space to the inclusion. -/
theorem homotopic_of_det_pos (L : E →L[ℝ] E) (hdet : 0 < L.det)
    (F ι : C(sphere (0 : E) 1, {v : E // v ≠ 0})) (hF : ∀ u, (F u : E) = L u)
    (hι : ∀ u, (ι u : E) = u) : F.Homotopic ι := by
  classical
  let b := Module.finBasis ℝ E
  have hM : 0 < (LinearMap.toMatrix b b (L : E →ₗ[ℝ] E)).det := by
    rwa [LinearMap.det_toMatrix]
  obtain ⟨γ, hγ⟩ := joinedIn_det_ne_zero_one hM
  let Φ : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ →ₗ[ℝ] E →L[ℝ] E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E)).toLinearMap.comp
      (Matrix.toLin b b).toLinearMap
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hne : ∀ (t : I) (u : sphere (0 : E) 1), Φ (γ t) u ≠ 0 := by
    intro t u hu
    have hd : LinearMap.det (Matrix.toLin b b (γ t)) ≠ 0 := by
      rw [LinearMap.det_toLin]; exact hγ t
    have := (LinearMap.equivOfDetNeZero _ hd).injective
      (a₁ := (u : E)) (a₂ := 0) (by simpa [Φ] using hu)
    exact ne_of_mem_sphere u.2 one_ne_zero this
  refine ⟨{
    toFun := fun p ↦ ⟨Φ (γ p.1) p.2, hne p.1 p.2⟩
    continuous_toFun := Continuous.subtype_mk ?_ _
    map_zero_left := fun u ↦ Subtype.ext ?_
    map_one_left := fun u ↦ Subtype.ext ?_ }⟩
  · exact (hΦ.comp (γ.continuous.comp continuous_fst)).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  · simp [hF, γ.source, Φ]
  · simp [hι, γ.target, Φ]

/-- The map of the unit sphere given by an invertible linear map is homotopic in the punctured
space to the inclusion exactly when the determinant is positive. -/
theorem homotopic_iff_det_pos (L : E →L[ℝ] E) (F ι : C(sphere (0 : E) 1, {v : E // v ≠ 0}))
    (hF : ∀ u, (F u : E) = L u) (hι : ∀ u, (ι u : E) = u) :
    F.Homotopic ι ↔ 0 < L.det := by
  refine ⟨det_pos_of_homotopic L (fun v hv ↦ ?_) F ι hF hι,
    fun h ↦ homotopic_of_det_pos L h F ι hF hι⟩
  by_contra hv0
  have := (F (unitSphereRetraction E ⟨v, hv0⟩)).2
  simp [hF, hv] at this

end Canon
