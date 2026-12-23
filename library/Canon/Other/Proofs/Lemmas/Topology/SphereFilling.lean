import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Filling of spheres by vanishing homotopy groups

When the `n`-th homotopy group of a space at a point vanishes, a map of the `n`-sphere whose image
contains the point is null-homotopic, and so a map on the frontier of a convex body of dimension
`n + 1` extends to the body.

## Main statements

* `Canon.nullhomotopic_of_subsingleton_homotopyGroup`
* `Canon.exists_extension_of_convex`
-/

noncomputable section

open Set Metric
open scoped Topology Topology.Homotopy unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A map of the sphere through a point at which the homotopy group of that degree vanishes is
null-homotopic. -/
theorem nullhomotopic_of_subsingleton_homotopyGroup {n : ℕ} [NeZero n] {x₀ : X}
    (hπ : Subsingleton (π_ n X x₀)) (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X))
    (hx : x₀ ∈ range f) : f.Nullhomotopic := by
  obtain ⟨c, q, hsurj, hinj⟩ := exists_cube_collapse n
  obtain ⟨v, rfl⟩ := hx
  let L := (ℝ ∙ ((c : EuclideanSpace ℝ (Fin (n + 1))) - v))ᗮ.reflection
  have hmem : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      L w ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun w => by simp
  let ψ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨fun w => ⟨L w, hmem w⟩, by fun_prop⟩
  have hψ : ψ c = v := Subtype.ext (Submodule.reflection_sub (by simp))
  have hψψ : f = (f.comp ψ).comp ψ := ContinuousMap.ext fun w =>
    congrArg f (Subtype.ext (Submodule.reflection_reflection _ _).symm)
  let fq : GenLoop (Fin n) X (f v) :=
    ⟨(f.comp ψ).comp q.1, fun y hy ↦ by
      show f (ψ (q y)) = f v
      rw [show q y = c from q.2 y hy, hψ]⟩
  obtain ⟨H⟩ := Quotient.exact
    (hπ.elim (Quotient.mk _ fq) (Quotient.mk _ GenLoop.const))
  let Q : C(I × (Fin n → I), I × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨fun p ↦ (p.1, q p.2), by fun_prop⟩
  have hQ : Topology.IsQuotientMap Q :=
    Topology.IsQuotientMap.of_surjective_continuous
      (fun p ↦ by obtain ⟨y, hy⟩ := hsurj p.2; exact ⟨(p.1, y), Prod.ext rfl hy⟩) Q.continuous
  have hfac : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, y⟩ ⟨t', z⟩ h
    obtain ⟨rfl, hq⟩ : t = t' ∧ q y = q z := Prod.ext_iff.1 h
    rcases hinj y z hq with rfl | ⟨hy, hz⟩
    · rfl
    · exact (H.eq_fst t hy).trans
        ((congrArg (fun w => f (ψ w)) hq).trans (H.eq_fst t hz).symm)
  have hnull : (f.comp ψ).Nullhomotopic := by
    refine ⟨f v, ⟨{ toContinuousMap := hQ.lift H.toContinuousMap hfac
                    map_zero_left := fun w ↦ ?_
                    map_one_left := fun w ↦ ?_ }⟩⟩
    all_goals
      obtain ⟨y, rfl⟩ := hsurj w
      refine (DFunLike.congr_fun (hQ.lift_comp H.toContinuousMap hfac) (_, y)).trans ?_
    · exact H.map_zero_left y
    · exact H.map_one_left y
  rw [hψψ]
  exact hnull.comp_left ψ

/-- A null-homotopic map on the unit sphere extends to the closed ball. -/
theorem exists_extension_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nonempty (sphere (0 : E) 1)] {f : C(sphere (0 : E) 1, X)} (hf : f.Nullhomotopic) :
    ∃ F : C(closedBall (0 : E) 1, X), ∀ v : sphere (0 : E) 1,
      F ⟨v, sphere_subset_closedBall v.2⟩ = f v := by
  classical
  obtain ⟨x, ⟨H⟩⟩ := hf
  obtain ⟨v₀⟩ := ‹Nonempty (sphere (0 : E) 1)›
  let dir : E → sphere (0 : E) 1 := fun w =>
    if h : w = 0 then v₀ else ⟨‖w‖⁻¹ • w, by simp [norm_smul, h]⟩
  have hdir : ∀ w : E, w ≠ 0 → ContinuousAt dir w := fun w hw => by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine ContinuousAt.congr (f := fun w : E => ‖w‖⁻¹ • w) ?_ ?_
    · exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw)).smul continuousAt_id
    · filter_upwards [isOpen_ne.mem_nhds hw] with z hz
      simp [dir, dif_neg hz]
  let τ : closedBall (0 : E) 1 → I := fun w =>
    Set.projIcc 0 1 zero_le_one (2 - 2 * ‖(w : E)‖)
  refine ⟨⟨fun w => if ‖(w : E)‖ ≤ 1 / 2 then x else H (τ w, dir w), ?_⟩, fun v => ?_⟩
  · refine continuous_if_le (by fun_prop) continuous_const continuousOn_const ?_ fun w hw => ?_
    · intro w hw
      have hw0 : (w : E) ≠ 0 := fun h => by
        have : ‖(w : E)‖ = 0 := by rw [h, norm_zero]
        have : (1 : ℝ) / 2 ≤ ‖(w : E)‖ := hw
        linarith
      exact ((map_continuous H).continuousAt.comp
        ((show Continuous τ by fun_prop).continuousAt.prodMk
        ((hdir _ hw0).comp continuous_subtype_val.continuousAt))).continuousWithinAt
    · have : τ w = 1 := by simp [τ, hw]; norm_num
      rw [this, H.apply_one, ContinuousMap.const_apply]
  · have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have hv0 : (v : E) ≠ 0 := fun h => by simp [h] at hv
    have hτ : τ ⟨v, sphere_subset_closedBall v.2⟩ = 0 := by simp [τ, hv]
    show (if ‖(v : E)‖ ≤ 1 / 2 then x else _) = _
    rw [if_neg (by rw [hv]; norm_num), hτ, H.apply_zero]
    exact congrArg f (Subtype.ext (by simp [dir, hv0, hv]))

/-- A map on the frontier of a convex body of dimension `n + 1` through a point at which the `n`-th
homotopy group vanishes extends to the body. -/
theorem exists_extension_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} [NeZero n] (hE : Module.finrank ℝ E = n + 1) {K : Set E}
    (hc : Convex ℝ K) (hK : IsCompact K) (hne : (interior K).Nonempty) {x₀ : X}
    (hπ : Subsingleton (π_ n X x₀)) (f : C(frontier K, X)) (hx : x₀ ∈ range f) :
    ∃ F : C(K, X), ∀ (v : K) (h : (v : E) ∈ frontier K), F v = f ⟨v, h⟩ := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hc.linear_image L.toLinearEquiv.toLinearMap)
    (by
      show (interior (L.toHomeomorph '' K)).Nonempty
      rw [← Homeomorph.image_interior]
      exact hne.image _)
    (hK.image L.continuous).isBounded
  change h '' closure (L.toHomeomorph '' K) = _ at hcl
  change h '' frontier (L.toHomeomorph '' K) = _ at hfr
  rw [← L.toHomeomorph.image_closure, hK.isClosed.closure_eq] at hcl
  rw [← L.toHomeomorph.image_frontier] at hfr
  let e := L.toHomeomorph.trans h
  have hcl' : e '' K = closedBall 0 1 := by rw [← hcl, image_image]; rfl
  have hfr' : e '' frontier K = sphere 0 1 := by rw [← hfr, image_image]; rfl
  let φ := (e.image (frontier K)).trans (Homeomorph.setCongr hfr')
  have hx' : x₀ ∈ range (f.comp (φ.symm : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      frontier K))) := by
    obtain ⟨w, rfl⟩ := hx
    exact ⟨φ w, congrArg f (φ.symm_apply_apply w)⟩
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    let ⟨v, _⟩ := hx'; ⟨v⟩
  obtain ⟨F, hF⟩ := exists_extension_closedBall
    (nullhomotopic_of_subsingleton_homotopyGroup hπ _ hx')
  refine ⟨F.comp ⟨fun v => ⟨e v, hcl' ▸ mem_image_of_mem e v.2⟩, by fun_prop⟩, fun v hv => ?_⟩
  refine (hF (φ ⟨v, hv⟩)).trans ?_
  exact congrArg f (φ.symm_apply_apply ⟨v, hv⟩)

end Canon

end
