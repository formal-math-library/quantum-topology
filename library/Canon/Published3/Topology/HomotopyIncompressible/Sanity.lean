/-
Tests of incompressibility up to homotopy.
-/
import Canon.Published3.Topology.HomotopyIncompressible
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Manifold3.Incompressible

/-!
# Incompressible up to homotopy, tested

The condition follows from the one by discs, and for a torus the two agree.  A level torus of the
thickened torus satisfies it, as does every retract of the space; the boundary torus of a solid
torus does not, because of a meridian disc.
-/

namespace Published3.HomotopyIncompressibleSanity

open Metric Topology

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- If the boundary of every compressing disc bounds a disc in `S`, then it is contractible. -/
theorem of_isLoopIncompressible (h : Manifold3.IsLoopIncompressible S) :
    IsHomotopyIncompressible S :=
  fun d hd hS => (h d hd hS).isContractibleCurve

/-- For a torus the condition is the one by discs. -/
theorem iff_isLoopIncompressible_of_torus (e : S ≃ₜ Circle × Circle) :
    IsHomotopyIncompressible S ↔ Manifold3.IsLoopIncompressible S := by
  refine ⟨fun h d hd hS => ?_, of_isLoopIncompressible⟩
  have h1 := h d hd hS
  rwa [← Surface.isContractibleCurve_image_homeomorph e, ← Surface.boundsDisk_torus_iff,
    Surface.boundsDisk_image_homeomorph] at h1

/-- A retract of the space satisfies the condition. -/
theorem of_retraction (r : C(M, S)) (hr : ∀ x : S, r x = x) : IsHomotopyIncompressible S := by
  intro d hd hS
  have hm (u : Circle) : d ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ ∈ S := by
    rw [← Set.mem_preimage, hS]
    exact u.norm_coe
  have hi : IsEmbedding fun u : Circle =>
      (⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ : closedBall (0 : ℂ) 1) :=
    IsEmbedding.of_comp (by fun_prop) continuous_subtype_val (IsEmbedding.subtypeVal (X := ℂ))
  let γ : C(Circle, S) := ⟨fun u => ⟨_, hm u⟩, (hd.continuous.comp hi.continuous).subtype_mk _⟩
  refine ⟨γ, (hd.comp hi).codRestrict _ _, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, u.norm_coe, rfl⟩
    · rintro ⟨z, hz, hx⟩
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext hx⟩
  · have h : γ = (r.comp ⟨d, hd.continuous⟩).comp ⟨_, hi.continuous⟩ :=
      ContinuousMap.ext fun u => (hr ⟨_, hm u⟩).symm
    have := Circle.contractibleSpace_closedBall
    rw [h]
    exact (Circle.nullhomotopic_of_contractibleSpace _).comp_right _

/-- A level torus of the thickened torus satisfies the condition. -/
theorem levelTorus : IsHomotopyIncompressible {p : (Circle × Circle) × ℝ | p.2 = 0} :=
  of_retraction ⟨fun p => ⟨(p.1, 0), rfl⟩, by fun_prop⟩ fun x => Subtype.ext (Prod.ext rfl x.2.symm)

/-- The boundary torus of the solid torus in `ℂ × S¹` does not satisfy the condition: the meridian
disc `z ↦ (z, 1)` compresses it. -/
theorem not_solidTorus_boundary : ¬ IsHomotopyIncompressible {p : ℂ × Circle | ‖p.1‖ = 1} := by
  intro h
  have hd : IsEmbedding fun z : closedBall (0 : ℂ) 1 => ((z : ℂ), (1 : Circle)) :=
    IsEmbedding.of_comp (by fun_prop) continuous_fst IsEmbedding.subtypeVal
  let γ : C(Circle, {p : ℂ × Circle | ‖p.1‖ = 1}) :=
    ⟨fun u => ⟨((u : ℂ), 1), u.norm_coe⟩, by fun_prop⟩
  let r : C({p : ℂ × Circle | ‖p.1‖ = 1}, Circle) :=
    ⟨fun p => ⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2⟩, by fun_prop⟩
  have hγ : IsEmbedding γ := IsEmbedding.of_comp γ.continuous r.continuous IsEmbedding.id
  refine Surface.not_isContractibleCurve_of_retraction γ hγ r (fun _ => rfl) ?_
  convert h _ hd rfl
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩, u.norm_coe, rfl⟩
  · rintro ⟨z, hz, hp⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext hp⟩

end Published3.HomotopyIncompressibleSanity
