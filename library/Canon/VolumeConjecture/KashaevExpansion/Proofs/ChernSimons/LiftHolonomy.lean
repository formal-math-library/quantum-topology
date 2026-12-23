/-
The homomorphism of a lift of a map between hyperbolic manifolds.
-/
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Hyperbolic.StructureTransport

/-!
# The homomorphism of a lift

A continuous map `f` between spaces with complete structures lifts to a map `D` of hyperbolic
space.  Every lift is equivariant for a homomorphism of the groups; it is surjective when every
loop at one point of the image is homotopic to the image of a loop, and it kills the elements
whose loops have null-homotopic images.

## Main results

* `VolumeConjecture.Expansion.exists_lift`
* `VolumeConjecture.Expansion.exists_monoidHom_of_lift`
* `VolumeConjecture.Expansion.surjective_of_lift`
* `VolumeConjecture.Expansion.eq_one_of_lift_of_nullhomotopic`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S₀ : CompleteStructure X}
  {S : CompleteStructure Y}

/-- Two paths from one point whose projections are homotopic end at one point. -/
theorem eq_of_homotopic_proj {q a b : UpperHalfSpace} (P : Path q a) (Q : Path q b)
    (h : ((⟨S.proj, S.proj_isQuotientCoveringMap.isCoveringMap.continuous⟩ :
      C(UpperHalfSpace, Y)).comp P.toContinuousMap).HomotopicRel
      ((⟨S.proj, S.proj_isQuotientCoveringMap.isCoveringMap.continuous⟩ :
      C(UpperHalfSpace, Y)).comp Q.toContinuousMap) {0, 1}) : a = b := by
  have hc := S.proj_isQuotientCoveringMap.isCoveringMap
  have := hc.liftPath_apply_one_eq_of_homotopicRel h q (congrArg S.proj P.source)
    (congrArg S.proj Q.source)
  rw [← (hc.eq_liftPath_iff' (Γ := P.toContinuousMap) _).2 ⟨rfl, P.source⟩,
    ← (hc.eq_liftPath_iff' (Γ := Q.toContinuousMap) _).2 ⟨rfl, Q.source⟩] at this
  exact P.target.symm.trans (this.trans Q.target)

/-- An element of the group is determined by its value at one point. -/
theorem eq_of_apply_eq {δ δ' : S.Γ} {q : UpperHalfSpace}
    (h : (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q = (δ' : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) :
    δ = δ' := by
  have h1 : (δ'⁻¹ * δ : S.Γ).1 q = q := by
    show δ'.1⁻¹ (δ.1 q) = q
    rw [h, IsometryEquiv.inv_apply_self]
  exact (inv_mul_eq_one.1 (Subtype.ext (S.free _ (δ'⁻¹ * δ).2 _ h1))).symm

/-- A continuous map lifts to hyperbolic space through two points over corresponding points. -/
theorem exists_lift (f : C(X, Y)) {p₀ q₀ : UpperHalfSpace} (h : S.proj q₀ = f (S₀.proj p₀)) :
    ∃ D : C(UpperHalfSpace, UpperHalfSpace), D p₀ = q₀ ∧ ∀ p, S.proj (D p) = f (S₀.proj p) := by
  obtain ⟨D, ⟨h0, hD⟩, -⟩ :=
    S.proj_isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts
      (f.comp ⟨S₀.proj, S₀.proj_isQuotientCoveringMap.isCoveringMap.continuous⟩) p₀ q₀ h
  exact ⟨D, h0, congrFun hD⟩

variable {f : C(X, Y)} {D : UpperHalfSpace → UpperHalfSpace}

/-- A lift is equivariant for a homomorphism of the groups. -/
theorem exists_monoidHom_of_lift (hD : Continuous D) (hl : ∀ p, S.proj (D p) = f (S₀.proj p)) :
    ∃ ρ : S₀.Γ →* S.Γ, ∀ (γ : S₀.Γ) p, D ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (ρ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (D p) := by
  have hc := S₀.proj_isQuotientCoveringMap
  have hc' := S.proj_isQuotientCoveringMap
  set p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  have hdeck : ∀ (γ : S₀.Γ) p, S.proj (D ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) =
      S.proj (D p) := fun γ p => by
    rw [hl, hl, show S₀.proj (γ.1 p) = S₀.proj p from hc.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩]
  have hex : ∀ γ : S₀.Γ, ∃ δ : S.Γ, ∀ p, D ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (D p) := fun γ => by
    obtain ⟨δ, hδ⟩ := hc'.apply_eq_iff_mem_orbit.1 (hdeck γ p₀)
    exact ⟨δ, congrFun (hc'.isCoveringMap.eq_of_comp_eq (hD.comp γ.1.continuous)
      (δ.1.continuous.comp hD) (funext fun p => (hdeck γ p).trans
        (hc'.apply_eq_iff_mem_orbit.2 ⟨δ, rfl⟩).symm) p₀ hδ.symm)⟩
  choose e he using hex
  refine ⟨MonoidHom.mk' e fun γ γ' => eq_of_apply_eq (q := D p₀) ?_, he⟩
  rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, ← he, ← he, ← he]
  rfl

/-- The homomorphism of a lift is onto when every loop at the image of one point is homotopic to
the image of a loop. -/
theorem surjective_of_lift (hD : Continuous D) (hl : ∀ p, S.proj (D p) = f (S₀.proj p))
    {ρ : S₀.Γ →* S.Γ} (hρ : ∀ (γ : S₀.Γ) p, D ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (ρ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (D p)) {x₀ : X}
    (hloop : ∀ b : Path (f x₀) (f x₀), ∃ a : Path x₀ x₀, (a.map f.continuous).Homotopic b) :
    Function.Surjective ρ := by
  intro δ
  have hc := S₀.proj_isQuotientCoveringMap
  have hc' := S.proj_isQuotientCoveringMap
  obtain ⟨p₀, rfl⟩ := hc.surjective x₀
  set P : Path (D p₀) ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (D p₀)) :=
    PathConnectedSpace.somePath _ _
  have hP : S.proj ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (D p₀)) = S.proj (D p₀) :=
    hc'.apply_eq_iff_mem_orbit.2 ⟨δ, rfl⟩
  obtain ⟨a, ha⟩ := hloop ((P.map hc'.isCoveringMap.continuous).cast (hl p₀).symm
    ((hl p₀).symm.trans hP.symm))
  set A := hc.isCoveringMap.liftPath a.toContinuousMap p₀ a.source
  have hA : S₀.proj ∘ A = a := hc.isCoveringMap.liftPath_lifts _ _ _
  have hA0 : A 0 = p₀ := hc.isCoveringMap.liftPath_zero _ _ _
  obtain ⟨γ, hγ⟩ := hc.apply_eq_iff_mem_orbit.1
    ((congrFun hA 1).trans a.target)
  refine ⟨γ, eq_of_apply_eq (q := D p₀) ((hρ γ p₀).symm.trans ?_)⟩
  let Q : Path (D p₀) (D ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀)) :=
    { toFun := D ∘ A
      continuous_toFun := hD.comp A.continuous
      source' := congrArg D hA0
      target' := congrArg D hγ.symm }
  have hQ : ∀ t, S.proj (Q t) = f (a t) := fun t =>
    (hl _).trans (congrArg f (congrFun hA t))
  refine eq_of_homotopic_proj (S := S) Q P ?_
  obtain ⟨H⟩ := ha
  exact ⟨ContinuousMap.HomotopyRel.cast H (ContinuousMap.ext fun t => (hQ t).symm)
    (ContinuousMap.ext fun t => rfl)⟩

/-- The homomorphism of a lift kills the elements whose loops have null-homotopic images. -/
theorem eq_one_of_lift_of_nullhomotopic (hD : Continuous D)
    (hl : ∀ p, S.proj (D p) = f (S₀.proj p))
    {ρ : S₀.Γ →* S.Γ} (hρ : ∀ (γ : S₀.Γ) p, D ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (ρ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (D p)) {γ : S₀.Γ} {p : UpperHalfSpace}
    (P : Path p ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p))
    {b : Path (f (S₀.proj p)) (f (S₀.proj p))}
    (hb : ∀ t, b t = f (S₀.proj (P t))) (hnull : b.Homotopic (Path.refl _)) : ρ γ = 1 := by
  have hc' := S.proj_isQuotientCoveringMap
  refine eq_of_apply_eq (q := D p) ((hρ γ p).symm.trans ?_)
  let Q : Path (D p) (D ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) := P.map hD
  refine eq_of_homotopic_proj (S := S) Q (Path.refl (D p)) ?_
  obtain ⟨H⟩ := hnull
  exact ⟨ContinuousMap.HomotopyRel.cast H
    (ContinuousMap.ext fun t => (hb t).trans (hl _).symm)
    (ContinuousMap.ext fun t => (hl p).symm)⟩

end VolumeConjecture.Expansion

end
