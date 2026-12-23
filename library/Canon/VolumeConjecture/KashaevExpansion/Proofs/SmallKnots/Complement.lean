/-
Oriented complements of knots carried by diffeomorphisms of the sphere.
-/
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Manifold.Orientation.Sphere

/-!
# Oriented complements of knots

A diffeomorphism of the 3-sphere that carries one link onto another restricts to the complements,
and keeps hyperbolicity.  It respects the orientations of the complements as it does those of the
sphere; the one at the end of an isotopy preserves them.

## Main results

* `VolumeConjecture.Expansion.exists_complement_diffeomorph`
* `VolumeConjecture.Expansion.preserves_complement`
* `VolumeConjecture.Expansion.exists_diffeomorph_of_isotopicB`
* `VolumeConjecture.Expansion.isHyperbolic_of_homeomorph`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Metric Function Manifold

namespace Manifold

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a jointly `C¹` family of maps, preserving orientation is an open condition on the parameter
and the point. -/
private theorem Orientation.PreservesAt.eventually_family_prod [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {p₀ : ℝ × M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f))
    (h : o.PreservesAt o' (f p₀.1) p₀.2) :
    ∀ᶠ p : ℝ × M in 𝓝 p₀, o.PreservesAt o' (f p.1) p.2 := by
  have a1 : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I) (𝓘(ℝ, ℝ).prod I) 1
      (Prod.fst : (ℝ × M) × M → ℝ × M) := contMDiff_fst
  have a2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (Prod.fst : ℝ × M → ℝ) := contMDiff_fst
  have a3 : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I) I 1
      (Prod.snd : (ℝ × M) × M → M) := contMDiff_snd
  have a4 := hf.comp ((a2.comp a1).prodMk a3)
  have hF : ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod I) I' 1
      (Function.uncurry fun p : ℝ × M => f p.1) (p₀, p₀.2) := a4 (p₀, p₀.2)
  have hD : ContinuousAt (inTangentCoordinates I I' (fun p : ℝ × M => p.2)
      (fun p => f p.1 p.2) (fun p => mfderiv I I' (f p.1) p.2) p₀) p₀ :=
    (ContMDiffAt.mfderiv (m := 0) (fun p : ℝ × M => f p.1) (fun p : ℝ × M => p.2) hF
      contMDiffAt_snd le_rfl).continuousAt
  have hc : ContinuousAt (fun p : ℝ × M => f p.1 p.2) p₀ := hf.continuous.continuousAt
  have hs : ContinuousAt (fun p : ℝ × M => p.2) p₀ := continuousAt_snd
  have hx₀ : p₀.2 ∈ (chartAt H p₀.2).source := mem_chart_source H p₀.2
  have hxx : p₀.2 ∈ (extChartAt I p₀.2).source := mem_extChartAt_source p₀.2
  have hfx₀ : f p₀.1 p₀.2 ∈ (chartAt H' (f p₀.1 p₀.2)).source :=
    mem_chart_source H' (f p₀.1 p₀.2)
  have hD₀ : inTangentCoordinates I I' (fun p : ℝ × M => p.2) (fun p => f p.1 p.2)
      (fun p => mfderiv I I' (f p.1) p.2) p₀ p₀ = mfderiv I I' (f p₀.1) p₀.2 := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun p : ℝ × M => p.2)
      (fun p => f p.1 p.2) (fun p => mfderiv I I' (f p.1) p.2) (x₀ := p₀) (x := p₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I p₀.2 p₀.2 p₀.2 v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f p₀.1 p₀.2) (f p₀.1 p₀.2) (f p₀.1 p₀.2) u = u :=
      fun u => tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f p₀.1) p₀.2) h1)
  have h3 : ∀ᶠ p in 𝓝 p₀, CarriesOrientation (E := E) (E' := E') (o.toFun p₀.2)
      (o'.toFun (f p₀.1 p₀.2)) (inTangentCoordinates I I' (fun p : ℝ × M => p.2)
        (fun p => f p.1 p.2) (fun p => mfderiv I I' (f p.1) p.2) p₀ p) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h4 : ∀ᶠ p : ℝ × M in 𝓝 p₀, p.2 ∈ (chartAt H p₀.2).source :=
    hs.eventually ((chartAt H p₀.2).open_source.mem_nhds hx₀)
  have h5 : ∀ᶠ p : ℝ × M in 𝓝 p₀, f p.1 p.2 ∈ (chartAt H' (f p₀.1 p₀.2)).source :=
    hc.eventually ((chartAt H' (f p₀.1 p₀.2)).open_source.mem_nhds hfx₀)
  have h6 := hs.eventually (o.locally_const p₀.2)
  have h7 := hc.eventually (o'.locally_const (f p₀.1 p₀.2))
  filter_upwards [h3, h4, h5, h6, h7] with p hp3 hp4 hp5 hp6 hp7
  obtain ⟨A, hA, hAo⟩ := hp6
  obtain ⟨B', hB', hB'o⟩ := hp7
  have hDx : ∀ v, inTangentCoordinates I I' (fun p : ℝ × M => p.2) (fun p => f p.1 p.2)
      (fun p => mfderiv I I' (f p.1) p.2) p₀ p (A v) = B' (mfderiv I I' (f p.1) p.2 v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun p : ℝ × M => p.2)
      (fun p => f p.1 p.2) (fun p => mfderiv I I' (f p.1) p.2) (x₀ := p₀) (x := p) hp4 hp5
    have hAv : A v = tangentCoordChange I p.2 p₀.2 p.2 v := hA v
    have h8 : tangentCoordChange I p₀.2 p.2 p.2 (A v) = v := by
      rw [hAv]
      exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _,
        by rw [extChartAt_source]; exact hp4⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))
    have h9 : inTangentCoordinates I I' (fun p : ℝ × M => p.2) (fun p => f p.1 p.2)
        (fun p => mfderiv I I' (f p.1) p.2) p₀ p (A v) =
        tangentCoordChange I' (f p.1 p.2) (f p₀.1 p₀.2) (f p.1 p.2)
          (mfderiv I I' (f p.1) p.2 (tangentCoordChange I p₀.2 p.2 p.2 (A v))) :=
      congrArg (fun L : E →L[ℝ] E' => L (A v)) key
    exact h9.trans ((congrArg (fun u : E => tangentCoordChange I' (f p.1 p.2) (f p₀.1 p₀.2)
      (f p.1 p.2) (mfderiv I I' (f p.1) p.2 u)) h8).trans
      (hB' (mfderiv I I' (f p.1) p.2 v)).symm)
  exact CarriesOrientation.of_conj (E := E) (E' := E') A B' hAo hB'o hp3 hDx

end Manifold

namespace VolumeConjecture.Expansion

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- A diffeomorphism of the sphere that carries a link onto another restricts to the
complements. -/
theorem exists_complement_diffeomorph
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hg : g '' L.carrier = L'.carrier) :
    ∃ φ : ↥L.complement ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ↥L'.complement,
      ∀ x, (φ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = g x := by
  have h1 : ∀ x : ↥L.complement, g x ∈ L'.complement := fun x hx => by
    obtain ⟨y, hy, e⟩ := hg.ge (show g x ∈ L'.carrier from hx)
    exact x.2 (g.injective e ▸ hy)
  have h2 : ∀ y : ↥L'.complement, g.symm y ∈ L.complement := fun y hy =>
    y.2 (hg ▸ ⟨_, hy, g.apply_symm_apply _⟩)
  exact ⟨{ toFun := fun x => ⟨g x, h1 x⟩
           invFun := fun y => ⟨g.symm y, h2 y⟩
           left_inv := fun x => Subtype.ext (g.symm_apply_apply _)
           right_inv := fun y => Subtype.ext (g.apply_symm_apply _)
           contMDiff_toFun := by
             rw [← ContMDiff.subtypeVal_comp_iff]
             exact g.contMDiff.comp contMDiff_subtype_val
           contMDiff_invFun := by
             rw [← ContMDiff.subtypeVal_comp_iff]
             exact g.symm.contMDiff.comp contMDiff_subtype_val },
    fun x => rfl⟩

/-- The restriction of a diffeomorphism of the sphere to the complements respects their
orientations as the diffeomorphism respects those of the sphere. -/
theorem preserves_complement
    {s s' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hgo : s.Preserves s' g)
    {φ : ↥L.complement ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ↥L'.complement}
    (hφ : ∀ x, (φ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = g x)
    {oU : Manifold.Orientation (𝓡 3) ↥L.complement}
    {oU' : Manifold.Orientation (𝓡 3) ↥L'.complement}
    (hU : oU.Preserves s Subtype.val) (hU' : oU'.Preserves s' Subtype.val) :
    oU.Preserves oU' φ := by
  have h1 := Manifold.Orientation.preserves_comap oU' φ (φ.contMDiff.of_le (by simp))
    fun x => (φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hcomp : ∀ x, Manifold.Orientation.PreservesAt _ s' (Subtype.val ∘ φ) x := fun x =>
    (hU' (φ x)).comp (h1 x) ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (φ.contMDiff.mdifferentiable (by simp) _)
  have h3 : oU.Preserves s' (g ∘ Subtype.val) := fun x =>
    (hgo x.1).comp (hU x) (g.contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
  rw [show (Subtype.val ∘ φ : ↥L.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
    g ∘ Subtype.val from funext hφ] at hcomp
  rwa [Manifold.Orientation.Preserves.eq_left h3 hcomp]

/-- A smooth family of diffeomorphisms of the sphere respects orientations at every time when it
does so at time zero. -/
private theorem preserves_of_diffeomorph_family
    {o o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) 1 (Function.uncurry fun t x => ψ t x))
    (h : o.Preserves o' (ψ 0)) (t : ℝ) : o.Preserves o' (ψ t) := by
  have hev : ∀ (p : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (t₀ : ℝ), p.Preserves o' (ψ t₀) → ∀ᶠ t in 𝓝 t₀, p.Preserves o' (ψ t) := by
    intro p t₀ hp
    have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        p.PreservesAt o' (ψ t) x :=
      isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        Manifold.Orientation.PreservesAt.eventually_family_prod (f := fun t => ψ t)
          (p₀ := (t₀, x)) hψ (hp x)
    exact h1.mono fun t ht x => ht x (Set.mem_univ x)
  have hcl : IsClopen {t | o.Preserves o' (ψ t)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun t₀ ht₀ => ?_),
      isOpen_iff_eventually.2 fun t₀ ht₀ => hev o t₀ ht₀⟩
    have h1 := Manifold.Orientation.preserves_comap o' (ψ t₀)
      ((ψ t₀).contMDiff.of_le (by simp))
      fun x => ((ψ t₀).mfderivToContinuousLinearEquiv (by simp) x).bijective
    refine (hev _ t₀ h1).mono fun s hs hs' => ht₀ ?_
    have hs'' : o.Preserves o' (ψ s) := hs'
    show o.Preserves o' (ψ t₀)
    rw [Manifold.Orientation.Preserves.eq_left hs'' hs]
    exact h1
  have hu := hcl.eq_univ ⟨0, h⟩
  exact hu.ge (Set.mem_univ t)

/-- Isotopic links differ by a diffeomorphism of the sphere that preserves its orientation. -/
theorem exists_diffeomorph_of_isotopicB
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' L.carrier = L'.carrier := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_diffeomorph_family_sphere
  refine ⟨ψ 1, preserves_of_diffeomorph_family (ψ := ψ) (hψ.of_le (by simp)) ?_ 1,
    Knot.Link.image_carrier_eq_of_forall h1⟩
  rw [h0]
  exact fun x => Manifold.Orientation.preserves_diffeomorph_refl _ x

/-- Hyperbolicity depends only on the complement as a space. -/
theorem isHyperbolic_of_homeomorph (e : ↥L.complement ≃ₜ ↥L'.complement) (h : L.IsHyperbolic) :
    L'.IsHyperbolic := by
  obtain ⟨S, hΓ, hvol⟩ := h
  exact ⟨S.transport e.symm, hΓ, hvol⟩

end VolumeConjecture.Expansion

end
