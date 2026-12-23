import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointedStandard
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.PuncturedTransport
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LoopDetection
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.SurfaceGroup
import Canon.Other.Proofs.QuantumInvariant.WRT.LinkInManifold
import Canon.Other.Proofs.Skein.GraphKnot
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.GroupTheory.OrderOfElement

/-!
# Images of loop classes on diffeomorphic surfaces

An orientation preserving diffeomorphism carries a push along a loop class to a push along the
image class, so the images of the two classes have finite order together, and the banded knot of
one class to one of the other. So a loop class of a closed surface is replaced by one of the
standard surface that is not killed in the free group of the upper loops.

## Main results

* `Canon.QuantumRep.exists_isSurfaceGroupImage_map`: finite order is carried over;
* `Canon.QuantumRep.exists_standardSurface_loop`: the reduction to the standard surface.
-/

noncomputable section

open Set Canon.MarkedTransport
open scoped Manifold ContDiff

namespace Canon

/-- A diffeomorphism carries a push to a push along the image class. -/
theorem IsPointPush.conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    {x₀ : M} {y₀ : M'} {γ : FundamentalGroup M x₀} {φ : M ≃ₘ⟮I, I⟯ M}
    (h : IsPointPush x₀ γ φ) (Θ : M ≃ₘ⟮I, I⟯ M') (hx : Θ x₀ = y₀) :
    IsPointPush y₀ (FundamentalGroup.mapOfEq ⟨Θ, Θ.continuous⟩ hx γ)
      (Θ.symm.trans (φ.trans Θ)) := by
  obtain ⟨Φ, hΦ, h0, h1, hb, p, hp, rfl⟩ := h
  refine ⟨fun t => Θ.symm.trans ((Φ t).trans Θ),
    Θ.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (Θ.symm.contMDiff.comp contMDiff_snd))),
    fun x => by simp [h0], fun x => by simp [h1], fun t x hx' => ?_,
    (p.map Θ.continuous).cast hx.symm hx.symm, fun t => ?_,
    by rw [FundamentalGroup.mapOfEq_apply]; rfl⟩
  · obtain ⟨z, hz, rfl⟩ := (Θ.image_boundary (by simp)).symm ▸ hx'
    simp [hb t z hz]
  · have : Θ.symm y₀ = x₀ := by rw [← hx, Θ.symm_apply_apply]
    simp [hp, this]

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation I M'}

/-- If the image of a loop class has finite order, so has the image of the class carried by an
orientation preserving diffeomorphism. -/
theorem exists_isSurfaceGroupImage_map (Θ : M ≃ₘ⟮I, I⟯ M')
    (hΘ : IsOrientationPreserving o o' Θ) {x₀ : M} {y₀ : M'} (hx : Θ x₀ = y₀) {A : ℂˣ}
    {γ : FundamentalGroup M x₀} {ρ} (h : IsSurfaceGroupImage o x₀ A γ ρ) :
    ∃ ρ', IsSurfaceGroupImage o' y₀ A (FundamentalGroup.mapOfEq ⟨Θ, Θ.continuous⟩ hx γ) ρ' ∧
      (IsOfFinOrder ρ → IsOfFinOrder ρ') := by
  obtain ⟨⟨g, hM⟩, hA, φ, f, hP, hf, hρ⟩ := h
  have hs : Θ '' (({x₀} : Finset M) : Set M) = (({y₀} : Finset M') : Set M') := by simp [hx]
  have hmem : ∀ n : suTwoColours (orderOf (A ^ 4)), classEquiv Θ hΘ hs
      (MappingClassGroup.mk o _ f) ∈ colourPreservingSubgroup o' (P := {y₀}) fun _ => (n : ℕ) :=
    fun _ _ => rfl
  refine ⟨fun n => colouredQuantumRepresentation o' ℂ A (P := {y₀}) (fun _ => n) ⟨_, hmem n⟩,
    ⟨⟨g, hM.of_homeomorph Θ.toHomeomorph⟩, hA, Θ.symm.trans (φ.trans Θ),
      markedEquiv Θ hΘ hs f, hP.conj Θ hx,
      fun x => congrArg Θ (hf (Θ.symm x)), fun n => ⟨hmem n, rfl⟩⟩, fun hfin => ?_⟩
  obtain ⟨N, hN, hρN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, funext fun n => AlgEquiv.ext fun y => ?_⟩
  obtain ⟨z, rfl⟩ := colouredMap_surjective Θ hΘ hs ℂ A
    (c := fun _ => n) (c' := fun _ => n) (fun _ _ => rfl) y
  obtain ⟨hn, hn'⟩ := hρ n
  have key : ∀ k : ℕ, (colouredQuantumRepresentation o' ℂ A (P := {y₀}) (fun _ => n)
      ⟨_, hmem n⟩ ^ k) (colouredMap Θ hΘ hs ℂ A (fun _ _ => rfl) z) =
        colouredMap Θ hΘ hs ℂ A (fun _ _ => rfl) ((ρ n ^ k) z) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' _ k, pow_succ' (ρ n) k, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hn']
      exact colouredQuantumRepresentation_classEquiv Θ hΘ hs ℂ A (fun _ _ => rfl) hn _ _
  rw [Pi.pow_apply, key N]
  show colouredMap Θ hΘ hs ℂ A _ ((ρ ^ N) n z) = _
  rw [hρN]
  rfl

end QuantumRep

namespace QuantumRep

open StandardSurface HandlebodyProfile

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- A non-trivial loop class of a closed surface with a banded knot in a three-manifold is
replaced by one of the standard surface, not killed by a given map to the free group of the upper
loops, with a knot presented by the same diagram and with images of finite order where the given
class has them. -/
theorem exists_standardSurface_loop {o : ManifoldOrientation (𝓡 2) M} {g : ℕ}
    (hM : IsSurfaceOfType g 0 M) {x₀ : M} {γ : FundamentalGroup M x₀}
    {W : FundamentalGroup (Surface g) (base g) →* FreeGroup (Fin g)}
    (hW : ∀ k : Fin g, W ((loops g).x k) = FreeGroup.of k ∧ W ((loops g).s k) = 1)
    {N : ClosedOrientedManifold 3} (e : (M × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (o.prod TQFT.circleOrientation) N.orientation e)
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (M × Circle)} (hL : IsGraphKnot x₀ γ L)
    {D : LinkDiagram} {S : Finset D.Component}
    (hD : N.IsLinkPresentedBy (L.map e.contMDiff e.injective
      fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective) D S)
    (hγ : γ ≠ 1) :
    ∃ (γ' : FundamentalGroup (Surface g) (base g))
      (e' : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
      (L' : FramedLink ((𝓡 2).prod (𝓡 1)) (Surface g × Circle)),
      W γ' ≠ 1 ∧ IsOrientationPreserving
          ((StandardCollar.orientation g).prod TQFT.circleOrientation) N.orientation e' ∧
        IsGraphKnot (base g) γ' L' ∧
        N.IsLinkPresentedBy (L'.map e'.contMDiff e'.injective
          fun x => (e'.mfderivToContinuousLinearEquiv (by simp) x).injective) D S ∧
        ∀ A : ℂˣ, 2 ≤ orderOf (A ^ 4) →
          (∃ ρ, IsSurfaceGroupImage o x₀ A γ ρ) ∧
            ∀ ρ, IsSurfaceGroupImage o x₀ A γ ρ → IsOfFinOrder ρ →
              ∃ ρ', IsSurfaceGroupImage (StandardCollar.orientation g) (base g) A γ' ρ' ∧
                IsOfFinOrder ρ' := by
  obtain ⟨Θ, hΘ, hQ⟩ := exists_diffeomorph_standardSurface_image_eq o hM
    (P := {x₀}) (Q := {base g}) rfl
  have hx : Θ.symm x₀ = base g := by
    have : Θ (base g) = x₀ := by simpa using hQ
    rw [← this, Θ.symm_apply_apply]
  let γ₁ := FundamentalGroup.mapOfEq ⟨Θ.symm, Θ.symm.continuous⟩ hx γ
  have hγ₁ : γ₁ ≠ 1 := fun h => hγ (by
    have h' := congrArg (FundamentalGroup.mapOfEq ⟨Θ, Θ.continuous⟩
      (show Θ (base g) = x₀ by rw [← hx, Θ.apply_symm_apply])) h
    rw [map_one] at h'
    refine Eq.trans ?_ h'
    simp only [γ₁, FundamentalGroup.mapOfEq_apply]
    induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
      (Θ.apply_symm_apply (p t)).symm)))
  obtain ⟨φ, hb, hφ, -, hne⟩ := exists_map_loopAction_ne_one hW hγ₁
  let Ψ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g := Θ.symm.trans φ
  have hΨ : Ψ x₀ = base g := (congrArg φ hx).trans hb
  have hΨo : IsOrientationPreserving o (StandardCollar.orientation g) Ψ :=
    hφ.comp (MarkedTransport.isOrientationPreserving_symm Θ hΘ) (φ.mdifferentiable (by simp))
      (Θ.symm.mdifferentiable (by simp))
  have hΨs : IsOrientationPreserving (StandardCollar.orientation g) o Ψ.symm :=
    MarkedTransport.isOrientationPreserving_symm Ψ hΨo
  let T := Ψ.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)
  let T' := Ψ.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)
  let e' := T'.trans e
  have hT : IsOrientationPreserving ((StandardCollar.orientation g).prod TQFT.circleOrientation)
      (o.prod TQFT.circleOrientation) T' :=
    hΨs.prodMap (g := id) (isOrientationPreserving_id _) (Ψ.symm.mdifferentiable (by simp))
      mdifferentiable_id
  refine ⟨FundamentalGroup.mapOfEq ⟨Ψ, Ψ.continuous⟩ hΨ γ, e',
    L.map T.contMDiff T.injective
      fun x => (T.mfderivToContinuousLinearEquiv (by simp) x).injective,
    ?_, he.comp hT (e.mdifferentiable (by simp)) (T'.mdifferentiable (by simp)), ?_, ?_,
    fun A hA => ⟨?_, fun ρ hρ hfin => ?_⟩⟩
  · refine fun h => hne ?_
    rw [← h]
    simp only [γ₁, loopAction, FundamentalGroup.mapOfEq_apply]
    induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    rfl
  · obtain ⟨h1, k, p, hk, hp, rfl⟩ := hL
    exact ⟨h1, fun t => Ψ (k t), (p.map Ψ.continuous).cast hΨ.symm hΨ.symm,
      fun i t => congrArg T (hk i t), fun t => congrArg Ψ (hp t),
      by rw [FundamentalGroup.mapOfEq_apply]; rfl⟩
  · obtain ⟨F, hF, strand, c, hp, hc, τ, ψ, σ, hτ, hσ, L₀, hL₀, hι⟩ := hD
    refine ⟨F, hF, strand, c, hp, hc, τ, ψ, σ, hτ, hσ, L₀, .trans _ _ _ ?_ hL₀, hι⟩
    refine FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_
    refine Eq.trans ?_ (tangentMap_comp_at (g := e') (f := T) (L.band i t)
      (e'.mdifferentiable (by simp) _) (T.mdifferentiable (by simp) _))
    exact congrArg (fun f => tangentMap _ _ f (L.band i t)) (funext fun q =>
      (congrArg e (T.symm_apply_apply q)).symm)
  · obtain ⟨ψ, hP⟩ := PointPush.exists_isPointPush (E := EuclideanSpace ℝ (Fin 2)) x₀ γ
    have hψ : ψ x₀ = x₀ := by
      obtain ⟨Φ, -, -, h1, -, p, hp, -⟩ := hP
      exact (h1 x₀).symm.trans ((hp 1).symm.trans p.target)
    let f : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M) :=
      ⟨ψ.toHomeomorph, ⟨ψ.contMDiff, ψ.symm.contMDiff⟩, PointPush.isOrientationPreserving o hP,
        by simp [hψ]⟩
    exact ⟨fun n => colouredQuantumRepresentation o ℂ A (P := {x₀}) (fun _ => n)
      ⟨MappingClassGroup.mk o _ f, fun _ => rfl⟩, ⟨g, hM⟩, hA, ψ, f, hP, fun _ => rfl,
      fun n => ⟨fun _ => rfl, rfl⟩⟩
  · obtain ⟨ρ', hρ', himp⟩ := exists_isSurfaceGroupImage_map Ψ hΨo hΨ hρ
    exact ⟨ρ', hρ', himp hfin⟩

end QuantumRep

end Canon

end
