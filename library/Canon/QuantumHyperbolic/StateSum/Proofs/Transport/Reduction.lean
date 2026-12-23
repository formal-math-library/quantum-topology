/-
The theorems on the state sum from its invariance for one triple.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Transport.Positivity
import Canon.QuantumHyperbolic.StateSum.Proofs
import Canon.Lemmas.SpineCalculus.AmbientOrientation
import Canon.Lemmas.SpineCalculus.Dilogarithm.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Triangulations of isotopic and of homeomorphic triples

An ambient isotopy moves a D-triangulation of `(W, L, ρ)` to one of the isotopic link with a
conjugate character, and an orientation-preserving homeomorphism to one of the image triple.  The
state sums are unchanged, so invariance for isotopic links and for homeomorphic triples follows
from invariance for two D-triangulations of one triple.

## Main results

* `SpineCalculus.exists_sign_root_stateSum_of_isotopy`: isotopic links with conjugate characters.
* `SpineCalculus.phaseEq_stateSum_of_homeomorph`: homeomorphic triples.
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic
open scoped unitInterval

universe u

namespace SpineCalculus

open Dilogarithm

variable {W W' : Type u} [TopologicalSpace W] [TopologicalSpace W']

/-- If a homotopy from the identity ends at the homeomorphism `h`, the track `c` of `h⁻¹ x₀`
carries every loop at `x₀` back from its image under `h⁻¹`. -/
theorem exists_pullbackLoop_eq (h : W ≃ₜ W)
    (F : (ContinuousMap.id W).Homotopy (h : C(W, W))) (x₀ : W) :
    ∃ η : Path.Homotopic.Quotient x₀ (h.symm x₀), ∀ ℓ, pullbackLoop h η ℓ = ℓ := by
  have hy : x₀ = (h : C(W, W)) (h.symm x₀) := (h.apply_symm_apply x₀).symm
  obtain ⟨c, hc⟩ : ∃ c : Path (h.symm x₀) x₀, ∀ s, c s = F.evalAt (h.symm x₀) s :=
    ⟨(F.evalAt (h.symm x₀)).cast rfl hy, fun _ => rfl⟩
  refine ⟨Path.Homotopic.Quotient.mk c.symm, fun ℓ => ?_⟩
  induction ℓ using Path.Homotopic.Quotient.ind with | mk ℓ =>
  let p : Path (h.symm x₀) (h.symm x₀) := ℓ.map h.symm.continuous
  have hom : (((p.map (map_continuous (ContinuousMap.id W))).trans
      (F.evalAt (h.symm x₀))).cast rfl hy).Homotopic
      (((F.evalAt (h.symm x₀)).trans (p.map (map_continuous (h : C(W, W))))).cast rfl hy) :=
    Path.Homotopic.map_trans_evalAt F p
  have key : (p.trans c).Homotopic (c.trans ℓ) := by
    have h1 : ((p.map (map_continuous (ContinuousMap.id W))).trans
        (F.evalAt (h.symm x₀))).cast rfl hy = p.trans c := by
      refine Path.ext (funext fun s => ?_)
      refine ((Path.trans_apply _ _ s).trans ?_).trans (Path.trans_apply p c s).symm
      split_ifs
      · rfl
      · exact (hc _).symm
    have h2 : ((F.evalAt (h.symm x₀)).trans
        (p.map (map_continuous (h : C(W, W))))).cast rfl hy = c.trans ℓ := by
      refine Path.ext (funext fun s => ?_)
      refine ((Path.trans_apply _ _ s).trans ?_).trans (Path.trans_apply c ℓ s).symm
      split_ifs
      · exact (hc _).symm
      · exact h.apply_symm_apply _
    rwa [← h1, ← h2]
  unfold pullbackLoop
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
    show (Path.Homotopic.Quotient.mk ℓ).map (h.symm : C(W, W)) =
      Path.Homotopic.Quotient.mk p from rfl, ← Path.Homotopic.Quotient.mk_trans p c,
    Path.Homotopic.Quotient.eq.2 key, Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A loop of `W'` at `f x₀` is the image of its preimage. -/
theorem map_pullbackLoop (f : W ≃ₜ W') (x₀ : W)
    (ℓ : Path.Homotopic.Quotient (f x₀) (f x₀)) :
    (pullbackLoop f ((Path.Homotopic.Quotient.refl x₀).cast rfl (f.symm_apply_apply x₀)) ℓ).map
      (f : C(W, W')) = ℓ := by
  have key : ∀ (b : W) (hb : b = x₀) (q : Path.Homotopic.Quotient b b),
      ((Path.Homotopic.Quotient.refl x₀).cast rfl hb).trans
        (q.trans ((Path.Homotopic.Quotient.refl x₀).cast rfl hb).symm) =
          q.cast hb.symm hb.symm := by
    rintro b rfl q
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    simp only [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.cast_rfl_rfl]
    simp only [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]
  unfold pullbackLoop
  rw [key]
  induction ℓ using Path.Homotopic.Quotient.ind with | mk ℓ =>
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun s => f.apply_symm_apply (ℓ s)))

/-- Numbers that differ by a `2N`-th root of unity have equal `2N`-th powers. -/
theorem pow_eq_of_phaseEq {N : ℕ} {a b : ℂ} (h : PhaseEq N a b) : a ^ (2 * N) = b ^ (2 * N) := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [mul_pow, hc, one_mul]

/-- If two D-triangulations of one triple always have state sums that differ by a phase, the
state sums for links in one ambient isotopy class, with conjugate characters, differ by a sign and
an `N`-th root of unity. -/
theorem exists_sign_root_stateSum_of_isotopy (hW : TopManifold.IsClosedManifold 3 W)
    (μ : TopManifold.ROrientation ℤ 3 W) (N : ℕ) [NeZero N] (hN : Odd N)
    (hinv : ∀ {L : Set W}, IsTameLink L → L.Nonempty → ∀ {x₀ : W}
      (ρ : FundamentalGroup W x₀ →* PSL2) (T T' : DTriangulation W L ρ),
        PhaseEq N (stateSum T' N μ) (stateSum T N μ))
    {L L' : Set W} (hL : IsTameLink L) (hne : L.Nonempty) (Φ : C(W × I, W))
    (hΦ : ∀ s, IsHomeomorph fun w => Φ (w, s)) (hΦ₀ : ∀ w, Φ (w, 0) = w)
    (hΦ₁ : (fun w => Φ (w, 1)) '' L = L') {x₀ : W} (ρ ρ' : FundamentalGroup W x₀ →* PSL2)
    (hρ : ∃ g : PSL2, ∀ a, ρ' a = g * ρ a * g⁻¹)
    (T : DTriangulation W L ρ) (T' : DTriangulation W L' ρ') :
    ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧
      stateSum T' N μ = ε * ξ * stateSum T N μ := by
  have := hW.compactSpace
  have := hW.t2Space
  obtain ⟨g, hg⟩ := hρ
  let h : W ≃ₜ W := (hΦ 1).homeomorph
  let F : (ContinuousMap.id W).Homotopy (h : C(W, W)) :=
    { toFun := fun p => Φ (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun w => hΦ₀ w
      map_one_left := fun _ => rfl }
  obtain ⟨η, hη⟩ := exists_pullbackLoop_eq h F x₀
  have hρ' : ∀ ℓ, ρ' (FundamentalGroup.fromPath ℓ) =
      g * ρ (FundamentalGroup.fromPath (pullbackLoop h η ℓ)) * g⁻¹ := fun ℓ => by
    rw [hη]
    exact hg _
  have hL' : h '' L = L' := hΦ₁
  have hS := stateSum_imageDTriangulation T h hL' η g hρ' (μ := μ) (μ' := μ)
    (rOrientation_map_of_isotopy μ Φ hΦ hΦ₀ h fun _ => rfl) N
  rw [← hS]
  exact (hinv (hL' ▸ isTameLink_image_homeomorph hL h) (hL' ▸ hne.image h) ρ' _
    T').exists_sign_mul hN

/-- If two D-triangulations of one triple always have state sums that differ by a phase, an
orientation-preserving homeomorphism of triples keeps the state sum up to a phase. -/
theorem phaseEq_stateSum_of_homeomorph (hW' : TopManifold.IsClosedManifold 3 W')
    (μ : TopManifold.ROrientation ℤ 3 W) (μ' : TopManifold.ROrientation ℤ 3 W') (N : ℕ) [NeZero N]
    (hinv : ∀ {L : Set W'}, IsTameLink L → L.Nonempty → ∀ {x₀ : W'}
      (ρ : FundamentalGroup W' x₀ →* PSL2) (T T' : DTriangulation W' L ρ),
        PhaseEq N (stateSum T' N μ') (stateSum T N μ'))
    {L : Set W} {L' : Set W'} (hL : IsTameLink L) (hne : L.Nonempty) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* PSL2) (f : W ≃ₜ W') (hf : IsOrientationPreserving μ μ' f)
    (hfL : f '' L = L') (ρ' : FundamentalGroup W' (f x₀) →* PSL2)
    (hρ : ∃ g : PSL2, ∀ a,
      ρ a = g * ρ' (FundamentalGroup.map ⟨f, f.continuous⟩ x₀ a) * g⁻¹)
    (T : DTriangulation W L ρ) (T' : DTriangulation W' L' ρ') :
    PhaseEq N (stateSum T' N μ') (stateSum T N μ) := by
  have := hW'.t2Space
  obtain ⟨g, hg⟩ := hρ
  let η : Path.Homotopic.Quotient x₀ (f.symm (f x₀)) :=
    (Path.Homotopic.Quotient.refl x₀).cast rfl (f.symm_apply_apply x₀)
  have hρ' : ∀ ℓ, ρ' (FundamentalGroup.fromPath ℓ) =
      g⁻¹ * ρ (FundamentalGroup.fromPath (pullbackLoop f η ℓ)) * g⁻¹⁻¹ := fun ℓ => by
    rw [hg, show FundamentalGroup.map ⟨f, f.continuous⟩ x₀
      (FundamentalGroup.fromPath (pullbackLoop f η ℓ)) = FundamentalGroup.fromPath ℓ from
      map_pullbackLoop f x₀ ℓ]
    group
  rw [← stateSum_imageDTriangulation T f hfL η g⁻¹ hρ' hf N]
  exact hinv (hfL ▸ isTameLink_image_homeomorph hL f) (hfL ▸ hne.image f) ρ' _ T'

/-- The statement of the quantum hyperbolic invariant from the invariance for one triple. -/
theorem exists_invariant_of_phaseEq [ConnectedSpace W] (hW : TopManifold.IsClosedManifold 3 W)
    (hW' : TopManifold.IsClosedManifold 3 W') (μ : TopManifold.ROrientation ℤ 3 W)
    (μ' : TopManifold.ROrientation ℤ 3 W') (N : ℕ) [NeZero N]
    (hinv : ∀ {L : Set W}, IsTameLink L → L.Nonempty → ∀ {x₀ : W}
      (ρ : FundamentalGroup W x₀ →* PSL2) (T T' : DTriangulation W L ρ),
        PhaseEq N (stateSum T' N μ) (stateSum T N μ))
    (hinv' : ∀ {L : Set W'}, IsTameLink L → L.Nonempty → ∀ {x₀ : W'}
      (ρ : FundamentalGroup W' x₀ →* PSL2) (T T' : DTriangulation W' L ρ),
        PhaseEq N (stateSum T' N μ') (stateSum T N μ'))
    {L : Set W} {L' : Set W'} (hL : IsTameLink L) (hne : L.Nonempty) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* PSL2) :
    Nonempty (DTriangulation W L ρ) ∧
      (∀ T₁ T₂ : DTriangulation W L ρ,
        (∃ ξ : ℂ, ξ ^ (2 * N) = 1 ∧ stateSum T₂ N μ = ξ * stateSum T₁ N μ) ∧
          stateSum T₂ N μ ^ (2 * N) = stateSum T₁ N μ ^ (2 * N)) ∧
      ∀ f : W ≃ₜ W', IsOrientationPreserving μ μ' f → f '' L = L' →
        ∀ ρ' : FundamentalGroup W' (f x₀) →* PSL2,
          (∃ g : PSL2, ∀ a,
            ρ a = g * ρ' (FundamentalGroup.map ⟨f, f.continuous⟩ x₀ a) * g⁻¹) →
          ∀ (T : DTriangulation W L ρ) (T' : DTriangulation W' L' ρ'),
            (∃ ξ : ℂ, ξ ^ (2 * N) = 1 ∧ stateSum T' N μ' = ξ * stateSum T N μ) ∧
              stateSum T' N μ' ^ (2 * N) = stateSum T N μ ^ (2 * N) := by
  refine ⟨exists_dTriangulation_proved hW μ hL hne ρ,
    fun T₁ T₂ => ⟨hinv hL hne ρ T₁ T₂, pow_eq_of_phaseEq (hinv hL hne ρ T₁ T₂)⟩,
    fun f hf hfL ρ' hρ T T' => ?_⟩
  have h := phaseEq_stateSum_of_homeomorph hW' μ μ' N hinv' hL hne ρ f hf hfL ρ' hρ T T'
  exact ⟨h, pow_eq_of_phaseEq h⟩

end SpineCalculus

end
