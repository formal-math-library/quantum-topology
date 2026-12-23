/-
Commuting projector models with a charge have no Hall conductance: proof.
-/
import Canon.Lemmas.FurtherTheory.BoundarySupport
import Canon.Lemmas.FurtherTheory.ChargeAction
import Canon.Lemmas.FurtherTheory.TailFilter
import Canon.Lemmas.Quantum.CommutingProjector.KuboVanishing
import Canon.Lemmas.Quantum.Lattice.CommutingDynamics
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Quantum.Lattice.KuboHall.Statements

/-!
# The vanishing of the Hall conductance of commuting projector models: proof
-/

open Asymptotics Filter Topology MeasureTheory
open Quantum.CommutingProjector LatticeDynamics CommutingProjector

namespace Quantum.Lattice

/-- **No Hall conductance for commuting projector models** (Kapustin–Fidkowski, in infinite
volume): on `ℤ²` a unique gapped ground state of commuting, charge-conserving projections of
bounded range has an absolutely convergent Kubo series with sum zero; the charges act by `U(1)`
and only sets at the boundary line carry a current through it.

Route: departure from the source, whose bundle of ground states over the torus of holonomies is
replaced by one flux in the plane. The results that the source quotes are not used: that algebraic
vector bundles over an algebraic torus are trivial (Gubeladze, Lam), and that the Hall conductance
is the limit of Chern numbers (Bachmann–De Roeck–Fraas, Monaco–Teufel). In their places stand
`CommutingProjector.norm_le_of_fluxBox` (the charge in the least eigenspace is periodic in the flux)
and `Quantum.CommutingProjector.IsConservingSystem.exists_kubo_eq_pairResponse` (gap and filter),
with `Quantum.Lattice.IsQuasiLocalAlgebra.exists_finset_forall_norm_sub_lt` (uniqueness of the
ground state); together they give `Quantum.CommutingProjector.IsConservingSystem.kubo_eq_zero`. The
dynamics is given by `Quantum.Lattice.IsQuasiLocalAlgebra.exists_isDynamics`, the functions `W` by
`FurtherTheory.exists_isTailFilter`, and `FurtherTheory.isTailFilter_iff` makes them weights of the
Kubo formula. -/
theorem hallConductance_eq_zero_of_commutingProjections_proved (d : (Fin 2 → ℤ) → ℕ)
    (hd : ∀ j, 1 ≤ d j) (_hD : ∃ D, ∀ j, d j ≤ D) :
    (∃ (A : Type) (_ : CStarAlgebra A)
      (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A), IsQuasiLocalAlgebra d ι) ∧
    ∀ (A : Type) [CStarAlgebra A] (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A),
      ∀ hι : IsQuasiLocalAlgebra d ι,
    ∀ (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}), (∀ j, IsSelfAdjoint (Q j)) →
      (∀ j, ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n) → (∃ q : ℝ, ∀ j, ‖Q j‖ ≤ q) →
    (∃ ρ : ℝ → (A ≃⋆ₐ[ℂ] A), IsChargeAction hι Q ρ) ∧
    ∀ (P : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X), (∀ Z, IsStarProjection (P Z)) →
    ∀ R : ℝ, (∀ Z, P Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z,
        Real.sqrt (∑ k, ((x k - y k : ℤ) : ℝ) ^ 2) ≤ R) →
      (∀ Z Z', Commute (ι Z (P Z)) (ι Z' (P Z'))) →
    ∀ hcons : (∀ Z, Commute (regionCharge hι Q Z) (ι Z (P Z))),
      (∃ M : ℕ, ∀ (j : Fin 2 → ℤ) (s : Finset (Finset (Fin 2 → ℤ))),
        (∀ Z ∈ s, P Z ≠ 0 ∧ j ∈ Z) → s.card ≤ M) →
    (∀ (k : Fin 2) (Z : Finset (Fin 2 → ℤ)), boundaryCurrent hι P Q {x | 0 ≤ x k} Z ≠ 0 →
      ∀ x ∈ Z, |(x k : ℝ)| ≤ R) ∧
    ∀ (ψ : A →ₗ[ℂ] ℂ) (γ : ℝ) (hψ : IsGappedGroundState ι P ψ γ),
      (∀ ω : A →ₗ[ℂ] ℂ, IsGroundState ι P ω → ω = ψ) →
    (∃ W : ℝ → ℝ, Integrable W ∧ (∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) ∧
      ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) ∧
    (∃ τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι P τ) ∧
      ∀ (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (hτ : IsDynamics ι P τ) (W : ℝ → ℝ), Integrable W →
        ∀ hdec : (∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹),
        (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) →
        (Summable fun p => ‖kuboSummand hτ ψ W Q {x | 0 ≤ x 0} {x | 0 ≤ x 1} p‖) ∧
          ∃ (hP : BddAbove (Set.range fun Z => ‖P Z‖))
            (hR : BddAbove ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) ''
              {Z | P Z ≠ 0}))
            (hW : ∃ w, SpectralFlow.IsWeight γ w ∧ W =ᵐ[volume] SpectralFlow.filter w),
          hallConductance hτ hψ.hasBulkGap ⟨hψ.unique, hP, hR, hW, hdec⟩ Q hcons 0 = 0 := by
  classical
  refine ⟨exists_isQuasiLocalAlgebra d hd, fun A _ ι hι Q hQsa hQz _ =>
    ⟨FurtherTheory.exists_chargeAction hι hQsa hQz, fun P hP R hR hcomm hcons _ =>
    ⟨fun k Z hne x hx => ?_, fun ψ γ hψ huniq => ?_⟩⟩⟩
  · exact FurtherTheory.abs_le_of_boundaryCurrent_ne_zero hι hR (hcons Z) hne x hx
  have hcoord : ∀ Z, P Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, ∀ i : Fin 2, |x i - y i| ≤ (⌈R⌉₊ : ℤ) := by
    intro Z hZ x hx y hy i
    have h1 : |((x i - y i : ℤ) : ℝ)| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => ((x k - y k : ℤ) : ℝ) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i))).trans (hR Z hZ x hx y hy)
    have h2 : ((|x i - y i| : ℤ) : ℝ) ≤ ((⌈R⌉₊ : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      exact h1.trans (by exact_mod_cast Nat.le_ceil R)
    exact_mod_cast h2
  have h : IsConservingSystem ι P Q (fun x => x 0) (fun x => x 1) ⌈R⌉₊ :=
    { quasiLocal := hι
      isStarProjection := hP
      commute := hcomm
      diam₁ := fun Z hZ x hx y hy => hcoord Z hZ x hx y hy 0
      diam₂ := fun Z hZ x hx y hy => hcoord Z hZ x hx y hy 1
      finite_box := fun n => Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (-n) n)
        fun _ => Set.finite_Icc _ _) fun x hx i _ => by
          fin_cases i
          · exact Set.mem_Icc.2 (abs_le.1 hx.1)
          · exact Set.mem_Icc.2 (abs_le.1 hx.2)
      isSelfAdjoint_charge := hQsa
      spectrum_charge := fun j z hz => hQz j z (AlgHom.spectrum_apply_subset (ι {j}) (Q j) hz)
      conserve := hcons }
  obtain ⟨W₀, hW₀⟩ := FurtherTheory.exists_isTailFilter hψ.pos
  refine ⟨⟨W₀, (FurtherTheory.isTailFilter_iff hψ.pos).1 hW₀⟩, hι.exists_isDynamics hcomm h.range
    fun Z => (hP Z).isSelfAdjoint, fun τ hτ W hW hdec htr => ?_⟩
  have hgap : ∀ (X : Finset (Fin 2 → ℤ)) (a : VolumeOp d X), ∃ b,
      Tendsto (fun Λ => ι Λ (volumeHamiltonian P Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian P Λ))
        atTop (𝓝 b) ∧
      γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re :=
    fun X a => by
      obtain ⟨b, hb, -⟩ := hψ.isGroundState.nonneg X a
      exact ⟨b, hb, hψ.le_apply X a b hb⟩
  have hcur : ∀ (i : Fin 2) (Z : Finset (Fin 2 → ℤ)),
      boundaryCurrent hι P Q {x | 0 ≤ x i} Z = current ι P Q (fun x => x i) Z := fun i Z => by
    simp [boundaryCurrent, current, regionCharge, chargeSum]
  have hJ : ∀ (i : Fin 2) (Z : Finset (Fin 2 → ℤ)), ∀ᶠ Λ in atTop,
      filteredEvolution τ W (boundaryCurrent hι P Q {x | 0 ≤ x i} Z) =
        smearedEvolution W (ι Λ (volumeHamiltonian P Λ)) (current ι P Q (fun x => x i) Z) := by
    intro i Z
    obtain ⟨a, ha⟩ := h.current_mem (fun x => x i) Z
    change ι Z a = _ at ha
    rw [hcur, ← ha]
    exact hι.eventually_filteredEvolution_eq hcomm h.range hτ W Z a
  obtain ⟨hs, hz⟩ := h.kubo_eq_zero hd hψ.isGroundState huniq hψ.pos hgap hW
    (fun ν hν => by rw [← htr ν hν]; simp only [mul_right_comm])
    (fun Z => filteredEvolution τ W (boundaryCurrent hι P Q {x | 0 ≤ x 0} Z))
    (fun Z => filteredEvolution τ W (boundaryCurrent hι P Q {x | 0 ≤ x 1} Z)) (hJ 0) (hJ 1)
  refine ⟨hs, ⟨1, Set.forall_mem_range.2 fun Z => (hP Z).norm_le⟩,
    ⟨⌈R⌉₊, Set.forall_mem_image.2 fun Z hZ =>
      Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg _) fun x hx y hy =>
        (dist_pi_le_iff (Nat.cast_nonneg _)).2 fun i => ?_⟩,
    ((FurtherTheory.isTailFilter_iff hψ.pos).2 ⟨hW, hdec, htr⟩).1, hz.tsum_eq⟩
  rw [Int.dist_eq', ← Int.cast_natCast]
  exact Int.cast_le.2 (hcoord Z hZ x hx y hy i)

end Quantum.Lattice
