import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CycleValue
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.IdealCycle
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Domain
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Tuples
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.SimplexBound
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Smearing a relative cocycle

A linear map of chains of a hyperbolic manifold of finite volume that vanishes on the cycles modulo
the ends of the cusps is the boundary of a linear map that vanishes in the ends.  So its average
over the translates of a straight simplex, with vertices moved to a discrete set, is zero.

## Main results

* `KashaevVolumeConjecture.VolumeRigidity.exists_primitive`
* `KashaevVolumeConjecture.VolumeRigidity.oddAverage_otherChain_eq_zero`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure MeasureTheory Measure SingularSubdivision CuspChains
  Manifold3.GromovThurston Manifold3.Straighten Set
  Hyperbolic.CompleteStructure.IsCuspCoordinates
open Hyperbolic.UpperHalfSpace (toOther)
open Canon (UpperHalfSpace3)
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume)
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.VolumeRigidity

/-- A linear map of chains that vanishes on the relative cycles modulo a subset is the value of
another one on the boundary. -/
theorem exists_primitive {X : Type*} [TopologicalSpace X] {E : Set X} {W : SChain X 3 →ₗ[ℤ] ℝ}
    (hW : ∀ z, (∀ τ ∈ (sbdry X 2 z).support, range τ ⊆ E) → W z = 0) :
    ∃ b : SChain X 2 →ₗ[ℤ] ℝ, (∀ τ : C(Splx 2, X), range τ ⊆ E → b (Finsupp.single τ 1) = 0) ∧
      ∀ c, W c = b (sbdry X 2 c) := by
  let N := Finsupp.supported ℤ ℤ {τ : C(Splx 2, X) | range τ ⊆ E}
  let f : SChain X 3 →ₗ[ℤ] SChain X 2 ⧸ N := N.mkQ ∘ₗ sbdry X 2
  obtain ⟨b, hb⟩ := (Module.Baer.of_divisible ℝ).extension_property
    ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl))
    ((LinearMap.ker f).liftQ W fun z hz => hW z ((Submodule.Quotient.mk_eq_zero _).1 hz))
  refine ⟨b ∘ₗ N.mkQ, fun τ hτ => ?_, fun c => ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).2 (Finsupp.single_mem_supported ℤ 1 hτ), map_zero]
  · exact (LinearMap.congr_fun hb (Submodule.Quotient.mk c)).symm

/-- A bounded invariant function of snapped points is an observable. -/
theorem isConfigObservable_snap {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {s : UpperHalfSpace3 → UpperHalfSpace3} (hs : IsSnap Γ s) {k : ℕ}
    {f : (Fin k → UpperHalfSpace3) → ℝ} {C : ℝ} (hC : ∀ v, |f (s ∘ v)| ≤ C)
    (hf : ∀ γ ∈ Γ, ∀ v, f (fun j => γ (v j)) = f v) : IsConfigObservable Γ fun v => f (s ∘ v) where
  measurable U _ := hs.measurableSet_setOf fun u => f u ∈ U
  bounded := ⟨C, hC⟩
  invariant γ hγ v := by rw [hs.comp_isometryEquiv hγ, hf γ hγ]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {D : Set UpperHalfSpace3}
  {s : UpperHalfSpace3 → UpperHalfSpace3}

/-- The straight simplex of the manifold on points of the second model. -/
def otherChain (S : CompleteStructure X) {n : ℕ} (v : Fin (n + 1) → UpperHalfSpace3) : SChain X n :=
  straightChain S fun l => toOther.symm (v l)

/-- Translates have the same straight simplex. -/
theorem otherChain_isometry {n : ℕ} {γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (hγ : γ ∈ otherGroup S.Γ) (v : Fin (n + 1) → UpperHalfSpace3) :
    otherChain S (fun l => γ (v l)) = otherChain S v := by
  obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.1 hγ
  refine Eq.trans (congrArg (straightChain S) (funext fun l => ?_))
    (straightChain_smul ⟨δ, hδ⟩ fun l => toOther.symm (v l))
  show toOther.symm (isometryGroupEquiv δ (v l)) = δ (toOther.symm (v l))
  conv_lhs => rw [← toOther.apply_symm_apply (v l)]
  rw [isometryGroupEquiv_apply, toOther.symm_apply_apply]

/-- **A linear map of chains that vanishes on relative cycles has average zero** over the translates
of a simplex with snapped vertices. -/
theorem oddAverage_otherChain_eq_zero (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hD : IsSmearDomain (otherGroup S.Γ) D) (hs : IsSnap (otherGroup S.Γ) s)
    {W : SChain X 3 →ₗ[ℤ] ℝ} :
    letI := cuspAction hΓ
    (∀ z, (∀ τ ∈ (sbdry X 2 z).support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) → W z = 0) →
    ∀ x : Fin 4 → UpperHalfSpace3, oddAverage D (fun v => W (otherChain S (s ∘ v))) x = 0 := by
  let _ := cuspAction hΓ
  intro hW x
  classical
  set E := (h.ballSystem hΓ).ends (projMap S)
  obtain ⟨b, hbE, hb⟩ := exists_primitive hW
  obtain ⟨U, hU, hUne, hUd⟩ := h.exists_isOpen_disjoint_ends hΓ
  obtain ⟨C, -, hC, -, -, -, -, hKC, -⟩ := exists_compact_forall_proj_mem_iff S
    (h.isCompact_compl_ends hΓ) (hUne.mono (interior_maximal (Set.disjoint_right.1 hUd.symm) hU))
  obtain ⟨canon, hinv, hcanon⟩ := exists_canonical_configuration (n := 2) S.isUniformizingGroup
  set d : ℝ := ∑ l, dist (x l) (x 0)
  have hx : ∀ l, dist (x l) (x 0) ≤ d := fun l => Finset.single_le_sum
    (f := fun j => dist (x j) (x 0)) (fun _ _ => dist_nonneg) (Finset.mem_univ l)
  have hfin := hs.finite_image_meetsOrbit hC hinv hcanon (2 * d + 6)
  -- the value of the primitive on triangles of bounded spread
  let β : (Fin 3 → UpperHalfSpace3) → ℝ := fun u =>
    if ∀ l, dist (u l) (u 0) ≤ 2 * d + 4 then b (otherChain S u) else 0
  have hβ : IsConfigObservable (otherGroup S.Γ) fun v => β (s ∘ v) := by
    refine isConfigObservable_snap hs (C := ∑ v ∈ hfin.toFinset, |b (otherChain S v)|)
      (fun v => ?_) fun γ hγ v => ?_
    · simp only [β]
      split_ifs with hv
      · obtain ⟨γ, hγ, hc⟩ := hcanon (s ∘ v)
        have hspread : ∀ l, dist (v l) (v 0) ≤ 2 * d + 6 := fun l =>
          calc dist (v l) (v 0)
              ≤ dist (v l) (s (v l)) + dist (s (v l)) (s (v 0)) + dist (s (v 0)) (v 0) :=
                dist_triangle4 ..
            _ ≤ 1 + (2 * d + 4) + 1 := by
              rw [dist_comm (v l)]
              exact add_le_add (add_le_add (hs.dist_le _) (hv l)) (hs.dist_le _)
            _ = 2 * d + 6 := by ring
        rw [← otherChain_isometry hγ, ← hc]
        by_cases hm : MeetsOrbit (otherGroup S.Γ) C (straightOther (canon (s ∘ v)))
        · exact Finset.single_le_sum (f := fun v => |b (otherChain S v)|) (fun _ _ => abs_nonneg _)
            (hfin.mem_toFinset.2 ⟨v, hspread, rfl, hm⟩)
        · rw [otherChain, straightChain, hbE, abs_zero]
          · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
          · rintro _ ⟨t, rfl⟩
            by_contra hE
            obtain ⟨δ, hδ, hδC⟩ := (hKC _).1 hE
            exact hm ⟨t, δ, hδ, hδC⟩
      · rw [abs_zero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · simp only [β, otherChain_isometry hγ, γ.dist_eq]
  rw [oddAverage_congr (f' := fun v => ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) *
    β (s ∘ v ∘ i.succAbove)), oddAverage_sum _ _ (fun i _ => hβ.comp_face i) hD]
  · exact Finset.sum_eq_zero fun i _ => by rw [oddAverage_comp_face hβ hD, mul_zero]
  · intro g y hy
    have hd : ∀ j, dist (s (g • y j)) (s (g • y 0)) ≤ d + 2 := fun j => by
      have h1 : dist (g • y j) (g • y 0) ≤ d := by
        rw [dist_smul]
        rcases hy with rfl | rfl
        · exact hx j
        · exact (Canon.UpperHalfSpace3.conjugation.dist_eq _ _).le.trans (hx j)
      have h2 := dist_triangle4 (s (g • y j)) (g • y j) (g • y 0) (s (g • y 0))
      have h3 := hs.dist_le (g • y 0)
      rw [dist_comm] at h3
      linarith [hs.dist_le (g • y j)]
    rw [hb, otherChain, sbdry_straightChain, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
    simp only [β]
    rw [if_pos fun l => ?_]
    · push_cast
      rfl
    · have h1 := hd (i.succAbove l)
      have h2 := hd (i.succAbove 0)
      have h3 := dist_triangle_right (s (g • y (i.succAbove l))) (s (g • y (i.succAbove 0)))
        (s (g • y 0))
      simp only [Function.comp_apply]
      linarith

end KashaevVolumeConjecture.VolumeRigidity
