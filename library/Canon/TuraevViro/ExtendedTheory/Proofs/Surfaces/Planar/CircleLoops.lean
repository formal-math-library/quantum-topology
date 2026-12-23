/-
Periodic parametrisations of the circles of a surface.
-/
import Canon.Bordism.Circle
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Manifold.CircleExp
import Canon.TuraevViro.Extended.TriangulatedBordism
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Straighten

/-!
# The circles as loops

A closed one-manifold cut into `n` circles is given by periodic, disjoint, regular loops from
marked points.  On the boundary of a surface mapped regularly to the plane these loops are regular
curves.  The standard loop of a circle is `t ↦ exp (2π t)`, and loops add up under disjoint union;
so they do not see orientations.

## Main definitions

* `TuraevViro.Surfaces.IsCircleLoops`: loops round the circles of a one-manifold.

## Main results

* `TuraevViro.Surfaces.isCircleLoops_exp`, `TuraevViro.Surfaces.IsCircleLoops.append`: the loop
  of one circle and the loops of a disjoint union.
* `TuraevViro.Surfaces.IsCircleLoops.exists_index`: the index of the circle of a point.
* `TuraevViro.Surfaces.deriv_circleCurve_ne_zero`: the loops are regular in a planar surface.
-/

open Function Set BordismB
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

/-- The maps `ℓ i` are regular loops of period one round the circles of `N`, one for each
circle. -/
structure IsCircleLoops {N : ClosedOrientedManifold 1} {n : ℕ} (ℓ : Fin n → ℝ → N.carrier) :
    Prop where
  eq_iff : ∀ i j (s t : ℝ), ℓ i s = ℓ j t ↔ i = j ∧ ∃ m : ℤ, s = t + m
  exists_eq : ∀ y, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ℓ i t = y
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 1) 1 (ℓ i)
  injective_mfderiv : ∀ i t, Injective (mfderiv 𝓘(ℝ) (𝓡 1) (ℓ i) t)

/-- A local diffeomorphism keeps curves regular. -/
theorem injective_mfderiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H' Y] {e : X → Y} {f : ℝ → X} {t : ℝ}
    (he : IsLocalDiffeomorphAt I I' 1 e (f t)) (hf : MDifferentiableAt 𝓘(ℝ) I f t)
    (hfi : Injective (mfderiv 𝓘(ℝ) I f t)) : Injective (mfderiv 𝓘(ℝ) I' (e ∘ f) t) := by
  rw [mfderiv_comp t (he.mdifferentiableAt one_ne_zero) hf]
  refine (Injective.comp ?_ hfi : _)
  rw [← he.mfderivToContinuousLinearEquiv_coe one_ne_zero]
  exact (he.mfderivToContinuousLinearEquiv one_ne_zero).injective

/-- The loop of one circle. -/
theorem isCircleLoops_exp :
    IsCircleLoops (N := circle) fun (_ : Fin 1) (t : ℝ) => Circle.exp (2 * Real.pi * t) where
  eq_iff i j s t := by
    refine ⟨fun h => ⟨Subsingleton.elim i j, ?_⟩, fun ⟨_, m, hm⟩ => ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      refine ⟨m, ?_⟩
      have : 2 * Real.pi * (s - t - m) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
    · exact Circle.exp_eq_exp.2 ⟨m, by rw [hm]; ring⟩
  exists_eq y := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective y
    refine ⟨0, Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
    rw [← Int.self_sub_floor]
    field_simp
    push_cast
    ring
  contMDiff _ := contMDiff_circleExp.comp
    (ContDiff.contMDiff (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 2 * Real.pi * t))
  injective_mfderiv _ t := by
    have hA : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 2 * Real.pi * t) t
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi)) :=
      (((hasDerivAt_id t).const_mul (2 * Real.pi)).hasFDerivAt.congr_fderiv
        (congrArg (ContinuousLinearMap.toSpanSingleton ℝ) (mul_one _))).hasMFDerivAt
    exact injective_mfderiv_comp (f := fun t : ℝ => 2 * Real.pi * t)
      (Manifold.isLocalDiffeomorph_circleExp (n := 1) _) hA.mdifferentiableAt (by
        rw [hA.mfderiv]
        intro (a : ℝ) (b : ℝ) he
        exact mul_right_cancel₀ (b := 2 * Real.pi) (by positivity)
          (he : a * (2 * Real.pi) = b * (2 * Real.pi)))

namespace IsCircleLoops

variable {M N : ClosedOrientedManifold 1} {n m : ℕ} {ℓ : Fin n → ℝ → N.carrier}
  {ℓ' : Fin m → ℝ → M.carrier}

/-- The loops in another numbering. -/
theorem reindex (h : IsCircleLoops ℓ) (e : Fin m ≃ Fin n) : IsCircleLoops fun i => ℓ (e i) where
  eq_iff i j s t := by rw [h.eq_iff, e.injective.eq_iff]
  exists_eq y := by
    obtain ⟨i, t, ht, hy⟩ := h.exists_eq y
    exact ⟨e.symm i, t, ht, by simpa using hy⟩
  contMDiff i := h.contMDiff _
  injective_mfderiv i := h.injective_mfderiv _

/-- The loops of a disjoint union. -/
theorem append (h : IsCircleLoops ℓ) (h' : IsCircleLoops ℓ')
    {L : Fin (n + m) → ℝ → (N.sum M).carrier} (hl : ∀ i t, L (i.castAdd m) t = Sum.inl (ℓ i t))
    (hr : ∀ i t, L (i.natAdd n) t = Sum.inr (ℓ' i t)) : IsCircleLoops L where
  eq_iff i j s t := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [hl, hl]
      refine Iff.trans ⟨fun e => (h.eq_iff i j s t).1 (Sum.inl_injective e), fun e =>
        congrArg Sum.inl ((h.eq_iff i j s t).2 e)⟩ (and_congr_left' ?_)
      exact (Fin.castAdd_inj ..).symm
    · rw [hl, hr]
      exact iff_of_false Sum.inl_ne_inr fun e => by
        simp [Fin.ext_iff] at e
        omega
    · rw [hr, hl]
      exact iff_of_false Sum.inr_ne_inl fun e => by
        simp [Fin.ext_iff] at e
        omega
    · rw [hr, hr]
      refine Iff.trans ⟨fun e => (h'.eq_iff i j s t).1 (Sum.inr_injective e), fun e =>
        congrArg Sum.inr ((h'.eq_iff i j s t).2 e)⟩ (and_congr_left' ?_)
      exact (Fin.natAdd_inj ..).symm
  exists_eq y := by
    rcases (y : N.carrier ⊕ M.carrier) with z | z
    · obtain ⟨i, t, ht, rfl⟩ := h.exists_eq z
      exact ⟨_, t, ht, hl i t⟩
    · obtain ⟨i, t, ht, rfl⟩ := h'.exists_eq z
      exact ⟨_, t, ht, hr i t⟩
  contMDiff i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [show L (i.castAdd m) = Sum.inl ∘ ℓ i from funext (hl i)]
      exact (ContMDiff.inl (M := N.carrier) (M' := M.carrier)).comp (h.contMDiff i)
    · rw [show L (i.natAdd n) = Sum.inr ∘ ℓ' i from funext (hr i)]
      exact (ContMDiff.inr (M := N.carrier) (M' := M.carrier)).comp (h'.contMDiff i)
  injective_mfderiv i t := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [show L (i.castAdd m) = Sum.inl ∘ ℓ i from funext (hl i)]
      exact injective_mfderiv_comp (f := ℓ i)
        (isLocalDiffeomorphAt_inl (M := N.carrier) (M' := M.carrier) (ℓ i t))
        ((h.contMDiff i).mdifferentiableAt one_ne_zero) (h.injective_mfderiv i t)
    · rw [show L (i.natAdd n) = Sum.inr ∘ ℓ' i from funext (hr i)]
      exact injective_mfderiv_comp (f := ℓ' i)
        (isLocalDiffeomorphAt_inr (M := N.carrier) (M' := M.carrier) (ℓ' i t))
        ((h'.contMDiff i).mdifferentiableAt one_ne_zero) (h'.injective_mfderiv i t)

variable (h : IsCircleLoops ℓ)
include h

/-- The index of the circle of a point. -/
theorem exists_index : ∃ c : N.carrier → Fin n, Continuous c ∧
    (∀ i, IsPreconnected (c ⁻¹' {i})) ∧ ∀ i t, c (ℓ i t) = i := by
  choose c t ht hc using h.exists_eq
  have hct : ∀ i s, c (ℓ i s) = i := fun i s => ((h.eq_iff _ _ _ _).1 (hc (ℓ i s))).1
  have hfib : ∀ i, c ⁻¹' {i} = ℓ i '' Icc 0 1 := fun i => by
    ext y
    refine ⟨fun hy => ⟨t y, ht y, ?_⟩, ?_⟩
    · rw [← (show c y = i from hy), hc]
    · rintro ⟨s, -, rfl⟩
      exact hct i s
  refine ⟨c, continuous_discrete_rng.2 fun i => ?_, fun i => ?_, hct⟩
  · rw [← compl_compl (c ⁻¹' {i}), isOpen_compl_iff]
    rw [show (c ⁻¹' {i})ᶜ = ⋃ j ∈ ({i}ᶜ : Set (Fin n)), c ⁻¹' {j} by ext y; simp]
    refine (Set.toFinite _).isClosed_biUnion fun j _ => ?_
    rw [hfib]
    exact (isCompact_Icc.image (h.contMDiff j).continuous).isClosed
  · rw [hfib]
    exact isPreconnected_Icc.image _ (h.contMDiff i).continuous.continuousOn

end IsCircleLoops

variable {N : ClosedOrientedManifold 1} {n : ℕ} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {ℓ : Fin n → ℝ → N.carrier}

/-- The loop on the boundary of the surface, read in the plane. -/
def circleCurve (ι : S.carrier → ℂ) (ℓ : Fin n → ℝ → N.carrier) (i : Fin n) (t : ℝ) : ℂ :=
  ι (S.outCollar (⟨0, le_rfl⟩, ℓ i t))

theorem contDiff_circleCurve {ι : S.carrier → ℂ} (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 ι)
    (hℓ : IsCircleLoops ℓ) (i : Fin n) : ContDiff ℝ 1 (circleCurve ι ℓ i) :=
  contMDiff_iff_contDiff.1 (hι.comp ((S.isLocalDiffeomorph_outCollar.contMDiff.of_le
    (by exact_mod_cast le_top)).comp (contMDiff_const.prodMk (hℓ.contMDiff i))))

theorem deriv_circleCurve_ne_zero {ι : S.carrier → ℂ} (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 ι)
    (hιd : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x)) (hℓ : IsCircleLoops ℓ) (i : Fin n)
    (t : ℝ) : deriv (circleCurve ι ℓ i) t ≠ 0 := by
  let z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  let κ : ℝ → EuclideanHalfSpace 1 × N.carrier := fun t => (z, ℓ i t)
  have hz : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) (fun _ : ℝ => z) t := mdifferentiableAt_const
  have hb : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (ℓ i) t :=
    (hℓ.contMDiff i).mdifferentiableAt one_ne_zero
  have hκ : MDifferentiableAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 1)) κ t := hz.prodMk hb
  have hκi : Injective (mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 1)) κ t) := fun a b h => by
    rw [show κ = fun t => (z, ℓ i t) from rfl, hz.mfderiv_prod hb] at h
    exact hℓ.injective_mfderiv i t (congrArg Prod.snd h)
  have hC := (S.isLocalDiffeomorph_outCollar (κ t))
  have hC1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ S.outCollar (κ t) := hC
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hg : Injective (fderiv ℝ (circleCurve ι ℓ i) t) := by
    rw [← mfderiv_eq_fderiv, show circleCurve ι ℓ i = ι ∘ (S.outCollar ∘ κ) from rfl,
      mfderiv_comp t (hι.mdifferentiableAt one_ne_zero) ((hC1.mdifferentiableAt hinf).comp t hκ),
      mfderiv_comp t (hC1.mdifferentiableAt hinf) hκ]
    refine ((hιd _).injective.comp (Injective.comp ?_ hκi) : _)
    rw [← hC1.mfderivToContinuousLinearEquiv_coe hinf]
    exact (hC1.mfderivToContinuousLinearEquiv hinf).injective
  intro h0
  rw [← fderiv_apply_one_eq_deriv] at h0
  exact one_ne_zero (hg (h0.trans (map_zero _).symm))

end TuraevViro.Surfaces
