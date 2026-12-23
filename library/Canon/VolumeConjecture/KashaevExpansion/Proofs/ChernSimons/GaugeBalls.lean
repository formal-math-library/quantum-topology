/-
Horoballs on which a gauge is triangular, and the vectors of the parabolic fixed points.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspCoset
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.IdentityLift

/-!
# The horoballs of a gauge

Above a height in cusp coordinates a gauge is triangular in the coordinate of each parabolic
fixed point. The first column of that coordinate is a vector of the point, equivariant up to
sign.

## Main results

* `VolumeConjecture.Expansion.isOriented_of_isPositive`
* `VolumeConjecture.Expansion.exists_gauge_height`
* `VolumeConjecture.Expansion.gaugeBalls`
* `VolumeConjecture.Expansion.cuspVector_smul`
-/

noncomputable section

open Set Topology Matrix CuspChains
open scoped MatrixGroups OnePoint

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure

/-- A positive structure is oriented. -/
theorem isOriented_of_isPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {S : CompleteStructure M}
    (h : S.IsPositive o) : S.IsOriented :=
  fun _ hγ => MonoidHom.mem_range.2 (exists_moebius_eq_of_isPositive h hγ)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Above some height a gauge is triangular in the coordinate of every parabolic fixed
point.** -/
theorem exists_gauge_height (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {f : UpperHalfSpace → SL(2, ℂ)} (hf : S.IsGauge f) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ (p : S.Cusp) (q : UpperHalfSpace), q ∈ h.above hΓ T p →
      (((h.coord hΓ p)⁻¹ * f q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  have hi : ∀ i, ∃ T : ℝ, 1 ≤ T ∧ ∀ q : UpperHalfSpace, T < q.t →
      (((g i)⁻¹ * f (g i • q) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := fun i =>
    exists_forall_triangular hf ((h.linearIndependent i).ne_zero 0) (h.shift_meridian i)
  choose T₀ hT₀ hT using hi
  refine ⟨2 + ∑ i, T₀ i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    zero_le_one.trans (hT₀ i)), fun p q hq => ?_⟩
  obtain ⟨hA, -⟩ := (h.exists_coord hΓ p).choose_spec
  set A := (h.exists_coord hΓ p).choose.1
  set i := (h.exists_coord hΓ p).choose.2
  obtain ⟨u, hu, rfl⟩ := hq
  have hiT : T₀ i < u.t := by
    have hu' : 2 + ∑ j, T₀ j < u.t := hu
    linarith [Finset.single_le_sum (fun j _ => zero_le_one.trans (hT₀ j)) (Finset.mem_univ i)]
  have h1 := hT i u hiT
  have he := hf.2.1 _ hA (g i • u)
  rw [show moebius A (g i • u) = (A * g i) • u from (mul_smul A (g i) u).symm, ← map_mul] at he
  show (((A * g i)⁻¹ * f ((A * g i) • u) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  rcases eq_or_eq_neg_of_moebius_eq he with e | e
  · rwa [e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · rw [e, _root_.mul_inv_rev, mul_assoc, mul_neg, inv_mul_cancel_left, mul_neg]
    simpa using h1

/-- The horoballs above a height at least two at the parabolic fixed points, as a ball system. -/
def gaugeBalls (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {T : ℝ} (hT : 2 ≤ T) :
    letI := cuspAction hΓ
    BallSystem S.Γ UpperHalfSpace S.Cusp :=
  letI := cuspAction hΓ
  { h.ballSystem hΓ with
    ball := h.above hΓ T
    isOpen_ball := h.isOpen_above hΓ T
    eq_of_mem := h.eq_of_mem_above hΓ (one_le_two.trans hT) (one_le_two.trans hT)
    smul_mem_ball := h.smul_mem_above hΓ T
    ball_mem_nhd := fun p => ⟨h.coord hΓ p * dilationMatrix T (two_pos.trans_le hT),
      (moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (h.coord_infty hΓ p),
      (horoball_mul_dilationMatrix _ _ _).subset⟩ }

/-- Outside the ends of the horoballs above a height the manifold is compact. -/
theorem isCompact_compl_ends_gaugeBalls (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {T : ℝ} (hT : 2 ≤ T) :
    letI := cuspAction hΓ
    IsCompact ((gaugeBalls hΓ h hT).ends (IsCuspCoordinates.projMap S))ᶜ := by
  let _ := cuspAction hΓ
  have he : (gaugeBalls hΓ h hT).ends (IsCuspCoordinates.projMap S) = ⋃ i, S.deepCusp (g i) T := by
    show S.proj '' (⋃ p, h.above hΓ T p) = _
    refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, q, hq, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨(h.exists_coord hΓ p).choose.2, _, ⟨q, hq, rfl⟩, ?_⟩
      show S.proj (g _ • q) = S.proj (((h.exists_coord hΓ p).choose.1 * g _) • q)
      rw [mul_smul]
      exact (S.proj_apply_of_mem (h.exists_coord hΓ p).choose_spec.1 _).symm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, mem_iUnion.2 ⟨⟨_, h.isParabolicFixedPoint_centre hΓ
        (A := 1) (by rw [map_one]; exact S.Γ.one_mem) i⟩, ?_⟩, rfl⟩
      rw [h.above_eq hΓ T (A := 1) (i := i) (by rw [map_one]; exact S.Γ.one_mem) rfl, one_mul]
      exact hx
  rw [he]
  exact h.isCompact_compl_iUnion_deepCusp T

/-- The vector of a parabolic fixed point: the first column of its coordinate. -/
def cuspVector (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (p : S.Cusp) :
    Fin 2 → ℂ :=
  fun j => h.coord hΓ p j 0

/-- **The coordinates are equivariant up to sign and a translation.** -/
theorem exists_coord_smul_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (γ : S.Γ)
    (p : S.Cusp) :
    ∃ w : ℂ,
      (lift hΓ).toFun γ * h.coord hΓ p =
          h.coord hΓ (letI := cuspAction hΓ; γ • p) * translationMatrix w ∨
        (lift hΓ).toFun γ * h.coord hΓ p =
          -(h.coord hΓ (letI := cuspAction hΓ; γ • p) * translationMatrix w) := by
  let _ := cuspAction hΓ
  obtain ⟨hA, hAp⟩ := (h.exists_coord hΓ p).choose_spec
  set A := (h.exists_coord hΓ p).choose.1
  set i := (h.exists_coord hΓ p).choose.2
  obtain ⟨hB, hBp⟩ := (h.exists_coord hΓ (γ • p)).choose_spec
  set B := (h.exists_coord hΓ (γ • p)).choose.1
  set j := (h.exists_coord hΓ (γ • p)).choose.2
  set L := (lift hΓ).toFun γ
  have hmem : moebius (B⁻¹ * L * A) ∈ S.Γ := by
    rw [map_mul, map_mul, map_inv]
    exact S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hB) (moebius_lift_mem hΓ γ)) hA
  have he : moebiusAtInfinity (B⁻¹ * L * A * g i) ∞ = moebiusAtInfinity (g j) ∞ := by
    rw [mul_assoc, moebiusAtInfinity_mul, hAp, moebiusAtInfinity_mul,
      show moebiusAtInfinity L p.1 = (γ • p).1 from rfl, ← hBp, moebiusAtInfinity_mul,
      moebiusAtInfinity_inv_apply]
  obtain ⟨hij, hcl⟩ := h.eq_of_centre_eq hmem he
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hcl
  have hmoe : moebius (B⁻¹ * L * A) = moebius (g i * translationMatrix w * (g i)⁻¹) := by
    rw [eq_conj_translation hw, map_mul moebius (g i * translationMatrix w),
      map_mul moebius (g i), map_inv, moebius_translationMatrix]
  refine ⟨w, ?_⟩
  show L * (A * g i) = B * g j * translationMatrix w ∨
    L * (A * g i) = -(B * g j * translationMatrix w)
  rw [← hij]
  rcases eq_or_eq_neg_of_moebius_eq hmoe with e | e
  · refine Or.inl ?_
    calc L * (A * g i) = B * (B⁻¹ * L * A) * g i := by group
      _ = B * g i * translationMatrix w := by rw [e]; group
  · refine Or.inr ?_
    calc L * (A * g i) = B * (B⁻¹ * L * A) * g i := by group
      _ = -(B * g i * translationMatrix w) := by
        rw [e, mul_neg, neg_mul]
        congr 1
        group

/-- **The vectors are equivariant up to sign.** -/
theorem cuspVector_smul (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (γ : S.Γ)
    (p : S.Cusp) :
    letI := cuspAction hΓ
    ((lift hΓ).toFun γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspVector hΓ h p =
        cuspVector hΓ h (γ • p) ∨
      ((lift hΓ).toFun γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspVector hΓ h p =
        -cuspVector hΓ h (γ • p) := by
  let _ := cuspAction hΓ
  have hcol : ∀ (A : SL(2, ℂ)) (w : ℂ) (j : Fin 2),
      ((A * translationMatrix w : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) j 0 = A j 0 :=
    fun A w j => by
    rw [Matrix.SpecialLinearGroup.coe_mul,
      show (translationMatrix w : Matrix (Fin 2) (Fin 2) ℂ) = !![1, w; 0, 1] from rfl]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨w, e | e⟩ := exists_coord_smul_eq hΓ h γ p
  · refine Or.inl (funext fun j => ?_)
    rw [cuspVector, ← hcol (h.coord hΓ (γ • p)) w j, ← e]
    simp [cuspVector, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · refine Or.inr (funext fun j => ?_)
    have h1 := congrArg (fun A : SL(2, ℂ) => A j 0) e
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, hcol] at h1
    rw [Pi.neg_apply, cuspVector, ← h1]
    simp [cuspVector, Matrix.mulVec, dotProduct, Matrix.mul_apply]

end VolumeConjecture.Expansion

end
