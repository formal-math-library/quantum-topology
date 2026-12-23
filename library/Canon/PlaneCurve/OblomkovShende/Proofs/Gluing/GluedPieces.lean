/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ChiProduct
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.PiecewiseInverse
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.IdealSets
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.RationalFamily
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.Fibre

/-!
# The ideals glued over a piece

Over a piece of ideals of `W` with a rational frame, and a constructible set of covectors, the
glued ideals form a constructible set with the product of the two Euler characteristics: gluing
is piecewise rational, and so is reading the ideal modulo `W` and the covector back.

## Main definitions

* `SkeinStructure.PlaneCurve.Gluing.readCovector`: the covector read off a glued ideal.
* `SkeinStructure.PlaneCurve.Gluing.gluedPiece`: the ideals glued over a piece.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.subspaceChi_gluedPiece`.
-/

open Set Module Matrix Polynomial
open SkeinStructure.Constructible
open scoped ComplexOrder

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

variable {σ : Type} {X : Set (σ → ℝ)}

variable {W : Polynomial (PowerSeries ℂ)} {N : ℕ}

/-- Gluing is a rational family in a rational family of ideals, frames and covectors. -/
theorem isRationalFamily_gluedSubspace (hN : N ≠ 0) (l : ℕ) {m t : ℕ}
    (a : End ℂ (Fin W.natDegree → ℂ)) (hX : IsConstructible X)
    {Ψ : (σ → ℝ) → Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ)}
    (hΨ : IsRationalFamily Ψ X)
    {φ : (σ → ℝ) → Matrix (Fin W.natDegree) (Fin (m + 1) × Fin W.natDegree) ℂ}
    (hφ : ∀ i k, IsPiecewiseRationalOn (fun x => φ x i k) X)
    {θ : (σ → ℝ) → Dual ℂ (Fin W.natDegree → ℂ)}
    (hθ : ∀ k, IsPiecewiseRationalOn (fun x => θ x (Pi.single k 1)) X) :
    IsRationalFamily (fun x => gluedSubspace W N hN l (Ψ x) (φ x).toLin' a t (θ x)) X := by
  classical
  let T := fun x => branchLow (W * branchEq N) N l (W.natDegree + t) hN -
    (LinearMap.pi fun s : Fin (W.natDegree + t) => PowerSeries.coeff (s : ℕ)) ∘ₗ
      covectorSeries a (θ x) t ∘ₗ (φ x).toLin' ∘ₗ windowRed W N l m
  refine (hΨ.comap_const hX (windowRed W N l m)).inf
    (IsRationalFamily.of_ker hX (M := fun x => LinearMap.toMatrix' (T x))
      (fun s u => ?_) fun x _ => by rw [Matrix.toLin'_toMatrix']) hX
  -- an entry is bilinear in the covector and the frame
  have e : ∀ x, LinearMap.toMatrix' (T x) s u =
      branchLow (W * branchEq N) N l (W.natDegree + t) hN (Pi.single u 1) s -
        ∑ k, θ x (Pi.single k 1) * ∑ i,
          LinearMap.toMatrix' (a ^ (W.natDegree + t - 1 - (s : ℕ))) k i *
            ∑ p, φ x i p * windowRed W N l m (Pi.single u 1) p := by
    intro x
    rw [LinearMap.toMatrix'_apply]
    simp only [T, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.pi_apply, Pi.sub_apply,
      coeff_covectorSeries a (θ x) t _ s.isLt]
    congr 1
    conv_lhs => rw [pi_eq_sum_univ' ((a ^ (W.natDegree + t - 1 - (s : ℕ))) _), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, ← LinearMap.toMatrix'_mulVec]
    simp [Matrix.mulVec, dotProduct]
  refine IsPiecewiseRationalOn.congr ?_ fun x _ => e x
  exact (IsPiecewiseRationalOn.const _ X).sub (IsPiecewiseRationalOn.sum fun k => (hθ k).mul
    (IsPiecewiseRationalOn.sum fun i => (IsPiecewiseRationalOn.const _ X).mul
      (IsPiecewiseRationalOn.sum fun p => (hφ i p).mul (IsPiecewiseRationalOn.const _ X))))

variable (W) (N) in
/-- The covector read off a glued ideal, from the matrix of its frame and its projector. -/
def readCovector (hN : N ≠ 0) (l m t : ℕ)
    (φ : Matrix (Fin W.natDegree) (Fin (m + 1) × Fin W.natDegree) ℂ)
    (P : Matrix (Fin (l + 1) × Fin (W * branchEq N).natDegree)
      (Fin (l + 1) × Fin (W * branchEq N).natDegree) ℂ) :
    Fin W.natDegree → ℂ := fun k =>
  let A := φ * LinearMap.toMatrix' (windowRed W N l m) * P
  branchLow (W * branchEq N) N l (W.natDegree + t) hN
    ((P * (Aᴴ * (A * Aᴴ)⁻¹)) *ᵥ Pi.single k 1)
    ⟨W.natDegree + t - 1, by have := k.isLt; omega⟩

/-- The reading is piecewise rational. -/
theorem isPiecewiseRationalOn_readCovector (hN : N ≠ 0) (l m t : ℕ) (hX : IsConstructible X)
    {φ : (σ → ℝ) → Matrix (Fin W.natDegree) (Fin (m + 1) × Fin W.natDegree) ℂ}
    (hφ : ∀ i k, IsPiecewiseRationalOn (fun x => φ x i k) X)
    {P : (σ → ℝ) → Matrix (Fin (l + 1) × Fin (W * branchEq N).natDegree)
      (Fin (l + 1) × Fin (W * branchEq N).natDegree) ℂ}
    (hP : ∀ i k, IsPiecewiseRationalOn (fun x => P x i k) X) (k : Fin W.natDegree) :
    IsPiecewiseRationalOn (fun x => readCovector W N hN l m t (φ x) (P x) k) X := by
  classical
  have hA : ∀ i j, IsPiecewiseRationalOn
      (fun x => (φ x * LinearMap.toMatrix' (windowRed W N l m) * P x) i j) X :=
    isPiecewiseRationalOn_mul_apply (isPiecewiseRationalOn_mul_apply hφ
      fun i j => IsPiecewiseRationalOn.const _ X) hP
  have hAh : ∀ i j, IsPiecewiseRationalOn
      (fun x => (φ x * LinearMap.toMatrix' (windowRed W N l m) * P x)ᴴ i j) X := fun i j => by
    obtain ⟨K, S, hS, hc, hr⟩ := hA j i
    exact ⟨K, S, hS, hc, fun p => (hr p).conj⟩
  have hZ := isPiecewiseRationalOn_mul_apply hP (isPiecewiseRationalOn_mul_apply hAh
    (isPiecewiseRationalOn_matrixInv hX (isPiecewiseRationalOn_mul_apply hA hAh)))
  set β := (LinearMap.proj (⟨W.natDegree + t - 1, by have := k.isLt; omega⟩ :
    Fin (W.natDegree + t))) ∘ₗ branchLow (W * branchEq N) N l (W.natDegree + t) hN
  refine (IsPiecewiseRationalOn.sum fun u => (hZ u k).mul
    (IsPiecewiseRationalOn.const (β (Pi.single u 1)) X)).congr fun x _ => ?_
  show β _ = _
  rw [pi_eq_sum_univ' ((_ : Matrix _ _ ℂ) *ᵥ Pi.single k 1), map_sum]
  exact Finset.sum_congr rfl fun u _ => by simp [Matrix.mulVec_single]

variable {m t l : ℕ} {M : Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ)}
  {φ : Matrix (Fin W.natDegree) (Fin (m + 1) × Fin W.natDegree) ℂ}
  {a : End ℂ (Fin W.natDegree → ℂ)} {η θ : Dual ℂ (Fin W.natDegree → ℂ)}

/-- The reading recovers the covector. -/
theorem IsFrame.readCovector_eq (h : IsFrame W M φ.toLin' a η) (hN : W.natDegree < N)
    (hθ : θ ∘ₗ (a ^ t) = η) (hl : m + t = l) (k : Fin W.natDegree) :
    readCovector W N (by omega) l m t φ (toMatrix (subspaceCoord
      (gluedSubspace W N (by omega) l M φ.toLin' a t θ))) k = θ (Pi.single k 1) := by
  classical
  set U := gluedSubspace W N (by omega : N ≠ 0) l M φ.toLin' a t θ with hU
  set P := toMatrix (subspaceCoord U)
  set A := φ * LinearMap.toMatrix' (windowRed W N l m) * P with hA
  have happ : ∀ u, A *ᵥ u = φ.toLin' (windowRed W N l m (P *ᵥ u)) := fun u => by
    rw [hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      Matrix.toLin'_apply]
  have hsurj : ∀ c, ∃ u, A *ᵥ u = c := fun c => by
    obtain ⟨v, hv, rfl⟩ := h.surjOn c
    rw [← h.map_windowRed_gluedSubspace hN hθ hl] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, by rw [happ, (toMatrix_subspaceCoord_mulVec_eq_self_iff U u).2 hu]⟩
  have hdet : (A * Aᴴ).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨u, hu⟩ := hsurj v
    refine hv0 (dotProduct_star_self_eq_zero.1 ?_)
    rw [← hu, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hu,
      (Matrix.self_mul_conjTranspose_mulVec_eq_zero A v).1 hv, dotProduct_zero]
  set z := (Aᴴ * (A * Aᴴ)⁻¹) *ᵥ Pi.single k 1
  have hz : φ.toLin' (windowRed W N l m (P *ᵥ z)) = Pi.single k 1 := by
    rw [← happ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  rw [← hz, covector_apply_of_mem hN (by have := k.isLt; omega)
    (toMatrix_subspaceCoord_mulVec_mem U z : P *ᵥ z ∈ U)]
  simp only [readCovector, ← hA, Matrix.mulVec_mulVec, z]
  rfl

variable (W) (N) in
/-- The ideals glued over a piece and a set of covectors. -/
def gluedPiece (hN : N ≠ 0) (l : ℕ) {m : ℕ} (t : ℕ)
    (P : Set (Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ)))
    (φ : ((Fin (m + 1) × Fin W.natDegree) × (Fin (m + 1) × Fin W.natDegree) × Bool → ℝ) →
      Matrix (Fin W.natDegree) (Fin (m + 1) × Fin W.natDegree) ℂ)
    (a : End ℂ (Fin W.natDegree → ℂ)) (Θ : Set (Fin W.natDegree × Bool → ℝ)) :
    Set (Submodule ℂ (Fin (l + 1) × Fin (W * branchEq N).natDegree → ℂ)) :=
  {U | ∃ M ∈ P, ∃ z ∈ Θ,
    U = gluedSubspace W N hN l M (φ (subspaceCoord M)).toLin' a t (covectorOfCoord z)}

variable {P : Set (Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ))}
  {Φ : ((Fin (m + 1) × Fin W.natDegree) × (Fin (m + 1) × Fin W.natDegree) × Bool → ℝ) →
    Matrix (Fin W.natDegree) (Fin (m + 1) × Fin W.natDegree) ℂ}
  {Θ : Set (Fin W.natDegree × Bool → ℝ)}

/-- **Gluing over a piece.** The glued ideals form a constructible set with the product of the
Euler characteristics. -/
theorem subspaceChi_gluedPiece (hN : W.natDegree < N) (hl : m + t = l)
    (hP : IsConstructible (subspaceCoord '' P))
    (hΦ : ∀ i k, IsRationalOn (fun x => Φ x i k) (subspaceCoord '' P))
    (hframe : ∀ M ∈ P, IsFrame W M (Φ (subspaceCoord M)).toLin' a η)
    (hΘ : IsConstructible Θ) (hΘη : ∀ z ∈ Θ, covectorOfCoord z ∘ₗ (a ^ t) = η) :
    IsConstructible (subspaceCoord '' gluedPiece W N (by omega) l t P Φ a Θ) ∧
      subspaceChi (gluedPiece W N (by omega) l t P Φ a Θ) = subspaceChi P * chi Θ := by
  classical
  have hN0 : N ≠ 0 := by omega
  -- the base
  set X := coordProd (subspaceCoord '' P) Θ with hXdef
  have hX : IsConstructible X := hP.coordProd hΘ
  have hXl : X ⊆ {x | x ∘ Sum.inl ∈ subspaceCoord '' P} := fun x hx => hx.1
  have hM : IsRationalFamily
      (fun x : _ ⊕ (Fin W.natDegree × Bool) → ℝ =>
        LinearMap.range (toMatrix (x ∘ Sum.inl)).toLin') X := by
    have h0 : IsRationalFamily
        (fun y : _ → ℝ => LinearMap.range (toMatrix y).toLin') (subspaceCoord '' P) :=
      IsRationalFamily.of_coord_eq fun y ⟨M, _, e⟩ => by rw [← e, range_toMatrix_subspaceCoord]
    exact (h0.comp_coordMap Sum.inl).mono hXl
  have hglue := isRationalFamily_gluedSubspace (W := W) hN0 l (t := t) a hX hM
    (φ := fun x => Φ (x ∘ Sum.inl))
    (fun i k => ((hΦ i k).isPiecewiseRationalOn.comp_coordMap Sum.inl).mono hXl)
    (θ := fun x => covectorOfCoord (x ∘ Sum.inr))
    (fun k => ((isRationalOn_complexCoord Θ k).isPiecewiseRationalOn.comp_coordMap Sum.inr).mono
      (fun x hx => hx.2) |>.congr fun x _ => by simp [covectorOfCoord_apply, Pi.single_apply])
  -- the target
  set S := gluedPiece W N hN0 l t P Φ a Θ with hSdef
  set Y₀ := subspaceCoord '' idealSubspaces (W * branchEq N) l
  have hY₀ : IsConstructible Y₀ := isConstructible_idealSubspaces _ l
  let U : ((Fin (l + 1) × Fin (W * branchEq N).natDegree) ×
      (Fin (l + 1) × Fin (W * branchEq N).natDegree) × Bool → ℝ) →
      Submodule ℂ (Fin (l + 1) × Fin (W * branchEq N).natDegree → ℂ) :=
    fun y => LinearMap.range (toMatrix y).toLin'
  have hU : ∀ V, U (subspaceCoord V) = V := range_toMatrix_subspaceCoord
  have hUfam : IsRationalFamily U Y₀ :=
    IsRationalFamily.of_coord_eq fun y ⟨V, _, e⟩ => by rw [← e, hU]
  have hJ := hUfam.map_const hY₀ (windowRed W N l m)
  set J := fun y => (U y).map (windowRed W N l m) with hJdef
  set Y₁ := Y₀ ∩ (fun y => subspaceCoord (J y)) ⁻¹' (subspaceCoord '' P) with hY₁def
  have hY₁ : IsConstructible Y₁ :=
    isConstructible_preimage_of_piecewiseRational hY₀ hJ.coord_apply hP
  let θ := fun y k => readCovector W N hN0 l m t (Φ (subspaceCoord (J y))) (toMatrix y) k
  have hΦJ : ∀ i k, IsPiecewiseRationalOn (fun y => Φ (subspaceCoord (J y)) i k) Y₁ := fun i k =>
    (hJ.mono inter_subset_left).comp hY₁ (hΦ i k).isPiecewiseRationalOn fun y hy => hy.2
  have hθ : ∀ k, IsPiecewiseRationalOn (fun y => θ y k) Y₁ :=
    isPiecewiseRationalOn_readCovector hN0 l m t hY₁ hΦJ
      fun i k => (isRationalOn_toMatrix id Y₁ i k).isPiecewiseRationalOn
  let G := fun y => (Sum.elim (subspaceCoord (J y)) (realCoord (θ y)) :
    _ ⊕ (Fin W.natDegree × Bool) → ℝ)
  have hG : ∀ s, IsPiecewiseRationalOn (fun y => (G y s : ℂ)) Y₁ := by
    rintro (s | ⟨k, b⟩)
    · exact (hJ.mono inter_subset_left).coord_apply s
    · exact IsPiecewiseRationalOn.matrixCoord_apply
        (A := fun y => Matrix.of fun (p : Fin W.natDegree) (_ : Unit) => θ y p)
        (fun p _ => hθ p) (k, (), b)
  set Y₂ := Y₁ ∩ G ⁻¹' X
  have hY₂ : IsConstructible Y₂ := isConstructible_preimage_of_piecewiseRational hY₁ hG hX
  let Ψ := fun y => gluedSubspace W N hN0 l (J y) (Φ (subspaceCoord (J y))).toLin' a t
    (covectorOfCoord (realCoord (θ y)))
  have hΨ : IsRationalFamily Ψ Y₂ :=
    isRationalFamily_gluedSubspace hN0 l a hY₂ (hJ.mono fun y hy => hy.1.1)
      (fun i k => (hΦJ i k).mono inter_subset_left) fun k =>
      ((hθ k).mono inter_subset_left).congr fun y _ => by
        simp [covectorOfCoord_apply, Pi.single_apply, complexCoord_realCoord]
  -- reading inverts gluing
  have hread : ∀ M ∈ P, ∀ z ∈ Θ,
      let y := subspaceCoord (gluedSubspace W N hN0 l M (Φ (subspaceCoord M)).toLin' a t
        (covectorOfCoord z))
      J y = M ∧ realCoord (θ y) = z ∧ y ∈ Y₀ := by
    intro M hM z hz y
    have hJy : J y = M := by
      simp only [J, y, hU]
      exact (hframe M hM).map_windowRed_gluedSubspace hN (hΘη z hz) hl
    refine ⟨hJy, ?_, ⟨_, (hframe M hM).gluedSubspace_mem hN (hΘη z hz) hl, rfl⟩⟩
    refine Eq.trans ?_ (coordOfCovector_covectorOfCoord z)
    refine congrArg realCoord (funext fun k => ?_)
    simp only [θ, hJy]
    exact (hframe M hM).readCovector_eq hN (hΘη z hz) hl k
  have himage : subspaceCoord '' S = Y₂ ∩ {y | subspaceCoord (Ψ y) = y} := by
    ext y
    constructor
    · rintro ⟨_, ⟨M, hM, z, hz, rfl⟩, rfl⟩
      obtain ⟨hJy, hθy, hy₀⟩ := hread M hM z hz
      refine ⟨⟨⟨hy₀, M, hM, (congrArg subspaceCoord hJy).symm⟩, ⟨M, hM, ?_⟩, ?_⟩, ?_⟩
      · exact (congrArg subspaceCoord hJy).symm
      · simp only [G, Sum.elim_comp_inr, hθy]
        exact hz
      · simp only [mem_ofPred_eq, Ψ, hJy, hθy]
    · rintro ⟨⟨⟨-, M, hM, e⟩, hGX⟩, hy⟩
      refine ⟨Ψ y, ⟨M, hM, realCoord (θ y), hGX.2, ?_⟩, hy⟩
      have hJy : J y = M := subspaceCoord_injective e.symm
      simp only [Ψ, hJy]
  have hS : IsConstructible (subspaceCoord '' S) := by
    rw [himage]
    have h := isConstructible_preimage_of_piecewiseRational hY₂
      (f := fun y => Sum.elim y (subspaceCoord (Ψ y))) (fun s => ?_)
      (T := {w | w ∘ Sum.inl = w ∘ Sum.inr}) ?_
    · convert h using 1
      ext y
      exact and_congr_right fun _ => ⟨fun e => e.symm, fun e => e.symm⟩
    · rcases s with s | s
      · exact (isRationalOn_ofReal s).isPiecewiseRationalOn
      · exact hΨ.coord_apply s
    · refine IsAlgebraic.isConstructible ?_
      convert isAlgebraic_setOf_forall_eval_eq_zero
        (ι := (Fin (l + 1) × Fin (W * branchEq N).natDegree) ×
          (Fin (l + 1) × Fin (W * branchEq N).natDegree) × Bool)
        (fun s => MvPolynomial.X (Sum.inl s) - MvPolynomial.X (Sum.inr s)) using 1
      ext w
      simp [funext_iff, sub_eq_zero, Complex.ofReal_inj]
  refine ⟨hS, ?_⟩
  rw [subspaceChi, subspaceChi, ← chi_coordProd hP hΘ]
  refine (chi_eq_of_piecewiseRational_invOn hX hS hglue.coord_apply
    (fun s => (hG s).mono ?_) (fun x hx => ?_) ?_ ⟨fun x hx => ?_, fun y hy => ?_⟩).symm
  · rw [himage]; exact fun y hy => hy.1.1
  · obtain ⟨⟨M, hM, e⟩, hz⟩ := hx
    refine ⟨_, ⟨M, hM, _, hz, rfl⟩, ?_⟩
    simp only [← e, range_toMatrix_subspaceCoord]
  · rw [himage]; exact fun y hy => hy.1.2
  · obtain ⟨⟨M, hM, e⟩, hz⟩ := hx
    obtain ⟨hJy, hθy, -⟩ := hread M hM _ hz
    funext s
    rcases s with s | s
    · simp only [← e, range_toMatrix_subspaceCoord, G, Sum.elim_inl, hJy]
      exact congrFun e s
    · simp only [← e, range_toMatrix_subspaceCoord, G, Sum.elim_inr, hθy]
      rfl
  · rw [himage] at hy
    simp only [G, Sum.elim_comp_inl, Sum.elim_comp_inr, range_toMatrix_subspaceCoord]
    exact hy.2

end SkeinStructure.PlaneCurve.Gluing

end
