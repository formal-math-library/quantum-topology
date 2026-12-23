import Canon.TangleGeneral.Higher.Proofs.Birth.Param
import Canon.TangleGeneral.Higher.Proofs.Members.BasisReversed
import Canon.TangleGeneral.Higher.Proofs.Pairs.Configuration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# Planes through the axes of the rows

A plane through the axes of the rows up to `p` is their span with the orthogonal plane where the
rows vanish.  The height of a birth on it needs no basis: the profile at the coordinate of the
axis less the squares of the other rows, with the squares of the coordinates not read scaled by a
constant, of the sign of the coordinates after the axis if there are any.  In a suitable basis
the plane is aligned and flat and this is the birth height.

## Main definitions

* `TangleGeneral.Higher.IsRow p r`: the horizontal directions which are read.
* `TangleGeneral.Higher.HasRowAxes p D`: the planes through the axes of the rows.
* `TangleGeneral.Higher.flatHeight p μ`: the height.
* `TangleGeneral.Higher.Member.IsFlatBirth p μ`: the members of this height over such planes.

## Main results

* `TangleGeneral.Higher.exists_basis_of_hasRowAxes`, `aligned_flat_of_basis`: **the aligned flat
  bases.**
* `TangleGeneral.Higher.Member.IsFlatBirth.exists_aligned`: the aligned flat member at a parameter.
* `TangleGeneral.Higher.Member.IsFlatBirth.isPlaced_sheet`: the members are placed.
-/

open Set Finset Function HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 2)}

/-- The horizontal directions read by the rows up to `p`. -/
abbrev IsRow (p : Fin (n + 2)) (r : Fin (k + (n + 1))) : Prop :=
  k ≤ (r : ℕ) ∧ k + (n + 1) ≤ (r : ℕ) + p + 1

/-- Having a row is decidable. -/
instance (p : Fin (n + 2)) : DecidablePred (HasRow p) := fun a ↦
  inferInstanceAs (Decidable (a ≤ p ∧ (p : ℕ) + 1 ≤ n + 1 + a))

/-- The plane of a frame contains the axes of the rows. -/
def HasRowAxes (p : Fin (n + 2)) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : Prop :=
  ∀ r, IsRow p r → Pi.single r 1 ∈ range D

/-- The sign of the squares of the coordinates not read. -/
def restSign (p : Fin (n + 2)) : ℝ :=
  if p = Fin.last (n + 1) then -1 else 1

/-- The factor of the square of a horizontal coordinate. -/
def flatWeight (p : Fin (n + 2)) (r : Fin (k + (n + 1))) : ℝ :=
  if IsRow p r then (if r = Fin.last (k + n) then 0 else -1)
  else restSign p * (3 * ((n : ℝ) + 2))

/-- **The height of a birth over a plane through the axes of the rows**, at horizontal
coordinates. -/
def flatHeight (p : Fin (n + 2)) (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  μ (q.1 (Fin.last (k + n)), q.2) + ∑ r, flatWeight p r * q.1 r ^ 2

/-- It is smooth. -/
theorem contDiff_flatHeight {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (flatHeight (k := k) p μ) := by
  have h : ∀ i : Fin (k + (n + 1)), ContDiff ℝ ∞
      fun q : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) ↦ q.1 i :=
    fun i ↦ (contDiff_apply ℝ ℝ i).comp contDiff_fst
  exact (hμ.comp ((h _).prodMk contDiff_snd)).add
    (ContDiff.sum fun i _ ↦ contDiff_const.mul ((h i).pow 2))

/-- The coordinate read in a direction. -/
abbrev rowCoord (p : Fin (n + 2)) (r : Fin (k + (n + 1))) : Fin (n + 2) :=
  ⟨(r : ℕ) + p + 1 - (k + (n + 1)), by omega⟩

/-- The direction reading a coordinate. -/
abbrev coordRow (p a : Fin (n + 2)) (ha : a ≤ p) : Fin (k + (n + 1)) :=
  ⟨k + (n + 1) + a - (p + 1), by have := Fin.le_def.1 ha; omega⟩

/-- The rows read the coordinates which are read, one each. -/
theorem sum_isRow (f : Fin (n + 2) → ℝ) :
    (∑ r : Fin (k + (n + 1)), if IsRow p r then f (rowCoord p r) else 0) =
      ∑ a, if HasRow p a then f a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun r _ ↦ rowCoord p r)
    (fun a ha ↦ coordRow p a (Finset.mem_filter.1 ha).2.1) (fun r hr ↦ ?_) (fun a ha ↦ ?_)
    (fun r hr ↦ ?_) (fun a ha ↦ ?_) fun _ _ ↦ rfl
  · have h := (Finset.mem_filter.1 hr).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.le_def.2 (by simp; omega), by simp; omega⟩
  · obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 ha).2
    have := Fin.le_def.1 h₁
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp; omega, by simp; omega⟩
  · have h := (Finset.mem_filter.1 hr).2
    exact Fin.ext (by simp; omega)
  · obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 ha).2
    have := Fin.le_def.1 h₁
    exact Fin.ext (by simp; omega)

/-- The last horizontal direction reads the axis. -/
theorem isRow_last (p : Fin (n + 2)) : IsRow p (Fin.last (k + n) : Fin (k + (n + 1))) :=
  ⟨by simp, by simp; omega⟩

/-- It is the only one. -/
theorem rowCoord_eq_self_iff {r : Fin (k + (n + 1))} (hr : IsRow p r) :
    rowCoord p r = p ↔ r = Fin.last (k + n) := by
  have h₁ := hr.1
  have h₂ := r.isLt
  simp only [Fin.ext_iff, Fin.val_last]
  omega

variable {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}

/-- An injective frame has vectors vanishing in the rows for the coordinates not read, orthogonal
and scaled. -/
theorem exists_unread_vectors (hD : Injective D) :
    ∃ rest : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (k + (n + 1)) → ℝ),
      (∀ τ, rest τ ∈ LinearMap.range D.toLinearMap) ∧ (∀ τ r, IsRow p r → rest τ r = 0) ∧
      ∀ τ, 3 * ((n : ℝ) + 2) * ∑ r, rest τ r ^ 2 = ∑ a, if HasRow p a then 0 else τ a ^ 2 := by
  classical
  let c : ℝ := 3 * ((n : ℝ) + 2)
  have hc : 0 < c := by positivity
  let Φ : (Fin (n + 2) → ℝ) →ₗ[ℝ] ({r : Fin (k + (n + 1)) // IsRow p r} → ℝ) :=
    LinearMap.pi fun r ↦ (LinearMap.proj r.1).comp D.toLinearMap
  let E : (Fin (n + 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + (n + 1))) :=
    (WithLp.linearEquiv 2 ℝ (Fin (k + (n + 1)) → ℝ)).symm.toLinearMap.comp D.toLinearMap
  have hE : Injective E :=
    (WithLp.linearEquiv 2 ℝ (Fin (k + (n + 1)) → ℝ)).symm.injective.comp hD
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + (n + 1)))) := (LinearMap.ker Φ).map E
  have hcardRow : Fintype.card {r : Fin (k + (n + 1)) // IsRow p r} =
      Fintype.card {a : Fin (n + 2) // HasRow p a} := by
    have h := sum_isRow (k := k) (p := p) fun _ ↦ (1 : ℝ)
    simp only [Finset.sum_boole, Nat.cast_inj] at h
    simpa [Fintype.card_subtype] using h
  have hcard : Fintype.card {a : Fin (n + 2) // ¬ HasRow p a} ≤ Module.finrank ℝ W := by
    have h₁ : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.ker Φ) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective E hE _)).symm
    have h₂ := LinearMap.finrank_range_add_finrank_ker Φ
    have h₃ := Submodule.finrank_le (LinearMap.range Φ)
    rw [Module.finrank_fintype_fun_eq_card] at h₃
    rw [Module.finrank_fin_fun] at h₂
    rw [h₁, Fintype.card_subtype_compl, Fintype.card_fin]
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (α := {a : Fin (n + 2) // ¬ HasRow p a}) (β := Fin (Module.finrank ℝ W))
    (by rw [Fintype.card_fin]; exact hcard)
  let b := stdOrthonormalBasis ℝ W
  let e : {a : Fin (n + 2) // ¬ HasRow p a} → EuclideanSpace ℝ (Fin (k + (n + 1))) :=
    fun a ↦ (b (ι a) : EuclideanSpace ℝ (Fin (k + (n + 1))))
  have hortho : Orthonormal ℝ e :=
    (b.orthonormal.comp_linearIsometry W.subtypeₗᵢ).comp _ ι.injective
  let rest : (Fin (n + 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + (n + 1))) :=
    (Real.sqrt c)⁻¹ • ∑ a : {a : Fin (n + 2) // ¬ HasRow p a},
      (LinearMap.proj a.1).smulRight (e a)
  have hrest : ∀ τ r, IsRow p r → rest τ r = 0 := by
    intro τ r hr
    have he : ∀ a, e a r = 0 := fun a ↦ by
      obtain ⟨v, hv, hve⟩ := (b (ι a)).2
      show (b (ι a) : EuclideanSpace ℝ (Fin (k + (n + 1)))) r = 0
      rw [← hve]
      exact congrFun (LinearMap.mem_ker.1 hv) ⟨r, hr⟩
    simp [rest, he]
  have hnorm : ∀ τ, (∑ r, rest τ r ^ 2) * c = ∑ a, if HasRow p a then 0 else τ a ^ 2 := by
    intro τ
    have h : inner ℝ (rest τ) (rest τ) =
        (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ *
          ∑ a : {a : Fin (n + 2) // ¬ HasRow p a}, τ a * τ a) := by
      simp only [rest, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, real_inner_smul_left, real_inner_smul_right]
      rw [hortho.inner_sum]
      simp
    have h' : inner ℝ (rest τ) (rest τ) = ∑ r, rest τ r ^ 2 := by
      rw [PiLp.inner_apply]
      simp [sq]
    rw [← h', h, ← mul_assoc (Real.sqrt c)⁻¹, ← mul_inv, Real.mul_self_sqrt hc.le, mul_right_comm,
      inv_mul_cancel₀ hc.ne', one_mul]
    rw [← Finset.sum_subtype (Finset.univ.filter fun a ↦ ¬ HasRow p a) (by simp)
      fun a ↦ τ a * τ a, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ite_not, sq]
  refine ⟨(WithLp.linearEquiv 2 ℝ (Fin (k + (n + 1)) → ℝ)).toLinearMap.comp rest, fun τ ↦ ?_,
    hrest, fun τ ↦ (mul_comm _ _).trans (hnorm τ)⟩
  simp only [rest, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearEquiv.coe_coe, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_)
  obtain ⟨v, -, hv⟩ := (b (ι a)).2
  exact ⟨v, (congrArg (WithLp.linearEquiv 2 ℝ (Fin (k + (n + 1)) → ℝ)) hv :)⟩

/-- An injective frame through the axes has a basis of coordinates read in the rows, orthogonal
and scaled in the others. -/
theorem exists_basis_of_hasRowAxes (hD : Injective D) (hax : HasRowAxes p D) :
    ∃ A : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ),
      (∀ τ r, IsRow p r → D (A τ) r = τ (rowCoord p r)) ∧
      ∀ τ, (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D (A τ) r ^ 2) =
        ∑ a, if HasRow p a then 0 else τ a ^ 2 := by
  classical
  obtain ⟨rest, hmem', hrest, hnorm⟩ := exists_unread_vectors (p := p) hD
  let L : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    (LinearMap.pi fun r ↦ if IsRow p r then LinearMap.proj (rowCoord p r) else 0) +
      rest
  have hrow : ∀ τ r, IsRow p r → L τ r = τ (rowCoord p r) := fun τ r hr ↦ by
    simp [L, if_pos hr, hrest τ r hr]
  have hnot : ∀ τ r, ¬ IsRow p r → L τ r = rest τ r := fun τ r hr ↦ by simp [L, hr]
  have hsum : ∀ τ, (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * L τ r ^ 2) =
      ∑ a, if HasRow p a then 0 else τ a ^ 2 := fun τ ↦ by
    rw [← hnorm τ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp [hrest τ r hr]
    · rw [hnot τ r hr]
  have hmem : ∀ τ, L τ ∈ LinearMap.range D.toLinearMap := fun τ ↦ by
    refine Submodule.add_mem _ ?_ ?_
    · rw [pi_eq_sum_univ' ((LinearMap.pi fun r : Fin (k + (n + 1)) ↦
        if IsRow p r then LinearMap.proj (rowCoord p r) else 0) τ)]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      by_cases hr : IsRow p r
      · exact Submodule.smul_mem _ _ (hax r hr)
      · simp [hr]
    · exact hmem' τ
  have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun τ hτ ↦ funext fun a ↦ by
    by_cases ha : HasRow p a
    · have hr : IsRow p (coordRow (k := k) p a ha.1) := by
        have := Fin.le_def.1 ha.1
        have := ha.2
        exact ⟨by simp; omega, by simp; omega⟩
      have := (hrow τ _ hr).symm.trans (congrFun hτ _)
      rwa [show rowCoord p (coordRow (k := k) p a ha.1) = a from Fin.ext (by
        have := Fin.le_def.1 ha.1; have := ha.2; simp; omega)] at this
    · have h := hsum τ
      simp only [hτ, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, ite_self, Finset.sum_const_zero] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ?_).1 h.symm a (Finset.mem_univ a)
      · simpa [ha] using this
      · split_ifs <;> positivity
  let A₀ : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    (LinearEquiv.ofInjective D.toLinearMap hD).symm.toLinearMap.comp
      (LinearMap.codRestrict _ L hmem)
  have hA₀ : ∀ τ, D (A₀ τ) = L τ := fun τ ↦
    congrArg Subtype.val ((LinearEquiv.ofInjective D.toLinearMap hD).apply_symm_apply ⟨_, hmem τ⟩)
  have hA₀inj : Injective A₀ := fun x y h ↦ hinj (by rw [← hA₀, ← hA₀, h])
  refine ⟨(LinearEquiv.ofInjectiveEndo A₀ hA₀inj).toContinuousLinearEquiv, fun τ r hr ↦ ?_,
    fun τ ↦ ?_⟩
  · show D (A₀ τ) r = _
    rw [hA₀, hrow τ r hr]
  · show (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D (A₀ τ) r ^ 2) = _
    rw [hA₀, hsum]

/-- **In a basis of coordinates read in the rows, orthogonal and scaled in the others, the plane
is aligned and flat and its height is the birth height.** -/
theorem aligned_flat_of_basis {A : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ)}
    (hrow : ∀ τ r, IsRow p r → D (A τ) r = τ (rowCoord p r))
    (hsum : ∀ τ, (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D (A τ) r ^ 2) =
      ∑ a, if HasRow p a then 0 else τ a ^ 2) :
    (∀ τ a, a ≤ p → ∀ r : Fin (k + (n + 1)), k ≤ (r : ℕ) →
        (r : ℕ) + (p : ℕ) + 1 = k + (n + 1) + a → D (A τ) r = τ a) ∧
      (∀ τ (r : Fin (k + (n + 1))), ((r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + (n + 1)) →
        3 * (((n + 1 : ℕ) : ℝ) + 1) * D (A τ) r ^ 2 ≤ ∑ i, if i = p then 0 else τ i ^ 2) ∧
      ∀ (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) τ σ,
        flatHeight p μ (D (A τ), σ) = birthHeight p μ (τ, σ) := by
  refine ⟨fun τ a ha r hr hra ↦ ?_, fun τ r hr ↦ ?_, fun μ τ σ ↦ ?_⟩
  · have := Fin.le_def.1 ha
    rw [hrow τ r ⟨hr, by omega⟩]
    exact congrArg τ (Fin.ext (by simp; omega))
  · have hn : ¬ IsRow p r := fun h ↦ by omega
    have h₁ : (∑ a, if HasRow p a then 0 else τ a ^ 2) ≤
        ∑ i, if i = p then 0 else τ i ^ 2 := Finset.sum_le_sum fun a _ ↦ by
      by_cases hp : a = p
      · subst hp
        simp [HasRow, show (a : ℕ) + 1 ≤ n + 1 + a by omega]
      · rw [if_neg hp]
        split_ifs
        exacts [sq_nonneg _, le_rfl]
    refine le_trans ?_ h₁
    rw [← hsum τ]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ ?_) (Finset.mem_univ r))
    · rw [if_neg hn]
      push_cast
      linarith
    · split_ifs <;> positivity
  · have hax' : D (A τ) (Fin.last (k + n)) = τ p :=
      (hrow τ _ (isRow_last p)).trans (congrArg τ
        ((rowCoord_eq_self_iff (isRow_last p)).2 rfl))
    rw [flatHeight, birthHeight]
    dsimp only
    rw [hax']
    congr 1
    have hsplit : ∀ r, flatWeight p r * D (A τ) r ^ 2 =
        (if IsRow p r then (if rowCoord p r = p then 0 else -1) * τ (rowCoord p r) ^ 2 else 0) +
          restSign p * (if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D (A τ) r ^ 2) := fun r ↦ by
      unfold flatWeight
      by_cases hr : IsRow p r
      · simp only [if_pos hr, hrow τ r hr, rowCoord_eq_self_iff hr]
        ring
      · simp only [if_neg hr]
        ring
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, sum_isRow (k := k) fun a ↦ (if a = p then 0 else -1) * τ a ^ 2, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : HasRow p a
    · simp only [if_pos ha]
      rcases ha.1.lt_or_eq with h | rfl
      · simp [axisSign, h, h.ne]
      · simp [axisSign]
    · simp only [if_neg ha]
      rcases not_and_or.1 ha with h | h
      · have h' : p < a := not_le.1 h
        have hp : p ≠ Fin.last (n + 1) := fun e ↦ (e ▸ h').not_ge (Fin.le_last a)
        simp [axisSign, not_lt.2 h'.le, h'.ne', restSign, hp]
      · have hp : p = Fin.last (n + 1) := Fin.ext (by simp; omega)
        have hap : a < p := Fin.lt_def.2 (by simp [hp]; omega)
        rw [hp] at hap
        simp [axisSign, hap, restSign, hp]

/-! ### The members -/

namespace Member

variable {M : Member k (n + 1) l} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **A birth member over planes through the axes of the rows**: over the extended simplex its
height is that of a birth there. -/
structure IsFlatBirth (M : Member k (n + 1) l) (p : Fin (n + 2))
    (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The planes contain the axes of the rows. -/
  hasRowAxes : ∀ s : ExtSimplex l, HasRowAxes p (M.dir s.1)
  /-- The height. -/
  height_eq : ∀ τ (s : ExtSimplex l), M.height (τ, s.1) = flatHeight p μ (M.dir s.1 τ, s.1)

/-- **In such a basis at a parameter the member is an aligned flat one with the height of a
birth**, on any side of the orientation. -/
theorem IsFlatBirth.exists_aligned_of_basis (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
    (s : ExtSimplex l) (A : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ))
    (hrow : ∀ τ r, IsRow p r → M.dir s.1 (A τ) r = τ (rowCoord p r))
    (hsum : ∀ τ, (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * M.dir s.1 (A τ) r ^ 2) =
      ∑ a, if HasRow p a then 0 else τ a ^ 2) :
    ∃ M' : Member k (n + 1) l, M'.IsAligned p ∧ M'.IsFlat p ∧ M'.height = birthHeight p μ ∧
      (∀ σ τ, M'.dir σ τ = M.dir s.1 (A τ)) ∧
        ∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1) := by
  obtain ⟨halign, hflat, hheight⟩ := aligned_flat_of_basis (l := l) hrow hsum
  obtain ⟨M', hh, hdir, hpath⟩ := M.exists_basis_of_det_ne_zero s
    (LinearMap.toMatrix' (A : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)))
    (by rw [LinearMap.det_toMatrix']; exact (A.toLinearEquiv.isUnit_det').ne_zero)
    (birthHeight p μ) (contDiff_birthHeight hμ) fun τ ↦ by
      rw [Matrix.toLin'_toMatrix', h.height_eq]
      exact hheight μ τ s.1
  simp only [Matrix.toLin'_toMatrix'] at hdir hpath
  refine ⟨M', fun s' τ a ha r hr hra ↦ ?_, fun s' τ r hr ↦ ?_, hh, hdir, hpath⟩
  · exact (congrFun (hdir s'.1 τ) r).trans (halign τ a ha r hr hra)
  · exact (congrFun (hdir s'.1 τ) r).symm ▸ hflat τ r hr

/-- **At a parameter such a member is an aligned flat one with the height of a birth**, in a
basis. -/
theorem IsFlatBirth.exists_aligned (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
    (s : ExtSimplex l) :
    ∃ (M' : Member k (n + 1) l) (A : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)),
      Surjective A ∧ M'.IsAligned p ∧ M'.IsFlat p ∧ M'.height = birthHeight p μ ∧
        ∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1) := by
  obtain ⟨A, hrow, hsum⟩ := exists_basis_of_hasRowAxes
    (injective_of_horizontalIncl (M.turn_zero s ▸ M.injective_turn (s, 0))) (h.hasRowAxes s)
  obtain ⟨M', hp, hf, hh, -, hpath⟩ := h.exists_aligned_of_basis hμ s A hrow hsum
  exact ⟨M', A, A.surjective, hp, hf, hh, hpath⟩

/-- **They are placed on intervals of a pair.** -/
theorem IsFlatBirth.isPlaced_sheet {kk : Fin (k + n + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ) (hI : IsPairPlaced I μ) :
    M.sheet.IsPlaced I :=
  isPlaced_sheet_of_bases fun s ↦ by
    obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ := h.exists_aligned hμ s
    exact ⟨M', A, hA, hpath, (hI.isBirthPlaced hp hf hh).isPlaced_sheet hμ hp hh⟩

end Member

end TangleGeneral.Higher
