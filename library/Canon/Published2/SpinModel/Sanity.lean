/-
Tests for the tower of a spin model and its Jones projections.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Published2.SpinModel

/-!
# Tests for the tower of a spin model

* The levels increase, from the scalars on, and the level `2 m` is the algebra of the first `m`
  sites.
* The Jones projections are projections with `eₖ eₖ₊₁ eₖ = eₖ / n` and `eₖ₊₁ eₖ eₖ₊₁ = eₖ₊₁ / n`,
  and `eₖ` lies in the level `k + 1`.
-/

namespace Published2.SpinModel.Sanity

open Quantum.Lattice Matrix

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {κ : ∀ X : Finset ℕ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The matrices of size `n` as operators of the volume with the one site `s`. -/
noncomputable def oneSite (s : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] VolumeOp (fun _ => n) ({s} : Finset ℕ) :=
  (Matrix.toEuclideanCLM (n := ({s} : Finset ℕ) → Fin n) (𝕜 := ℂ)).toStarAlgHom.comp
    { (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.funUnique ({s} : Finset ℕ) (Fin n)).symm).toAlgHom with
      map_star' := fun x => (Matrix.conjTranspose_reindex _ _ x).symm }

/-- The operators at one site as a star homomorphism. -/
noncomputable def siteHom (κ : ∀ X : Finset ℕ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A) (s : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] A :=
  (κ {s}).comp (oneSite s)

variable (hκ : IsQuasiLocalAlgebra (fun _ => n) κ)

theorem siteHom_apply (s : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) : siteHom κ s x = siteOp hκ s x := by
  refine congrArg (κ {s}) (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.ext fun a b => ?_))
  rw [Matrix.of_apply, Fintype.prod_unique]
  rfl

/-- Two commuting copies `u` and `v` of the matrices, with `M` the matrix with all entries `1 / n`:
the projections `u M` and `∑ i, u eᵢᵢ * v eᵢᵢ` satisfy the relations of neighbouring Jones
projections. -/
theorem jones_relations (u v : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] A)
    (huv : ∀ x y, Commute (u x) (v y)) :
    u (of fun _ _ => (n : ℂ)⁻¹) * (∑ i, u (single i i 1) * v (single i i 1)) *
        u (of fun _ _ => (n : ℂ)⁻¹) = (n : ℂ)⁻¹ • u (of fun _ _ => (n : ℂ)⁻¹) ∧
      (∑ i, u (single i i 1) * v (single i i 1)) * u (of fun _ _ => (n : ℂ)⁻¹) *
        (∑ i, u (single i i 1) * v (single i i 1)) =
          (n : ℂ)⁻¹ • ∑ i, u (single i i 1) * v (single i i 1) := by
  set M : Matrix (Fin n) (Fin n) ℂ := of fun _ _ => (n : ℂ)⁻¹
  have h1 : ∀ i, M * single i i 1 * M = (n : ℂ)⁻¹ • M := fun i => by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [M]
    · exact fun j _ hj => by rw [Matrix.mul_single_apply_of_ne (hbj := hj), zero_mul]
    · simp
  have h2 : ∀ i j, (single i i 1 : Matrix (Fin n) (Fin n) ℂ) * M * single j j 1 =
      (n : ℂ)⁻¹ • single i j 1 := fun i j => by
    rw [Matrix.single_mul_mul_single]
    simp [M, Matrix.smul_single]
  have h3 : ∑ i, v (single i i 1) = 1 := by rw [← map_sum, Matrix.sum_single_one, map_one]
  constructor
  · rw [Finset.mul_sum, Finset.sum_mul]
    have h : ∀ i, u M * (u (single i i 1) * v (single i i 1)) * u M =
        (n : ℂ)⁻¹ • u M * v (single i i 1) := fun i => by
      rw [mul_assoc, mul_assoc, ← (huv M (single i i 1)).eq, ← mul_assoc, ← mul_assoc, ← map_mul,
        ← map_mul, h1, map_smul]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, h3, mul_one]
  · rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∀ j,
        u (single i i 1) * v (single i i 1) * u M * (u (single j j 1) * v (single j j 1)) =
          (n : ℂ)⁻¹ • (u (single i j 1) * v (single i i 1 * single j j 1)) := fun j => by
      rw [← smul_mul_assoc, ← map_smul, ← h2, map_mul, map_mul, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (v _) (u M), ← (huv M (single i i 1)).eq, mul_assoc,
        ← mul_assoc (v _) (u (single j j 1)), ← (huv (single j j 1) (single i i 1)).eq, mul_assoc]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => h j, Finset.sum_eq_single i]
    · rw [Matrix.single_mul_single_same, mul_one]
    · intro j _ hj
      rw [Matrix.single_mul_single_of_ne (h := hj.symm), map_zero, mul_zero, smul_zero]
    · simp

include hκ in
theorem commute_siteHom {s t : ℕ} (hst : s ≠ t)
    (x y : Matrix (Fin n) (Fin n) ℂ) : Commute (siteHom κ s x) (siteHom κ t y) :=
  hκ.commute_apply (Finset.disjoint_singleton.2 hst) _ _

theorem meanProjection_eq (s : ℕ) :
    meanProjection hκ s = siteHom κ s (of fun _ _ => (n : ℂ)⁻¹) := (siteHom_apply hκ s _).symm

theorem diagonalProjection_eq (s : ℕ) : diagonalProjection hκ s =
    ∑ i, siteHom κ s (single i i 1) * siteHom κ (s + 1) (single i i 1) := by
  simp only [siteHom_apply hκ]
  rfl

theorem jonesProjection_odd (s : ℕ) : jonesProjection hκ (2 * s + 1) = meanProjection hκ s := by
  rw [jonesProjection, if_pos (even_two_mul s), Nat.mul_div_cancel_left s two_pos]

theorem jonesProjection_even (s : ℕ) :
    jonesProjection hκ (2 * s + 2) = diagonalProjection hκ s := by
  rw [jonesProjection, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one s)),
    show (2 * s + 1) / 2 = s by omega]

/-- Property. Neighbouring Jones projections satisfy `e f e = e / n`. -/
theorem jonesProjection_mul_mul (k : ℕ) :
    jonesProjection hκ (k + 1) * jonesProjection hκ (k + 2) * jonesProjection hκ (k + 1) =
        (n : ℂ)⁻¹ • jonesProjection hκ (k + 1) ∧
      jonesProjection hκ (k + 2) * jonesProjection hκ (k + 1) * jonesProjection hκ (k + 2) =
        (n : ℂ)⁻¹ • jonesProjection hκ (k + 2) := by
  obtain ⟨s, rfl | rfl⟩ := k.even_or_odd'
  · rw [jonesProjection_odd, jonesProjection_even, meanProjection_eq, diagonalProjection_eq]
    exact jones_relations _ _ (commute_siteHom hκ s.succ_ne_self.symm)
  · rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by ring, jonesProjection_odd,
      show 2 * s + 1 + 1 = 2 * s + 2 by ring, jonesProjection_even, meanProjection_eq,
      diagonalProjection_eq, Finset.sum_congr rfl fun i _ =>
        (commute_siteHom hκ s.succ_ne_self.symm (single i i 1) (single i i 1)).eq]
    exact (jones_relations _ _ (commute_siteHom hκ s.succ_ne_self)).symm

/-- Property. The Jones projections are projections. -/
theorem isStarProjection_jonesProjection (k : ℕ) :
    IsStarProjection (jonesProjection hκ k) := by
  obtain _ | k := k
  · exact IsStarProjection.zero A
  obtain ⟨s, rfl | rfl⟩ := k.even_or_odd'
  · rw [jonesProjection_odd, meanProjection_eq]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, ← map_mul]
      congr 1
      ext a b
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.pos.ne'
      simp [Matrix.mul_apply]
      field_simp
    · rw [IsSelfAdjoint, ← map_star]
      congr 1
      ext a b
      simp
  · rw [show 2 * s + 1 + 1 = 2 * s + 2 by ring, jonesProjection_even, diagonalProjection_eq]
    have hc := commute_siteHom hκ s.succ_ne_self.symm
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : ∀ j, siteHom κ s (single i i 1) * siteHom κ (s + 1) (single i i 1) *
          (siteHom κ s (single j j 1) * siteHom κ (s + 1) (single j j 1)) =
            siteHom κ s (single i i 1 * single j j 1) *
              siteHom κ (s + 1) (single i i 1 * single j j 1) := fun j => by
        rw [map_mul, map_mul, (hc _ _).symm.mul_mul_mul_comm]
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => h j, Finset.sum_eq_single i]
      · rw [Matrix.single_mul_single_same, mul_one]
      · intro j _ hj
        rw [Matrix.single_mul_single_of_ne (h := hj.symm), map_zero, zero_mul]
      · simp
    · rw [IsSelfAdjoint, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul, ← map_star, ← map_star, Matrix.star_eq_conjTranspose, conjTranspose_single,
        star_one, (hc _ _).eq]

/-- Property. The levels increase. -/
theorem level_mono : Monotone (level hκ) := fun _ _ h =>
  StarAlgebra.adjoin_mono fun _ ⟨s, x, hx, ha⟩ => ⟨s, x, hx.elim (fun h1 => Or.inl (h1.trans_le h))
    fun h1 => (h1.1.trans_le h).lt_or_eq.imp_right fun h2 => ⟨h2, h1.2⟩, ha⟩

/-- Property. The lowest level is the scalars. -/
theorem level_zero : level hκ 0 = ⊥ := by
  rw [eq_bot_iff]
  exact StarAlgebra.adjoin_le fun _ ⟨s, x, hx, _⟩ =>
    hx.elim (fun h => absurd h (Nat.not_lt_zero _)) fun h => absurd h.1 (Nat.succ_ne_zero _)

/-- Property. The Jones projection `eₖ` lies in the level `k + 1`. -/
theorem jonesProjection_mem_level (k : ℕ) : jonesProjection hκ k ∈ level hκ (k + 1) := by
  obtain _ | k := k
  · exact zero_mem _
  obtain ⟨s, rfl | rfl⟩ := k.even_or_odd'
  · rw [jonesProjection_odd]
    exact StarAlgebra.subset_adjoin ℂ _ ⟨s, _, Or.inl (by omega), rfl⟩
  · rw [show 2 * s + 1 + 1 = 2 * s + 2 by ring, jonesProjection_even]
    exact sum_mem fun i _ => mul_mem
      (StarAlgebra.subset_adjoin ℂ _ ⟨s, _, Or.inl (by omega), rfl⟩)
      (StarAlgebra.subset_adjoin ℂ _ ⟨s + 1, _, Or.inr ⟨by ring, fun _ _ hab =>
        if_neg fun h => hab (h.1.symm.trans h.2)⟩, rfl⟩)

/-- Property. The level one is the algebra of the diagonal matrices at the site `0`. -/
theorem mem_level_one {a : A} : a ∈ level hκ 1 ↔ ∃ f, siteOp hκ 0 (diagonal f) = a := by
  let D : (Fin n → ℂ) →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { Matrix.diagonalAlgHom ℂ with map_star' := fun f => (diagonal_conjTranspose f).symm }
  have h : level hκ 1 = ((siteHom κ 0).comp D).range := by
    refine le_antisymm (StarAlgebra.adjoin_le ?_) ?_
    · rintro _ ⟨s, x, hx, rfl⟩
      obtain ⟨hs, hd⟩ := hx.resolve_left (by omega)
      obtain rfl : s = 0 := by omega
      rw [← hd.diagonal_diag]
      exact ⟨diag x, siteHom_apply hκ 0 _⟩
    · rintro _ ⟨f, rfl⟩
      exact StarAlgebra.subset_adjoin ℂ _
        ⟨0, diagonal f, Or.inr ⟨rfl, isDiag_diagonal f⟩, siteHom_apply hκ 0 _⟩
  rw [h]
  exact exists_congr fun f => by rw [← siteHom_apply hκ]; rfl

/-- A product of one operator at each of the first `m` sites lies in the level `2 m`. -/
theorem apply_productOp_mem_level (m : ℕ)
    (w : Finset.range m → Matrix (Fin n) (Fin n) ℂ) :
    κ (Finset.range m) (productOp w) ∈ level hκ (2 * m) := by
  induction m with
  | zero =>
    rw [show w = fun _ => 1 from funext fun x => absurd x.2 (by simp), productOp_one, map_one]
    exact one_mem _
  | succ m ih =>
    have hX : Finset.range m ⊆ Finset.range (m + 1) := Finset.range_subset_range.2 m.le_succ
    have hY : ({m} : Finset ℕ) ⊆ Finset.range (m + 1) := by simp
    rw [productOp_eq_mul (d := fun _ => n) hX hY (by simp) (by rw [Finset.range_add_one]; ext; simp)
      w, map_mul, hκ.apply_includeOp, hκ.apply_includeOp]
    refine mul_mem (level_mono hκ (by omega) (ih _)) (StarAlgebra.subset_adjoin ℂ _
      ⟨m, w ⟨m, by simp⟩, Or.inl (by omega), congrArg (fun v => κ {m} (productOp v)) ?_⟩)
    exact funext fun x => congrArg w (Subtype.ext (Finset.mem_singleton.1 x.2))

/-- Property. The level `2 m` is the algebra of all operators on the first `m` sites. -/
theorem level_two_mul (m : ℕ) :
    level hκ (2 * m) = (κ (Finset.range m)).range := by
  refine le_antisymm (StarAlgebra.adjoin_le ?_) ?_
  · rintro _ ⟨s, x, hx, rfl⟩
    have hs : ({s} : Finset ℕ) ⊆ Finset.range m := by
      rw [Finset.singleton_subset_iff, Finset.mem_range]
      omega
    exact ⟨_, hκ.apply_includeOp hs _⟩
  · rintro _ ⟨a, rfl⟩
    have hu : ∀ u v : ∀ x : Finset.range m, Fin n,
        matrixUnit (d := fun _ => n) (Finset.range m) u v =
        productOp fun x => single (u x) (v x) 1 := fun u v => by
      refine opMatrix_injective (Matrix.ext fun a b => ?_)
      rw [opMatrix_matrixUnit, opMatrix_productOp]
      simp only [Matrix.single_apply, Fintype.prod_boole, funext_iff, forall_and]
    change κ (Finset.range m) a ∈ _
    rw [eq_sum_opMatrix_smul_matrixUnit a, map_sum]
    refine sum_mem fun u _ => ?_
    rw [map_sum]
    refine sum_mem fun v _ => ?_
    rw [map_smul, hu]
    exact SMulMemClass.smul_mem _ (apply_productOp_mem_level hκ m _)

end Published2.SpinModel.Sanity
