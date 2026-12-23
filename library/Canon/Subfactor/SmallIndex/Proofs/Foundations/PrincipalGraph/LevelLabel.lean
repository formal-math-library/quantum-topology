import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.LevelSubmodule
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.BaseLevel
import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraph.Dictionary
import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraph.CommutantSteps
import Canon.Lemmas.Subfactor.PrincipalGraphUnique

/-!
# The irreducible bimodules of a level

In a Jones tower the minimal projections of `(T c)' ∩ T K`, for `c ≤ 1 ≤ K`, are the irreducible
sub-bimodules of the tensor power at that level, over `T c` on the left and over `T 1` or `T 0`
on the right as `K` is odd or even. Equivalent projections are isomorphic bimodules, and the
bimodule maps between two of them form their corner.

## Main definitions

* `SmallIndexSubfactors.levelLabel`: the bimodule of an element at a level.

## Main results

* `SmallIndexSubfactors.isIrreducible_levelLabel`, `SmallIndexSubfactors.exists_levelLabel_iso`:
  minimal projections are the irreducible bimodules.
* `SmallIndexSubfactors.levelLabel_iso_mul_e`: two steps up.
* `SmallIndexSubfactors.edges_levelLabel`: the edges between consecutive levels.
-/

-- Instances under the binders and subobjects here need the deeper synthesis of pending goals.
set_option maxSynthPendingDepth 3

namespace SmallIndexSubfactors

open Subfactor MulOpposite
open LambdaLattice (IsMinimalProjection ProjectionEquiv)
open scoped TensorProduct

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {c K : ℕ} {P : Subalgebra ℂ (T 1)}

/-- The bimodule that an element of the relative commutant cuts out at the level `K`: over `T 1`
on the right when `K` is odd, over `T 0` when it is even. -/
noncomputable def levelLabel (hJ : IsJonesTower N M T e tr) (P : Subalgebra ℂ (T 1)) (K : ℕ)
    (z : B) : Label (baseLevel T) P :=
  if K % 2 = 1 then Sum.inr ⟨(K / 2).succPNat, levelSubmodule hJ 1 (K / 2) (K / 2) P ⊤ z⟩
  else Sum.inl ⟨(K / 2 - 1).succPNat,
    levelSubmodule hJ 0 (K / 2) (K / 2 - 1) P (baseLevel T) z⟩

/-- The bimodule at an odd level. -/
theorem levelLabel_odd (hJ : IsJonesTower N M T e tr) (r : ℕ) (z : B) :
    levelLabel hJ P (1 + 2 * r) z =
      Sum.inr ⟨r.succPNat, levelSubmodule hJ 1 r r P ⊤ z⟩ := by
  rw [levelLabel, if_pos (by omega), show (1 + 2 * r) / 2 = r by omega]

/-- The bimodule at an even level. -/
theorem levelLabel_even (hJ : IsJonesTower N M T e tr) (r : ℕ) (z : B) :
    levelLabel hJ P (0 + 2 * (r + 1)) z =
      Sum.inl ⟨r.succPNat, levelSubmodule hJ 0 (r + 1) r P (baseLevel T) z⟩ := by
  rw [levelLabel, if_neg (by omega), show (0 + 2 * (r + 1)) / 2 = r + 1 by omega]
  rfl

/-- A level from `1` on is odd or even. -/
theorem level_cases (hK : 1 ≤ K) :
    (∃ r, K = 1 + 2 * r) ∨ ∃ r, K = 0 + 2 * (r + 1) := by
  rcases Nat.even_or_odd K with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inr ⟨r - 1, by omega⟩
  · exact Or.inl ⟨r, by omega⟩

/-- Membership in the subalgebra `⊤` of `T 1`, in the form of the levels. -/
theorem mem_top_iff_mem_one (x : T 1) : x ∈ (⊤ : Subalgebra ℂ (T 1)) ↔ (x : B) ∈ T 1 :=
  iff_of_true Algebra.mem_top x.2

/-- The tensor powers are semisimple over `T c` and either algebra on the right. -/
theorem isSchurSemisimple_left (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) :
    TensorPowerSucc.IsSchurSemisimple (baseLevel T) P (baseLevel T) ∧
      TensorPowerSucc.IsSchurSemisimple (baseLevel T) P ⊤ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isSchurSemisimple_baseLevel hJ
  interval_cases c
  · obtain rfl : P = baseLevel T := SetLike.ext hP
    exact ⟨h₁, h₂⟩
  · obtain rfl : P = ⊤ := SetLike.ext fun x => (hP x).trans (mem_top_iff_mem_one x).symm
    exact ⟨h₃, h₄⟩

/-- The trace is positive and faithful on a relative commutant. -/
theorem tr_pos_relativeCommutant (hJ : IsJonesTower N M T e tr) (x : B)
    (hx : x ∈ relativeCommutant (T c) (T K)) (h0 : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r :=
  hJ.isAlgebraic.tr_star_mul_self_pos K x (Tower.mem_of_mem_relativeCommutant hx) h0

/-- A minimal projection of the level cuts out an irreducible bimodule. -/
theorem isIrreducible_levelLabel (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hK : 1 ≤ K) {p : B}
    (hp : IsMinimalProjection (relativeCommutant (T c) (T K)) p) :
    (levelLabel hJ P K p).IsIrreducible := by
  obtain ⟨hN, hM⟩ := isSchurSemisimple_left hJ hc hP
  have hid : IsIdempotentElem (⟨p, hp.1⟩ : relativeCommutant (T c) (T K)) :=
    Subtype.ext hp.2.1.isIdempotentElem.eq
  rcases level_cases hK with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [levelLabel_odd]
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (n := r) (r := r) (by omega) le_rfl hc hP
      (mem_top_iff_mem_one (T := T))
    change IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ)
      (levelSubmodule hJ 1 r r P ⊤ p)
    have := (hM r).1
    rw [levelSubmodule_eq_range hJ (by omega) hP mem_top_iff_mem_one hid (hΦ _)]
    exact isSimpleModule_range (p := ⟨p, hp.1⟩) Φ hp
  · rw [levelLabel_even]
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (a := 0) (n := r) (r := r + 1) (Q := baseLevel T)
      (by omega) zero_le_one hc hP (fun _ => Iff.rfl)
    change IsSimpleModule (↥P ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)
      (levelSubmodule hJ 0 (r + 1) r P (baseLevel T) p)
    have := (hN r).1
    rw [levelSubmodule_eq_range hJ (by omega) hP (fun _ => Iff.rfl) hid (hΦ _)]
    exact isSimpleModule_range (p := ⟨p, hp.1⟩) Φ hp

/-- Every irreducible bimodule is cut out by a minimal projection of some level. -/
theorem exists_levelLabel_iso (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (X : Label (baseLevel T) P) (hX : X.IsIrreducible) :
    ∃ K p, 1 ≤ K ∧ IsMinimalProjection (relativeCommutant (T c) (T K)) p ∧
      X.Iso (levelLabel hJ P K p) := by
  obtain ⟨hN, hM⟩ := isSchurSemisimple_left hJ hc hP
  obtain (⟨⟨k, hk⟩, S⟩ | ⟨⟨k, hk⟩, S⟩) := X
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (a := 0) (n := r) (r := r + 1) (Q := baseLevel T)
      (by omega) zero_le_one hc hP (fun _ => Iff.rfl)
    have := (hN r).1
    change IsSimpleModule (↥P ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) S at hX
    obtain ⟨p, hp, hpS⟩ := exists_range_eq (R := (↥P ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ))
      (tr_pos_relativeCommutant hJ) Φ S hX ((hN r).2.2 S hX)
    have hid : IsIdempotentElem p := Subtype.ext hp.2.1.isIdempotentElem.eq
    refine ⟨_, p, by omega, hp, ?_⟩
    rw [levelLabel_even, levelSubmodule_eq_range hJ (by omega) hP (fun _ => Iff.rfl) hid (hΦ _),
      hpS]
    exact Label.iso_refl _
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (n := r) (r := r) (by omega) le_rfl hc hP
      (mem_top_iff_mem_one (T := T))
    have := (hM r).1
    change IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ) S at hX
    obtain ⟨p, hp, hpS⟩ := exists_range_eq (R := (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ))
      (tr_pos_relativeCommutant hJ) Φ S hX ((hM r).2.2 S hX)
    have hid : IsIdempotentElem p := Subtype.ext hp.2.1.isIdempotentElem.eq
    refine ⟨_, p, by omega, hp, ?_⟩
    rw [levelLabel_odd, levelSubmodule_eq_range hJ (by omega) hP mem_top_iff_mem_one hid (hΦ _),
      hpS]
    exact Label.iso_refl _

/-- Equivalent projections cut out isomorphic bimodules. -/
theorem levelLabel_iso_of_projectionEquiv (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hK : 1 ≤ K) {p q : B}
    (hp : IsMinimalProjection (relativeCommutant (T c) (T K)) p)
    (hq : IsMinimalProjection (relativeCommutant (T c) (T K)) q)
    (h : ProjectionEquiv (relativeCommutant (T c) (T K)) p q) :
    (levelLabel hJ P K p).Iso (levelLabel hJ P K q) := by
  have hidp : IsIdempotentElem (⟨p, hp.1⟩ : relativeCommutant (T c) (T K)) :=
    Subtype.ext hp.2.1.isIdempotentElem.eq
  have hidq : IsIdempotentElem (⟨q, hq.1⟩ : relativeCommutant (T c) (T K)) :=
    Subtype.ext hq.2.1.isIdempotentElem.eq
  rcases level_cases hK with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [levelLabel_odd, levelLabel_odd]
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (n := r) (r := r) (by omega) le_rfl hc hP
      (mem_top_iff_mem_one (T := T))
    change Nonempty (levelSubmodule hJ 1 r r P ⊤ p ≃ₗ[_] levelSubmodule hJ 1 r r P ⊤ q)
    rw [levelSubmodule_eq_range hJ (by omega) hP mem_top_iff_mem_one hidp (hΦ _),
      levelSubmodule_eq_range hJ (by omega) hP mem_top_iff_mem_one hidq (hΦ _)]
    exact nonempty_range_equiv (R := (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ))
      (tr_pos_relativeCommutant hJ) Φ
      (p := ⟨p, hp.1⟩) (q := ⟨q, hq.1⟩) hp.2.1 hq.2.1 h
  · rw [levelLabel_even, levelLabel_even]
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (a := 0) (n := r) (r := r + 1) (Q := baseLevel T)
      (by omega) zero_le_one hc hP (fun _ => Iff.rfl)
    change Nonempty (levelSubmodule hJ 0 (r + 1) r P (baseLevel T) p ≃ₗ[_]
      levelSubmodule hJ 0 (r + 1) r P (baseLevel T) q)
    rw [levelSubmodule_eq_range hJ (by omega) hP (fun _ => Iff.rfl) hidp (hΦ _),
      levelSubmodule_eq_range hJ (by omega) hP (fun _ => Iff.rfl) hidq (hΦ _)]
    exact nonempty_range_equiv (R := (↥P ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)) (tr_pos_relativeCommutant hJ) Φ
      (p := ⟨p, hp.1⟩) (q := ⟨q, hq.1⟩) hp.2.1 hq.2.1 h

/-- A non-zero idempotent whose range is isomorphic to that of another one has a non-zero
corner with it. -/
theorem exists_mul_mul_ne_zero_of_range_equiv {A : StarSubalgebra ℂ B} {R X : Type*} [Ring R]
    [Algebra ℂ R] [AddCommGroup X] [Module R X] [Module ℂ X] [IsScalarTower ℂ R X]
    (Φ : A ≃ₐ[ℂ] Module.End R X) {p q : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hp0 : p ≠ 0) (f : LinearMap.range (Φ p) ≃ₗ[R] LinearMap.range (Φ q)) :
    ∃ x ∈ A, (q : B) * x * p ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨F⟩ := nonempty_homRange_equiv_corner Φ hp hq
  refine hp0 (Φ.injective ?_)
  rw [map_zero]
  have hf : f.toLinearMap = 0 := F.injective (Subtype.ext (by
    obtain ⟨x, hx, hxe⟩ := (F f.toLinearMap).2
    rw [map_zero, ← hxe]
    exact (mul_assoc (q : B) x p).symm.trans (hcon x hx)))
  refine LinearMap.ext fun ξ => congrArg Subtype.val (f.injective (a₁ := ⟨Φ p ξ, ξ, rfl⟩)
    (a₂ := 0) ?_)
  rw [map_zero]
  exact LinearMap.congr_fun hf _

/-- If a non-zero projection and an idempotent cut out isomorphic bimodules at one level, their
corner is not zero. -/
theorem exists_mul_mul_ne_zero_of_iso (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hK : 1 ≤ K) {p q : B}
    (hp : IsMinimalProjection (relativeCommutant (T c) (T K)) p)
    (hq : q ∈ relativeCommutant (T c) (T K)) (hq2 : IsIdempotentElem q)
    (h : (levelLabel hJ P K p).Iso (levelLabel hJ P K q)) :
    ∃ x ∈ relativeCommutant (T c) (T K), q * x * p ≠ 0 := by
  have hidp : IsIdempotentElem (⟨p, hp.1⟩ : relativeCommutant (T c) (T K)) :=
    Subtype.ext hp.2.1.isIdempotentElem.eq
  have hidq : IsIdempotentElem (⟨q, hq⟩ : relativeCommutant (T c) (T K)) :=
    Subtype.ext hq2.eq
  have hp0 : (⟨p, hp.1⟩ : relativeCommutant (T c) (T K)) ≠ 0 :=
    fun h0 => hp.2.2.1 (congrArg Subtype.val h0)
  rcases level_cases hK with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [levelLabel_odd, levelLabel_odd] at h
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (n := r) (r := r) (by omega) le_rfl hc hP
      (mem_top_iff_mem_one (T := T))
    change Nonempty (levelSubmodule hJ 1 r r P ⊤ p ≃ₗ[(↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ)]
      levelSubmodule hJ 1 r r P ⊤ q) at h
    rw [levelSubmodule_eq_range hJ (by omega) hP mem_top_iff_mem_one hidp (hΦ _),
      levelSubmodule_eq_range hJ (by omega) hP mem_top_iff_mem_one hidq (hΦ _)] at h
    obtain ⟨f⟩ := h
    exact exists_mul_mul_ne_zero_of_range_equiv
      (R := (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ))
      Φ hidp hidq hp0 f
  · rw [levelLabel_even, levelLabel_even] at h
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (a := 0) (n := r) (r := r + 1) (Q := baseLevel T)
      (by omega) zero_le_one hc hP (fun _ => Iff.rfl)
    change Nonempty (levelSubmodule hJ 0 (r + 1) r P (baseLevel T) p
      ≃ₗ[(↥P ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)]
      levelSubmodule hJ 0 (r + 1) r P (baseLevel T) q) at h
    rw [levelSubmodule_eq_range hJ (by omega) hP (fun _ => Iff.rfl) hidp (hΦ _),
      levelSubmodule_eq_range hJ (by omega) hP (fun _ => Iff.rfl) hidq (hΦ _)] at h
    obtain ⟨f⟩ := h
    exact exists_mul_mul_ne_zero_of_range_equiv
      (R := (↥P ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)) Φ hidp hidq hp0 f

/-- Two levels up, an idempotent times the Jones projection cuts out the same bimodule. -/
theorem levelLabel_iso_mul_e (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hK : 1 ≤ K) {z : B}
    (hz : z ∈ relativeCommutant (T c) (T K)) (hz2 : IsIdempotentElem z) :
    (levelLabel hJ P K z).Iso (levelLabel hJ P (K + 2) (z * e (K + 1))) := by
  rcases level_cases hK with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [levelLabel_odd, show 1 + 2 * r + 2 = 1 + 2 * (r + 1) by omega, levelLabel_odd]
    exact nonempty_levelSubmodule_equiv_succ hJ (n := r) (by omega) (by omega) hP
      mem_top_iff_mem_one hz hz2
  · rw [levelLabel_even, show 0 + 2 * (r + 1) + 2 = 0 + 2 * (r + 1 + 1) by omega, levelLabel_even]
    exact nonempty_levelSubmodule_equiv_succ hJ (n := r) (by omega) (by omega) hP
      (fun _ => Iff.rfl) hz hz2

/-- Isomorphic bimodules lie at levels of one parity. -/
theorem mod_two_eq_of_iso (hJ : IsJonesTower N M T e tr) {L : ℕ} {p q : B}
    (h : (levelLabel hJ P K p).Iso (levelLabel hJ P L q)) : K % 2 = L % 2 := by
  rw [levelLabel, levelLabel] at h
  split_ifs at h <;> first | omega | exact h.elim

/-- Levels of one parity have no edges. -/
theorem edges_levelLabel_of_mod_two_eq (hJ : IsJonesTower N M T e tr) {L : ℕ}
    (hKL : K % 2 = L % 2) (p q : B) :
    (levelLabel hJ P K p).edges (levelLabel hJ P L q) = 0 := by
  rw [levelLabel, levelLabel]
  split_ifs <;> first | omega | rfl

/-- **Edges between consecutive levels.** -/
theorem edges_levelLabel (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hK : 1 ≤ K) {p q : B}
    (hp : p ∈ relativeCommutant (T c) (T K)) (hp2 : IsStarProjection p)
    (hq : q ∈ relativeCommutant (T c) (T (K + 1))) (hq2 : IsStarProjection q) :
    (levelLabel hJ P K p).edges (levelLabel hJ P (K + 1) q) =
      Module.finrank ℂ ((relativeCommutant (T c) (T (K + 1))).toSubalgebra.toSubmodule.map
        ((LinearMap.mulLeft ℂ p).comp (LinearMap.mulRight ℂ q))) := by
  -- at an odd level the edges are a corner
  have hodd : ∀ r : ℕ, ∀ p ∈ relativeCommutant (T c) (T (1 + 2 * r)), IsIdempotentElem p →
      ∀ q ∈ relativeCommutant (T c) (T (0 + 2 * (r + 1))), IsIdempotentElem q →
      (levelLabel hJ P (1 + 2 * r) p).edges (levelLabel hJ P (0 + 2 * (r + 1)) q) =
      Module.finrank ℂ
        ((relativeCommutant (T c) (T (0 + 2 * (r + 1)))).toSubalgebra.toSubmodule.map
          ((LinearMap.mulLeft ℂ q).comp (LinearMap.mulRight ℂ p))) := by
    intro r p hp hp2 q hq hq2
    rw [levelLabel_odd, levelLabel_even]
    change Module.finrank ℂ (restrictRight (baseLevel T) P (k := r.succPNat)
      (levelSubmodule hJ 1 r r P ⊤ p) →ₗ[↥P ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ]
        levelSubmodule hJ 0 (r + 1) r P (baseLevel T) q) = _
    obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (a := 0) (n := r) (r := r + 1) (Q := baseLevel T)
      (by omega) zero_le_one hc hP (fun _ => Iff.rfl)
    have hp' : p ∈ relativeCommutant (T c) (T (0 + 2 * (r + 1))) :=
      Tower.mem_relativeCommutant_of_le le_rfl (hJ.isAlgebraic.mono_le (by omega)) hp
    have hidp : IsIdempotentElem (⟨p, hp'⟩ : relativeCommutant (T c) (T (0 + 2 * (r + 1)))) :=
      Subtype.ext hp2.eq
    have hidq : IsIdempotentElem (⟨q, hq⟩ : relativeCommutant (T c) (T (0 + 2 * (r + 1)))) :=
      Subtype.ext hq2.eq
    rw [restrictRight_levelSubmodule hJ hP hp,
      levelSubmodule_eq_range hJ (by omega) hP (fun _ => Iff.rfl) hidp (hΦ _),
      levelSubmodule_eq_range hJ (by omega) hP (fun _ => Iff.rfl) hidq (hΦ _)]
    obtain ⟨F⟩ := nonempty_homRange_equiv_corner (R := (↥P ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)) Φ hidp hidq
    exact F.finrank_eq
  have h := hJ.isAlgebraic
  rcases level_cases hK with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show 1 + 2 * r + 1 = 0 + 2 * (r + 1) by omega] at hq ⊢
    rw [hodd r p hp hp2.isIdempotentElem q hq hq2.isIdempotentElem]
    exact finrank_corner_comm _ hp2.isSelfAdjoint.star_eq hq2.isSelfAdjoint.star_eq
  · set K := 0 + 2 * (r + 1) with hKdef
    have hpe : p * e (K + 1) ∈ relativeCommutant (T c) (T (K + 2)) :=
      mul_mem (Tower.mem_relativeCommutant_of_le le_rfl (h.mono_le (by omega)) hp)
        (e_mem_relativeCommutant h (by omega) le_rfl)
    have hpe2 : IsIdempotentElem (p * e (K + 1)) :=
      IsIdempotentElem.mul_of_commute
        (h.e_commute K (Tower.mem_of_mem_relativeCommutant hp)).symm hp2.isIdempotentElem
        (h.e_mul_self K)
    rw [Label.edges_congr (levelLabel_iso_mul_e hJ hc hP hK hp hp2.isIdempotentElem),
      Label.edges_comm]
    have h1 := hodd (r + 1) q
      (by rwa [show 1 + 2 * (r + 1) = K + 1 by omega]) hq2.isIdempotentElem (p * e (K + 1))
      (by rwa [show 0 + 2 * (r + 1 + 1) = K + 2 by omega]) hpe2
    rw [show 1 + 2 * (r + 1) = K + 1 by omega, show 0 + 2 * (r + 1 + 1) = K + 2 by omega] at h1
    have hstar : star (p * e (K + 1)) = p * e (K + 1) := by
      rw [star_mul, h.star_e, hp2.isSelfAdjoint.star_eq,
        h.e_commute K (Tower.mem_of_mem_relativeCommutant hp)]
    rw [h1, finrank_corner_comm _ hq2.isSelfAdjoint.star_eq hstar,
      finrank_corner_mul_e h (by omega) hp hq,
      finrank_corner_comm _ hp2.isSelfAdjoint.star_eq hq2.isSelfAdjoint.star_eq]

end SmallIndexSubfactors
