import Canon.Other.Proofs.Lemmas.Subfactor.ExtremePacking
import Canon.Other.Proofs.Lemmas.Subfactor.StandardPlanar.ShiftRange
import Canon.Other.Proofs.Lemmas.Subfactor.TowerRowData
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion
import Canon.Other.Proofs.Subfactor.StandardInvariant

/-!
# Packing in the even rows of a tower with extreme trace

If the trace on the union of the `N′ ∩ M_k` is extreme then projections of `P_a′ ∩ P_b`, `a` even,
of total trace at most one pack orthogonally, up to any error, in some `P_a′ ∩ P_L`: for `a = 0`
this is packing under an extreme trace, and the shift by two carries it to every even `a`.

## Main results

* `Canon.Subfactor.JonesTower.exists_packing_commutantRegion`
-/

noncomputable section

open scoped ComplexOrder

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

theorem starModule_union : StarModule ℂ T.Union where
  star_smul c x := by
    obtain ⟨n, X, rfl⟩ := T.exists_toUnion x
    rw [← map_smul, ← map_star, star_smul, map_smul, map_star]

/-- The shift by two commutes with the inclusions of distant algebras. -/
theorem toUnion_shift_inclLE {a b c : ℕ} (hab : a ≤ b) {x : T.evenRow b} (hbc : b ≤ c)
    (hx : (x : T.obj b) ∈ T.higherRelativeCommutant hab) :
    T.toUnion (c + 2) (T.shift c ⟨T.inclLE hbc x,
      T.mem_higherRelativeCommutant_mono hab (Nat.zero_le a) hbc hx⟩ : T.obj (c + 2)) =
      T.toUnion (b + 2) (T.shift b x : T.obj (b + 2)) := by
  induction c, hbc using Nat.le_induction with
  | base => simp only [T.inclLE_self]; rfl
  | succ c hbc ih =>
    rw [← ih]
    have h1 : (⟨T.inclLE (hbc.trans c.le_succ) x,
        T.mem_higherRelativeCommutant_mono hab (Nat.zero_le a) _ hx⟩ : T.evenRow (c + 1)) =
        T.commutantIncl (Nat.zero_le c) ⟨T.inclLE hbc x,
          T.mem_higherRelativeCommutant_mono hab (Nat.zero_le a) hbc hx⟩ :=
      Subtype.ext (DFunLike.congr_fun (T.inclLE_succ hbc) _)
    rw [h1, shift_commutantIncl]
    exact T.toUnion_incl (c + 2) _

/-- The first region is finite dimensional. -/
theorem finiteDimensional_commutantRegion_zero (L : ℕ) :
    FiniteDimensional ℂ (T.commutantRegion 0 L) := by
  have := T.finiteDimensional_evenRow L
  refine Module.Finite.of_surjective (((T.toUnion L).comp
    (T.higherRelativeCommutant (Nat.zero_le L)).subtype).codRestrict (T.commutantRegion 0 L)
      fun X => (T.toUnion_mem_commutantRegion_iff _).2 X.2).toAlgHom.toLinearMap fun x => ?_
  obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion (Nat.zero_le L)).1 x.2
  exact ⟨⟨X, hX⟩, Subtype.ext hXx⟩

/-- A tracial positive functional below the trace is a multiple of it on the even row, if the
trace is extreme there. -/
theorem eq_mul_unionTr_of_extreme
    (hext : IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      (fun k => T.commutantTr (Nat.zero_le k)))
    (φ : T.Union →ₗ[ℂ] ℂ)
    (htr : ∀ L, ∀ x ∈ T.commutantRegion 0 L, ∀ y ∈ T.commutantRegion 0 L, φ (x * y) = φ (y * x))
    (hpos : ∀ L, ∀ x ∈ T.commutantRegion 0 L,
      0 ≤ φ (star x * x) ∧ φ (star x * x) ≤ T.unionTr (star x * x))
    (L : ℕ) {x : T.Union} (hx : x ∈ T.commutantRegion 0 L) : φ x = φ 1 * T.unionTr x := by
  obtain ⟨h0, h1⟩ := hpos 0 1 (one_mem _)
  rw [star_one, one_mul] at h0 h1
  rw [T.unionTr_one] at h1
  obtain ⟨h0re, h0im⟩ := Complex.nonneg_iff.1 h0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, φ 1 = (t : ℂ) := ⟨(φ 1).re, Complex.ext rfl (by simp [← h0im])⟩
  rw [ht] at h0re h1
  rw [Complex.ofReal_re] at h0re
  have h1re : t ≤ 1 := by exact_mod_cast h1
  let res : ∀ k, T.evenRow k →ₗ[ℂ] ℂ := fun k => φ.comp ((T.toUnion k).comp
    (T.higherRelativeCommutant (Nat.zero_le k)).subtype).toAlgHom.toLinearMap
  let τ : ∀ k, T.evenRow k →ₗ[ℂ] ℂ := fun k => T.commutantTr (Nat.zero_le k)
  have hmem : ∀ k (y : T.evenRow k), T.toUnion k y ∈ T.commutantRegion 0 k := fun k y =>
    (T.toUnion_mem_commutantRegion_iff _).2 y.2
  have hrc : ∀ k y, res (k + 1) (T.commutantIncl (Nat.zero_le k) y) = res k y := fun k y =>
    congrArg φ (T.toUnion_incl k _)
  have hr1 : ∀ k, res k 1 = (t : ℂ) := fun k => by
    show φ (T.toUnion k 1) = _
    rw [map_one, ht]
  have hrt : ∀ k y z, res k (y * z) = res k (z * y) := fun k y z => by
    show φ (T.toUnion k ((y : T.obj k) * z)) = φ (T.toUnion k ((z : T.obj k) * y))
    rw [map_mul (T.toUnion k), map_mul (T.toUnion k)]
    exact htr k _ (hmem k y) _ (hmem k z)
  have hrp : ∀ k y, 0 ≤ res k (star y * y) ∧ res k (star y * y) ≤ τ k (star y * y) := fun k y => by
    show 0 ≤ φ (T.toUnion k (star (y : T.obj k) * y)) ∧
      φ (T.toUnion k (star (y : T.obj k) * y)) ≤ tr (star (y : T.obj k) * y)
    rw [← T.unionTr_toUnion, map_mul (T.toUnion k), map_star]
    exact hpos k _ (hmem k y)
  obtain ⟨⟨hτc, hτ1, hτt, hτp⟩, hext⟩ := isExtremeTracialState_iff.1 hext
  have hψ : ∀ a b c : ℝ, 0 < a + b * t → 0 ≤ a → a + b = c → 0 ≤ c →
      IsTracialStateOnTower (fun k => T.commutantIncl (Nat.zero_le k))
        (fun k => (((a + b * t)⁻¹ : ℝ) : ℂ) • ((a : ℂ) • τ k + (b : ℂ) • res k)) := by
    intro a b c hn ha habc hc
    refine ⟨fun k y => ?_, fun k => ?_, fun k y z => ?_, fun k y => ?_⟩
    · simp [τ, hτc, hrc]
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, τ, hτ1, hr1]
      exact_mod_cast (by rw [mul_one, inv_mul_cancel₀ hn.ne'] :
        (a + b * t)⁻¹ * (a * 1 + b * t) = 1)
    · simp [τ, hτt, hrt]
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      refine mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hn.le)) ?_
      have hr := hrp k y
      rw [show (a : ℂ) * τ k (star y * y) + (b : ℂ) * res k (star y * y) =
        (a : ℂ) * (τ k (star y * y) - res k (star y * y)) + (c : ℂ) * res k (star y * y) by
          rw [← habc]; push_cast; ring]
      exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 ha) (sub_nonneg.2 hr.2))
        (mul_nonneg (Complex.zero_le_real.2 hc) hr.1)
  obtain ⟨X, hX, rfl⟩ := (T.mem_commutantRegion (Nat.zero_le L)).1 hx
  have key := LinearMap.congr_fun (congrFun (hext _ _
    (hψ 1 1 2 (by linarith) zero_le_one (by norm_num) zero_le_two)
    (hψ 2 (-1) 1 (by linarith) zero_le_two (by norm_num) zero_le_one)
    ((1 + t) / 3) (by linarith) (by linarith) fun k y => by
      have h2 : (2 : ℂ) + -(t : ℂ) ≠ 0 := by
        exact_mod_cast (show (2 : ℝ) + -t ≠ 0 by linarith)
      have h3 : (1 : ℂ) + t ≠ 0 := by exact_mod_cast (show (1 : ℝ) + t ≠ 0 by linarith)
      show τ k y = _
      simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      push_cast
      field_simp
      ring) L) ⟨X, hX⟩
  change (((1 + 1 * t)⁻¹ : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * tr X + ((1 : ℝ) : ℂ) * φ (T.toUnion L X)) =
    tr X at key
  rw [T.unionTr_toUnion, ht]
  have h3 : (1 : ℂ) + t ≠ 0 := by exact_mod_cast (show (1 : ℝ) + t ≠ 0 by linarith)
  push_cast at key
  field_simp at key
  linear_combination key

/-- Projections of an even region pack orthogonally further right, if the trace on the even row
is extreme and the subfactor is extremal. -/
theorem exists_packing_commutantRegion (hE : N.IsExtremal)
    (hext : IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      (fun k => T.commutantTr (Nat.zero_le k))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ {a b : ℕ}, Even a → a ≤ b → ∀ {r : ℕ} (P : Fin r → T.Union),
      (∀ k, P k ∈ T.commutantRegion a b ∧ IsStarProjection (P k)) →
      ∑ k, (T.unionTr (P k)).re ≤ 1 →
      ∃ L ≥ b, ∃ w : Fin r → T.Union,
        (∀ k, w k ∈ T.commutantRegion a L ∧ IsStarProjection (star (w k) * w k) ∧
          P k * (star (w k) * w k) = star (w k) * w k ∧
          (T.unionTr (P k)).re - (T.unionTr (star (w k) * w k)).re ≤ δ) ∧
        ∀ k k', k ≠ k' → star (w k) * w k' = 0 := by
  rintro a b ⟨c, rfl⟩
  induction c generalizing b with
  | zero =>
    intro _ r P hP hsum
    have := T.starModule_union
    have := fun L => T.finiteDimensional_commutantRegion_zero L
    exact exists_packing_of_extreme T.unionTr_star_mul_self_pos T.unionTr_mul_comm T.unionTr_one
      (T.commutantRegion 0) (fun _ _ h => T.commutantRegion_mono le_rfl h)
      (fun φ h h' L x hx => T.eq_mul_unionTr_of_extreme hext φ h h' L hx) P hP hsum hδ
  | succ c ih =>
    intro hab r P hP hsum
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    rw [show c + 1 + (c + 1) = c + c + 2 by omega] at hP hab ⊢
    have hcb : c + c ≤ b := by omega
    have hpre : ∀ k, ∃ x : T.evenRow b, (x : T.obj b) ∈ T.higherRelativeCommutant hcb ∧
        T.toUnion (b + 2) (T.shift b x : T.obj (b + 2)) = P k := fun k => by
      obtain ⟨Y, hY, hYP⟩ := (T.mem_commutantRegion hab).1 (hP k).1
      obtain ⟨x, hx, hxY⟩ := T.exists_shift_eq hE hcb hY
      exact ⟨x, hx, hxY ▸ hYP⟩
    choose x hx hxP using hpre
    have hmul : ∀ {L : ℕ} (u v : T.evenRow L), T.toUnion (L + 2) (T.shift L (u * v) : T.obj _) =
        T.toUnion (L + 2) (T.shift L u : T.obj _) * T.toUnion (L + 2) (T.shift L v : T.obj _) :=
      fun {L} u v => by rw [map_mul, MulMemClass.coe_mul, map_mul]
    have hstar : ∀ {L : ℕ} (u : T.evenRow L), T.toUnion (L + 2) (T.shift L (star u) : T.obj _) =
        star (T.toUnion (L + 2) (T.shift L u : T.obj _)) :=
      fun {L} u => by rw [map_star, StarMemClass.coe_star, map_star]
    have hinj : ∀ {L : ℕ} {u v : T.evenRow L}, T.toUnion (L + 2) (T.shift L u : T.obj _) =
        T.toUnion (L + 2) (T.shift L v : T.obj _) → u = v :=
      fun {L u v} h => shift_injective hE (Subtype.ext (T.toUnion_injective _ h))
    have hPx : ∀ k, IsStarProjection (T.toUnion b (x k : T.obj b)) := fun k => by
      have h1 : x k * x k = x k := hinj (by rw [hmul, hxP, (hP k).2.isIdempotentElem.eq])
      have h2 : star (x k) = x k := hinj (by rw [hstar, hxP, (hP k).2.isSelfAdjoint.star_eq])
      exact ⟨by show _ * _ = _; rw [← map_mul, ← MulMemClass.coe_mul, h1],
        by show star _ = _; rw [← map_star, ← StarMemClass.coe_star, h2]⟩
    obtain ⟨L, hL, w, hw, hort⟩ := ih hcb (fun k => T.toUnion b (x k : T.obj b))
      (fun k => ⟨(T.toUnion_mem_commutantRegion_iff hcb).2 (hx k), hPx k⟩)
      (le_of_eq_of_le (Finset.sum_congr rfl fun k _ => by
        rw [T.unionTr_toUnion, ← tr_shift hE, ← T.unionTr_toUnion, hxP]) hsum)
    have hcL : c + c ≤ L := hcb.trans hL
    have hwX : ∀ k, ∃ X : T.evenRow L, (X : T.obj L) ∈ T.higherRelativeCommutant hcL ∧
        T.toUnion L (X : T.obj L) = w k := fun k => by
      obtain ⟨X, hX, hXw⟩ := (T.mem_commutantRegion hcL).1 (hw k).1
      exact ⟨⟨X, T.mem_higherRelativeCommutant_of_le (Nat.zero_le _) hcL hX⟩, hX, hXw⟩
    choose X hX hXw using hwX
    let y : Fin r → T.evenRow L := fun k => ⟨T.inclLE hL (x k),
      T.mem_higherRelativeCommutant_mono hcb (Nat.zero_le _) hL (hx k)⟩
    have hyP : ∀ k, T.toUnion (L + 2) (T.shift L (y k) : T.obj _) = P k := fun k =>
      (T.toUnion_shift_inclLE hcb hL (hx k)).trans (hxP k)
    have hyx : ∀ k, T.toUnion L (y k : T.obj L) = T.toUnion b (x k : T.obj b) := fun k =>
      T.toUnion_inclLE hL _
    have hback : ∀ {u v : T.evenRow L}, T.toUnion L (u : T.obj L) = T.toUnion L (v : T.obj L) →
        u = v := fun h => Subtype.ext (T.toUnion_injective L h)
    refine ⟨L + 2, by omega, fun k => T.toUnion (L + 2) (T.shift L (X k) : T.obj _),
      fun k => ⟨(T.toUnion_mem_commutantRegion_iff _).2 (shift_mem hcL (hX k)), ?_, ?_, ?_⟩,
      fun k k' h => ?_⟩
    · have hw' := (hw k).2.1
      have h1 : star (X k) * X k * (star (X k) * X k) = star (X k) * X k :=
        hback (by simpa [map_mul, map_star, hXw] using hw'.isIdempotentElem.eq)
      refine ⟨?_, ?_⟩
      · show _ * _ = _
        rw [← hstar, ← hmul, ← hmul, h1]
      · show star _ = _
        rw [star_mul, star_star]
    · have h1 : y k * (star (X k) * X k) = star (X k) * X k :=
        hback (by simpa [map_mul, map_star, hXw, hyx] using (hw k).2.2.1)
      rw [← hstar, ← hmul, ← hyP, ← hmul, h1]
    · rw [← hstar, ← hmul, T.unionTr_toUnion, tr_shift hE, ← hxP, T.unionTr_toUnion, tr_shift hE]
      convert (hw k).2.2.2 using 2
      · rw [T.unionTr_toUnion]
      · rw [← hXw, ← map_star, ← map_mul, T.unionTr_toUnion]
        rfl
    · have h1 : star (X k) * X k' = 0 :=
        hback (by simpa [map_mul, map_star, hXw] using hort k k' h)
      rw [← hstar, ← hmul, h1, map_zero, ZeroMemClass.coe_zero, map_zero]

end Canon.Subfactor.JonesTower

end
