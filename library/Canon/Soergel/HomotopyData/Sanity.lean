/-
Tests for homogeneous bimodule maps and homotopy equivalence data.
-/
import Canon.Soergel.HomotopyData
import Canon.Lemmas.Soergel.Basic
import Canon.Soergel.Homotopy.Sanity

/-!
# Tests for bimodule maps and homotopy data

A homogeneous bimodule map of internal degree `0` is a homomorphism of bimodules in the sense of
`BimoduleComplex.IsHom`, and homotopy data exist exactly for homotopy equivalent complexes.
Multiplication by a variable has bidegree `(2, 0)` and no other; no map but zero goes from the
polynomial ring to it with its right action twisted by a transposition. The cone of the identity
has data with the zero complex, with a homotopy that cannot vanish, and all its data with itself
are given by numbers; the polynomial ring and the exact complex `R → R → k` have none with the
zero complex.
-/

noncomputable section

namespace Soergel.BimoduleComplex.HomotopyDataSanity

open MvPolynomial
open HomotopyTests (zeroComplex)

variable {k : Type} [CommRing k] {n : ℕ}

/-- In internal degree zero the homogeneous bimodule maps are the homomorphisms of bimodules. -/
theorem isBimodHom_zero_iff (M N : BimoduleComplex k n) (b : ℤ)
    (f : M.carrier →ₗ[k] N.carrier) : IsBimodHom M N 0 b f ↔ M.IsHom N b f :=
  ⟨fun h => ⟨fun i => LinearMap.ext (h.xl i), fun i => LinearMap.ext (h.xr i),
      fun p q m hm => by simpa using h.mem p q m hm⟩,
    fun ⟨h1, h2, h3⟩ => ⟨fun i m => LinearMap.congr_fun (h1 i) m,
      fun i m => LinearMap.congr_fun (h2 i) m, fun p q m hm => by simpa using h3 p q m hm⟩⟩

/-- Multiplication by a variable, on either side, is a map of bidegree `(2, 0)`. -/
theorem isBimodHom_variable : ∀ (M : BimoduleComplex k n) (i : Fin n),
    IsBimodHom M M 2 0 (M.xl i) ∧ IsBimodHom M M 2 0 (M.xr i) := fun M i =>
  ⟨⟨fun j m => LinearMap.congr_fun (M.xl_comm i j) m,
      fun j m => LinearMap.congr_fun (M.xl_xr_comm i j) m,
      fun p q m hm => by rw [add_zero]; exact M.xl_mem i p q m hm⟩,
    ⟨fun j m => (LinearMap.congr_fun (M.xl_xr_comm j i) m).symm,
      fun j m => LinearMap.congr_fun (M.xr_comm i j) m,
      fun p q m hm => by rw [add_zero]; exact M.xr_mem i p q m hm⟩⟩

/-- Multiplication by a variable of the polynomial ring has no other bidegree. -/
theorem bidegree_variable (a b : ℤ)
    (h : IsBimodHom (regular ℚ 1) (regular ℚ 1) a b ((regular ℚ 1).xl 0)) : a = 2 ∧ b = 0 := by
  have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈
      (if (0 : ℤ) = 0 then polyPiece ℚ 1 0 else ⊥) := by
    rw [if_pos rfl]; exact one_mem_polyPiece ℚ 1
  have h2 : (X 0 * 1 : MvPolynomial (Fin 1) ℚ) ∈
      (if (0 : ℤ) + b = 0 then polyPiece ℚ 1 (0 + a) else ⊥) :=
    h.mem 0 0 (1 : MvPolynomial (Fin 1) ℚ) h1
  have hX : (X 0 * 1 : MvPolynomial (Fin 1) ℚ) ≠ 0 := by simp
  by_cases hb : (0 : ℤ) + b = 0
  · rw [if_pos hb] at h2
    have h3 : (X 0 * 1 : MvPolynomial (Fin 1) ℚ) ∈ polyPiece ℚ 1 (0 + 2) :=
      X_mul_mem_polyPiece ℚ 1 0 0 1 (one_mem_polyPiece ℚ 1)
    have := eq_of_mem_polyPiece ℚ 1 hX h2 h3
    exact ⟨by omega, by omega⟩
  · rw [if_neg hb, Submodule.mem_bot] at h2
    exact absurd h2 hX

/-- No map but zero goes from the polynomial ring in two variables to the same ring with its
right action twisted by their exchange: a bimodule map commutes with both actions. -/
theorem eq_zero_of_isBimodHom_twisted : ∀ (a b : ℤ)
    (f : (regular ℚ 2).carrier →ₗ[ℚ] (twistedRegular ℚ 2 (Equiv.swap 0 1)).carrier),
    IsBimodHom (regular ℚ 2) (twistedRegular ℚ 2 (Equiv.swap 0 1)) a b f → f = 0 := by
  intro a b f hf
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ, F = f := ⟨f, rfl⟩
  have hl : ∀ i p, F (X i * p) = X i * F p := fun i p => by
    rw [hF]; exact hf.xl i p
  have hr : F (X 0 * 1) = X (Equiv.swap (0 : Fin 2) 1 0) * F 1 := by
    rw [hF]; exact hf.xr 0 (1 : MvPolynomial (Fin 2) ℚ)
  rw [Equiv.swap_apply_left] at hr
  have h1 : F 1 = 0 := by
    by_contra hne
    exact absurd (X_injective (mul_right_cancel₀ hne ((hl 0 1).symm.trans hr))) (by decide)
  have h0 : ∀ p, F p = 0 := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, h1, smul_zero]
    | add p q hp hq => rw [map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [mul_comm, hl, hp, mul_zero]
  rw [← hF]
  exact LinearMap.ext h0

/-- Homotopy data exist exactly for homotopy equivalent complexes. -/
theorem nonempty_htpyData_iff (M N : BimoduleComplex k n) :
    Nonempty (HtpyData M N) ↔ M.HomotopyEquivalent N :=
  ⟨fun ⟨e⟩ => ⟨e.f, e.g, e.h, e.h', (isBimodHom_zero_iff _ _ 0 _).1 e.hf, LinearMap.ext e.f_d,
      (isBimodHom_zero_iff _ _ 0 _).1 e.hg, LinearMap.ext e.g_d,
      (isBimodHom_zero_iff _ _ _ _).1 e.hh, (isBimodHom_zero_iff _ _ _ _).1 e.hh',
      LinearMap.ext e.gf, LinearMap.ext e.fg⟩,
    fun ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', hgf, hfg⟩ =>
      ⟨⟨f, g, h, h', (isBimodHom_zero_iff _ _ 0 _).2 hf, (isBimodHom_zero_iff _ _ 0 _).2 hg,
        (isBimodHom_zero_iff _ _ _ _).2 hh, (isBimodHom_zero_iff _ _ _ _).2 hh',
        fun m => LinearMap.congr_fun hfd m, fun m => LinearMap.congr_fun hgd m,
        fun m => LinearMap.congr_fun hgf m, fun m => LinearMap.congr_fun hfg m⟩⟩⟩

/-- With the zero complex on one side, an element on which `d h + h d` vanishes is zero. -/
theorem eq_zero_of_subsingleton {M N : BimoduleComplex k n} [Subsingleton N.carrier]
    (e : HtpyData M N) (u : M.carrier) (h0 : M.d (e.h u) + e.h (M.d u) = 0) : u = 0 := by
  have h := e.gf u
  rwa [h0, Subsingleton.elim (e.f u) 0, map_zero, zero_sub, neg_eq_zero] at h

/-- The cone of the identity has homotopy data with the zero complex. -/
theorem nonempty_identityCone_zeroComplex :
    Nonempty (HtpyData (identityCone ℚ 1) (zeroComplex ℚ 1)) :=
  (nonempty_htpyData_iff _ _).2 (HomotopyTests.homotopyEquivalent_identityCone_zeroComplex ℚ 1)

/-- The cone of the identity is contractible: with itself it has data whose two maps vanish. -/
theorem exists_null_identityCone :
    ∃ e : HtpyData (identityCone ℚ 1) (identityCone ℚ 1), e.f = 0 ∧ e.g = 0 := by
  have zero : IsBimodHom (identityCone ℚ 1) (identityCone ℚ 1) 0 0 0 :=
    (isBimodHom_zero_iff _ _ _ _).2 (HomotopyTests.isHom_zero _ _ 0)
  have hh := (isBimodHom_zero_iff _ _ _ _).2
    (HomotopyTests.isHom_neg (isHom_identityConeHomotopy ℚ 1))
  have hgf : ∀ m, -m = (identityCone ℚ 1).d ((-identityConeHomotopy ℚ 1) m) +
      (-identityConeHomotopy ℚ 1) ((identityCone ℚ 1).d m) := fun m => by
    simp only [LinearMap.neg_apply, map_neg, ← neg_add]
    exact congrArg Neg.neg (LinearMap.congr_fun (identityCone_d_comp_homotopy ℚ 1) m).symm
  exact ⟨⟨0, 0, -identityConeHomotopy ℚ 1, -identityConeHomotopy ℚ 1, zero, zero, hh, hh,
    fun _ => by simp, fun _ => by simp,
    fun m => by rw [LinearMap.zero_apply, zero_sub]; exact hgf m,
    fun m => by rw [LinearMap.zero_apply, zero_sub]; exact hgf m⟩, rfl, rfl⟩

/-- The homotopy on the cone of the identity is not zero. -/
theorem homotopy_ne_zero : ∀ e : HtpyData (identityCone ℚ 1) (zeroComplex ℚ 1), e.h ≠ 0 := by
  intro e he
  have : Subsingleton (zeroComplex ℚ 1).carrier := inferInstanceAs (Subsingleton PUnit)
  have h0 : ∀ x, (identityCone ℚ 1).d (e.h x) + e.h ((identityCone ℚ 1).d x) = 0 := fun x => by
    simp [he]
  exact one_ne_zero (α := MvPolynomial (Fin 1) ℚ)
    (congrArg Prod.fst (eq_zero_of_subsingleton e
      ((1, 0) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ) (h0 _)))

/-- Both maps of homotopy data from the cone of the identity to itself are multiplications by
numbers: they keep the bidegree and commute with both actions and with the differential. -/
theorem maps_identityCone : ∀ e : HtpyData (identityCone ℚ 1) (identityCone ℚ 1),
    (∃ c : ℚ, ∀ m, e.f m = c • m) ∧ ∃ c : ℚ, ∀ m, e.g m = c • m := by
  suffices key : ∀ f : (identityCone ℚ 1).carrier →ₗ[ℚ] (identityCone ℚ 1).carrier,
      IsBimodHom (identityCone ℚ 1) (identityCone ℚ 1) 0 0 f →
      (∀ m, f ((identityCone ℚ 1).d m) = (identityCone ℚ 1).d (f m)) →
      ∃ c : ℚ, ∀ m, f m = c • m from
    fun e => ⟨key _ e.hf e.f_d, key _ e.hg e.g_d⟩
  intro f hf hd
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ →ₗ[ℚ]
      MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ, F = f := ⟨f, rfl⟩
  have hm := (mem_identityCone_piece ℚ 1 _ _ (F (1, 0))).1 (by
    rw [hF]
    exact hf.mem 0 (-1) ((1, 0) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ)
      ((mem_identityCone_piece ℚ 1 _ _ _).2
        ⟨by rw [if_pos rfl]; exact one_mem_polyPiece ℚ 1, zero_mem _⟩))
  rw [if_pos (show (-1 : ℤ) + 0 = -1 by norm_num), if_neg (show ¬(-1 : ℤ) + 0 = 0 by norm_num),
    Submodule.mem_bot] at hm
  have hc : (F (1, 0)).1 = C (coeff 0 (F (1, 0)).1) := by
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_C]
    split_ifs with hd0
    · rw [hd0]
    · by_contra hne
      have := (mem_polyPiece_iff ℚ 1).1 hm.1 d hne
      have hz : d.degree = 0 := by omega
      exact hd0 ((Finsupp.degree_eq_zero_iff d).1 hz).symm
  refine ⟨coeff 0 (F (1, 0)).1, fun m => ?_⟩
  have h10 : F (1, 0) = coeff 0 (F (1, 0)).1 • (1, 0) :=
    Prod.ext (hc.trans (by simp [smul_eq_C_mul])) (by rw [hm.2]; simp)
  have h01 : F (0, 1) = coeff 0 (F (1, 0)).1 • (0, 1) := by
    have h := hd ((1, 0) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ)
    rw [← hF, identityCone_d_apply] at h
    exact h.trans ((congrArg _ h10).trans ((map_smul (identityCone ℚ 1).d _ _).trans rfl))
  have hX : ∀ (i : Fin 1) (p q : MvPolynomial (Fin 1) ℚ),
      F (X i * p, X i * q) = (X i * (F (p, q)).1, X i * (F (p, q)).2) := fun i p q => by
    rw [hF]; exact hf.xl i ((p, q) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ)
  have hl : ∀ p : MvPolynomial (Fin 1) ℚ, F (p, 0) = coeff 0 (F (1, 0)).1 • (p, 0) ∧
      F (0, p) = coeff 0 (F (1, 0)).1 • (0, p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have e : ∀ (u : MvPolynomial (Fin 1) ℚ), (C c * u) = c • u := fun u => (smul_eq_C_mul u c).symm
      rw [← mul_one (C c), e]
      refine ⟨?_, ?_⟩
      · rw [show ((c • (1 : MvPolynomial (Fin 1) ℚ), (0 : MvPolynomial (Fin 1) ℚ))) =
          c • ((1 : MvPolynomial (Fin 1) ℚ), (0 : MvPolynomial (Fin 1) ℚ)) by simp, map_smul, h10,
          smul_comm, ← h10]
      · rw [show (((0 : MvPolynomial (Fin 1) ℚ), c • (1 : MvPolynomial (Fin 1) ℚ))) =
          c • ((0 : MvPolynomial (Fin 1) ℚ), (1 : MvPolynomial (Fin 1) ℚ)) by simp, map_smul, h01,
          smul_comm]
    | add p q hp hq =>
      refine ⟨?_, ?_⟩
      · rw [show ((p + q, (0 : MvPolynomial (Fin 1) ℚ))) = (p, 0) + (q, 0) by simp, map_add, hp.1,
          hq.1, smul_add]
      · rw [show (((0 : MvPolynomial (Fin 1) ℚ), p + q)) = (0, p) + (0, q) by simp, map_add, hp.2,
          hq.2, smul_add]
    | mul_X p i hp =>
      have h1 := hX i p 0
      have h2 := hX i 0 p
      rw [mul_zero, hp.1] at h1
      rw [mul_zero, hp.2] at h2
      rw [mul_comm p]
      exact ⟨h1.trans (Prod.ext (mul_smul_comm _ _ _) (by simp)),
        h2.trans (Prod.ext (by simp) (mul_smul_comm _ _ _))⟩
  obtain ⟨p, q⟩ := m
  rw [← hF]
  show F (p, q) = coeff 0 (F (1, 0)).1 • (p, q)
  rw [show (p, q) = (p, (0 : MvPolynomial (Fin 1) ℚ)) + (0, q) by simp, map_add, (hl p).1,
    (hl q).2, smul_add]

/-- The polynomial ring has no homotopy data with the zero complex. -/
theorem isEmpty_regular_zeroComplex :
    IsEmpty (HtpyData (regular ℚ 1) (zeroComplex ℚ 1)) := by
  have : Subsingleton (zeroComplex ℚ 1).carrier := inferInstanceAs (Subsingleton PUnit)
  exact ⟨fun e => one_ne_zero (α := MvPolynomial (Fin 1) ℚ)
    (eq_zero_of_subsingleton e (1 : MvPolynomial (Fin 1) ℚ)
      ((zero_add _).trans (map_zero e.h)))⟩

/-- The zero complex has no homotopy data with the polynomial ring. -/
theorem isEmpty_zeroComplex_regular :
    IsEmpty (HtpyData (zeroComplex ℚ 1) (regular ℚ 1)) :=
  ⟨fun e => isEmpty_regular_zeroComplex.false
    ⟨e.g, e.f, e.h', e.h, e.hg, e.hf, e.hh', e.hh, e.g_d, e.f_d, e.fg, e.gf⟩⟩

/-- The exact complex `R → R → k` has no homotopy data with the zero complex: the homotopies are
bimodule maps. -/
theorem isEmpty_augmentedKoszul :
    IsEmpty (HtpyData (HomotopyTests.augmentedKoszul ℚ) (zeroComplex ℚ 1)) ∧
      IsEmpty (HtpyData (zeroComplex ℚ 1) (HomotopyTests.augmentedKoszul ℚ)) :=
  ⟨⟨fun e => HomotopyTests.not_homotopyEquivalent_augmentedKoszul_zeroComplex ℚ
      ((nonempty_htpyData_iff _ _).1 ⟨e⟩)⟩,
    ⟨fun e => HomotopyTests.not_homotopyEquivalent_augmentedKoszul_zeroComplex ℚ
      ((nonempty_htpyData_iff _ _).1
        ⟨⟨e.g, e.f, e.h', e.h, e.hg, e.hf, e.hh', e.hh, e.g_d, e.f_d, e.fg, e.gf⟩⟩)⟩⟩

end Soergel.BimoduleComplex.HomotopyDataSanity

end
