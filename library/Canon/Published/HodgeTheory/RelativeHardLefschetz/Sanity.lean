/-
Tests for the perverse filtration and the hard Lefschetz property of the perverse cohomology groups.
-/
import Canon.AlgebraicGeometry.WeilConjectures.Weight.Sanity
import Canon.Lemmas.Links.HodgeTheory.PerverseFiltration
import Canon.LinearAlgebra.MonodromyFiltration
import Canon.Published.HodgeTheory.RelativeHardLefschetz
import Mathlib

/-!
# Tests for the hard Lefschetz property of the perverse cohomology groups

* The perverse filtration is the monodromy filtration in each degree, up to a shift.
* For the class zero, as for a map to a point, the perverse cohomology groups are the cohomology
  groups in one degree each, and the property is the hard Lefschetz property.
* For the projection of a product of two projective lines to one of them, the perverse cohomology
  groups are computed. An ample class has the property, and the pullback of a point from the base
  has not.
-/

namespace Published.HodgeTheory

namespace RelativeHardLefschetzSanity

/-- Property. On a graded module with an operator `N` of degree two, the perverse filtration of the
part of degree `r` is given by the monodromy filtration of `N`. -/
theorem perverseFiltration_eq_inf {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {H : ℤ → Submodule R V} [DirectSum.Decomposition H] {N : Module.End R V}
    (hN : ∀ r, H r ≤ (H (r + 2)).comap N) (n p r : ℤ) :
    perverseFiltration H n N p r = N.monodromyFiltration (n - p - r) ⊓ H r :=
  perverseFiltration_eq n p r hN

section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {H : ℤ → Submodule R A} [GradedAlgebra H]
  {n : ℤ} {η L : H 2}

/-- Property. The powers of `L` are isomorphisms between opposite perverse cohomology groups of any
graded algebra. -/
theorem isPerverseIso_pow_lef (l : ℕ) (i : ℤ) :
    IsPerverseIso H n L ((L : A) ^ l) (n + i - l) i (n + i + l) i :=
  isPerverseIso_pow l i

/-- Property. The hard Lefschetz property says that `η ^ i` induces isomorphisms between
subquotients of the monodromy filtration of the product with `L`. -/
theorem hasPerverseHardLefschetz_iff :
    HasPerverseHardLefschetz H n η L ↔
      ∀ (r : ℤ) (i : ℕ), (Algebra.lmul R A ((η : A) ^ i)).InducesSubquotientIso
        ((Algebra.lmul R A L).monodromyFiltration (n - i - r) ⊓ H r)
        ((Algebra.lmul R A L).monodromyFiltration (n - i - r - 1) ⊓ H r)
        ((Algebra.lmul R A L).monodromyFiltration (n - i - r) ⊓ H (r + 2 * i))
        ((Algebra.lmul R A L).monodromyFiltration (n - i - r - 1) ⊓ H (r + 2 * i)) := by
  have hN (r : ℤ) : H r ≤ (H (r + 2)).comap (Algebra.lmul R A L) := fun x hx => by
    simpa [add_comm] using SetLike.mul_mem_graded L.2 hx
  have hle (m : ℤ) : (Algebra.lmul R A L).monodromyFiltration (m - 1) ≤
      (Algebra.lmul R A L).monodromyFiltration m :=
    iSup_le fun j => iSup_le fun l => iSup_le fun h =>
      le_iSup_of_le j (le_iSup_of_le l (le_iSup_of_le (by omega) le_rfl))
  have h0 : HasPerverseHardLefschetz H n η L ↔
      ∀ (r : ℤ) (i : ℕ), IsPerverseIso H n L ((η : A) ^ i) r (-i) (r + 2 * i) i :=
    ⟨fun h r i => h.eta i r, fun h => ⟨fun i r => h r i, isPerverseIso_pow⟩⟩
  rw [h0]
  refine forall₂_congr fun r i => ?_
  simp only [isPerverseIso_iff, perverseFiltration_eq _ _ _ hN]
  rw [show n - -(-(i : ℤ)) - r = n - i - r by ring,
    show n - -(i : ℤ) - (r + 2 * i) = n - i - r by ring,
    show n - (-(i : ℤ) + 1) - (r + 2 * i) = n - i - r - 1 by ring,
    show n - (-(-(i : ℤ)) + 1) - r = n - i - r - 1 by ring]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨inf_le_inf_right _ (hle _), inf_le_inf_right _ (hle _), fun x hx => (h1 x hx).1,
      fun x hx => (h1 x ⟨hle _ hx.1, hx.2⟩).2.2 hx, fun x hx => (h1 x hx.1).2.1 hx.2,
      fun y hy => ?_⟩
    obtain ⟨x, hx, hxy⟩ := h2 y hy
    exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, y - (η : A) ^ i * x, hxy, by simp⟩
  · intro h
    refine ⟨fun x hx => ⟨h.mapsTo hx, fun h1 => h.injective ⟨hx, h1⟩, fun h1 => h.mapsTo_sub h1⟩,
      fun y hy => ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, z, hz, hxz⟩ := Submodule.mem_sup.1 (h.surjective hy)
    refine ⟨x, hx, ?_⟩
    rw [← hxz]
    exact (add_sub_cancel_left _ z).symm ▸ hz

end Algebra

section Point

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Value. For the zero operator, as for a map to a point, the perverse filtration of the group of
degree `r` has only one step. -/
theorem perverseFiltration_zero (H : ℤ → Submodule K V) (n p r : ℤ) :
    perverseFiltration H n 0 p r = if p + r ≤ n then H r else ⊥ := by
  split_ifs with h
  · refine le_antisymm (iSup_le fun a => iSup_le fun b => iSup_le fun _ =>
      inf_le_left.trans inf_le_left) fun x hx => Submodule.mem_iSup_of_mem (n - (p + r))
        (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by ring) ⟨⟨hx, ?_⟩, x, ?_⟩))
    · simp [zero_pow (show (n - (p + r) + 1).toNat ≠ 0 by omega)]
    · simp
  · refine eq_bot_iff.2 (iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_)
    rintro x ⟨⟨-, hx⟩, y, rfl⟩
    rcases lt_or_ge a 0 with ha | ha
    · simpa [show (a + 1).toNat = 0 by omega] using hx
    · simp [zero_pow (show (-b).toNat ≠ 0 by omega)]

variable {A : Type*} [Ring A] [Algebra K A] {H : ℤ → Submodule K A} {n : ℤ}

/-- The perverse filtration of the class zero. -/
theorem perverseFiltration_lmul_zero (p r : ℤ) :
    perverseFiltration H n (Algebra.lmul K A (0 : H 2)) p r = if p + r ≤ n then H r else ⊥ := by
  rw [ZeroMemClass.coe_zero, map_zero]
  exact perverseFiltration_zero H n p r

/-- Value. For the class zero, as for a map to a point, the perverse cohomology group of index `b`
in degree `n + b` is the whole cohomology group. -/
theorem nonempty_perverseCohomology_zero (b : ℤ) :
    Nonempty (PerverseCohomology H n 0 (n + b) b ≃ₗ[K] H (n + b)) := by
  have h1 : perverseFiltration H n (Algebra.lmul K A (0 : H 2)) (-b) (n + b) =
      H (n + b) := by
    rw [perverseFiltration_lmul_zero, if_pos (by omega)]
  have h2 : perverseFiltration H n (Algebra.lmul K A (0 : H 2)) (-b + 1) (n + b) = ⊥ := by
    rw [perverseFiltration_lmul_zero, if_neg (by omega)]
  refine ⟨Submodule.quotEquivOfEqBot _ ?_ ≪≫ₗ LinearEquiv.ofEq _ _ h1⟩
  rw [h2, Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype]

/-- Value. The other perverse cohomology groups of the class zero vanish. -/
theorem subsingleton_perverseCohomology_zero_iff (a b : ℤ) :
    Subsingleton (PerverseCohomology H n 0 a b) ↔ (a = n + b → H a = ⊥) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top,
    perverseFiltration_lmul_zero, perverseFiltration_lmul_zero]
  split_ifs <;> first | omega | simp [show a ≠ n + b by omega] | simp [show a = n + b by omega]

/-- Value. For the class zero, as for a map to a point, the hard Lefschetz property of the perverse
cohomology groups is the usual one: the power `η ^ i` is a bijection from degree `n - i` to degree
`n + i`. -/
theorem hasPerverseHardLefschetz_zero_iff [GradedAlgebra H] {η : H 2} :
    HasPerverseHardLefschetz H n η 0 ↔
      ∀ i : ℕ, Set.BijOn ((η : A) ^ i * ·) (H (n - i)) (H (n + i)) := by
  have hpow (r : ℤ) (i : ℕ) (x : A) (hx : x ∈ H r) : (η : A) ^ i * x ∈ H (r + 2 * i) := by
    simpa [add_comm, mul_comm] using SetLike.mul_mem_graded (SetLike.pow_mem_graded i η.2) hx
  have h0 : HasPerverseHardLefschetz H n η 0 ↔
      ∀ (i : ℕ) (r : ℤ), IsPerverseIso H n 0 ((η : A) ^ i) r (-i) (r + 2 * i) i :=
    ⟨fun h => h.eta, fun h => ⟨h, isPerverseIso_pow⟩⟩
  simp only [h0, isPerverseIso_iff, perverseFiltration_lmul_zero]
  constructor
  · intro h i
    obtain ⟨h1, h2⟩ := h i (n - i)
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      show n - (i : ℤ) + 2 * i = n + i by ring] at *
    refine ⟨fun x hx => (h1 x hx).1, fun x hx y hy hxy => sub_eq_zero.1 ?_, fun y hy => ?_⟩
    · simpa [mul_sub, sub_eq_zero.2 hxy] using (h1 _ (sub_mem hx hy)).2
    · obtain ⟨x, hx, hxy⟩ := h2 y hy
      exact ⟨x, hx, (sub_eq_zero.1 ((Submodule.mem_bot K).1 hxy)).symm⟩
  · intro h i r
    rcases lt_trichotomy (i + r : ℤ) n with h0 | h0 | h0
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      exact ⟨fun x hx => ⟨hpow r i x hx, by simp [hx, hpow r i x hx]⟩,
        fun y hy => ⟨0, zero_mem _, by simpa using hy⟩⟩
    · obtain rfl : r = n - i := by omega
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        show n - (i : ℤ) + 2 * i = n + i by ring]
      refine ⟨fun x hx => ⟨(h i).mapsTo hx, ?_⟩, fun y hy => ?_⟩
      · simp only [Submodule.mem_bot]
        exact ⟨fun h1 => (h i).injOn hx (zero_mem _) (by simpa using h1), fun h1 => by simp [h1]⟩
      · obtain ⟨x, hx, rfl⟩ := (h i).surjOn hy
        exact ⟨x, hx, by simp⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp

end Point

section Product

open TrivSqZeroExt (inl inr)

/-- The cohomology ring of a product of two projective lines: the polynomials in two classes `a` and
`b` of square zero, with the basis `1`, `a`, `b`, `ab`. -/
abbrev CohomologyRing : Type := DualNumber (DualNumber ℚ)

/-- The class `x + y a + z b + t ab`. -/
def ofCoeffs (x y z t : ℚ) : CohomologyRing := inl (inl x + inr y) + inr (inl z + inr t)

@[simp]
theorem fst_fst_ofCoeffs (x y z t : ℚ) : (ofCoeffs x y z t).fst.fst = x := by simp [ofCoeffs]

@[simp]
theorem fst_snd_ofCoeffs (x y z t : ℚ) : (ofCoeffs x y z t).fst.snd = y := by simp [ofCoeffs]

@[simp]
theorem snd_fst_ofCoeffs (x y z t : ℚ) : (ofCoeffs x y z t).snd.fst = z := by simp [ofCoeffs]

@[simp]
theorem snd_snd_ofCoeffs (x y z t : ℚ) : (ofCoeffs x y z t).snd.snd = t := by simp [ofCoeffs]

theorem ext_coeffs {v w : CohomologyRing} (h1 : v.fst.fst = w.fst.fst) (h2 : v.fst.snd = w.fst.snd)
    (h3 : v.snd.fst = w.snd.fst) (h4 : v.snd.snd = w.snd.snd) : v = w :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h1 h2) (TrivSqZeroExt.ext h3 h4)

/-- The grading of the cohomology ring. -/
def grading (r : ℤ) : Submodule ℚ CohomologyRing where
  carrier := {v | (r ≠ 0 → v.fst.fst = 0) ∧ (r ≠ 2 → v.fst.snd = 0 ∧ v.snd.fst = 0) ∧
    (r ≠ 4 → v.snd.snd = 0)}
  add_mem' := by simp +contextual
  zero_mem' := by simp
  smul_mem' := by simp +contextual

theorem mem_grading {r : ℤ} {v : CohomologyRing} : v ∈ grading r ↔
    (r ≠ 0 → v.fst.fst = 0) ∧ (r ≠ 2 → v.fst.snd = 0 ∧ v.snd.fst = 0) ∧
      (r ≠ 4 → v.snd.snd = 0) :=
  Iff.rfl

/-- The component of degree `r`. -/
def component (r : ℤ) : CohomologyRing →ₗ[ℚ] grading r where
  toFun v := ⟨ofCoeffs (if r = 0 then v.fst.fst else 0) (if r = 2 then v.fst.snd else 0)
    (if r = 2 then v.snd.fst else 0) (if r = 4 then v.snd.snd else 0), by
      simp +contextual [mem_grading]⟩
  map_add' v w := Subtype.ext (by apply ext_coeffs <;> simp <;> split_ifs <;> simp)
  map_smul' c v := Subtype.ext (by apply ext_coeffs <;> simp)

theorem component_same {r : ℤ} (v : grading r) : component r v = v := by
  obtain ⟨v, hv⟩ := v
  rw [mem_grading] at hv
  refine Subtype.ext (ext_coeffs ?_ ?_ ?_ ?_) <;> simp [component] <;> grind

theorem component_of_ne {r s : ℤ} (h : s ≠ r) (v : grading r) : component s v = 0 := by
  obtain ⟨v, hv⟩ := v
  rw [mem_grading] at hv
  refine Subtype.ext (ext_coeffs ?_ ?_ ?_ ?_) <;> simp [component] <;> grind

noncomputable instance : GradedAlgebra (R := ℚ) (A := CohomologyRing) grading where
  one_mem := by simp [mem_grading]
  mul_mem i j v w hv hw := by
    simp only [mem_grading, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add] at *
    grind
  toDecomposition := .ofLinearMap grading
    (∑ r ∈ {0, 2, 4}, DirectSum.lof ℚ ℤ (fun i => grading i) r ∘ₗ component r)
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, DirectSum.coeLinearMap_lof]
      refine ext_coeffs ?_ ?_ ?_ ?_ <;> simp [component])
    (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      rw [Finset.sum_eq_single i, component_same]
      · intro r _ h
        rw [component_of_ne h, map_zero]
      · intro h
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        rw [show component i v = 0 from Subtype.ext (by apply ext_coeffs <;> simp [component, h]),
          map_zero])

/-- The class `a` of a point of the first line. -/
def classA : grading 2 := ⟨ofCoeffs 0 1 0 0, by simp [mem_grading]⟩

/-- The class `b` of a point of the second line. -/
def classB : grading 2 := ⟨ofCoeffs 0 0 1 0, by simp [mem_grading]⟩

/-- The monodromy filtration of the product with `a`: the elements `1` and `b` have weight `1` and
the elements `a` and `ab` have weight `-1`. -/
theorem mem_monodromyFiltration_classA (m : ℤ) (v : CohomologyRing) :
    v ∈ (Algebra.lmul ℚ CohomologyRing classA).monodromyFiltration m ↔
      (m < 1 → v.fst.fst = 0 ∧ v.snd.fst = 0) ∧ (m < -1 → v.fst.snd = 0 ∧ v.snd.snd = 0) := by
  set N := Algebra.lmul ℚ CohomologyRing classA with hN
  have hmono : Monotone N.monodromyFiltration := fun a b hab =>
    iSup_le fun j => iSup_le fun l => iSup_le fun h =>
      le_iSup_of_le j (le_iSup_of_le l (le_iSup_of_le (by omega) le_rfl))
  have hNv (v : CohomologyRing) : N v = ofCoeffs 0 v.fst.fst 0 v.snd.fst := by
    apply ext_coeffs <;> simp [hN, classA, ofCoeffs]
  obtain ⟨h1, h2, h3, h4⟩ := WeilWeight.Sanity.monodromyFiltration_of_sq_eq_zero N
    (LinearMap.ext fun v => by rw [sq, Module.End.mul_apply, hNv, hNv]; apply ext_coeffs <;> simp)
  rcases le_or_gt m (-2) with h | h
  · rw [le_bot_iff.1 ((hmono h).trans_eq h1), Submodule.mem_bot]
    refine ⟨fun h => by simp [h], fun ⟨h1, h2⟩ => ?_⟩
    have := h1 (by omega)
    have := h2 (by omega)
    apply ext_coeffs <;> simp [*]
  rcases le_or_gt 1 m with h' | h'
  · rw [top_le_iff.1 (h4.symm.trans_le (hmono h'))]
    simp [show ¬ m < 1 by omega, show ¬ m < -1 by omega]
  obtain rfl | rfl : m = -1 ∨ m = 0 := by omega
  · rw [h2, LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      simp [hNv]
    · intro h
      exact ⟨ofCoeffs v.fst.snd 0 v.snd.snd 0, by rw [hNv]; apply ext_coeffs <;> simp [h]⟩
  · rw [h3, LinearMap.mem_ker, hNv]
    refine ⟨fun h => ?_, fun h => by apply ext_coeffs <;> simp [h]⟩
    have h1 := congrArg (fun w : CohomologyRing => w.fst.snd) h
    have h2 := congrArg (fun w : CohomologyRing => w.snd.snd) h
    simp at h1 h2
    simp [h1, h2]

/-- Value. For the projection to the line with the class `a`, the classes `1` and `a` lie in the
step `1` of the perverse filtration, and the classes `b` and `ab` in the step `-1`. -/
theorem mem_perverseFiltration_classA (p r : ℤ) (v : CohomologyRing) :
    v ∈ perverseFiltration grading 2 (Algebra.lmul ℚ CohomologyRing classA) p r ↔
      v ∈ grading r ∧ (1 < p → v.fst = 0) ∧ (-1 < p → v.snd = 0) := by
  have h := perverseFiltration_eq (R := ℚ) (V := CohomologyRing) (H := grading)
    (N := Algebra.lmul ℚ CohomologyRing classA) 2 p r fun r v hv => by
      simpa [add_comm] using SetLike.mul_mem_graded classA.2 hv
  rw [h, Submodule.mem_inf, mem_monodromyFiltration_classA, mem_grading, TrivSqZeroExt.ext_iff,
    TrivSqZeroExt.ext_iff]
  simp only [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
  grind

/-- A perverse cohomology group that one coefficient `f` describes. -/
theorem finrank_eq_one {a b : ℤ} {f : CohomologyRing → ℚ} (hf : IsLinearMap ℚ f)
    {v : CohomologyRing} (hv : v ∈ grading a ∧ (1 < -b → v.fst = 0) ∧ (-1 < -b → v.snd = 0))
    (hfv : f v = 1) (h : ∀ u ∈ grading a, (1 < -b → u.fst = 0) → (-1 < -b → u.snd = 0) →
      ((1 < -b + 1 → u.fst = 0) ∧ (-1 < -b + 1 → u.snd = 0) ↔ f u = 0)) :
    Module.finrank ℚ (PerverseCohomology (R := ℚ) (A := CohomologyRing) grading 2 classA a b) =
      1 := by
  set P := perverseFiltration grading 2 (Algebra.lmul ℚ CohomologyRing classA) (-b) a
  set Q := perverseFiltration grading 2 (Algebra.lmul ℚ CohomologyRing classA) (-b + 1) a
  have h1 : Q.submoduleOf P = LinearMap.ker ((hf.mk' f).domRestrict P) := by
    ext ⟨u, hu⟩
    have h2 := (mem_perverseFiltration_classA _ _ _).1 hu
    exact (mem_perverseFiltration_classA _ _ _).trans
      ((and_iff_right h2.1).trans (h u h2.1 h2.2.1 h2.2.2))
  have h2 : Function.Surjective ((hf.mk' f).domRestrict P) := fun c =>
    ⟨c • ⟨v, (mem_perverseFiltration_classA _ _ _).2 hv⟩, by
      rw [map_smul, LinearMap.domRestrict_apply, IsLinearMap.mk'_apply, hfv, smul_eq_mul, mul_one]⟩
  exact (Submodule.quotEquivOfEq _ _ h1 ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ h2).finrank_eq.trans (Module.finrank_self ℚ)

/-- Value. The direct image has two perverse cohomology sheaves, of the indices `-1` and `1`. Both
are constant sheaves on the first line, so each has two cohomology groups of dimension one. -/
theorem finrank_perverseCohomology (a b : ℤ) :
    Module.finrank ℚ (PerverseCohomology (R := ℚ) (A := CohomologyRing) grading 2 classA a b) =
      if (b = -1 ∨ b = 1) ∧ (a = b + 1 ∨ a = b + 3) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl | rfl, rfl | rfl⟩ := h
    · exact finrank_eq_one (f := fun v => v.fst.fst) ⟨by simp, by simp⟩ (v := ofCoeffs 1 0 0 0)
        (by simp [mem_grading, TrivSqZeroExt.ext_iff]) (by simp)
        (by simp [mem_grading, TrivSqZeroExt.ext_iff]; grind)
    · exact finrank_eq_one (f := fun v => v.fst.snd) ⟨by simp, by simp⟩ (v := ofCoeffs 0 1 0 0)
        (by simp [mem_grading, TrivSqZeroExt.ext_iff]) (by simp)
        (by simp [mem_grading, TrivSqZeroExt.ext_iff]; grind)
    · exact finrank_eq_one (f := fun v => v.snd.fst) ⟨by simp, by simp⟩ (v := ofCoeffs 0 0 1 0)
        (by simp [mem_grading, TrivSqZeroExt.ext_iff]) (by simp)
        (by simp [mem_grading, TrivSqZeroExt.ext_iff]; grind)
    · exact finrank_eq_one (f := fun v => v.snd.snd) ⟨by simp, by simp⟩ (v := ofCoeffs 0 0 0 1)
        (by simp [mem_grading, TrivSqZeroExt.ext_iff]) (by simp)
        (by simp [mem_grading, TrivSqZeroExt.ext_iff]; grind)
  · have : Subsingleton
        (PerverseCohomology (R := ℚ) (A := CohomologyRing) grading 2 classA a b) := by
      rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
      intro v hv
      rw [mem_perverseFiltration_classA] at hv ⊢
      simp only [mem_grading, TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_zero,
        TrivSqZeroExt.snd_zero] at hv ⊢
      grind
    exact Module.finrank_zero_of_subsingleton

theorem classA_mul (u : CohomologyRing) :
    (classA : CohomologyRing) * u = ofCoeffs 0 u.fst.fst 0 u.snd.fst := by
  apply ext_coeffs <;> simp [classA, ofCoeffs]

theorem classB_mul (u : CohomologyRing) :
    (classB : CohomologyRing) * u = ofCoeffs 0 0 u.fst.fst u.fst.snd := by
  apply ext_coeffs <;> simp [classB, ofCoeffs]

/-- Example. For the projection of a product of two projective lines to the first one, the ample
class `a + b` has the hard Lefschetz property. -/
theorem hasPerverseHardLefschetz :
    HasPerverseHardLefschetz (R := ℚ) (A := CohomologyRing) grading 2 (classA + classB) classA := by
  refine ⟨fun i r => isPerverseIso_iff.2 ?_, fun l i => isPerverseIso_pow l i⟩
  simp only [neg_neg, mem_perverseFiltration_classA]
  obtain rfl | rfl | hi : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  · refine ⟨fun u hu => ?_, fun v hv => ⟨v, ?_⟩⟩ <;> simp_all
  · simp only [pow_one, Submodule.coe_add, add_mul, classA_mul, classB_mul]
    refine ⟨fun u hu => ?_, fun v hv => ⟨ofCoeffs v.snd.fst v.snd.snd 0 0, ?_⟩⟩
    · simp [mem_grading, TrivSqZeroExt.ext_iff] at hu ⊢
      grind
    · simp [mem_grading, TrivSqZeroExt.ext_iff] at hv ⊢
      grind
  · refine ⟨fun u hu => ?_, fun v hv => ⟨0, ?_⟩⟩
    · obtain rfl : u = 0 := TrivSqZeroExt.ext (hu.2.1 (by omega)) (hu.2.2 (by omega))
      simp
    · simp [hv.1]
      omega

/-- Non-example. The class `a`, the pullback from the first projective line, does not have it. -/
theorem not_hasPerverseHardLefschetz :
    ¬ HasPerverseHardLefschetz (R := ℚ) (A := CohomologyRing) grading 2 classA classA := by
  intro h
  have h0 := ((isPerverseIso_iff.1 (h.eta 1 0)).1 1
    ((mem_perverseFiltration_classA _ _ _).2 (by simp [mem_grading]))).2
  rw [mem_perverseFiltration_classA, mem_perverseFiltration_classA, pow_one, classA_mul] at h0
  simp [mem_grading, TrivSqZeroExt.ext_iff] at h0

end Product

end RelativeHardLefschetzSanity

end Published.HodgeTheory
