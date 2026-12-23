import Canon.Other.Proofs.Lemmas.Algebra.CompletedCongruence
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.Lemmas.Algebra.NilpotentSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The quantum group modulo a power of the parameter

The quotient of the series over the symbols by the relators and `ℏ ^ N`, an algebra over
`k⟦ℏ⟧ / (ℏ ^ N)`. Maps out of the series over any algebra into an algebra over the truncated scalars
are given by their values on constants, the parameter going to the parameter.

## Main definitions

* `Canon.FormalQuantumGroup.TruncScalar`, `Canon.FormalQuantumGroup.Truncation`: the truncated
  scalars and quantum group.
* `Canon.FormalQuantumGroup.truncEval`: series evaluated in an algebra over the truncated scalars.
* `Canon.FormalQuantumGroup.truncExp`: the exponential `exp (ℏ y)` in such an algebra.
* `Canon.FormalQuantumGroup.truncLift`: the universal property of the truncation.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k]

variable (k) in
/-- The series of scalars modulo `ℏ ^ N`. -/
abbrev TruncScalar (N : ℕ) : Type _ := PowerSeries k ⧸ Ideal.span {(X : PowerSeries k) ^ N}

variable (k) in
/-- The parameter among the truncated scalars. -/
def truncParam (N : ℕ) : TruncScalar k N := Ideal.Quotient.mk _ X

variable {N : ℕ}

theorem truncParam_pow : truncParam k N ^ N = 0 := by
  rw [truncParam, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

section Eval

variable {B C Q : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C] [Ring Q] [Algebra k Q]
  [Algebra (TruncScalar k N) Q]

/-- A series evaluated in an algebra over the truncated scalars, coefficients read through `f`. -/
def truncEval (f : B →ₐ[k] Q) : PowerSeries B →ₐ[k] Q :=
  nilpotentEval f (algebraMap (TruncScalar k N) Q (truncParam k N))
    (fun b ↦ Algebra.commutes _ (f b))
    (show algebraMap (TruncScalar k N) Q (truncParam k N) ^ N = 0 by
      rw [← map_pow, truncParam_pow, map_zero])

@[simp]
theorem truncEval_C (f : B →ₐ[k] Q) (b : B) : truncEval (N := N) f (PowerSeries.C b) = f b :=
  nilpotentEval_C b

@[simp]
theorem truncEval_X (f : B →ₐ[k] Q) :
    truncEval (N := N) f X = algebraMap (TruncScalar k N) Q (truncParam k N) :=
  nilpotentEval_X

theorem truncEval_X_pow (f : B →ₐ[k] Q) : truncEval (N := N) f (X ^ N) = 0 := by
  rw [map_pow, truncEval_X, ← map_pow, truncParam_pow, map_zero]

/-- Maps out of series which send the parameter to the parameter agree if they agree on
constants. -/
theorem truncEval_ext {ψ ψ' : PowerSeries B →ₐ[k] Q}
    (hX : ψ X = algebraMap (TruncScalar k N) Q (truncParam k N))
    (hX' : ψ' X = algebraMap (TruncScalar k N) Q (truncParam k N))
    (hC : ∀ b, ψ (PowerSeries.C b) = ψ' (PowerSeries.C b)) : ψ = ψ' :=
  algHom_ext_of_nilpotent (N := N) (by rw [hX, ← map_pow, truncParam_pow, map_zero]) hC
    (hX.trans hX'.symm)

/-- An algebra map out of series which sends the parameter to the parameter is an evaluation. -/
theorem eq_truncEval {ψ : PowerSeries B →ₐ[k] Q}
    (hX : ψ X = algebraMap (TruncScalar k N) Q (truncParam k N)) :
    ψ = truncEval (N := N) (ψ.comp (constSeries k B)) :=
  truncEval_ext hX (truncEval_X _) fun b ↦ by simp [constSeries]

theorem truncEval_mapAlgHom (f : C →ₐ[k] Q) (g : B →ₐ[k] C) (u : PowerSeries B) :
    truncEval (N := N) f (mapAlgHom g u) = truncEval (N := N) (f.comp g) u :=
  DFunLike.congr_fun (truncEval_ext (ψ := (truncEval (N := N) f).comp (mapAlgHom g))
    (ψ' := truncEval (N := N) (f.comp g)) (by simp [mapAlgHom_apply]) (truncEval_X _)
    fun b ↦ by simp [mapAlgHom_apply]) u

theorem truncEval_extend (f : C →ₐ[k] Q) (g : B →ₐ[k] PowerSeries C) (u : PowerSeries B) :
    truncEval (N := N) f (HAdic.extend g u) =
      truncEval (N := N) ((truncEval (N := N) f).comp g) u :=
  DFunLike.congr_fun (truncEval_ext (ψ := (truncEval (N := N) f).comp (HAdic.extend g))
    (ψ' := truncEval (N := N) ((truncEval (N := N) f).comp g))
    (by
      have h := HAdic.extend_X_mul g 1
      simp only [mul_one, map_one] at h
      simp [h])
    (truncEval_X _) fun b ↦ by simp [HAdic.extend_apply_C]) u

theorem map_truncEval [IsScalarTower k (TruncScalar k N) Q] {R : Type*} [Ring R] [Algebra k R]
    [Algebra (TruncScalar k N) R]
    [IsScalarTower k (TruncScalar k N) R] (g : Q →ₐ[TruncScalar k N] R) (f : B →ₐ[k] Q)
    (u : PowerSeries B) :
    g (truncEval (N := N) f u) = truncEval (N := N) ((g.restrictScalars k).comp f) u :=
  DFunLike.congr_fun (truncEval_ext (ψ := (g.restrictScalars k).comp (truncEval (N := N) f))
    (ψ' := truncEval (N := N) ((g.restrictScalars k).comp f))
    (by simp) (truncEval_X _) fun b ↦ by simp) u

theorem truncEval_scalarSeries [IsScalarTower k (TruncScalar k N) Q] (f : B →ₐ[k] Q)
    (s : PowerSeries k) :
    truncEval (N := N) f (scalarSeries s) =
      algebraMap (TruncScalar k N) Q (Ideal.Quotient.mk _ s) := by
  have h := truncEval_mapAlgHom (N := N) f (Algebra.ofId k B) s
  rw [show mapAlgHom (Algebra.ofId k B) s = scalarSeries s from rfl] at h
  refine h.trans (DFunLike.congr_fun (truncEval_ext
    (ψ := truncEval (N := N) (f.comp (Algebra.ofId k B)))
    (ψ' := ((Algebra.ofId (TruncScalar k N) Q).restrictScalars k).comp
      (Ideal.Quotient.mkₐ k _)) (truncEval_X _) rfl fun b ↦ ?_) s)
  change truncEval (N := N) _ (PowerSeries.C b) =
    algebraMap (TruncScalar k N) Q (algebraMap k (PowerSeries k) b : PowerSeries k)
  rw [truncEval_C, Ideal.Quotient.mk_algebraMap, ← IsScalarTower.algebraMap_apply]
  exact (f.comp (Algebra.ofId k B)).commutes b

/-- An evaluation kills the closed ideal of the series that it kills. -/
theorem truncEval_eq_zero_of_mem_closedSpan {S : Set (PowerSeries B)} (f : B →ₐ[k] Q)
    (hS : ∀ x ∈ S, truncEval (N := N) f x = 0) {u : PowerSeries B}
    (hu : u ∈ HAdic.closedSpan S) : truncEval (N := N) f u = 0 := by
  refine (TwoSidedIdeal.mem_ker _).1 (TwoSidedIdeal.span_le.2 ?_
    ((TwoSidedIdeal.mem_iInf _).1 hu N))
  rintro x (hx | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
  exacts [hS x hx, truncEval_X_pow f]

end Eval

variable [Algebra ℚ k]

section Exp

variable {Q R : Type*} [Ring Q] [Algebra k Q] [Algebra (TruncScalar k N) Q]
  [Ring R] [Algebra k R] [Algebra (TruncScalar k N) R]

variable (N) in
/-- The exponential `exp (ℏ y)` in an algebra over the truncated scalars. -/
def truncExp (y : Q) : Q := truncEval (N := N) (AlgHom.id k Q) (expSeries (k := k) y)

theorem truncEval_expSeries {B : Type*} [Ring B] [Algebra k B] (f : B →ₐ[k] Q) (y : B) :
    truncEval (N := N) f (expSeries (k := k) y) = truncExp (k := k) N (f y) := by
  rw [truncExp, ← mapAlgHom_expSeries_apply, truncEval_mapAlgHom, AlgHom.id_comp]

theorem map_truncExp [IsScalarTower k (TruncScalar k N) Q]
    [IsScalarTower k (TruncScalar k N) R] (g : Q →ₐ[TruncScalar k N] R) (y : Q) :
    g (truncExp (k := k) N y) = truncExp (k := k) N (g y) := by
  rw [truncExp, map_truncEval, truncEval_expSeries]
  rfl

theorem truncExp_add {x y : Q} (h : Commute x y) :
    truncExp (k := k) N (x + y) = truncExp (k := k) N x * truncExp (k := k) N y := by
  rw [truncExp, expSeries_add_of_commute h, map_mul]
  rfl

@[simp]
theorem truncExp_zero : truncExp (k := k) N (0 : Q) = 1 := by
  rw [truncExp, expSeries_zero_eq_one, map_one]

theorem truncExp_mul_neg (y : Q) : truncExp (k := k) N y * truncExp (k := k) N (-y) = 1 := by
  rw [← truncExp_add (Commute.refl y).neg_right, add_neg_cancel, truncExp_zero]

end Exp

/-- The relators together with `ℏ ^ N`. -/
def truncIdeal (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) : TwoSidedIdeal (PowerSeries (Free I k)) :=
  TwoSidedIdeal.span ({r | Rel d a r} ∪ {X ^ N})

/-- The quantum group modulo `ℏ ^ N`. -/
def Truncation (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) : Type _ :=
  (truncIdeal a d N).ringCon.Quotient

variable {a : I → I → ℤ} {d : I → kˣ}

instance : Ring (Truncation a d N) :=
  inferInstanceAs (Ring (truncIdeal a d N).ringCon.Quotient)

instance : Algebra k (Truncation a d N) :=
  inferInstanceAs (Algebra k (truncIdeal a d N).ringCon.Quotient)

/-- The class of a series over the symbols. -/
def truncMk (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) : PowerSeries (Free I k) →ₐ[k] Truncation a d N :=
  (truncIdeal a d N).ringCon.mkₐ k

theorem truncMk_surjective : Function.Surjective (truncMk a d N) :=
  RingCon.mk'_surjective (c := (truncIdeal a d N).ringCon)

theorem truncMk_eq_iff {x y : PowerSeries (Free I k)} :
    truncMk a d N x = truncMk a d N y ↔ x - y ∈ truncIdeal a d N :=
  Quotient.eq''.trans (TwoSidedIdeal.rel_iff _ _ _)

theorem truncMk_rel {r : PowerSeries (Free I k)} (hr : Rel d a r) : truncMk a d N r = 0 := by
  rw [← map_zero (truncMk a d N), truncMk_eq_iff, sub_zero]
  exact TwoSidedIdeal.subset_span (Or.inl hr)

theorem truncMk_X_pow : truncMk a d N (X ^ N) = 0 := by
  rw [← map_zero (truncMk a d N), truncMk_eq_iff, sub_zero]
  exact TwoSidedIdeal.subset_span (Or.inr rfl)

/-- The truncated scalars in the truncation. -/
def truncScalarHom (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) : TruncScalar k N →+* Truncation a d N :=
  Ideal.Quotient.lift _ ((truncMk a d N).toRingHom.comp scalarSeries) fun s hs ↦ by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hs
    rw [map_mul, RingHom.comp_apply, map_pow, scalarSeries, PowerSeries.map_X]
    exact mul_eq_zero_of_left truncMk_X_pow _

theorem truncScalarHom_commute (r : TruncScalar k N) (x : Truncation a d N) :
    truncScalarHom a d N r * x = x * truncScalarHom a d N r := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨y, rfl⟩ := truncMk_surjective x
  change truncMk a d N (scalarSeries s) * truncMk a d N y =
    truncMk a d N y * truncMk a d N (scalarSeries s)
  rw [← map_mul, ← map_mul]
  congr 1
  ext n : 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp [scalarSeries, Algebra.commutes]

instance : Algebra (TruncScalar k N) (Truncation a d N) :=
  RingHom.toAlgebra' (truncScalarHom a d N) truncScalarHom_commute

theorem algebraMap_truncation (s : PowerSeries k) :
    algebraMap (TruncScalar k N) (Truncation a d N) (Ideal.Quotient.mk _ s) =
      truncMk a d N (scalarSeries s) := rfl

instance : IsScalarTower k (TruncScalar k N) (Truncation a d N) :=
  ⟨fun c r x ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    change truncScalarHom a d N (Ideal.Quotient.mk _ (c • s)) * x =
      c • (truncScalarHom a d N (Ideal.Quotient.mk _ s) * x)
    rw [← smul_mul_assoc]
    congr 1
    change truncMk a d N (scalarSeries (c • s)) = c • truncMk a d N (scalarSeries s)
    rw [← map_smul]
    congr 1
    ext n : 1
    simp [scalarSeries, Algebra.smul_def, PowerSeries.algebraMap_apply]⟩

instance : IsScalarTower (TruncScalar k N) (TruncScalar k N) (Truncation a d N) :=
  ⟨fun r s x ↦ (mul_smul r s x :)⟩

theorem truncMk_X :
    truncMk a d N X = algebraMap (TruncScalar k N) (Truncation a d N) (truncParam k N) := by
  rw [truncParam, algebraMap_truncation, scalarSeries, PowerSeries.map_X]

/-- The classes of the symbols. -/
def truncSym (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) : Free I k →ₐ[k] Truncation a d N :=
  (truncMk a d N).comp (constSeries k _)

theorem truncMk_eq_truncEval :
    truncMk a d N = truncEval (N := N) (truncSym a d N) :=
  eq_truncEval truncMk_X

/-- The classes of two series agree if they agree in `U_ℏ`. -/
theorem truncMk_eq_of_mk_eq {x y : PowerSeries (Free I k)} (h : mk a d x = mk a d y) :
    truncMk a d N x = truncMk a d N y :=
  truncMk_eq_iff.2 ((TwoSidedIdeal.mem_iInf _).1 (mk_eq_mk_iff.1 h) N)

/-- A series in the ideal of the truncation is a multiple of `ℏ ^ N` in `U_ℏ`. -/
theorem exists_smul_eq_of_mem_truncIdeal {u : PowerSeries (Free I k)}
    (hu : u ∈ truncIdeal a d N) :
    ∃ y, mk a d u = (X : PowerSeries k) ^ N • y := by
  let J : TwoSidedIdeal (PowerSeries (Free I k)) :=
    .mk' {u | ∃ y, mk a d u = (X : PowerSeries k) ^ N • y}
      ⟨0, by rw [map_zero, smul_zero]⟩
      (fun {u v} hu hv ↦ by
        obtain ⟨y, hy⟩ := hu; obtain ⟨z, hz⟩ := hv
        exact ⟨y + z, by rw [map_add, hy, hz, smul_add]⟩)
      (fun {u} hu ↦ by
        obtain ⟨y, hy⟩ := hu
        exact ⟨-y, by rw [map_neg, hy, smul_neg]⟩)
      (fun {u v} hv ↦ by
        obtain ⟨y, hy⟩ := hv
        exact ⟨mk a d u * y, by rw [map_mul, hy, mul_smul_comm]⟩)
      (fun {u v} hu ↦ by
        obtain ⟨y, hy⟩ := hu
        exact ⟨y * mk a d v, by rw [map_mul, hy, smul_mul_assoc]⟩)
  suffices h : truncIdeal a d N ≤ J by
    have := h hu
    rwa [TwoSidedIdeal.mem_mk'] at this
  refine TwoSidedIdeal.span_le.2 ?_
  rintro v (hv | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
  · refine ⟨0, ?_⟩
    rw [smul_zero, ← map_zero (mk a d), mk_eq_mk_iff, sub_zero]
    exact HAdic.subset_closedSpan _ hv
  · refine ⟨1, ?_⟩
    rw [Algebra.smul_def, mul_one]
    change mk a d (X ^ N) = mk a d (scalarSeries (X ^ N : PowerSeries k))
    simp [scalarSeries]

/-- The projection of `U_ℏ` to its truncation. -/
def truncProj (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) :
    FormalQuantumGroup a d →ₐ[k] Truncation a d N where
  toFun := Quotient.lift (truncMk a d N) fun _ _ h ↦
    truncMk_eq_of_mk_eq (Quotient.sound h)
  map_one' := map_one (truncMk a d N)
  map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact map_mul (truncMk a d N) x y
  map_zero' := map_zero (truncMk a d N)
  map_add' := by rintro ⟨x⟩ ⟨y⟩; exact map_add (truncMk a d N) x y
  commutes' c := (truncMk a d N).commutes c

@[simp]
theorem truncProj_mk (u : PowerSeries (Free I k)) :
    truncProj a d N (mk a d u) = truncMk a d N u := rfl

section Lift

variable {Q : Type*} [Ring Q] [Algebra k Q] [Algebra (TruncScalar k N) Q]
  [IsScalarTower k (TruncScalar k N) Q]

/-- An action of the symbols killing the relators gives a map out of the truncation. -/
def truncLift (f : Free I k →ₐ[k] Q) (h : ∀ r, Rel d a r → truncEval (N := N) f r = 0) :
    Truncation a d N →ₐ[TruncScalar k N] Q where
  toFun := Quotient.lift (truncEval (N := N) f) fun x y hxy ↦ by
    rw [← sub_eq_zero, ← map_sub, ← TwoSidedIdeal.mem_ker]
    refine TwoSidedIdeal.span_le.2 ?_ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
    rintro z (hz | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    exacts [h z hz, truncEval_X_pow f]
  map_one' := map_one (truncEval f)
  map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact map_mul (truncEval f) x y
  map_zero' := map_zero (truncEval f)
  map_add' := by rintro ⟨x⟩ ⟨y⟩; exact map_add (truncEval f) x y
  commutes' r := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact truncEval_scalarSeries f s

@[simp]
theorem truncLift_truncMk (f : Free I k →ₐ[k] Q)
    (h : ∀ r, Rel d a r → truncEval (N := N) f r = 0) (u : PowerSeries (Free I k)) :
    truncLift f h (truncMk a d N u) = truncEval (N := N) f u := rfl

end Lift

/-- The symbols generate the truncation over the truncated scalars. -/
theorem adjoin_truncSym (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) :
    Algebra.adjoin (TruncScalar k N)
      (Set.range fun x : I ⊕ I ⊕ I ↦ truncSym a d N (FreeAlgebra.ι k x)) = ⊤ := by
  set T := Algebra.adjoin (TruncScalar k N)
    (Set.range fun x : I ⊕ I ⊕ I ↦ truncSym a d N (FreeAlgebra.ι k x))
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨u, rfl⟩ := truncMk_surjective x
  rw [truncMk_eq_truncEval]
  change ∑ i ∈ Finset.range N,
    algebraMap (TruncScalar k N) (Truncation a d N) (truncParam k N) ^ i *
      truncSym a d N (coeff i u) ∈ T
  refine T.sum_mem fun i _ ↦ T.mul_mem (T.pow_mem (T.algebraMap_mem _) i) ?_
  induction coeff i u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k (TruncScalar k N)]
    exact T.algebraMap_mem _
  | grade1 x => exact Algebra.subset_adjoin ⟨x, rfl⟩
  | mul x y hx hy => rw [map_mul]; exact T.mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact T.add_mem hx hy

/-- Maps out of the truncation agree if they agree on the symbols. -/
theorem truncation_algHom_ext {Q : Type*} [Semiring Q] [Algebra (TruncScalar k N) Q]
    {φ φ' : Truncation a d N →ₐ[TruncScalar k N] Q}
    (hH : ∀ i, φ (truncSym a d N (freeH i)) = φ' (truncSym a d N (freeH i)))
    (hE : ∀ i, φ (truncSym a d N (freeE i)) = φ' (truncSym a d N (freeE i)))
    (hF : ∀ i, φ (truncSym a d N (freeF i)) = φ' (truncSym a d N (freeF i))) : φ = φ' :=
  AlgHom.ext_of_adjoin_eq_top (adjoin_truncSym a d N) (by
    rintro _ ⟨i | i | i, rfl⟩
    exacts [hH i, hE i, hF i])


/-- The counit of the truncation. -/
def truncCounit (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) :
    Truncation a d N →ₐ[TruncScalar k N] TruncScalar k N :=
  truncLift ((Algebra.ofId k (TruncScalar k N)).comp (counit I k)) fun r hr ↦ by
    rw [← truncEval_mapAlgHom]
    convert map_zero (truncEval (N := N) (Algebra.ofId k (TruncScalar k N))) using 2
    have hkRatio : ∀ i, mapAlgHom (counit I k) (kRatio d i (freeH i)) = 0 := fun i ↦ by
      have hneg : counit I k (half d i • -freeH i) = 0 := by simp [counit, freeH]
      have hpos : counit I k (half d i • freeH i) = 0 := by simp [counit, freeH]
      rw [kRatio, map_mul, mul_eq_zero_of_right]
      ext n
      simp only [mapAlgHom_apply, coeff_map, divX, kSeries, expSeries, coeff_mk, map_sub,
        map_smul, map_pow, RingHom.coe_coe, hneg, hpos, sub_self, map_zero]
    cases hr with
    | H_H i j => simp [counit, freeH, mapAlgHom_apply]
    | H_E i j => simp [counit, freeH, freeE, mapAlgHom_apply]
    | H_F i j => simp [counit, freeH, freeF, mapAlgHom_apply]
    | E_F i j =>
      split_ifs
      · rw [map_sub, hkRatio]
        simp [counit, freeE, freeF, mapAlgHom_apply]
      · simp [counit, freeE, freeF, mapAlgHom_apply]
    | serre_E i j _ =>
      rw [serre, map_sum]
      exact Finset.sum_eq_zero fun s _ ↦ by simp [counit, freeE, mapAlgHom_apply]
    | serre_F i j _ =>
      rw [serre, map_sum]
      exact Finset.sum_eq_zero fun s _ ↦ by simp [counit, freeF, mapAlgHom_apply]

@[simp]
theorem truncCounit_truncSym (x : Free I k) :
    truncCounit a d N (truncSym a d N x) =
      algebraMap k (TruncScalar k N) (counit I k x) :=
  truncEval_C _ x

section Square

/-- The symbols in the two legs of the square of the truncation. -/
def truncSquareSym (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) :
    (⨂[k] _ : Fin 2, Free I k) →ₐ[k]
      Truncation a d N ⊗[TruncScalar k N] Truncation a d N :=
  tensorPowerLift
    ![(Algebra.TensorProduct.includeLeft (S := k)).comp (truncSym a d N),
      ((Algebra.TensorProduct.includeRight (R := TruncScalar k N)).restrictScalars k).comp
        (truncSym a d N)]
    fun i j hij x y ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Commute, SemiconjBy]

/-- A series over the square of the symbols in the square of the truncation. -/
def truncSquare (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) : PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₐ[k]
    Truncation a d N ⊗[TruncScalar k N] Truncation a d N :=
  truncEval (N := N) (truncSquareSym a d N)

theorem truncSquare_legSeries_zero (u : PowerSeries (Free I k)) :
    truncSquare a d N (legSeries 0 u) = truncMk a d N u ⊗ₜ 1 := by
  rw [truncSquare, legSeries, truncEval_mapAlgHom, truncMk_eq_truncEval]
  refine Eq.trans ?_ (map_truncEval (Algebra.TensorProduct.includeLeft
    (R := TruncScalar k N) (S := TruncScalar k N) (B := Truncation a d N)) (truncSym a d N) u).symm
  congr 2
  refine AlgHom.ext fun x ↦ ?_
  rw [AlgHom.comp_apply, truncSquareSym, tensorPowerLift_single]
  rfl

theorem truncSquare_legSeries_one (u : PowerSeries (Free I k)) :
    truncSquare a d N (legSeries 1 u) = 1 ⊗ₜ truncMk a d N u := by
  rw [truncSquare, legSeries, truncEval_mapAlgHom, truncMk_eq_truncEval]
  refine Eq.trans ?_ (map_truncEval (Algebra.TensorProduct.includeRight
    (R := TruncScalar k N) (A := Truncation a d N)) (truncSym a d N) u).symm
  congr 2
  refine AlgHom.ext fun x ↦ ?_
  rw [AlgHom.comp_apply, truncSquareSym, tensorPowerLift_single]
  rfl

theorem truncSquare_legs (u v : PowerSeries (Free I k)) :
    truncSquare a d N (legSeries 0 u * legSeries 1 v) =
      truncMk a d N u ⊗ₜ truncMk a d N v := by
  rw [map_mul, truncSquare_legSeries_zero, truncSquare_legSeries_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The square map kills the relations. -/
theorem truncSquare_eq_zero {x : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hx : x ∈ relationIdeal d a 2) : truncSquare a d N x = 0 := by
  refine truncEval_eq_zero_of_mem_closedSpan _ ?_ hx
  rintro _ ⟨i, r, hr, rfl⟩
  change truncSquare a d N (legSeries i r) = 0
  match i with
  | 0 => rw [truncSquare_legSeries_zero, truncMk_rel hr, TensorProduct.zero_tmul]
  | 1 => rw [truncSquare_legSeries_one, truncMk_rel hr, TensorProduct.tmul_zero]

end Square

end Canon.FormalQuantumGroup

end
