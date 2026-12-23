/-
Tests for `Canon.Published2.DiscriminantForm`: linking forms, discriminant forms, Gauss sums.
-/
import Canon.Published2.DiscriminantForm
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Published2.DiscriminantForm

namespace Sanity

open Matrix

/-! ### Exponentials -/

/-- The number `exp (2πi x)` of the class of a rational number `x`. -/
theorem exp_coe (x : ℚ) :
    exp (x : AddCircle (1 : ℚ)) = Complex.exp (2 * Real.pi * Complex.I * x) := by
  have h : exp (x : AddCircle (1 : ℚ)) =
      AddCircle.toCircle (T := 1) (((x : ℝ) : AddCircle (1 : ℝ))) := rfl
  rw [h, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The exponential turns sums into products. -/
theorem exp_add (x y : AddCircle (1 : ℚ)) : exp (x + y) = exp x * exp y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h := exp_coe (x + y)
  rw [Rat.cast_add, mul_add, Complex.exp_add, ← exp_coe, ← exp_coe] at h
  exact h

/-- The Gauss sum of a quadratic function on a finite group is the sum of the exponentials of its
values. -/
theorem gaussBrown_eq {G : Type*} [AddCommGroup G] [Finite G]
    (q : QuadraticFunction G (AddCircle (1 : ℚ))) : q.gaussBrown = ∑ᶠ x, exp (q x) := rfl

/-- The exponentials of opposite classes are complex conjugates. -/
theorem conj_exp (x : AddCircle (1 : ℚ)) : starRingEnd ℂ (exp x) = exp (-x) := by
  rw [exp, exp, map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

/-- The sum of the exponentials of a quadratic function on a finite group that is not degenerate has
the square root of the order of the group as its absolute value. -/
theorem sq_norm_sum_exp {G : Type*} [AddCommGroup G] [Fintype G]
    (Q : QuadraticFunction G (AddCircle (1 : ℚ)))
    (hQ : ∀ z, (∀ x, QuadraticMap.polar Q z x = 0) → z = 0) :
    ‖∑ x, exp (-Q x)‖ ^ 2 = Fintype.card G := by
  classical
  have hadd (z x y : G) :
      QuadraticMap.polar Q z (x + y) = QuadraticMap.polar Q z x + QuadraticMap.polar Q z y := by
    rw [QuadraticMap.polar_comm Q z, QuadraticMap.polar_comm Q z, QuadraticMap.polar_comm Q z]
    exact Q.polar_add_left x y z
  have h0 (z : G) : QuadraticMap.polar Q z 0 = 0 := by simpa using hadd z 0 0
  have hQ0 : Q 0 = 0 := by simpa [QuadraticMap.polar] using h0 0
  have he0 : exp 0 = 1 := by simpa using exp_coe 0
  have he {x : AddCircle (1 : ℚ)} (hx : exp x = 1) : x = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ((exp_coe x).symm.trans hx)
    refine (AddCircle.coe_eq_zero_iff 1).2 ⟨n, ?_⟩
    have h1 : (x : ℂ) = n := mul_left_cancel₀ Complex.two_pi_I_ne_zero (hn.trans (mul_comm _ _))
    rw [zsmul_one]
    exact_mod_cast h1.symm
  have hsum (z : G) :
      ∑ x, exp (QuadraticMap.polar Q z x) = if z = 0 then (Fintype.card G : ℂ) else 0 := by
    let ψ : AddChar G ℂ :=
      { toFun := fun x => exp (QuadraticMap.polar Q z x)
        map_zero_eq_one' := by rw [h0, he0]
        map_add_eq_mul' := fun x y => by rw [hadd, exp_add] }
    have h1 : ψ = 0 ↔ z = 0 := by
      refine ⟨fun h => hQ z fun x => he (DFunLike.congr_fun h x), ?_⟩
      rintro rfl
      refine DFunLike.ext _ _ fun x => ?_
      change exp (QuadraticMap.polar Q 0 x) = 1
      rw [QuadraticMap.polar_comm, h0, he0]
    rw [← if_congr h1 rfl rfl]
    exact ψ.sum_eq_ite
  have hS : (∑ x, exp (-Q x)) * starRingEnd ℂ (∑ x, exp (-Q x)) = Fintype.card G := by
    calc (∑ x, exp (-Q x)) * starRingEnd ℂ (∑ x, exp (-Q x))
        = ∑ x, ∑ z, exp (Q z) * exp (QuadraticMap.polar Q z x) := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight x)]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [conj_exp, neg_neg, ← exp_add, ← exp_add, QuadraticMap.polar]
          congr 1
          change -Q x + Q (z + x) = _
          abel
      _ = Fintype.card G := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hsum]
          simp [hQ0, he0]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hS
  exact_mod_cast hS

/-! ### The linking form of a matrix -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) (hM : M.IsSymm)
  (hdet : M.det ≠ 0)

include hdet in
/-- The order of the group on which the linking form is defined is the absolute value of the
determinant. -/
theorem card_discriminantGroup :
    Nat.card ((n → ℤ) ⧸ LinearMap.range M.mulVecLin) = M.det.natAbs := by
  have hinj : Function.Injective M.mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun v hv => eq_zero_of_mulVec_eq_zero hdet hv
  rw [← Submodule.natAbs_det_equiv (LinearMap.range M.mulVecLin)
    (LinearEquiv.ofInjective M.mulVecLin hinj), ← LinearMap.det_toLin' M]
  rfl

/-- The linking form on the classes of two integral vectors, written out. -/
theorem linkingForm_mk (a b : n → ℤ) :
    linkingForm M hM hdet (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      ((∑ i, ∑ j, a i * (M.map (Int.cast : ℤ → ℚ))⁻¹ i j * b j : ℚ) : AddCircle (1 : ℚ)) := by
  refine congrArg (fun x : ℚ => (x : AddCircle (1 : ℚ))) ?_
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc, Function.comp_apply]

/-- The linking form is symmetric. -/
theorem linkingForm_comm (a b : (n → ℤ) ⧸ LinearMap.range M.mulVecLin) :
    linkingForm M hM hdet a b = linkingForm M hM hdet b a := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact inverseForm_comm hM a b

/-- The linking form is not degenerate: only `0` pairs with every element to `0`. -/
theorem linkingForm_injective : Function.Injective (linkingForm M hM hdet) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hu : IsUnit (M.map (Int.cast : ℤ → ℚ)).det := by
    rw [show (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) from
      (RingHom.map_det (Int.castRingHom ℚ) M).symm, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.2 hdet
  have h : ∀ j, ∃ c : ℤ, (c : ℚ) = ((Int.cast ∘ a) ᵥ* (M.map (Int.cast : ℤ → ℚ))⁻¹) j := by
    intro j
    have h := LinearMap.congr_fun ha (Submodule.Quotient.mk (Pi.single j 1))
    have h' : inverseForm M a (Pi.single j 1) = 0 := h
    rw [inverseForm_apply, AddCircle.coe_eq_zero_iff] at h'
    obtain ⟨c, hc⟩ := h'
    refine ⟨c, ?_⟩
    rw [zsmul_one] at hc
    have h1 : (Int.cast ∘ (Pi.single j 1 : n → ℤ) : n → ℚ) = Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    rw [hc, dotProduct_mulVec, h1, dotProduct_single_one]
  choose c hc using h
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨c, ?_⟩
  have h2 : (Int.cast ∘ (M *ᵥ c) : n → ℚ) = Int.cast ∘ a := by
    rw [show (Int.cast ∘ (M *ᵥ c) : n → ℚ) = M.map (Int.cast : ℤ → ℚ) *ᵥ (Int.cast ∘ c) from
      funext (RingHom.map_mulVec (Int.castRingHom ℚ) M c), show (Int.cast ∘ c : n → ℚ) = _ from
      funext hc, ← vecMul_transpose, ← transpose_map, hM.eq, vecMul_vecMul,
      nonsing_inv_mul _ hu, vecMul_one]
  exact funext fun i => Int.cast_injective (α := ℚ) (congrFun h2 i)

/-- The linking form of the matrix `(p)`, the linking matrix of a circle with framing `p`: the form
`(a, b) ↦ a b / p` on the integers modulo `p`. -/
theorem linkingForm_lens (p : ℤ) (hM : !![p].IsSymm) (hdet : !![p].det ≠ 0) (a b : ℤ) :
    linkingForm !![p] hM hdet (Submodule.Quotient.mk ![a]) (Submodule.Quotient.mk ![b]) =
      ((a * b / p : ℚ) : AddCircle (1 : ℚ)) := by
  refine congrArg (fun x : ℚ => (x : AddCircle (1 : ℚ))) ?_
  have hp : (p : ℚ) ≠ 0 := by
    simpa using hdet
  have h : (!![p].map (Int.cast : ℤ → ℚ))⁻¹ = !![(p : ℚ)⁻¹] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [mul_apply, mul_inv_cancel₀ hp]
  rw [h]
  simp [dotProduct, mulVec, div_eq_mul_inv]
  ring

/-- The exponential of the linking form, written out: the number `exp (2πi yᵀ M⁻¹ y)`. -/
theorem linkingWeight_mk (y : n → ℤ) :
    linkingWeight M hM hdet (Submodule.Quotient.mk y) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((Int.cast ∘ y) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (Int.cast ∘ y) : ℚ)) :=
  exp_coe _

/-- The exponential of the linking form takes equal values on opposite elements, and its polar form
is the square of the exponentiated linking form: it is a quadratic form with values in the group
of non-zero complex numbers. -/
theorem linkingWeight_neg_add :
    (∀ x, linkingWeight M hM hdet (-x) = linkingWeight M hM hdet x) ∧
      ∀ x y, linkingWeight M hM hdet (x + y) = linkingWeight M hM hdet x *
        linkingWeight M hM hdet y * exp (2 • linkingForm M hM hdet x y) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [linkingWeight, LinearMap.map_neg₂, map_neg, neg_neg, linkingWeight]
  · rw [linkingWeight, linkingWeight, linkingWeight, ← exp_add, ← exp_add, LinearMap.map_add₂,
      map_add, map_add, linkingForm_comm M hM hdet y x, two_nsmul]
    congr 1
    abel

/-- For the matrix `(3)` the exponential of the linking form is a primitive third root of unity at
the class of `1`. -/
theorem linkingWeight_three (hM : !![(3 : ℤ)].IsSymm) (hdet : !![(3 : ℤ)].det ≠ 0) :
    linkingWeight !![3] hM hdet (Submodule.Quotient.mk ![1]) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [linkingWeight, linkingForm_lens, exp_coe]
  congr 1
  push_cast
  ring

end Matrix

/-! ### The discriminant form of a lattice -/

section Lattice

variable {V : Type*} [AddCommGroup V] (q : QuadraticFunction V ℚ) (L : AddSubgroup V)
  (hL : ∀ x ∈ L, ∃ m : ℤ, q x = m)

include hL in
/-- A lattice on which the quadratic function is integral lies in its dual lattice. -/
theorem le_dualLattice : L ≤ dualLattice q L := fun x hx y hy => by
  obtain ⟨a, ha⟩ := hL x hx
  obtain ⟨b, hb⟩ := hL y hy
  obtain ⟨c, hc⟩ := hL _ (add_mem hx hy)
  exact ⟨c - a - b, by rw [QuadraticMap.polar, ha, hb, hc]; push_cast; ring⟩

/-- The discriminant form on the class of a vector of the dual lattice. -/
theorem discriminantForm_mk (x : dualLattice q L) :
    discriminantForm q L hL (QuotientAddGroup.mk x) = ((q x : ℚ) : AddCircle (1 : ℚ)) := rfl

/-- The form `B (x, y) = q (x + y) - q x - q y` of a quadratic function on a rational vector space,
as a bilinear form. -/
def polarForm [Module ℚ V] (q : QuadraticFunction V ℚ) : LinearMap.BilinForm ℚ V :=
  (AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (QuadraticMap.polar q x) fun y y' => by
    rw [QuadraticMap.polar_comm q x, polar_add_left, QuadraticMap.polar_comm q x,
      QuadraticMap.polar_comm q x]).toRatLinearMap) fun x x' =>
    LinearMap.ext (polar_add_left q x x')).toRatLinearMap

/-- The dual lattice is the dual submodule of Mathlib for the bilinear form of the quadratic
function. -/
theorem coe_dualLattice [Module ℚ V] :
    (dualLattice q L : Set V) =
      LinearMap.BilinForm.dualSubmodule (polarForm q) (AddSubgroup.toIntSubmodule L) := by
  ext x
  refine forall₂_congr fun y _ => ?_
  rw [Submodule.mem_one]
  exact exists_congr fun m => ⟨Eq.symm, Eq.symm⟩

/-- The discriminant form of a lattice in a rational vector space is not degenerate if the
quadratic function is not. -/
theorem discriminantForm_nondegenerate [Module ℚ V]
    [hLat : (AddSubgroup.toIntSubmodule L).IsLattice ℚ]
    (hq : ∀ x, (∀ y, QuadraticMap.polar q x y = 0) → x = 0)
    (x : dualLattice q L ⧸ L.addSubgroupOf (dualLattice q L))
    (hx : ∀ y, QuadraticMap.polar (discriminantForm q L hL) x y = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  let b := (Module.Free.chooseBasis ℤ (AddSubgroup.toIntSubmodule L)).extendOfIsLattice ℚ
  have hb : Submodule.span ℤ (Set.range b) = AddSubgroup.toIntSubmodule L := by
    have h : Set.range b = (AddSubgroup.toIntSubmodule L).subtype ''
        Set.range (Module.Free.chooseBasis ℤ (AddSubgroup.toIntSubmodule L)) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun i => Module.Basis.extendOfIsLattice_apply ℚ _ i)
    rw [h, Submodule.span_image, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hB : (polarForm q).Nondegenerate :=
    ⟨hq, fun y hy => hq y fun x => (QuadraticMap.polar_comm q y x).trans (hy x)⟩
  have hS : (polarForm q).IsSymm := ⟨fun x y => QuadraticMap.polar_comm q x y⟩
  have h := (polarForm q).dualSubmodule_dualSubmodule_of_basis (R := ℤ) hB hS b
  rw [hb] at h
  refine (QuotientAddGroup.eq_zero_iff x).2 ?_
  change x.1 ∈ AddSubgroup.toIntSubmodule L
  rw [← h]
  intro y hy
  have hy' : y ∈ dualLattice q L := by
    rw [← SetLike.mem_coe, coe_dualLattice]
    exact hy
  have h0 : ((QuadraticMap.polar q x.1 y : ℚ) : AddCircle (1 : ℚ)) = 0 :=
    hx (QuotientAddGroup.mk ⟨y, hy'⟩)
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  exact Submodule.mem_one.2
    ⟨m, ((eq_intCast (algebraMap ℤ ℚ) m).trans (zsmul_one m).symm).trans hm⟩

/-- The Gauss sum is obtained from the sum of the exponentials of the discriminant form. -/
theorem gaussSum_eq [Fintype (dualLattice q L ⧸ L.addSubgroupOf (dualLattice q L))] :
    gaussSum q L hL = starRingEnd ℂ (discriminantForm q L hL).gaussBrown /
      √(Fintype.card (dualLattice q L ⧸ L.addSubgroupOf (dualLattice q L))) := by
  simp only [gaussSum, gaussBrown_eq, finsum_eq_sum_of_fintype, map_sum, conj_exp]

/-- The Gauss sum of the discriminant form of a lattice in a rational vector space has absolute
value one, if the quadratic function is not degenerate. -/
theorem norm_gaussSum [Module ℚ V] [(AddSubgroup.toIntSubmodule L).IsLattice ℚ]
    (hq : ∀ x, (∀ y, QuadraticMap.polar q x y = 0) → x = 0)
    [Fintype (dualLattice q L ⧸ L.addSubgroupOf (dualLattice q L))] : ‖gaussSum q L hL‖ = 1 := by
  have h := sq_norm_sum_exp (discriminantForm q L hL) (discriminantForm_nondegenerate q L hL hq)
  have hn : (0 : ℝ) < Fintype.card (dualLattice q L ⧸ L.addSubgroupOf (dualLattice q L)) :=
    Nat.cast_pos.2 Fintype.card_pos
  rw [gaussSum, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_eq_one_iff_eq (Real.sqrt_pos.2 hn).ne', ← h, Real.sqrt_sq (norm_nonneg _)]

end Lattice


section Coordinates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The lattice `ℤⁿ` of the integral vectors in `ℚⁿ`. -/
def integralVectors (n : Type*) : AddSubgroup (n → ℚ) :=
  ((Int.castAddHom ℚ).compLeft n).range

/-- In the coordinates of a basis of the lattice the discriminant group is the cokernel of the
matrix `K` of the bilinear form.  For `q x = xᵀ K x / 2` the discriminant form is
`y ↦ yᵀ K⁻¹ y / 2` on the cokernel. -/
theorem exists_equiv_cokernel (K : Matrix n n ℤ) (hK : K.IsSymm) (hdet : K.det ≠ 0)
    (q : QuadraticFunction (n → ℚ) ℚ)
    (hq : ∀ x, q x = (x ⬝ᵥ K.map (Int.cast : ℤ → ℚ) *ᵥ x) / 2)
    (hL : ∀ x ∈ integralVectors n, ∃ m : ℤ, q x = m) :
    ∃ e : ((n → ℤ) ⧸ LinearMap.range K.mulVecLin) ≃+
        (dualLattice q (integralVectors n) ⧸
          (integralVectors n).addSubgroupOf (dualLattice q (integralVectors n))),
      (∀ y : n → ℤ, discriminantForm q _ hL (e (Submodule.Quotient.mk y)) =
        (((Int.cast ∘ y) ⬝ᵥ (K.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (Int.cast ∘ y) / 2 : ℚ) :
          AddCircle (1 : ℚ))) ∧
      ∀ a b, QuadraticMap.polar (discriminantForm q _ hL) (e a) (e b) =
        linkingForm K hK hdet a b := by
  set A : Matrix n n ℚ := K.map (Int.cast : ℤ → ℚ) with hA
  have hu : IsUnit A.det := by
    rw [show A.det = (K.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) K).symm,
      isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.2 hdet
  have hAs : Aᵀ = A := by rw [hA, ← transpose_map, hK.eq]
  have hcast : ∀ c : n → ℤ, (Int.cast ∘ (K *ᵥ c) : n → ℚ) = A *ᵥ (Int.cast ∘ c) := fun c =>
    funext (RingHom.map_mulVec (Int.castRingHom ℚ) K c)
  have hB : ∀ x y, QuadraticMap.polar q x y = (A *ᵥ x) ⬝ᵥ y := fun x y => by
    have h : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hAs]
    rw [QuadraticMap.polar, hq, hq, hq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (A *ᵥ x), h]
    ring
  have hinv : ∀ y : n → ℚ, A *ᵥ (A⁻¹ *ᵥ y) = y := fun y => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hmem : ∀ y : n → ℤ, A⁻¹ *ᵥ (Int.cast ∘ y) ∈ dualLattice q (integralVectors n) := by
    rintro y _ ⟨m, rfl⟩
    refine ⟨y ⬝ᵥ m, ?_⟩
    rw [hB, hinv]
    exact (RingHom.map_dotProduct (Int.castRingHom ℚ) y m).symm
  let φ : (n → ℤ) →+ dualLattice q (integralVectors n) :=
    AddMonoidHom.mk' (fun y => ⟨A⁻¹ *ᵥ (Int.cast ∘ y), hmem y⟩) fun y y' => Subtype.ext <|
      (congrArg (A⁻¹ *ᵥ ·) (funext fun i => Int.cast_add (y i) (y' i))).trans (mulVec_add _ _ _)
  let f := ((QuotientAddGroup.mk' ((integralVectors n).addSubgroupOf
    (dualLattice q (integralVectors n)))).comp φ).toIntLinearMap
  have hker : LinearMap.range K.mulVecLin = LinearMap.ker f := by
    ext y
    have h0 : y ∈ LinearMap.ker f ↔ A⁻¹ *ᵥ (Int.cast ∘ y) ∈ integralVectors n :=
      QuotientAddGroup.eq_zero_iff (φ y)
    rw [h0]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      change (Int.cast ∘ c : n → ℚ) = A⁻¹ *ᵥ (Int.cast ∘ (K *ᵥ c))
      rw [hcast, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    · rintro ⟨c, hc⟩
      refine ⟨c, funext fun i => Int.cast_injective (α := ℚ) ?_⟩
      have h := hcast c
      rw [show (Int.cast ∘ c : n → ℚ) = _ from hc, hinv] at h
      exact congrFun h i
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h : ∀ i, ∃ m : ℤ, (A *ᵥ x.1) i = m := fun i => by
      obtain ⟨m, hm⟩ := x.2 (Pi.single i 1) ⟨Pi.single i 1, by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]⟩
      rw [hB, dotProduct_single_one] at hm
      exact ⟨m, hm⟩
    choose y hy using h
    refine ⟨y, congrArg QuotientAddGroup.mk (Subtype.ext ?_)⟩
    change A⁻¹ *ᵥ (Int.cast ∘ y) = x.1
    rw [show (Int.cast ∘ y : n → ℚ) = A *ᵥ x.1 from funext fun i => (hy i).symm, mulVec_mulVec,
      nonsing_inv_mul _ hu, one_mulVec]
  refine ⟨((Submodule.quotEquivOfEq _ _ hker).trans
    (f.quotKerEquivOfSurjective hsurj)).toAddEquiv, fun y => ?_, fun a b => ?_⟩
  · refine congrArg (fun x : ℚ => (x : AddCircle (1 : ℚ)))
      ((hq (A⁻¹ *ᵥ (Int.cast ∘ y))).trans ?_)
    rw [hinv, dotProduct_comm]
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine congrArg (fun x : ℚ => (x : AddCircle (1 : ℚ)))
      ((hB (A⁻¹ *ᵥ (Int.cast ∘ a)) (A⁻¹ *ᵥ (Int.cast ∘ b))).trans ?_)
    rw [hinv]

end Coordinates

/-! ### Examples -/

/-- For `q x = x ^ 2` and the lattice `ℤ` in `ℚ` the dual lattice consists of the halves of the
integers. -/
theorem mem_dualLattice_sq (q : QuadraticFunction ℚ ℚ) (hq : ∀ x, q x = x ^ 2) (x : ℚ) :
    x ∈ dualLattice q (Int.castAddHom ℚ).range ↔ ∃ m : ℤ, 2 * x = m := by
  have h : ∀ y, QuadraticMap.polar q x y = 2 * x * y := fun y => by
    rw [QuadraticMap.polar, hq, hq, hq]
    ring
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := hx 1 ⟨1, by simp⟩
    exact ⟨m, by rw [← hm, h, mul_one]⟩
  · rintro ⟨m, hm⟩ _ ⟨k, rfl⟩
    exact ⟨m * k, by rw [h, hm]; simp⟩

/-- The discriminant form of the lattice `ℤ` with `q x = x ^ 2` takes the value `1 / 4` at the class
of `1 / 2`. -/
theorem discriminantForm_half (q : QuadraticFunction ℚ ℚ) (hq : ∀ x, q x = x ^ 2)
    (hL : ∀ x ∈ (Int.castAddHom ℚ).range, ∃ m : ℤ, q x = m)
    (h : (1 / 2 : ℚ) ∈ dualLattice q (Int.castAddHom ℚ).range) :
    discriminantForm q _ hL (QuotientAddGroup.mk ⟨1 / 2, h⟩) =
      ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [discriminantForm_mk, hq]
  norm_num

/-- For the lattice `ℤ` with `q x = x ^ 2` the group `L* / L` has two elements, and the Gauss sum is
`(1 - i) / √2`, the number `exp (-πi / 4)`. -/
theorem gaussSum_sq (q : QuadraticFunction ℚ ℚ) (hq : ∀ x, q x = x ^ 2)
    (hL : ∀ x ∈ (Int.castAddHom ℚ).range, ∃ m : ℤ, q x = m) :
    ∃ _ : Fintype (dualLattice q (Int.castAddHom ℚ).range ⧸
        (Int.castAddHom ℚ).range.addSubgroupOf (dualLattice q (Int.castAddHom ℚ).range)),
      gaussSum q _ hL = Complex.exp (-(Real.pi / 4) * Complex.I) := by
  classical
  have h : (1 / 2 : ℚ) ∈ dualLattice q (Int.castAddHom ℚ).range :=
    (mem_dualLattice_sq q hq _).2 ⟨1, by norm_num⟩
  set G := dualLattice q (Int.castAddHom ℚ).range ⧸
    (Int.castAddHom ℚ).range.addSubgroupOf (dualLattice q (Int.castAddHom ℚ).range)
  let c : G := QuotientAddGroup.mk ⟨1 / 2, h⟩
  have h0 (x : dualLattice q (Int.castAddHom ℚ).range) :
      (QuotientAddGroup.mk x : G) = 0 ↔ ∃ m : ℤ, m = (x : ℚ) := QuotientAddGroup.eq_zero_iff x
  have hc : (0 : G) ≠ c := fun h1 => by
    obtain ⟨m, hm⟩ := (h0 _).1 h1.symm
    have h2 : 2 * m = 1 := by exact_mod_cast (by rw [hm]; norm_num : (2 : ℚ) * m = 1)
    omega
  have hG (x : G) : x ∈ ({0, c} : Finset G) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨m, hm⟩ := (mem_dualLattice_sq q hq _).1 x.2
    rw [Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
    · refine Or.inl ((h0 x).2 ⟨k, ?_⟩)
      push_cast at hm
      linarith
    · have h1 := (h0 (x - ⟨1 / 2, h⟩)).2 ⟨k, by
        push_cast at hm ⊢
        linarith⟩
      exact Or.inr (sub_eq_zero.1 h1)
  let _ : Fintype G := ⟨{0, c}, hG⟩
  refine ⟨inferInstance, ?_⟩
  have hu : (Finset.univ : Finset G) = {0, c} := rfl
  have he (x : dualLattice q (Int.castAddHom ℚ).range) :
      exp (-discriminantForm q _ hL (QuotientAddGroup.mk x)) =
        Complex.exp (-(2 * Real.pi * x.1 ^ 2) * Complex.I) := by
    rw [discriminantForm_mk, ← AddCircle.coe_neg, exp_coe, hq]
    push_cast
    ring_nf
  have h1 : exp (-discriminantForm q _ hL 0) = 1 := (he 0).trans (by simp)
  have h2 : exp (-discriminantForm q _ hL c) = -Complex.I := by
    have h3 : (-(2 * Real.pi * ((1 / 2 : ℚ) : ℂ) ^ 2) * Complex.I : ℂ) =
        -(Real.pi / 2 * Complex.I) := by
      push_cast
      ring
    rw [he, h3, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have h3 : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  have h4 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt two_pos.le
  have h5 : (√2 : ℂ) ≠ 0 := fun h => by simp [h] at h4
  rw [gaussSum, Fintype.card, hu, Finset.sum_pair hc, Finset.card_pair hc, h1, h2,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, h3, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, Nat.cast_ofNat,
    div_eq_iff h5]
  push_cast
  linear_combination (Complex.I - 1) / 2 * h4

/-- The discriminant form need not be even: for `q x = (3 x ^ 2 + x) / 2`, which is integral on
`ℤ`, it takes the values `1 / 3` and `0` at the classes of `1 / 3` and `-1 / 3`. -/
theorem discriminantForm_third (q : QuadraticFunction ℚ ℚ) (hq : ∀ x, q x = (3 * x ^ 2 + x) / 2)
    (hL : ∀ x ∈ (Int.castAddHom ℚ).range, ∃ m : ℤ, q x = m)
    (h : (1 / 3 : ℚ) ∈ dualLattice q (Int.castAddHom ℚ).range) :
    discriminantForm q _ hL (QuotientAddGroup.mk ⟨1 / 3, h⟩) =
        ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) ∧
      discriminantForm q _ hL (-QuotientAddGroup.mk ⟨1 / 3, h⟩) = 0 := by
  constructor
  · rw [discriminantForm_mk, hq]
    norm_num
  · have h0 := discriminantForm_mk q _ hL (-⟨1 / 3, h⟩)
    rw [hq] at h0
    refine h0.trans ?_
    norm_num

end Sanity

end Published2.DiscriminantForm
