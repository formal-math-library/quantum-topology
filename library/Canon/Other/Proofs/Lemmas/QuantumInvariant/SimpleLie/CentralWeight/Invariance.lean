import Canon.Other.Proofs.Lemmas.Algebra.Adic.Product
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.HighestVector.SimpleString
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Extension
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.Scalar

/-!
# Invariance of the Cartan part of a central element under the shifted Weyl group

The scalar of a central element on a highest weight module is read on the image of the highest
weight vector under `F i ^ p`, in a word of the longest element that begins with `i`. This is an
identity of polynomials in the weight, and at `l i = p - 1` it says that the Cartan part has the
same value at `l` and at `s_i • l`.

## Main statements

* `Canon.FormalQuantumGroup.cartanEval_dotReflection`: the invariance.
-/

noncomputable section

open Finsupp PowerSeries

namespace Canon.FormalQuantumGroup

/-- A family supported on the image of an injective map has the sum of its restriction, with the
converse. -/
theorem hasAdicSum_of_comp_of_injective {R M ι κ : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {t : R} {f : ι → M} {x : M} {e : κ → ι} (he : Function.Injective e)
    (h0 : ∀ i, i ∉ Set.range e → f i = 0) (hf : HasAdicSum t (f ∘ e) x) : HasAdicSum t f x :=
  fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := hf N
  refine ⟨s.image e, fun s' h' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs (s'.preimage e he.injOn) fun j hj ↦
    Finset.mem_preimage.2 (h' (Finset.mem_image_of_mem e hj))
  refine ⟨y, ?_⟩
  rw [← hy, ← Finset.sum_preimage e s' he.injOn f fun i _ hi ↦ h0 i hi]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {c₀ : k} {d : I → kˣ} {i : I} {w : List I}

/-- The coefficients of index `(m, κ, m)` as those of index `(0, κ, 0)`. -/
def diagonalCoefficients (c : PBWIndex w → PowerSeries k) (m : Fin w.length → ℕ) :
    PBWIndex w → PowerSeries k :=
  fun J ↦ if J.1 = 0 ∧ J.2.2 = 0 then c (m, J.2.1, m) else 0

omit [Fintype I] [DecidableEq I] [CharZero k] [Algebra ℚ k] in
/-- They tend to zero. -/
theorem isAdicNull_diagonalCoefficients {c : PBWIndex w → PowerSeries k}
    (hc : IsAdicNull (X : PowerSeries k) c) (m : Fin w.length → ℕ) :
    IsAdicNull (X : PowerSeries k) (diagonalCoefficients c m) := fun N ↦ by
  refine Set.Finite.subset ((hc N).image fun J : PBWIndex w ↦ ((0, J.2.1, 0) : PBWIndex w))
    fun J hJ ↦ ?_
  by_cases h : J.1 = 0 ∧ J.2.2 = 0
  · refine ⟨(m, J.2.1, m), fun ⟨y, hy⟩ ↦ hJ ⟨y, ?_⟩, Prod.ext h.1.symm (Prod.ext rfl h.2.symm)⟩
    rw [diagonalCoefficients, if_pos h]
    exact hy
  · exact absurd ⟨0, by rw [diagonalCoefficients, if_neg h, smul_zero]⟩ hJ

/-- The scalar by which `j` lowerings and raisings along `i` act on `F i ^ p` at a highest weight
vector, as a series of polynomials in `μ x = (λ | α_x)`, apart from the Cartan monomial. -/
def stringFactor (d : I → kˣ) (i : I) (p j : ℕ) : PowerSeries (MvPolynomial I k) :=
  let x : MvPolynomial I k := MvPolynomial.C ((d i)⁻¹ : kˣ).val * MvPolynomial.X i
  PowerSeries.map MvPolynomial.C (invFactorial d i j * invFactorial d i j) *
    stringProduct d i p j x *
      expSeries (k := k) (MvPolynomial.C ((j : k) * half d i) *
        (x - MvPolynomial.C (((p - j : ℕ) : k) * 2)))

/-- The shift by `-q` times the root `α_i`. -/
def rootShift (D : CartanDatum I) (d : I → kˣ) (i : I) (q : ℕ) :
    MvPolynomial I k →ₐ[k] MvPolynomial I k :=
  MvPolynomial.aeval fun x ↦ MvPolynomial.X x - MvPolynomial.C ((q : k) * ((d x : k) * (D.a x i : k)))

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- The value of the factor at `μ`. -/
theorem mapAlgHom_stringFactor (p j : ℕ) (μ : I → k) :
    mapAlgHom (MvPolynomial.aeval μ) (stringFactor d i p j) =
      invFactorial d i j * invFactorial d i j * stringProduct d i p j (((d i)⁻¹ : kˣ).val * μ i) *
        ((QuantumGroup.formalExp ((j : k) * half d i * (((d i)⁻¹ : kˣ).val * μ i -
          ((p - j : ℕ) : k) * 2)) : (PowerSeries k)ˣ) : PowerSeries k) := by
  have hC : ∀ r, mapAlgHom (MvPolynomial.aeval μ) (PowerSeries.map MvPolynomial.C r) = r :=
    fun r ↦ PowerSeries.ext fun p ↦ by simp [mapAlgHom_apply]
  simp only [stringFactor, map_mul, hC, mapAlgHom_stringProduct, mapAlgHom_expSeries_apply,
    map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  ext N
  simp [expSeries, QuantumGroup.formalExp, coeff_rescale, mul_comm]

omit [Fintype I] [DecidableEq I] [CharZero k] [Algebra ℚ k] in
/-- A value after a shift is the value at the shifted point. -/
theorem mapAlgHom_rootShift (q : ℕ) (μ : I → k) (F : PowerSeries (MvPolynomial I k)) :
    mapAlgHom (MvPolynomial.aeval μ) (mapAlgHom (rootShift D d i q) F) =
      mapAlgHom (MvPolynomial.aeval fun x ↦ μ x - (q : k) * ((d x : k) * (D.a x i : k))) F := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [mapAlgHom_apply, PowerSeries.coeff_map, RingHom.coe_coe]
  rw [← AlgHom.comp_apply, rootShift, MvPolynomial.comp_aeval]
  simp

variable {n : ℕ} {Λ : LatticeRep D c₀ d n} {top : Fin n} {l : I → ℤ}

/-- An element of `U_√ℏ` on `F i ^ p` at a highest weight vector, in the same weight space. -/
theorem rootEntry_mul_F_pow (hΛ : Λ.IsHighest top l) (h : IsStandardData D d (i :: w))
    {c : PBWIndex (i :: w) → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k)
      (fun J ↦ c J • rootLeg D.a d 0 (pbwMonomial D d (i :: w) J.1 J.2.1 J.2.2)) x)
    {p : ℕ} {a : Fin n}
    (ha : matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ p)) ≠ 0) :
    Λ.toMatrixRep.rootEntry a top (x * rootLeg D.a d 0 (F D.a d i ^ p)) =
      (∑ j ∈ Finset.range (p + 1),
        HAdic.squareParameter (k := k)
            (mapAlgHom (MvPolynomial.aeval fun x ↦ (d x : k) * (l x : k)) (stringFactor d i p j)) *
          mapAlgHom (MvPolynomial.aeval fun x ↦ (d x : k) * (l x : k) -
              ((p - j : ℕ) : k) * ((d x : k) * (D.a x i : k)))
            (cartanPart (diagonalCoefficients c (LatticeRep.headExponent i w j)))) *
        HAdic.squareParameter (k := k) (matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ p))) := by
  classical
  set z := matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ p))
  set L := (Λ.toMatrixRep.rootEntry a top).comp
    (LinearMap.mulRight (PowerSeries k) (rootLeg D.a d (0 : Fin 1) (F D.a d i ^ p))) with hL
  have hLe : ∀ u, L (rootLeg D.a d 0 u) =
      HAdic.squareParameter (k := k) (matrixEntry a top (Λ.toMatrixRep.toHom (u * F D.a d i ^ p))) :=
    fun u ↦ by
    rw [hL, LinearMap.comp_apply, LinearMap.mulRight_apply, ← map_mul, MatrixRep.rootEntry_rootLeg]
  have he : ∀ j, Function.Injective fun κ : I → ℕ ↦
      ((LatticeRep.headExponent i w j, κ, LatticeRep.headExponent i w j) : PBWIndex (i :: w)) :=
    fun j κ κ' e ↦ congrArg (·.2.1) e
  have hhead : ∀ j j' : ℕ, LatticeRep.headExponent i w j = LatticeRep.headExponent i w j' →
      j = j' := fun j j' e ↦ by
    simpa [LatticeRep.headExponent] using congrFun e ⟨0, Nat.succ_pos _⟩
  have hpart : ∀ j ∈ Finset.range (p + 1), HasAdicSum (X : PowerSeries k)
      (fun J : PBWIndex (i :: w) ↦ if J.1 = LatticeRep.headExponent i w j ∧
          J.2.2 = LatticeRep.headExponent i w j then
        L (c J • rootLeg D.a d 0 (pbwMonomial D d (i :: w) J.1 J.2.1 J.2.2)) else 0)
      (HAdic.squareParameter (k := k)
          (mapAlgHom (MvPolynomial.aeval fun x ↦ (d x : k) * (l x : k)) (stringFactor d i p j)) *
        mapAlgHom (MvPolynomial.aeval fun x ↦ (d x : k) * (l x : k) -
            ((p - j : ℕ) : k) * ((d x : k) * (D.a x i : k)))
          (cartanPart (diagonalCoefficients c (LatticeRep.headExponent i w j))) *
        HAdic.squareParameter (k := k) z) := by
    intro j hj
    refine hasAdicSum_of_comp_of_injective (he j) (fun J hJ ↦ if_neg fun e ↦ hJ ⟨J.2.1,
      Prod.ext e.1.symm (Prod.ext rfl e.2.symm)⟩) ?_
    have hs := (hasAdicSum_mapAlgHom_cartanPart
      (isAdicNull_diagonalCoefficients hc (LatticeRep.headExponent i w j))
      fun x ↦ (d x : k) * (l x : k) - ((p - j : ℕ) : k) * ((d x : k) * (D.a x i : k))).smul
      (HAdic.squareParameter (k := k)
        (mapAlgHom (MvPolynomial.aeval fun x ↦ (d x : k) * (l x : k)) (stringFactor d i p j) * z))
    rw [smul_eq_mul, map_mul] at hs
    rw [mul_right_comm]
    refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f _) (funext fun κ ↦ ?_))).1
      hs
    rw [Pi.smul_apply, Function.comp_apply, if_pos ⟨rfl, rfl⟩, map_smul, hLe,
      hΛ.entry_simpleMonomial h.isFiniteType i w (Finset.mem_range_succ_iff.1 hj) κ a,
      diagonalCoefficients, if_pos ⟨rfl, rfl⟩, mapAlgHom_stringFactor]
    simp only [map_mul, HAdic.squareParameter_C, smul_eq_mul]
    rw [← mul_assoc _ ((d i : k)) (l i : k), Units.inv_mul, one_mul]
    simp only [mul_sub, mul_left_comm ((d _ : k))]
    ring
  have hsum := hasAdicSum_finset_sum _ hpart
  rw [← Finset.sum_mul] at hsum
  refine HasAdicSum.unique (fun y hy ↦ series_eq_zero y fun N ↦ by simpa using hy N) (hx.map L) ?_
  refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f _) (funext fun J ↦ ?_))).1
    hsum
  by_cases hJ : ∃ j ≤ p, J.1 = LatticeRep.headExponent i w j ∧ J.2.2 = LatticeRep.headExponent i w j
  · obtain ⟨j, hj, e⟩ := hJ
    rw [Finset.sum_eq_single j (fun j' _ hne ↦ if_neg fun e' ↦ hne (hhead _ _ (e'.1.symm.trans e.1)))
      (fun hj' ↦ absurd (Finset.mem_range_succ_iff.2 hj) hj'), if_pos e]
  · simp only [not_exists, not_and] at hJ
    rw [Finset.sum_eq_zero fun j hj ↦ if_neg fun e ↦ hJ j (Finset.mem_range_succ_iff.1 hj) e.1 e.2,
      map_smul, hLe, hΛ.entry_monomial_mul_F_pow_eq_zero h J (fun j hj e ↦ hJ j hj e.1 e.2) ha,
      map_zero, smul_zero]

/-- In a word beginning with `i`, the Cartan part of an expansion of a central element is
invariant under the shifted reflection at `i`. -/
theorem mapAlgHom_cartanPart_dotReflection (h : IsStandardData D d (i :: w))
    {c : PBWIndex (i :: w) → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k)
      (fun J ↦ c J • rootLeg D.a d 0 (pbwMonomial D d (i :: w) J.1 J.2.1 J.2.2)) x)
    (hcen : ∀ y, Commute x y) (μ : I → k) :
    mapAlgHom (MvPolynomial.aeval (dotReflection D i μ)) (cartanPart c) =
      mapAlgHom (MvPolynomial.aeval μ) (cartanPart c) := by
  classical
  have hD := h.isFiniteType
  have hd : ∀ j, (d j : k) = D.d j := h.coe_scaling
  -- the identity read on the modules with `p ≤ l i`
  have key : ∀ (p : ℕ) (μ : I → k), μ i = (d i : k) * ((p : k) - 1) →
      mapAlgHom (MvPolynomial.aeval μ) (cartanPart c) =
        mapAlgHom (MvPolynomial.aeval (dotReflection D i μ)) (cartanPart c) := by
    intro p μ hμ
    set G : PowerSeries (MvPolynomial I k) := ∑ j ∈ Finset.range (p + 1),
      HAdic.squareParameter (k := k) (stringFactor d i p j) *
        mapAlgHom (rootShift D d i (p - j))
          (cartanPart (diagonalCoefficients c (LatticeRep.headExponent i w j))) with hG
    have hval : ∀ ν, mapAlgHom (MvPolynomial.aeval ν) G = ∑ j ∈ Finset.range (p + 1),
        HAdic.squareParameter (k := k) (mapAlgHom (MvPolynomial.aeval ν) (stringFactor d i p j)) *
          mapAlgHom (MvPolynomial.aeval fun x ↦
              ν x - ((p - j : ℕ) : k) * ((d x : k) * (D.a x i : k)))
            (cartanPart (diagonalCoefficients c (LatticeRep.headExponent i w j))) := fun ν ↦ by
      simp [hG, HAdic.mapAlgHom_squareParameter, mapAlgHom_rootShift]
    have hF : cartanPart c = G := PowerSeries.ext fun N ↦ sub_eq_zero.1
      (eval_eq_zero_of_forall_le D (fun _ ↦ (p : ℤ)) fun l hl ↦ by
        have hdom : D.weightLattice.IsDominant l := fun x ↦ by
          simpa [CartanDatum.weightLattice] using (Int.natCast_nonneg p).trans (hl x)
        obtain ⟨n, Λ, top, hΛ⟩ := exists_isHighest hD (one_ne_zero (α := k))
          (fun j ↦ by rw [one_mul]; exact hd j) hdom
        obtain ⟨a, ha⟩ := hΛ.exists_entry_F_pow_ne_zero hD i p (hl i)
        have e := rootEntry_mul_F_pow hΛ h hc hx ha
        rw [MatrixRep.rootEntry_apply, map_mul, rootHom_eq_scalarSeries hΛ hcen, matrixEntry_mul,
          Finset.sum_eq_single a (fun b _ hb ↦ by
            rw [LatticeRep.matrixEntry_scalarSeries, if_neg hb.symm, zero_mul]) (by simp),
          LatticeRep.matrixEntry_scalarSeries, if_pos rfl, ← MatrixRep.rootEntry_apply,
          MatrixRep.rootEntry_rootLeg, rootEntry_eq_mapAlgHom_cartanPart hΛ h hc hx, ← hval] at e
        have e' := congrArg (coeff N) (mul_right_cancel₀ (fun hz ↦ ha ?_) e)
        · simp only [mapAlgHom_apply, PowerSeries.coeff_map, RingHom.coe_coe] at e'
          rw [map_sub, sub_eq_zero, show (fun x ↦ ((D.d x * l x : ℤ) : k)) =
            fun x ↦ (d x : k) * (l x : k) from funext fun x ↦ by push_cast; rw [hd]]
          exact e'
        · have hz' := congrArg HAdic.evenPart hz
          rw [HAdic.evenPart_squareParameter] at hz'
          rw [hz']
          ext m
          simp [HAdic.evenPart])
    conv_lhs => rw [hF, hval]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (by simp)]
    · rw [mapAlgHom_stringFactor, stringProduct, Finset.prod_range_zero, invFactorial_zero,
        Nat.cast_zero, zero_mul, zero_mul, Nat.sub_zero,
        show (QuantumGroup.formalExp (0 : k) : (PowerSeries k)ˣ) = 1 from
          Units.ext (PowerSeries.ext fun m ↦ by cases m <;> simp [QuantumGroup.formalExp])]
      simp only [Units.val_one, mul_one, map_one, one_mul]
      have hc0 : cartanPart (diagonalCoefficients c (LatticeRep.headExponent i w 0)) =
          cartanPart c := by
        rw [show LatticeRep.headExponent i w 0 = 0 from Pi.single_zero _]
        simp [cartanPart, diagonalCoefficients]
      rw [hc0]
      congr 3
      funext x
      have hs : (D.d i : k) * (D.a i x : k) = (D.d x : k) * (D.a x i : k) := by
        exact_mod_cast congrArg (Int.cast : ℤ → k) (D.symmetrizable i x)
      rw [dotReflection, hμ, hd, hd]
      linear_combination (p : k) * hs
    · rw [mapAlgHom_stringFactor, stringProduct_eq_zero d ?_ (Nat.pos_of_ne_zero hj)]
      · simp
      · rw [hμ, ← mul_assoc, Units.inv_mul, one_mul, sub_add_cancel]
  -- the coefficients are polynomials
  refine PowerSeries.ext fun N ↦ ?_
  simp only [mapAlgHom_apply, PowerSeries.coeff_map, RingHom.coe_coe]
  set P := coeff N (cartanPart c)
  set Q := MvPolynomial.aeval (fun x ↦ MvPolynomial.X x -
    (MvPolynomial.X i + MvPolynomial.C (D.d i : k)) * MvPolynomial.C (D.a i x : k)) P with hQ
  have hQev : ∀ ν : I → k, MvPolynomial.aeval ν Q = MvPolynomial.aeval (dotReflection D i ν) P :=
    fun ν ↦ by
    rw [hQ, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
    rfl
  have hPQ : Q = P := by
    refine MvPolynomial.funext_set (fun x ↦ if x = i then
      Set.range fun p : ℕ ↦ (d i : k) * ((p : k) - 1) else Set.univ) (fun x ↦ ?_) fun ν hν ↦ ?_
    · by_cases hx : x = i
      · rw [if_pos hx]
        exact Set.infinite_range_of_injective fun p q e ↦ Nat.cast_injective
          (sub_left_injective (mul_left_cancel₀ (d i).ne_zero e))
      · rw [if_neg hx]
        have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
        exact Set.infinite_univ
    · have hi := hν i (Set.mem_univ i)
      simp only [if_pos] at hi
      obtain ⟨p, hp⟩ := hi
      have e := congrArg (coeff N) (key p ν hp.symm)
      simp only [mapAlgHom_apply, PowerSeries.coeff_map, RingHom.coe_coe] at e
      exact (hQev ν).trans e.symm
  rw [← hQev, hPQ]

/-- The Cartan part of a central element of the core subalgebra is invariant under the shifted
reflections. -/
theorem cartanEval_dotReflection {w : List I} (h : IsStandardData D d w)
    {c : (Fin 1 → PBWIndex w) → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x)
    (hcen : ∀ y, Commute x y) (i : I) (μ : I → k) :
    cartanEval (dotReflection D i μ) (cartanPart fun J ↦ c fun _ ↦ J) =
      cartanEval μ (cartanPart fun J ↦ c fun _ ↦ J) := by
  have hD := h.isFiniteType
  obtain ⟨v, hv⟩ := hD.exists_isLongestWord_cons i
  have h' : IsStandardData D d (i :: v) := ⟨h.isSimple, h.exists_d_eq_one, hv, h.coe_scaling⟩
  obtain ⟨c', hc', hx'⟩ := exists_rootExpansion h'.isTopologicalBasis x
  have hall : ∀ ν : I → k, cartanEval ν (cartanPart fun J ↦ c fun _ ↦ J) =
      mapAlgHom (MvPolynomial.aeval ν) (cartanPart c') := by
    intro ν
    refine PowerSeries.ext fun N ↦ ?_
    obtain ⟨P, hP⟩ := exists_coeff_cartanEval (cartanPart fun J ↦ c fun _ ↦ J) N
    have hPQ : P = coeff N (cartanPart c') := sub_eq_zero.1
      (eval_eq_zero_of_forall_le D (fun _ ↦ (0 : ℤ)) fun l hl ↦ by
        have hdom : D.weightLattice.IsDominant l := fun x ↦ by
          simpa [CartanDatum.weightLattice] using hl x
        obtain ⟨n, Λ, top, hΛ⟩ := exists_isHighest hD (one_ne_zero (α := k))
          (fun j ↦ by rw [one_mul]; exact h.coe_scaling j) hdom
        have e := (rootEntry_eq_cartanEval_cartanPart hΛ h hc hx).symm.trans
          (rootEntry_eq_mapAlgHom_cartanPart hΛ h' hc' hx')
        rw [show (fun x ↦ ((D.d x * l x : ℤ) : k)) = fun x ↦ (d x : k) * (l x : k) from
          funext fun x ↦ by push_cast; rw [h.coe_scaling], map_sub, ← hP, e]
        simp [mapAlgHom_apply])
    rw [hP, hPQ]
    simp [mapAlgHom_apply]
  rw [hall, hall, mapAlgHom_cartanPart_dotReflection h' hc' hx' hcen]

/-- The Cartan part of a central element of the core subalgebra is, as a function of `λ + ρ`,
invariant under the Weyl group. -/
theorem cartanEval_weylGroup {w : List I} (h : IsStandardData D d w)
    {c : (Fin 1 → PBWIndex w) → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x)
    (hcen : ∀ y, Commute x y) {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup)
    (m : I → ℤ) :
    cartanEval (fun j ↦ ((D.d j * (g m - D.weylVector) j : ℤ) : k))
        (cartanPart fun J ↦ c fun _ ↦ J) =
      cartanEval (fun j ↦ ((D.d j * (m - D.weylVector) j : ℤ) : k))
        (cartanPart fun J ↦ c fun _ ↦ J) := by
  revert m
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    intro m
    obtain ⟨i, rfl⟩ := hg
    have e := cartanEval_dotReflection h hc hx hcen i
      (fun j ↦ ((D.d j * (m - D.weylVector) j : ℤ) : k))
    rw [dotReflection_intCast] at e
    rw [← e]
    congr 2
    funext j
    simp only [RootDatum.reflection_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      CartanDatum.weightLattice, CartanDatum.weylVector, LinearMap.proj_apply]
    push_cast
    ring
  | one => exact fun m ↦ rfl
  | mul a b _ _ ha hb => exact fun m ↦ (ha (b m)).trans (hb m)
  | inv a _ ha =>
    intro m
    refine (ha (a.symm m)).symm.trans ?_
    rw [LinearEquiv.apply_symm_apply]

end Canon.FormalQuantumGroup

end
