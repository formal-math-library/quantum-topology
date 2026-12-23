import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Products of functionals on the completed tensor powers of `U_√ℏ`

Functionals on `U_ℏ`, one for each leg, multiply to a functional on the completed tensor power of
`U_√ℏ`, whose value on a product of legs is the product of the values.

## Main results

* `Canon.FormalQuantumGroup.exists_rootCoordinate`: the product functional.
-/

open scoped TensorProduct
open PowerSeries Finset

noncomputable section

namespace Canon.FormalQuantumGroup

section Extension

variable {k : Type*} [CommRing k] {B : Type*} [AddCommGroup B] [Module k B]

/-- The coefficientwise continuous extension of a linear map with values in series, at `m`. -/
private def extensionCoeff (L : B →ₗ[k] PowerSeries k) (u : ℕ → B) (m : ℕ) : k :=
  ∑ p ∈ antidiagonal m, coeff p.2 (L (u p.1))

end Extension

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The continuous extension of a linear map `A → k⟦ℏ⟧` to series. -/
private def seriesExtension (L : A →ₗ[k] PowerSeries k) : PowerSeries A →ₗ[k] PowerSeries k where
  toFun u := PowerSeries.mk fun m ↦ extensionCoeff L (fun i ↦ coeff i u) m
  map_add' u v := by ext m; simp [extensionCoeff, sum_add_distrib]
  map_smul' c u := by ext m; simp [extensionCoeff, mul_sum]

private theorem seriesExtension_C (L : A →ₗ[k] PowerSeries k) (x : A) :
    seriesExtension L (C x) = L x := by
  ext m
  simp only [seriesExtension, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, extensionCoeff]
  rw [Finset.sum_eq_single (0, m)]
  · simp
  · intro p hp hne
    have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using mem_antidiagonal.1 hp))
    simp [coeff_C, this]
  · simp

private theorem seriesExtension_X_mul (L : A →ₗ[k] PowerSeries k) (u : PowerSeries A) :
    seriesExtension L (X * u) = X * seriesExtension L u := by
  ext m
  simp only [seriesExtension, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, extensionCoeff]
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_mk, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_succ_X_mul]

private theorem seriesExtension_X_pow_mul (L : A →ₗ[k] PowerSeries k) (N : ℕ)
    (u : PowerSeries A) : seriesExtension L (X ^ N * u) = X ^ N * seriesExtension L u := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ', pow_succ', mul_assoc, seriesExtension_X_mul, ih, mul_assoc]

/-- A series is its constant term plus a multiple of the parameter. -/
private theorem exists_const_add_X_mul (u : PowerSeries A) : ∃ c v, u = C c + X * v :=
  ⟨constantCoeff u, _, by rw [add_comm]; exact eq_X_mul_shift_add_const u⟩

private theorem seriesExtension_scalar (L : A →ₗ[k] PowerSeries k) (r : PowerSeries k)
    (u : PowerSeries A) :
    seriesExtension L (scalarSeries r * u) = r * seriesExtension L u := by
  suffices h : ∀ m (r : PowerSeries k), coeff m (seriesExtension L (scalarSeries r * u)) =
      coeff m (r * seriesExtension L u) from PowerSeries.ext fun m ↦ h m r
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r
    obtain ⟨c₀, v, hv⟩ := exists_const_add_X_mul r
    have hC : scalarSeries (A := A) (C c₀) * u = c₀ • u := by
      ext i
      simp [scalarSeries, Algebra.smul_def, PowerSeries.algebraMap_apply]
    have hX : scalarSeries (A := A) (X * v) = X * scalarSeries v := by
      simp [scalarSeries]
    rw [hv, map_add, add_mul, map_add, hC, map_smul, hX, mul_assoc, seriesExtension_X_mul,
      add_mul, map_add, map_add, mul_assoc, ← smul_eq_C_mul]
    congr 1
    cases m with
    | zero => simp
    | succ m => simp only [coeff_succ_X_mul, ih m m.lt_succ_self]

private theorem seriesExtension_squareParameter (L : A →ₗ[k] PowerSeries k) (u : PowerSeries A) :
    seriesExtension ((HAdic.squareParameter (k := k)).toLinearMap ∘ₗ L)
        (HAdic.squareParameter (k := k) u) =
      HAdic.squareParameter (k := k) (seriesExtension L u) := by
  suffices h : ∀ m (u : PowerSeries A),
      coeff m (seriesExtension ((HAdic.squareParameter (k := k)).toLinearMap ∘ₗ L)
        (HAdic.squareParameter (k := k) u)) =
      coeff m (HAdic.squareParameter (k := k) (seriesExtension L u)) from
    PowerSeries.ext fun m ↦ h m u
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u
    obtain ⟨c₀, v, hv⟩ := exists_const_add_X_mul u
    have hC : ∀ (B : Type _) [Ring B] [Algebra k B] (x : B),
        HAdic.squareParameter (k := k) (C x) = C x := fun B _ _ x ↦ by
      ext i
      rw [HAdic.coeff_squareParameter]
      rcases i.even_or_odd' with ⟨j, rfl | rfl⟩ <;> simp [coeff_C]
    have hX2 : ∀ (B : Type _) [Ring B] [Algebra k B],
        HAdic.squareParameter (k := k) (X : PowerSeries B) = X ^ 2 := fun B _ _ ↦ by
      simpa using HAdic.squareParameter_X_pow (k := k) (A := B) 1
    have hX2' : HAdic.squareParameter (k := k) (X : PowerSeries k) = X ^ 2 := by
      simpa using HAdic.squareParameter_X_pow (k := k) (A := k) 1
    rw [hv, map_add, map_add, map_mul, hC, hX2, seriesExtension_C, seriesExtension_X_pow_mul,
      map_add (seriesExtension L), seriesExtension_C, seriesExtension_X_mul, map_add, map_add,
      map_mul (HAdic.squareParameter (k := k) (A := k)), hX2', map_add, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    congr 1
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with h
    · exact ih _ (by omega) v
    · rfl

/-- A relator in one leg times constant series on both sides is killed, when all products of
constant series are. -/
private theorem seriesExtension_mul_mul_eq_zero (L : A →ₗ[k] PowerSeries k) {R : PowerSeries A}
    (h : ∀ x y : A, seriesExtension L (C x * R * C y) = 0) (u v : PowerSeries A) :
    seriesExtension L (u * R * v) = 0 := by
  have h1 : ∀ (u : PowerSeries A) (y : A), seriesExtension L (u * R * C y) = 0 := fun u y ↦ by
    refine PowerSeries.ext fun m ↦ ?_
    induction m using Nat.strong_induction_on generalizing u with
    | _ m ih =>
      obtain ⟨c₀, w, hw⟩ := exists_const_add_X_mul u
      rw [hw, add_mul, add_mul, map_add, h, zero_add, mul_assoc X, mul_assoc X,
        seriesExtension_X_mul]
      cases m with
      | zero => simp
      | succ m => rw [coeff_succ_X_mul, ih m m.lt_succ_self]; simp
  refine PowerSeries.ext fun m ↦ ?_
  induction m using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    obtain ⟨c₀, w, hw⟩ := exists_const_add_X_mul v
    rw [hw, mul_add, map_add, h1, zero_add, ← mul_assoc, (commute_X (u * R)).eq, mul_assoc,
      seriesExtension_X_mul]
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_X_mul, ih m m.lt_succ_self]; simp

/-- A product over the positions is scaled by a central factor in one position. -/
private theorem prod_ofFn_update_central {B : Type*} [Monoid B] {z : B} (hz : ∀ x, Commute z x) :
    ∀ {n : ℕ} (f : Fin n → B) (i : Fin n) (y : B),
      (List.ofFn (Function.update f i (z * y))).prod = z * (List.ofFn (Function.update f i y)).prod
  | 0, _, i, _ => i.elim0
  | n + 1, f, i, y => by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [List.ofFn_succ, mul_assoc]
    · have hz0 : ∀ y : B, Function.update f i.succ y 0 = f 0 := fun y ↦
        Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
      have hs : ∀ y : B, (fun j : Fin n ↦ Function.update f i.succ y j.succ) =
          Function.update (fun j ↦ f j.succ) i y := fun y ↦ funext fun j ↦ by
        rcases eq_or_ne j i with rfl | h <;> simp [*]
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, hz0, hz0, hs, hs,
        prod_ofFn_update_central hz, ← mul_assoc, ← (hz (f 0)).eq, mul_assoc]

variable [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- A functional on `U_ℏ` as a linear map on the free algebra. -/
private def freeFunctional (f : FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k) :
    Free I k →ₗ[k] PowerSeries k :=
  (f.restrictScalars k).comp
    ((FormalQuantumGroup.mk a d).comp (constSeries k (Free I k))).toLinearMap

private theorem mk_scalar_mul (r : PowerSeries k) (u : PowerSeries (Free I k)) :
    FormalQuantumGroup.mk a d (scalarSeries r * u) = r • FormalQuantumGroup.mk a d u := by
  rw [map_mul, Algebra.smul_def]
  rfl

variable (f : Fin n → (FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k))

/-- The product of the functionals on tensor powers of the free algebra. -/
private def tensorFunctional : (⨂[k] _ : Fin n, Free I k) →ₗ[k] PowerSeries k :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k n (PowerSeries k)).compLinearMap fun i ↦ freeFunctional (f i))

private theorem tensorFunctional_tprod (x : Fin n → Free I k) :
    tensorFunctional f (PiTensorProduct.tprod k x) =
      (List.ofFn fun i ↦ freeFunctional (f i) (x i)).prod := by
  simp [tensorFunctional]

omit [Algebra ℚ k] in
private theorem prod_legSeries_C (x : Fin n → Free I k) :
    (List.ofFn fun i ↦ legSeries (k := k) i (C (x i))).prod = C (PiTensorProduct.tprod k x) := by
  have h1 : (List.ofFn fun i ↦ PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n ↦ Free I k) i (x i)).prod = PiTensorProduct.tprod k x := by
    have h2 : (List.ofFn fun i ↦ (Pi.mulSingle i (x i) : Fin n → Free I k)).prod = x := by
      funext j
      rw [Pi.list_prod_apply, List.map_ofFn]
      have : ((fun g : Fin n → Free I k ↦ g j) ∘ fun i ↦ Pi.mulSingle i (x i)) =
          Pi.mulSingle j (x j) := funext fun i ↦ by
        rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm]
      rw [this, FiniteType.EnvelopingPower.prod_ofFn_mulSingle]
    conv_rhs => rw [← h2, ← PiTensorProduct.tprodMonoidHom_apply, map_list_prod, List.map_ofFn]
    congr 2
  rw [← h1, map_list_prod, List.map_ofFn]
  congr 1
  ext1 i
  simp [legSeries, PowerSeries.mapAlgHom_apply]

/-- On a product of legs the product functional has the product of the values. -/
private theorem seriesExtension_tensorFunctional (u : Fin n → PowerSeries (Free I k)) :
    seriesExtension (tensorFunctional f) (List.ofFn fun i ↦ legSeries (k := k) i (u i)).prod =
      (List.ofFn fun i ↦ f i (FormalQuantumGroup.mk a d (u i))).prod := by
  let P : MultilinearMap k (fun _ : Fin n ↦ PowerSeries (Free I k))
      (PowerSeries (⨂[k] _ : Fin n, Free I k)) :=
    (MultilinearMap.mkPiAlgebraFin k n _).compLinearMap fun i ↦ (legSeries i).toLinearMap
  let Q : MultilinearMap k (fun _ : Fin n ↦ PowerSeries (Free I k)) (PowerSeries k) :=
    (MultilinearMap.mkPiAlgebraFin k n _).compLinearMap fun i ↦
      ((f i).restrictScalars k).comp (FormalQuantumGroup.mk a d).toLinearMap
  let Δ : MultilinearMap k (fun _ : Fin n ↦ PowerSeries (Free I k)) (PowerSeries k) :=
    (seriesExtension (tensorFunctional f)).compMultilinearMap P - Q
  have hΔ : ∀ u, Δ u = seriesExtension (tensorFunctional f)
      (List.ofFn fun i ↦ legSeries (k := k) i (u i)).prod -
        (List.ofFn fun i ↦ f i (FormalQuantumGroup.mk a d (u i))).prod := fun u ↦ by
    simp [Δ, P, Q]
  have hX : ∀ (u : Fin n → PowerSeries (Free I k)) (i : Fin n) (v : PowerSeries (Free I k)),
      Δ (Function.update u i (X * v)) = X * Δ (Function.update u i v) := fun u i v ↦ by
    have e1 : ∀ y, (fun j ↦ legSeries (k := k) j (Function.update u i y j)) =
        Function.update (fun j ↦ legSeries (k := k) j (u j)) i (legSeries (k := k) i y) :=
      fun y ↦ funext fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*]
    have e2 : ∀ y, (fun j ↦ f j (FormalQuantumGroup.mk a d (Function.update u i y j))) =
        Function.update (fun j ↦ f j (FormalQuantumGroup.mk a d (u j))) i
          (f i (FormalQuantumGroup.mk a d y)) :=
      fun y ↦ funext fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*]
    have e3 : legSeries (k := k) i (X * v) = X * legSeries (k := k) i v := by
      simp [legSeries, PowerSeries.mapAlgHom_apply]
    have e4 : f i (FormalQuantumGroup.mk a d (X * v)) =
        X * f i (FormalQuantumGroup.mk a d v) := by
      rw [show (X : PowerSeries (Free I k)) = scalarSeries (k := k) X by simp [scalarSeries],
        mk_scalar_mul, map_smul, smul_eq_mul]
    rw [hΔ, hΔ, e1, e1, e2, e2, e3, e4, prod_ofFn_update_central (fun x ↦ (commute_X x).symm),
      prod_ofFn_update_central (fun x ↦ Commute.all _ x), seriesExtension_X_mul, mul_sub]
  have key : ∀ N (t : Finset (Fin n)) (u : Fin n → PowerSeries (Free I k)),
      (∀ i ∉ t, ∃ x, u i = C x) → (X : PowerSeries k) ^ N ∣ Δ u := by
    intro N
    induction N with
    | zero => intro t u _; simp
    | succ N ihN =>
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro u hu
        choose x hx using fun i ↦ hu i (notMem_empty i)
        have h0 : Δ u = 0 := by
          rw [hΔ, show u = fun i ↦ C (x i) from funext hx, prod_legSeries_C, seriesExtension_C,
            tensorFunctional_tprod, sub_eq_zero]
          rfl
        rw [h0]
        exact dvd_zero _
      | insert i t hit iht =>
        intro u hu
        obtain ⟨c₀, v, hv⟩ := exists_const_add_X_mul (u i)
        rw [← Function.update_eq_self i u, hv, Δ.map_update_add, hX]
        refine dvd_add (iht _ fun j hj ↦ ?_) ?_
        · rcases eq_or_ne j i with rfl | h
          · exact ⟨_, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne h]
            exact hu j (by simp [h, hj])
        · rw [pow_succ']
          exact mul_dvd_mul_left _ (ihN univ _ fun j hj ↦ absurd (mem_univ j) hj)
  rw [← sub_eq_zero, ← hΔ]
  refine PowerSeries.ext fun m ↦ ?_
  obtain ⟨z, hz⟩ := key (m + 1) univ u fun j hj ↦ absurd (mem_univ j) hj
  rw [hz, coeff_X_pow_mul', if_neg (by omega), map_zero]

/-- The functional of a product of legs kills the relations. -/
private theorem seriesExtension_tensorFunctional_rel (i : Fin n) {r : PowerSeries (Free I k)}
    (hr : r ∈ definingIdeal a d) (x y : ⨂[k] _ : Fin n, Free I k) :
    seriesExtension (tensorFunctional f) (C x * legSeries (k := k) i r * C y) = 0 := by
  induction x using PiTensorProduct.induction_on with
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx', add_zero]
  | smul_tprod c x =>
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy', add_zero]
    | smul_tprod c' y =>
      have hC : ∀ (c : k) (z : ⨂[k] _ : Fin n, Free I k), C (c • z) = c • C z := fun c z ↦ by
        ext m; simp [coeff_C]
      simp only [hC, smul_mul_assoc, mul_smul_comm, map_smul]
      rw [show C (PiTensorProduct.tprod k x) * legSeries (k := k) i r *
          C (PiTensorProduct.tprod k y) = (List.ofFn fun j ↦ legSeries (k := k) j
            (C (x j) * Function.update (1 : Fin n → PowerSeries (Free I k)) i r j *
              C (y j))).prod by
        simp only [map_mul]
        rw [FiniteType.EnvelopingPower.prod_ofFn_mul _ _ (fun a b h ↦ ?_),
          FiniteType.EnvelopingPower.prod_ofFn_mul _ _ (fun a b h ↦ ?_), prod_legSeries_C,
          prod_legSeries_C]
        · congr 2
          have : (fun j ↦ legSeries (k := k) j
              ((Function.update 1 i r : Fin n → PowerSeries (Free I k)) j)) =
              Pi.mulSingle i (legSeries (k := k) i r) := funext fun j ↦ by
            rcases eq_or_ne j i with rfl | h <;> simp [*]
          rw [this, FiniteType.EnvelopingPower.prod_ofFn_mulSingle]
        all_goals
          refine HAdic.commute_of_coeff fun p q ↦ ?_
          try simp only [← map_mul]
          simp only [legSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
          exact commute_singleAlgHom h _ _,
        seriesExtension_tensorFunctional]
      rw [List.prod_eq_zero (List.mem_ofFn.2 ⟨i, ?_⟩), smul_zero, smul_zero]
      have h0 : FormalQuantumGroup.mk a d r = 0 := by
        rw [← map_zero (FormalQuantumGroup.mk a d), FormalQuantumGroup.mk_eq_mk_iff, sub_zero]
        exact hr
      simp [h0]

/-- Functionals on `U_ℏ`, one for each leg, give a functional on the completed tensor power of
`U_√ℏ` taking a product of legs to the product of their values, with `ℏ = (√ℏ) ^ 2`. -/
theorem exists_rootCoordinate :
    ∃ Φ : RootPower a d n →ₗ[PowerSeries k] PowerSeries k, ∀ u : Fin n → FormalQuantumGroup a d,
      Φ (List.ofFn fun i ↦ rootLeg a d i (u i)).prod =
        HAdic.squareParameter (k := k) (List.ofFn fun i ↦ f i (u i)).prod := by
  set L := (HAdic.squareParameter (k := k) (A := k)).toLinearMap ∘ₗ tensorFunctional f with hL
  have hker : ∀ u ∈ rootRelationIdeal a d n, seriesExtension L u = 0 := by
    intro u hu
    refine PowerSeries.ext fun m ↦ ?_
    let J : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin n, Free I k)) :=
      .mk' {z | ∀ p q, (X : PowerSeries k) ^ (m + 1) ∣ seriesExtension L (p * z * q)}
        (fun p q ↦ by simp)
        (fun hy hz p q ↦ by rw [mul_add, add_mul, map_add]; exact dvd_add (hy p q) (hz p q))
        (fun {y} hy p q ↦ by rw [mul_neg p y, neg_mul, map_neg]; exact (hy p q).neg_right)
        (fun {y z} hz p q ↦ by rw [← mul_assoc p y z]; exact hz _ q)
        (fun {y z} hy p q ↦ by rw [← mul_assoc p y z, mul_assoc (p * y) z q]; exact hy p _)
    have hle : TwoSidedIdeal.span (HAdic.squareParameter (k := k) ''
        {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries (k := k) i r = x} ∪
          {X ^ (m + 1)}) ≤ J := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro z (⟨_, ⟨i, r, hr, rfl⟩, rfl⟩ | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk'] <;>
        intro p q
      · rw [seriesExtension_mul_mul_eq_zero L (fun x y ↦ ?_) p q]
        · exact dvd_zero _
        have hC : ∀ z : ⨂[k] _ : Fin n, Free I k,
            (C z : PowerSeries _) = HAdic.squareParameter (k := k) (C z) := fun z ↦ by
          ext j
          rw [HAdic.coeff_squareParameter]
          rcases j.even_or_odd' with ⟨l, rfl | rfl⟩ <;> simp [coeff_C]
        rw [hC x, hC y, ← map_mul, ← map_mul, hL, seriesExtension_squareParameter,
          seriesExtension_tensorFunctional_rel f i (HAdic.subset_closedSpan _ hr), map_zero]
      · rw [((commute_X p).pow_right (m + 1)).eq, mul_assoc, seriesExtension_X_pow_mul]
        exact dvd_mul_right _ _
    have h := hle ((TwoSidedIdeal.mem_iInf _).1 hu (m + 1))
    rw [TwoSidedIdeal.mem_mk'] at h
    obtain ⟨z, hz⟩ := h 1 1
    rw [one_mul, mul_one] at hz
    rw [hz, coeff_X_pow_mul', if_neg (by omega), map_zero]
  refine ⟨{ toFun := Quotient.lift (seriesExtension L) fun u v h ↦ ?_
            map_add' := ?_, map_smul' := ?_ }, fun u ↦ ?_⟩
  · rw [← sub_eq_zero, ← map_sub]
    exact hker _ ((TwoSidedIdeal.rel_iff _ _ _).1 h)
  · rintro ⟨u⟩ ⟨v⟩
    exact map_add (seriesExtension L) u v
  · rintro r ⟨u⟩
    exact seriesExtension_scalar L r u
  · choose v hv using fun i ↦ RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) (u i)
    obtain rfl : u = fun i ↦ FormalQuantumGroup.mk a d (v i) := funext fun i ↦ (hv i).symm
    simp only [rootLeg_mk]
    rw [show (List.ofFn fun i ↦ rootMk a d n
        (HAdic.squareParameter (k := k) (legSeries (k := k) i (v i)))).prod =
      rootMk a d n (HAdic.squareParameter (k := k)
        (List.ofFn fun i ↦ legSeries (k := k) i (v i)).prod) by
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]; rfl]
    change seriesExtension L _ = _
    rw [hL, seriesExtension_squareParameter, seriesExtension_tensorFunctional]

end Canon.FormalQuantumGroup

end
