import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.Algebra.CompletedCongruence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IsUniversalRMatrixFor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.CartanFactor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.QuasiRMatrix
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# From the Drinfeld–Jimbo R-matrix to `D Θ⁻¹`

With `F` the Cartan factor and `R = R̃ F` the Drinfeld–Jimbo R-matrix, conjugation by `F` carries
Lyubashenko's comultiplication to the opposite of that of Habiro and Le. So the exchange of the
legs of `F R̃`, which is `F Θ⁻¹`, intertwines the comultiplication of Habiro and Le with its
opposite and satisfies both hexagon identities whenever `R` is a universal R-matrix.

## Main definitions

* `Canon.FormalQuantumGroup.transportedRMatrix`: the exchanged element.

## Main results

* `Canon.FormalQuantumGroup.transportedRMatrix_mul_quasiRMatrix`: it is `F Θ⁻¹`.
* `Canon.FormalQuantumGroup.isUniversalRMatrixFor_transportedRMatrix`: the transport.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] {n : ℕ}

/-- Algebra maps out of a tensor power which an element intertwines on every leg are intertwined
by it. -/
theorem semiconjBy_of_legs {A Q : Type*} [Ring A] [Algebra k A] [Ring Q] [Algebra k Q]
    {α β : (⨂[k] _ : Fin n, A) →ₐ[k] Q} {r : Q}
    (h : ∀ i x, SemiconjBy r (β (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n ↦ A) i x))
      (α (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i x)))
    (u : ⨂[k] _ : Fin n, A) : SemiconjBy r (β u) (α u) := by
  induction u using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add]; exact hx.add_right hy
  | smul_tprod c z =>
    rw [map_smul, map_smul, tprod_eq_prod_single, map_list_prod, map_list_prod]
    refine SemiconjBy.smul_right ?_ c
    simp only [List.map_ofFn, Function.comp_def]
    have : ∀ {m : ℕ} (f g : Fin m → Q), (∀ i, SemiconjBy r (f i) (g i)) →
        SemiconjBy r (List.ofFn f).prod (List.ofFn g).prod := by
      intro m
      induction m with
      | zero => intro f g _; simp [SemiconjBy]
      | succ m ih =>
        intro f g hfg
        simp only [List.ofFn_succ, List.prod_cons]
        exact (hfg 0).mul_right (ih _ _ fun i ↦ hfg _)
    exact this _ _ fun i ↦ h i (z i)

/-- A map of the free algebra intertwined on the symbols is intertwined. -/
theorem semiconjBy_of_symbols {Q : Type*} [Ring Q] [Algebra k Q] {α β : Free I k →ₐ[k] Q} {r : Q}
    (h : ∀ x, SemiconjBy r (β (FreeAlgebra.ι k x)) (α (FreeAlgebra.ι k x)))
    (u : Free I k) : SemiconjBy r (β u) (α u) := by
  induction u using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Algebra.commute_algebraMap_right c r
  | grade1 x => exact h x
  | add x y hx hy => rw [map_add, map_add]; exact hx.add_right hy
  | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy

/-- The cancellation in both hexagons. -/
theorem hexagon_conj {Q : Type*} [Monoid Q] {a b c x y e : Q} (ha : IsUnit a) (hb : IsUnit b)
    (hac : Commute a c) (hy : Commute (a * c) y) (hx : Commute (c * b) x) (hbc : Commute b c)
    (he : e * (a * b) = x * a * (y * b)) : c * (a * b * e) = a * x * (b * y) * c := by
  have he' : e * a = x * a * y := hb.mul_left_injective (by simpa only [mul_assoc] using he)
  refine ha.mul_left_injective ?_
  calc c * (a * b * e) * a = c * a * b * (e * a) := by simp only [mul_assoc]
    _ = a * (c * b * x) * (a * y) := by rw [he', ← hac.eq]; simp only [mul_assoc]
    _ = a * x * (b * c) * (a * y) := by rw [hx.eq, hbc.eq]; simp only [mul_assoc]
    _ = a * x * b * (c * a * y) := by simp only [mul_assoc]
    _ = a * x * b * (y * (c * a)) := by rw [← hac.eq, hy.eq]
    _ = _ := by simp only [mul_assoc]

variable [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- The class of a constant which commutes with that of a series makes its exponential commute
with it. -/
theorem commute_tensorMk_expSeries {X : ⨂[k] _ : Fin n, Free I k}
    {u : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (h : Commute (relConst d a X) (tensorMk a d u)) :
    Commute (tensorMk a d (expSeries (k := k) X)) (tensorMk a d u) := by
  let F : Polynomial k →ₐ[k] PowerSeries (⨂[k] _ : Fin n, Free I k) :=
    (constSeries k _).comp (Polynomial.aeval X)
  have hF : ∀ p, F p * u - u * F p ∈ relationIdeal d a n := fun p ↦ by
    refine (tensorMk_eq_tensorMk_iff).1 ?_
    rw [map_mul, map_mul]
    change Commute (relConst d a (Polynomial.aeval X p)) (tensorMk a d u)
    induction p using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C, AlgHom.commutes]; exact Algebra.commute_algebraMap_left c _
    | add p q hp hq => rw [map_add, map_add]; exact hp.add_left hq
    | monomial m c hm =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      exact hm.mul_left (by rw [Polynomial.aeval_X]; exact h)
  have hu := HAdic.extend_mul_sub_mul_extend_mem_closedSpan (F := F) (G := F) hF
    (expSeries (k := k) (Polynomial.X : Polynomial k))
  rw [extend_expSeries_of_apply F (y := X) (congrArg PowerSeries.C (Polynomial.aeval_X X))] at hu
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  exact (tensorMk_eq_tensorMk_iff).2 hu

/-- An element intertwining the values of two maps into series intertwines their extensions. -/
theorem semiconjBy_extend {A : Type*} [Ring A] [Algebra k A]
    {α β : A →ₐ[k] PowerSeries (⨂[k] _ : Fin n, Free I k)}
    {r : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (h : ∀ x, SemiconjBy (tensorMk a d r) (tensorMk a d (β x)) (tensorMk a d (α x)))
    (u : PowerSeries A) : SemiconjBy (tensorMk a d r) (tensorMk a d (HAdic.extend β u))
      (tensorMk a d (HAdic.extend α u)) := by
  have := HAdic.extend_mul_sub_mul_extend_mem_closedSpan (F := α) (G := β) (R := r)
    (fun x ↦ (tensorMk_eq_tensorMk_iff).1 (by rw [map_mul, map_mul]; exact (h x).eq.symm)) u
  have e := (tensorMk_eq_tensorMk_iff).2 this
  rw [map_mul, map_mul] at e
  exact e.symm

/-- Placing legs respects congruences modulo the relations. -/
theorem tensorMk_placeLegs_congr {m : ℕ} (σ : Fin m ↪ Fin n)
    {u v : PowerSeries (⨂[k] _ : Fin m, Free I k)} (h : tensorMk a d u = tensorMk a d v) :
    tensorMk a d (mapAlgHom (placeLegs σ) u) = tensorMk a d (mapAlgHom (placeLegs σ) v) := by
  rw [tensorMk_eq_tensorMk_iff] at h ⊢
  rw [← map_sub]
  exact HAdic.map_mem_closedSpan (mapAlgHom (placeLegs σ)).toRingHom
    (by simp [mapAlgHom_apply, PowerSeries.map_X])
    (by
      rintro _ ⟨i, r, hr, rfl⟩
      exact HAdic.subset_closedSpan _
        ⟨σ i, r, hr, (HAdic.mapAlgHom_placeLegs_legSeries σ i r).symm⟩) h

/-- A series in legs other than `l` commutes with the symbols in leg `l`. -/
theorem commute_symClass_placeLegs {m : ℕ} {σ : Fin m ↪ Fin n} {l : Fin n} (hl : ∀ i, σ i ≠ l)
    (x : Free I k) (u : PowerSeries (⨂[k] _ : Fin m, Free I k)) :
    Commute (symClass d a l x) (tensorMk a d (mapAlgHom (placeLegs σ) u)) := by
  rw [← tensorMk_legSeries_C]
  refine Commute.map (HAdic.commute_of_coeff fun i j ↦ ?_) (tensorMk a d)
  simp only [legSeries, mapAlgHom_apply, coeff_map, RingHom.coe_coe, coeff_C]
  split_ifs
  · exact (commute_placeLegs_single hl _ _).symm
  · rw [map_zero]; exact Commute.zero_left _

/-- An element intertwining the values of two maps out of a tensor power on every leg intertwines
their extensions. -/
theorem semiconjBy_extend_of_legs {m : ℕ}
    {α β : (⨂[k] _ : Fin m, Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin n, Free I k)}
    {r : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (h : ∀ i x, SemiconjBy (tensorMk a d r)
      (tensorMk a d (β (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin m ↦ Free I k) i x)))
      (tensorMk a d (α (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin m ↦ Free I k) i x))))
    (u : PowerSeries (⨂[k] _ : Fin m, Free I k)) :
    SemiconjBy (tensorMk a d r) (tensorMk a d (HAdic.extend β u))
      (tensorMk a d (HAdic.extend α u)) :=
  semiconjBy_extend (fun v ↦ semiconjBy_of_legs (α := (tensorMk a d).comp α)
    (β := (tensorMk a d).comp β) h v) u

/-- An element intertwining two comultiplications, placed on the legs which they fill, intertwines
their applications to a leg of the square. -/
theorem semiconjBy_extend_comul {α β : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    {r : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (h : ∀ x, SemiconjBy (tensorMk a d r) (tensorMk a d (β x)) (tensorMk a d (α x)))
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    SemiconjBy (tensorMk a d (HAdic.leg12 r)) (tensorMk a d (HAdic.extend (comulFirst β) u))
      (tensorMk a d (HAdic.extend (comulFirst α) u)) ∧
    SemiconjBy (tensorMk a d (HAdic.leg23 r)) (tensorMk a d (HAdic.extend (comulSecond β) u))
      (tensorMk a d (HAdic.extend (comulSecond α) u)) := by
  have hσ : ∀ (σ : Fin 2 ↪ Fin 3) (x : Free I k),
      SemiconjBy (tensorMk a d (mapAlgHom (placeLegs σ) r))
        (tensorMk a d (mapAlgHom (placeLegs σ) (β x)))
        (tensorMk a d (mapAlgHom (placeLegs σ) (α x))) := fun σ x ↦ by
    have e := tensorMk_placeLegs_congr σ (show tensorMk a d (r * β x) = tensorMk a d (α x * r) by
      rw [map_mul, map_mul]; exact (h x).eq)
    simp only [map_mul] at e
    exact e
  have hl : ∀ (σ : Fin 2 ↪ Fin 3) (l : Fin 3), (∀ i, σ i ≠ l) → ∀ x : Free I k,
      Commute (tensorMk a d (mapAlgHom (placeLegs σ) r)) (tensorMk a d (legSeries l (C x))) :=
    fun σ l hl x ↦ by
      rw [tensorMk_legSeries_C]
      exact (commute_symClass_placeLegs hl x r).symm
  constructor <;> refine semiconjBy_extend_of_legs (fun i x ↦ ?_) u <;>
    simp only [comulFirst, comulSecond, tensorPowerLift_single] <;> fin_cases i
  · exact hσ _ x
  · exact hl _ _ (by decide) x
  · exact hl _ _ (by decide) x
  · exact hσ _ x

omit [Algebra ℚ k] in
/-- Placing legs twice. -/
theorem mapAlgHom_placeLegs_placeLegs {m l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin n ↪ Fin l)
    (u : PowerSeries (⨂[k] _ : Fin m, Free I k)) :
    mapAlgHom (placeLegs τ) (mapAlgHom (placeLegs σ) u) =
      mapAlgHom (placeLegs (σ.trans τ)) u := by
  have e : (placeLegs (k := k) (A := Free I k) τ).comp (placeLegs σ) = placeLegs (σ.trans τ) :=
    PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
      simp [placeLegs, -PiTensorProduct.singleAlgHom_apply]
  refine PowerSeries.ext fun N ↦ ?_
  simp only [mapAlgHom_apply, coeff_map, RingHom.coe_coe]
  exact DFunLike.congr_fun e _

omit [Algebra ℚ k] in
/-- Placing an exchanged series is placing the series with the exchanged legs. -/
theorem placeLegs_flip (σ τ : Fin 2 ↪ Fin 3) (h : ∀ i, τ i = σ (![1, 0] i))
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    mapAlgHom (placeLegs σ) (HAdic.flip u) = mapAlgHom (placeLegs τ) u := by
  have e : τ = (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2).trans σ := DFunLike.ext _ _ h
  rw [HAdic.flip, mapAlgHom_placeLegs_placeLegs, ← e]

/-- The reversal of three legs. -/
def reverseLegs : Fin 3 ↪ Fin 3 := ⟨![2, 1, 0], by decide⟩

omit [Algebra ℚ k] in
/-- The opposite comultiplication in one leg of an exchanged series is the comultiplication in the
other leg of the series, with the three legs reversed. -/
theorem extend_comul_flip (Δ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    HAdic.extend (comulFirst (HAdic.flip.comp Δ)) (HAdic.flip u) =
      mapAlgHom (placeLegs reverseLegs) (HAdic.extend (comulSecond Δ) u) ∧
    HAdic.extend (comulSecond (HAdic.flip.comp Δ)) (HAdic.flip u) =
      mapAlgHom (placeLegs reverseLegs) (HAdic.extend (comulFirst Δ) u) := by
  rw [HAdic.flip, HAdic.extend_map_right, HAdic.extend_map_right, ← HAdic.extend_map_left,
    ← HAdic.extend_map_left]
  have hP : ∀ (σ τ : Fin 2 ↪ Fin 3) (v : PowerSeries (⨂[k] _ : Fin 2, Free I k)),
      (∀ i, (τ.trans reverseLegs) i = σ (![1, 0] i)) →
      mapAlgHom (placeLegs σ) (HAdic.flip v) =
        mapAlgHom (placeLegs reverseLegs) (mapAlgHom (placeLegs τ) v) := fun σ τ v h ↦
    (placeLegs_flip σ _ h v).trans (mapAlgHom_placeLegs_placeLegs τ _ v).symm
  have hleg : ∀ (p : Fin 3) (x : Free I k),
      mapAlgHom (placeLegs reverseLegs) (legSeries (k := k) p (constSeries k _ x)) =
        legSeries (k := k) (reverseLegs p) (constSeries k _ x) := fun p x ↦
    HAdic.mapAlgHom_placeLegs_legSeries _ _ _
  have hswap : ∀ (i : Fin 2) (x : Free I k), placeLegs (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2)
      (inLeg i x) = inLeg (![1, 0] i) x := fun i x ↦ tensorPowerLift_single _ _ i x
  constructor
  · refine congrArg (HAdic.extend · u) (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hswap]
    simp only [inLeg, comulFirst, comulSecond, tensorPowerLift_single]
    fin_cases i
    · exact (hleg 0 x).symm
    · exact hP ⟨![(0 : Fin 3), 1], by decide⟩ ⟨![(1 : Fin 3), 2], by decide⟩ (Δ x) (by decide)
  · refine congrArg (HAdic.extend · u) (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hswap]
    simp only [inLeg, comulFirst, comulSecond, tensorPowerLift_single]
    fin_cases i
    · exact hP ⟨![(1 : Fin 3), 2], by decide⟩ ⟨![(0 : Fin 3), 1], by decide⟩ (Δ x) (by decide)
    · exact (hleg 2 x).symm

section Cartan

variable [Fintype I] [DecidableEq I] (D : CartanDatum I)

variable (k) in
/-- The exponent of the Cartan factor in two legs. -/
def legExponent (p q : Fin n) : ⨂[k] _ : Fin n, Free I k :=
  ∑ l, ∑ m, drinfeldJimboCartan k D l m • (inLeg p (freeH l) * inLeg q (freeH m))

variable (k) in
/-- The Cartan factor in two legs. -/
def legCartan (p q : Fin n) : PowerSeries (⨂[k] _ : Fin n, Free I k) :=
  expSeries (k := k) (legExponent k D p q)

omit [Algebra ℚ k] [Fintype I] in
/-- The coefficients of the Cartan factor are symmetric. -/
theorem drinfeldJimboCartan_comm [Algebra ℚ k] [Fintype I] (l m : I) :
    drinfeldJimboCartan k D l m = drinfeldJimboCartan k D m l := by
  have hB : (Matrix.of fun i j ↦ ((D.d i : ℤ) * D.a i j : ℚ)).transpose =
      Matrix.of fun i j ↦ ((D.d i : ℤ) * D.a i j : ℚ) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact_mod_cast (D.symmetrizable i j).symm
  set B : Matrix I I ℚ := Matrix.of fun i j ↦ ((D.d i : ℤ) * D.a i j : ℚ)
  have h : B.transpose⁻¹ = B⁻¹ := by rw [hB]
  rw [← Matrix.transpose_nonsing_inv] at h
  have h := congrFun (congrFun h m) l
  rw [Matrix.transpose_apply] at h
  rw [drinfeldJimboCartan, drinfeldJimboCartan, h]
  congr 1
  ring

theorem legExponent_comm {p q : Fin n} (h : p ≠ q) : legExponent k D p q = legExponent k D q p := by
  rw [legExponent, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [drinfeldJimboCartan_comm, (commute_singleAlgHom h (freeH l) (freeH m)).eq]

theorem legCartan_comm {p q : Fin n} (h : p ≠ q) : legCartan k D p q = legCartan k D q p := by
  rw [legCartan, legCartan, legExponent_comm D h]

theorem placeLegs_legCartan {m : ℕ} (σ : Fin m ↪ Fin n) (p q : Fin m) :
    mapAlgHom (placeLegs σ) (legCartan k D p q) = legCartan k D (σ p) (σ q) := by
  rw [legCartan, mapAlgHom_expSeries_apply, legCartan]
  congr 1
  simp [legExponent, placeLegs, -PiTensorProduct.singleAlgHom_apply]

variable {D}

theorem commute_legExponent (p q p' q' : Fin n) :
    Commute (relConst d a (legExponent k D p q)) (relConst d a (legExponent k D p' q')) := by
  simp only [legExponent, map_sum, map_smul, map_mul]
  exact Commute.sum_left _ _ _ fun l _ ↦ Commute.sum_left _ _ _ fun m _ ↦
    Commute.sum_right _ _ _ fun l' _ ↦ Commute.sum_right _ _ _ fun m' _ ↦
      ((((commute_symClass_H d a p p' l l').mul_right (commute_symClass_H d a p q' l m')).mul_left
        ((commute_symClass_H d a q p' m l').mul_right
          (commute_symClass_H d a q q' m m'))).smul_left _).smul_right _

theorem tensorMk_legCartan_mul (p q p' q' : Fin n) :
    tensorMk a d (legCartan k D p q) * tensorMk a d (legCartan k D p' q') =
      tensorMk a d (expSeries (k := k) (legExponent k D p q + legExponent k D p' q')) := by
  rw [← map_mul]
  refine tensorMk_congr d a ?_
  simp only [legCartan, map_mul, mapAlgHom_expSeries_apply, map_add]
  exact (expSeries_add_of_commute (commute_legExponent p q p' q')).symm

theorem commute_legCartan (p q p' q' : Fin n) :
    Commute (tensorMk a d (legCartan k D p q)) (tensorMk a d (legCartan k D p' q')) := by
  rw [Commute, SemiconjBy, tensorMk_legCartan_mul, tensorMk_legCartan_mul, add_comm]

end Cartan

section Transport

variable [Fintype I] [DecidableEq I] (D : CartanDatum I) (w : List I)

variable (k) in
/-- The element `F R̃` with the legs exchanged. -/
def transportedRMatrix : PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  HAdic.flip (legCartan k D 0 1 * rootExpProd D.a (D.doubledScaling k) w)

theorem drinfeldJimboRSeries_eq_legCartan : drinfeldJimboRSeries k D w =
    rootExpProd D.a (D.doubledScaling k) w * legCartan k D 0 1 :=
  drinfeldJimboRSeries_eq D w

theorem flip_legCartan : HAdic.flip (legCartan k D (0 : Fin 2) 1) = legCartan k D 0 1 :=
  (placeLegs_legCartan D _ 0 1).trans (legCartan_comm D (by decide))

omit [Fintype I] in
theorem constantCoeff_rootExpProd {a : I → I → ℤ} {d : I → kˣ} (w : List I) :
    constantCoeff (rootExpProd a d w) = 1 := by
  rw [rootExpProd, map_list_prod, List.prod_eq_one]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
  exact constantCoeff_qExp _ _

/-- The exchanged element times the quasi-R-matrix is the Cartan factor. -/
theorem transportedRMatrix_mul_quasiRMatrix :
    transportedRMatrix k D w * quasiRMatrix D.a (D.doubledScaling k) w = legCartan k D 0 1 := by
  have hu : IsUnit (HAdic.flip (rootExpProd D.a (D.doubledScaling k) w)) :=
    (isUnit_iff_constantCoeff.2 (by rw [constantCoeff_rootExpProd]; exact isUnit_one)).map _
  have h := quasiRMatrix_mul_flip_rootExpProd D.a (D.doubledScaling k) w
  rw [transportedRMatrix, map_mul, flip_legCartan, mul_assoc]
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at h ⊢
  rw [Units.eq_inv_of_mul_eq_one_right h] at *
  simp

variable {D w} (hD : D.IsFiniteType)

include hD

/-- Conjugation by the Cartan factor carries Lyubashenko's comultiplication to the opposite of
that of Habiro and Le. -/
theorem legCartan_mul_drinfeldJimboComul (x : Free I k) :
    SemiconjBy (tensorMk D.a (D.doubledScaling k) (legCartan k D (0 : Fin 2) 1))
      (tensorMk D.a (D.doubledScaling k) (drinfeldJimboComul (D.doubledScaling k) x))
      (tensorMk D.a (D.doubledScaling k) (HAdic.flip (comul (D.doubledScaling k) x))) := by
  set d := D.doubledScaling k
  set F := tensorMk D.a d (legCartan k D (0 : Fin 2) 1)
  have heq : ∀ {u v}, u - v ∈ relationIdeal d D.a 2 → tensorMk D.a d u = tensorMk D.a d v :=
    fun h ↦ (tensorMk_eq_tensorMk_iff).2 h
  have hhalf : ∀ i, half d i = (D.d i : k) := fun i ↦ by
    rw [half, show (d i : k) = algebraMap ℚ k (2 * (D.d i : ℚ)) from rfl, ← map_mul,
      ← map_natCast (algebraMap ℚ k)]
    congr 1
    ring
  refine semiconjBy_of_symbols
    (α := (tensorMk D.a d).comp (HAdic.flip.comp (comul d)))
    (β := (tensorMk D.a d).comp (drinfeldJimboComul d)) (fun y ↦ ?_) x
  have hflip : ∀ (p : Fin 2) (u : PowerSeries (Free I k)),
      HAdic.flip (legSeries (k := k) p u) = legSeries (k := k) (![1, 0] p) u :=
    fun p u ↦ HAdic.mapAlgHom_placeLegs_legSeries _ p u
  rcases y with j | j | j <;>
    simp only [AlgHom.comp_apply, comul, drinfeldJimboComul, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, Sum.elim_inr, map_add, map_mul, hflip, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · rw [add_comm (tensorMk D.a d (legSeries 1 _))]
    refine SemiconjBy.add_right ?_ ?_ <;> rw [SemiconjBy, ← map_mul, ← map_mul] <;>
      exact heq (cartanExp_commute_H _ _ j)
  · have h0 := cartanExp_mul_left (d := d) (a := D.a) (drinfeldJimboCartan k D)
      (hasWeight_freeE (0 : Fin 2) j) (drinfeldJimboCartan_apply k D hD j).1
    have h1 := cartanExp_mul_right (d := d) (a := D.a) (drinfeldJimboCartan k D)
      (hasWeight_freeE (1 : Fin 2) j) (drinfeldJimboCartan_apply k D hD j).2
    rw [← hhalf] at h0 h1
    have h2 := cartanExp_commute_exp (d := d) (a := D.a) (drinfeldJimboCartan k D) (0 : Fin 2) j
      (-half d j)
    have hK : legSeries (k := k) (0 : Fin 2) (kSeries d j (-(freeH j : Free I k))) *
        legSeries 0 (expSeries (k := k) (half d j • freeH j)) = 1 := by
      rw [← map_mul, kSeries, smul_neg, expSeries_neg_mul, map_one]
    rw [neg_smul, ← smul_neg] at h2
    have e0 := heq h0
    have e1 := heq h1
    have e2 := heq h2
    simp only [map_mul] at e0 e1 e2
    change F * _ = _ * F at e0
    change F * _ = _ * F at e1
    change F * _ = _ * F at e2
    have eK := congrArg (tensorMk D.a d) hK
    rw [map_mul, map_one] at eK
    show F * _ = _ * F
    rw [add_mul, mul_add, kSeries, ← mul_assoc F, e0, e2, mul_assoc _ F, e1, ← mul_assoc,
      ← mul_assoc, show tensorMk D.a d (legSeries 0 (expSeries (k := k)
        (half d j • -(freeH j : Free I k)))) *
        tensorMk D.a d (legSeries 0 (expSeries (k := k) (half d j • freeH j))) = 1 from eK,
      one_mul]
    rw [← map_mul, ((HAdic.commute_of_coeff fun i m ↦ by
      simp only [legSeries, mapAlgHom_apply, coeff_map]
      exact commute_singleAlgHom (by decide : (0 : Fin 2) ≠ 1) _ _) :
        Commute (legSeries (k := k) (0 : Fin 2) (C (freeE j)))
          (legSeries (1 : Fin 2) (expSeries (k := k) (half d j • freeH j)))).eq, map_mul, kSeries,
      add_comm]
  · have h0 := cartanExp_mul_left (d := d) (a := D.a) (drinfeldJimboCartan k D)
      (hasWeight_freeF (0 : Fin 2) j) (t := -half d j) (j := j) fun m ↦ by
        simp only [neg_mul, Finset.sum_neg_distrib, (drinfeldJimboCartan_apply k D hD j).1 m, hhalf]
        split_ifs <;> simp
    have h1 := cartanExp_mul_right (d := d) (a := D.a) (drinfeldJimboCartan k D)
      (hasWeight_freeF (1 : Fin 2) j) (t := -half d j) (j := j) fun m ↦ by
        simp only [neg_mul, Finset.sum_neg_distrib, (drinfeldJimboCartan_apply k D hD j).2 m, hhalf]
        split_ifs <;> simp
    have h2 := cartanExp_commute_exp (d := d) (a := D.a) (drinfeldJimboCartan k D) (1 : Fin 2) j
      (half d j)
    rw [neg_smul, ← smul_neg] at h0 h1
    have hK : legSeries (k := k) (1 : Fin 2) (expSeries (k := k)
      (half d j • -(freeH j : Free I k))) *
        legSeries 1 (kSeries d j (freeH j)) = 1 := by
      rw [← map_mul, kSeries, smul_neg, expSeries_neg_mul, map_one]
    have e0 := heq h0
    have e1 := heq h1
    have e2 := heq h2
    simp only [map_mul] at e0 e1 e2
    change F * _ = _ * F at e0
    change F * _ = _ * F at e1
    change F * _ = _ * F at e2
    have eK := congrArg (tensorMk D.a d) hK
    rw [map_mul, map_one] at eK
    show F * _ = _ * F
    rw [add_mul, mul_add, kSeries, ← mul_assoc F, e0, e1, mul_assoc _ F, e2, ← mul_assoc,
      mul_assoc (tensorMk D.a d (legSeries 0 (C (freeF j)))),
      show tensorMk D.a d (legSeries 1 (expSeries (k := k)
        (half d j • -(freeH j : Free I k)))) *
        tensorMk D.a d (legSeries 1 (expSeries (k := k) (half d j • freeH j))) = 1 from eK,
      mul_one]
    rw [← map_mul _ (legSeries 0 (expSeries (k := k) _)), ((HAdic.commute_of_coeff fun i m ↦ by
      simp only [legSeries, mapAlgHom_apply, coeff_map]
      exact commute_singleAlgHom (by decide : (1 : Fin 2) ≠ 0) _ _) :
        Commute (legSeries (k := k) (1 : Fin 2) (C (freeF j)))
          (legSeries (0 : Fin 2) (expSeries (k := k) (half d j • -freeH j)))).eq.symm, map_mul,
      kSeries, add_comm]

/-- The Cartan factor carries the opposite of Lyubashenko's comultiplication to that of Habiro and
Le. -/
theorem legCartan_mul_flip_drinfeldJimboComul (x : Free I k) :
    SemiconjBy (tensorMk D.a (D.doubledScaling k) (legCartan k D (0 : Fin 2) 1))
      (tensorMk D.a (D.doubledScaling k)
        (HAdic.flip (drinfeldJimboComul (D.doubledScaling k) x)))
      (tensorMk D.a (D.doubledScaling k) (comul (D.doubledScaling k) x)) := by
  set d := D.doubledScaling k
  have h := tensorMk_placeLegs_congr (⟨![(1 : Fin 2), 0], by decide⟩ : Fin 2 ↪ Fin 2)
    (show tensorMk D.a d (legCartan k D 0 1 * drinfeldJimboComul d x) =
      tensorMk D.a d (HAdic.flip (comul d x) * legCartan k D 0 1) by
    rw [map_mul, map_mul]; exact (legCartan_mul_drinfeldJimboComul hD x).eq)
  change tensorMk D.a d (HAdic.flip _) = tensorMk D.a d (HAdic.flip _) at h
  rw [map_mul HAdic.flip, map_mul HAdic.flip, flip_legCartan, HAdic.flip_flip, map_mul,
    map_mul] at h
  exact h

variable (hR : ∃ Δ, IsUniversalRMatrixFor D.a (D.doubledScaling k)
  (drinfeldJimboComul (D.doubledScaling k)) (drinfeldJimboRMatrix k D w) Δ)

include hR

/-- The exchanged element intertwines the comultiplication with its opposite. -/
theorem transportedRMatrix_semiconj (x : Free I k) :
    SemiconjBy (tensorMk D.a (D.doubledScaling k) (transportedRMatrix k D w))
      (tensorMk D.a (D.doubledScaling k) (comul (D.doubledScaling k) x))
      (tensorMk D.a (D.doubledScaling k) (HAdic.flip (comul (D.doubledScaling k) x))) := by
  set d := D.doubledScaling k
  set F := tensorMk D.a d (legCartan k D (0 : Fin 2) 1)
  set R := tensorMk D.a d (rootExpProd D.a d w)
  have hF : ∀ x, SemiconjBy F (tensorMk D.a d (drinfeldJimboComul d x))
      (tensorMk D.a d (HAdic.flip (comul d x))) := legCartan_mul_drinfeldJimboComul hD
  have hflip : ∀ {u v}, tensorMk D.a d u = tensorMk D.a d v →
      tensorMk D.a d (HAdic.flip u) = tensorMk D.a d (HAdic.flip v) := fun h ↦
    tensorMk_placeLegs_congr _ h
  have hF' : SemiconjBy F (tensorMk D.a d (HAdic.flip (drinfeldJimboComul d x)))
      (tensorMk D.a d (comul d x)) := legCartan_mul_flip_drinfeldJimboComul hD x
  have hR' : R * F * tensorMk D.a d (drinfeldJimboComul d x) =
      tensorMk D.a d (HAdic.flip (drinfeldJimboComul d x)) * (R * F) := by
    have h := (tensorMk_eq_tensorMk_iff).2 ((isUniversalRMatrixFor_iff.1 hR).2.flip_comul_mul x)
    rw [drinfeldJimboRSeries_eq_legCartan, map_mul, map_mul, map_mul] at h
    exact h.symm
  obtain ⟨F', hFF', hF'F⟩ : ∃ F', F * F' = 1 ∧ F' * F = 1 :=
    ⟨tensorMk D.a d (expSeries (k := k) (-legExponent k D 0 1)),
      by rw [← map_mul, legCartan, expSeries_mul_neg, map_one],
      by rw [← map_mul, legCartan, expSeries_neg_mul, map_one]⟩
  have key : F * R * tensorMk D.a d (HAdic.flip (comul d x)) =
      tensorMk D.a d (comul d x) * (F * R) := by
    calc F * R * tensorMk D.a d (HAdic.flip (comul d x))
        = F * R * (tensorMk D.a d (HAdic.flip (comul d x)) * F) * F' := by
          rw [mul_assoc (F * R), mul_assoc _ F, hFF', mul_one]
      _ = F * (R * F * tensorMk D.a d (drinfeldJimboComul d x)) * F' := by
          rw [← (hF x).eq]; simp only [mul_assoc]
      _ = F * tensorMk D.a d (HAdic.flip (drinfeldJimboComul d x)) * R * (F * F') := by
          rw [hR']; simp only [mul_assoc]
      _ = _ := by rw [hFF', mul_one, hF'.eq, mul_assoc]
  have h := hflip (show tensorMk D.a d (legCartan k D 0 1 * rootExpProd D.a d w *
      HAdic.flip (comul d x)) = tensorMk D.a d (comul d x * (legCartan k D 0 1 *
        rootExpProd D.a d w)) by simpa only [map_mul] using key)
  rw [map_mul HAdic.flip, HAdic.flip_flip, map_mul HAdic.flip (comul d x)] at h
  simpa only [SemiconjBy, transportedRMatrix, map_mul] using h

omit hD in
/-- The product of q-exponentials commutes modulo the relations with `H ⊗ 1 + 1 ⊗ H`. -/
theorem commute_rootExpProd_sum_H (i : I) :
    Commute (symClass (D.doubledScaling k) D.a (0 : Fin 2) (freeH i) +
        symClass (D.doubledScaling k) D.a (1 : Fin 2) (freeH i))
      (tensorMk D.a (D.doubledScaling k) (rootExpProd D.a (D.doubledScaling k) w)) := by
  set d := D.doubledScaling k
  set F := tensorMk D.a d (legCartan k D (0 : Fin 2) 1)
  set R := tensorMk D.a d (rootExpProd D.a d w)
  set h := symClass d D.a (0 : Fin 2) (freeH i) + symClass d D.a (1 : Fin 2) (freeH i)
  have hF : Commute h F := by
    refine Commute.add_left ?_ ?_ <;>
    · rw [Commute, SemiconjBy, ← tensorMk_legSeries_C, ← map_mul, ← map_mul]
      exact ((tensorMk_eq_tensorMk_iff).2 (cartanExp_commute_H _ _ i)).symm
  have hΔ : tensorMk D.a d (drinfeldJimboComul d (freeH i)) = h := by
    simp [drinfeldJimboComul, freeH, h, tensorMk_legSeries_C]
  have hΔ' : tensorMk D.a d (HAdic.flip (drinfeldJimboComul d (freeH i))) = h := by
    simp only [drinfeldJimboComul, freeH, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_add,
      HAdic.flip, HAdic.mapAlgHom_placeLegs_legSeries, tensorMk_legSeries_C]
    simp [h, freeH, add_comm]
  have hR' : tensorMk D.a d (HAdic.flip (drinfeldJimboComul d (freeH i)) *
        drinfeldJimboRSeries k D w) =
      tensorMk D.a d (drinfeldJimboRSeries k D w * drinfeldJimboComul d (freeH i)) :=
    (tensorMk_eq_tensorMk_iff).2 ((isUniversalRMatrixFor_iff.1 hR).2.flip_comul_mul (freeH i))
  simp only [drinfeldJimboRSeries_eq_legCartan, map_mul, hΔ, hΔ'] at hR'
  have hu : IsUnit F := (show IsUnit (legCartan k D (0 : Fin 2) 1) from
    ⟨⟨_, _, expSeries_mul_neg (k := k) (legExponent k D (0 : Fin 2) 1),
      expSeries_neg_mul (k := k) _⟩, rfl⟩).map (tensorMk D.a d)
  refine hu.mul_left_injective ?_
  show h * R * F = R * h * F
  rw [mul_assoc, hR', mul_assoc, mul_assoc, hF.eq]

omit hD hR in
/-- The sum of the two Cartan exponents meeting in one leg commutes with the product of
q-exponentials in the other two. -/
theorem commute_exponent_rootExpProd (h : ∀ i, Commute (symClass (D.doubledScaling k) D.a
      (0 : Fin 2) (freeH i) + symClass (D.doubledScaling k) D.a (1 : Fin 2) (freeH i))
      (tensorMk D.a (D.doubledScaling k) (rootExpProd D.a (D.doubledScaling k) w)))
    (σ : Fin 2 ↪ Fin 3) {l : Fin 3} (hl : ∀ i, σ i ≠ l) :
    Commute
      (tensorMk D.a (D.doubledScaling k) (legCartan k D (σ 0) l) *
        tensorMk D.a (D.doubledScaling k) (legCartan k D (σ 1) l))
      (tensorMk D.a (D.doubledScaling k)
        (mapAlgHom (placeLegs σ) (rootExpProd D.a (D.doubledScaling k) w))) := by
  set d := D.doubledScaling k
  rw [tensorMk_legCartan_mul]
  refine commute_tensorMk_expSeries ?_
  simp only [legExponent, map_add, map_sum, map_smul, map_mul, ← Finset.sum_add_distrib,
    ← smul_add, ← add_mul]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦
    (Commute.mul_left ?_ (commute_symClass_placeLegs hl _ _)).smul_left _
  -- the commutation of the first two legs, placed along `σ`
  have e := tensorMk_placeLegs_congr σ (show tensorMk D.a d
      ((legSeries 0 (C (freeH i)) + legSeries 1 (C (freeH i))) * rootExpProd D.a d w) =
      tensorMk D.a d (rootExpProd D.a d w *
        (legSeries 0 (C (freeH i)) + legSeries 1 (C (freeH i)))) by
    simp only [map_mul, map_add, tensorMk_legSeries_C]
    exact (h i).eq)
  simp only [map_mul, map_add, HAdic.mapAlgHom_placeLegs_legSeries, tensorMk_legSeries_C] at e
  exact e

omit hD hR in
/-- The values of the two sides of the first hexagon on the Cartan factor. -/
theorem tensorMk_extend_comul_legCartan :
    tensorMk D.a (D.doubledScaling k) (HAdic.extend
        (comulFirst (drinfeldJimboComul (D.doubledScaling k))) (legCartan k D (0 : Fin 2) 1)) =
      tensorMk D.a (D.doubledScaling k) (legCartan k D (0 : Fin 3) 2) *
        tensorMk D.a (D.doubledScaling k) (legCartan k D (1 : Fin 3) 2) ∧
    tensorMk D.a (D.doubledScaling k) (HAdic.extend
        (comulSecond (drinfeldJimboComul (D.doubledScaling k))) (legCartan k D (0 : Fin 2) 1)) =
      tensorMk D.a (D.doubledScaling k) (legCartan k D (0 : Fin 3) 2) *
        tensorMk D.a (D.doubledScaling k) (legCartan k D (0 : Fin 3) 1) := by
  set d := D.doubledScaling k
  rw [tensorMk_legCartan_mul, tensorMk_legCartan_mul]
  have hΔ : ∀ i, drinfeldJimboComul d (freeH i) =
      C (inLeg (0 : Fin 2) (freeH i) + inLeg (1 : Fin 2) (freeH i)) := fun i ↦ by
    rw [map_add, ← legSeries_C_apply, ← legSeries_C_apply]
    exact FreeAlgebra.lift_ι_apply _ _
  constructor <;> refine congrArg (tensorMk D.a d) (extend_expSeries_of_apply _ ?_) <;>
    simp only [legExponent, map_sum, map_smul, map_mul, map_add, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [show comulFirst (drinfeldJimboComul d) (inLeg (0 : Fin 2) (freeH i)) =
        C (inLeg (0 : Fin 3) (freeH i) + inLeg (1 : Fin 3) (freeH i)) by
      rw [inLeg, comulFirst, tensorPowerLift_single, Matrix.cons_val_zero, AlgHom.comp_apply, hΔ]
      simp [mapAlgHom_apply, placeLegs, -PiTensorProduct.singleAlgHom_apply],
      show comulFirst (drinfeldJimboComul d) (inLeg (1 : Fin 2) (freeH j)) =
        C (inLeg (2 : Fin 3) (freeH j)) by
      rw [inLeg, comulFirst, tensorPowerLift_single]
      exact legSeries_C_apply _ _, ← map_mul]
    rw [smul_constant, ← map_add, ← smul_add, add_mul]
  · rw [show comulSecond (drinfeldJimboComul d) (inLeg (1 : Fin 2) (freeH j)) =
        C (inLeg (1 : Fin 3) (freeH j) + inLeg (2 : Fin 3) (freeH j)) by
      rw [inLeg, comulSecond, tensorPowerLift_single, Matrix.cons_val_one, Matrix.cons_val_zero,
        AlgHom.comp_apply, hΔ]
      simp [mapAlgHom_apply, placeLegs, -PiTensorProduct.singleAlgHom_apply],
      show comulSecond (drinfeldJimboComul d) (inLeg (0 : Fin 2) (freeH i)) =
        C (inLeg (0 : Fin 3) (freeH i)) by
      rw [inLeg, comulSecond, tensorPowerLift_single]
      exact legSeries_C_apply _ _, ← map_mul]
    rw [smul_constant, ← map_add, ← smul_add, mul_add, add_comm (inLeg _ _ * inLeg (1 : Fin 3) _)]

omit hD hR in
theorem isUnit_tensorMk_legCartan (p q : Fin n) :
    IsUnit (tensorMk D.a (D.doubledScaling k) (legCartan k D p q)) :=
  (show IsUnit (legCartan k D p q) from
    ⟨⟨_, _, expSeries_mul_neg (k := k) (legExponent k D p q), expSeries_neg_mul (k := k) _⟩,
      rfl⟩).map _

omit hD in
/-- The first comultiplication of `F R̃`, conjugated by the Cartan factor of its legs. -/
theorem legCartan_mul_extend_comulFirst :
    tensorMk D.a (D.doubledScaling k) (legCartan k D (0 : Fin 3) 1 *
        HAdic.extend (comulFirst (drinfeldJimboComul (D.doubledScaling k)))
          (legCartan k D (0 : Fin 2) 1 * rootExpProd D.a (D.doubledScaling k) w)) =
      tensorMk D.a (D.doubledScaling k)
        (HAdic.leg13 (legCartan k D (0 : Fin 2) 1 * rootExpProd D.a (D.doubledScaling k) w) *
          HAdic.leg23 (legCartan k D (0 : Fin 2) 1 * rootExpProd D.a (D.doubledScaling k) w) *
          legCartan k D (0 : Fin 3) 1) := by
  have hX := commute_exponent_rootExpProd (commute_rootExpProd_sum_H hR)
    (⟨![(0 : Fin 3), 2], by decide⟩ : Fin 2 ↪ Fin 3) (l := 1) (by decide)
  have hY := commute_exponent_rootExpProd (commute_rootExpProd_sum_H hR)
    (⟨![(1 : Fin 3), 2], by decide⟩ : Fin 2 ↪ Fin 3) (l := 0) (by decide)
  have hE := (tensorMk_eq_tensorMk_iff).2 (isUniversalRMatrixFor_iff.1 hR).2.comul_first
  simp only [drinfeldJimboRSeries_eq_legCartan, map_mul, HAdic.leg13, HAdic.leg23,
    placeLegs_legCartan, tensorMk_extend_comul_legCartan.1, Function.Embedding.coeFn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hX hY hE ⊢
  rw [legCartan_comm D (show (2 : Fin 3) ≠ 1 by decide)] at hX
  rw [legCartan_comm D (show (1 : Fin 3) ≠ 0 by decide),
    legCartan_comm D (show (2 : Fin 3) ≠ 0 by decide), (commute_legCartan _ _ _ _).eq] at hY
  exact hexagon_conj (isUnit_tensorMk_legCartan _ _) (isUnit_tensorMk_legCartan _ _)
    (commute_legCartan _ _ _ _) hY hX (commute_legCartan _ _ _ _) hE

omit hD in
/-- The second comultiplication of `F R̃`, conjugated by the Cartan factor of its legs. -/
theorem legCartan_mul_extend_comulSecond :
    tensorMk D.a (D.doubledScaling k) (legCartan k D (1 : Fin 3) 2 *
        HAdic.extend (comulSecond (drinfeldJimboComul (D.doubledScaling k)))
          (legCartan k D (0 : Fin 2) 1 * rootExpProd D.a (D.doubledScaling k) w)) =
      tensorMk D.a (D.doubledScaling k)
        (HAdic.leg13 (legCartan k D (0 : Fin 2) 1 * rootExpProd D.a (D.doubledScaling k) w) *
          HAdic.leg12 (legCartan k D (0 : Fin 2) 1 * rootExpProd D.a (D.doubledScaling k) w) *
          legCartan k D (1 : Fin 3) 2) := by
  have hX := commute_exponent_rootExpProd (commute_rootExpProd_sum_H hR)
    (⟨![(0 : Fin 3), 2], by decide⟩ : Fin 2 ↪ Fin 3) (l := 1) (by decide)
  have hY := commute_exponent_rootExpProd (commute_rootExpProd_sum_H hR)
    (⟨![(0 : Fin 3), 1], by decide⟩ : Fin 2 ↪ Fin 3) (l := 2) (by decide)
  have hE := (tensorMk_eq_tensorMk_iff).2 (isUniversalRMatrixFor_iff.1 hR).2.comul_second
  simp only [drinfeldJimboRSeries_eq_legCartan, map_mul, HAdic.leg13, HAdic.leg12,
    placeLegs_legCartan, tensorMk_extend_comul_legCartan.2, Function.Embedding.coeFn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hX hY hE ⊢
  rw [legCartan_comm D (show (2 : Fin 3) ≠ 1 by decide), (commute_legCartan _ _ _ _).eq] at hX
  exact hexagon_conj (isUnit_tensorMk_legCartan _ _) (isUnit_tensorMk_legCartan _ _)
    (commute_legCartan _ _ _ _) hY hX (commute_legCartan _ _ _ _) hE

/-- The exchanged element satisfies both hexagon identities. -/
theorem transportedRMatrix_hexagons :
    tensorMk D.a (D.doubledScaling k) (HAdic.extend (comulFirst (comul (D.doubledScaling k)))
        (transportedRMatrix k D w)) =
      tensorMk D.a (D.doubledScaling k)
        (HAdic.leg13 (transportedRMatrix k D w) * HAdic.leg23 (transportedRMatrix k D w)) ∧
    tensorMk D.a (D.doubledScaling k) (HAdic.extend (comulSecond (comul (D.doubledScaling k)))
        (transportedRMatrix k D w)) =
      tensorMk D.a (D.doubledScaling k)
        (HAdic.leg13 (transportedRMatrix k D w) * HAdic.leg12 (transportedRMatrix k D w)) := by
  obtain ⟨hi₁, hi₂⟩ := semiconjBy_extend_comul (α := comul (D.doubledScaling k))
    (β := HAdic.flip.comp (drinfeldJimboComul (D.doubledScaling k)))
    (r := legCartan k D (0 : Fin 2) 1)
    (fun x ↦ legCartan_mul_flip_drinfeldJimboComul hD x) (transportedRMatrix k D w)
  have h₁ := tensorMk_placeLegs_congr reverseLegs (legCartan_mul_extend_comulFirst hR)
  have h₂ := tensorMk_placeLegs_congr reverseLegs (legCartan_mul_extend_comulSecond hR)
  rw [transportedRMatrix] at hi₁ hi₂ ⊢
  generalize legCartan k D (0 : Fin 2) 1 * rootExpProd D.a (D.doubledScaling k) w = S at *
  obtain ⟨e₁, e₂⟩ := extend_comul_flip (drinfeldJimboComul (D.doubledScaling k)) S
  simp only [HAdic.leg12, HAdic.leg23, placeLegs_legCartan, Function.Embedding.coeFn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hi₁ hi₂
  simp only [map_mul, HAdic.leg12, HAdic.leg13, HAdic.leg23, placeLegs_legCartan,
    mapAlgHom_placeLegs_placeLegs] at h₁ h₂ ⊢
  constructor
  · refine (isUnit_tensorMk_legCartan (D := D) (0 : Fin 3) 1).mul_left_injective ?_
    refine hi₁.eq.symm.trans ?_
    rw [← e₁, legCartan_comm D (show reverseLegs 1 ≠ reverseLegs 2 by decide)] at h₂
    rw [placeLegs_flip _ ((⟨![(0 : Fin 3), 2], by decide⟩ : Fin 2 ↪ Fin 3).trans reverseLegs)
        (by decide), placeLegs_flip _
      ((⟨![(0 : Fin 3), 1], by decide⟩ : Fin 2 ↪ Fin 3).trans reverseLegs) (by decide)]
    exact h₂
  · refine (isUnit_tensorMk_legCartan (D := D) (1 : Fin 3) 2).mul_left_injective ?_
    refine hi₂.eq.symm.trans ?_
    rw [← e₂, legCartan_comm D (show reverseLegs 0 ≠ reverseLegs 1 by decide)] at h₁
    rw [placeLegs_flip _ ((⟨![(0 : Fin 3), 2], by decide⟩ : Fin 2 ↪ Fin 3).trans reverseLegs)
        (by decide), placeLegs_flip _
      ((⟨![(1 : Fin 3), 2], by decide⟩ : Fin 2 ↪ Fin 3).trans reverseLegs) (by decide)]
    exact h₁

/-- The transport: the exchanged element is a universal R-matrix for the comultiplication of
Habiro and Le. -/
theorem isUniversalRMatrixFor_transportedRMatrix :
    ∃ Δ, IsUniversalRMatrixFor D.a (D.doubledScaling k) (comul (D.doubledScaling k))
      (tensorMk D.a (D.doubledScaling k) (transportedRMatrix k D w)) Δ := by
  set d := D.doubledScaling k
  have hflip : ∀ x, HAdic.flip (comul d x) * transportedRMatrix k D w -
      transportedRMatrix k D w * comul d x ∈ relationIdeal d D.a 2 := fun x ↦
    (tensorMk_eq_tensorMk_iff).1 (by
      rw [map_mul, map_mul]; exact (transportedRMatrix_semiconj hD hR x).eq.symm)
  refine isUniversalRMatrixFor_iff.2
    ⟨fun r hr ↦ extend_comul_rel (fun i j ↦ ?_) D.a_self (fun i j h ↦ D.a_nonpos h) hr,
      ?_, hflip, (tensorMk_eq_tensorMk_iff).1 (transportedRMatrix_hexagons hD hR).1,
      (tensorMk_eq_tensorMk_iff).1 (transportedRMatrix_hexagons hD hR).2⟩
  · simpa [neg_mul] using doubledScaling_neg_symm (k := k) D i j
  · obtain ⟨R', h₁, h₂⟩ := isUnit_iff_exists.1
      ((isUnit_iff_constantCoeff.2 (by
        rw [map_mul, constantCoeff_rootExpProd, mul_one]
        simp [legCartan, expSeries, ← coeff_zero_eq_constantCoeff_apply]) :
          IsUnit (legCartan k D (0 : Fin 2) 1 * rootExpProd D.a d w)).map HAdic.flip)
    refine ⟨R', ?_, ?_⟩
    · rw [show transportedRMatrix k D w * R' = 1 from h₁, sub_self]; exact zero_mem _
    · rw [show R' * transportedRMatrix k D w = 1 from h₂, sub_self]; exact zero_mem _

end Transport

end Canon.FormalQuantumGroup

end
