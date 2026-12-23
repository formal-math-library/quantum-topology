import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.QuasiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio

/-!
# Change of coefficients in the quantum group over formal power series

A map of `ℚ`-algebras which sends scalings `d` to scalings `d'` sends symbols to symbols, and with
them the relations, the comultiplication, the symmetries, the quasi-R-matrix and the Cartan
factor to those of `d'`.

## Main definitions

* `Canon.FormalQuantumGroup.freeChange`: the change of coefficients of the free algebra.
* `Canon.FormalQuantumGroup.powerChange`: that of its tensor powers.
* `Canon.FormalQuantumGroup.seriesChange`: that of series over a tensor power.

## Main results

* `Canon.FormalQuantumGroup.seriesChange_mem_relationIdeal`: relations go to relations.
* `Canon.FormalQuantumGroup.seriesChange_quasiRMatrix`: the quasi-R-matrix.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k k' : Type*} [CommRing k] [CommRing k'] (f : k →+* k')

variable (I) in
/-- The change of coefficients of the free algebra on the symbols. -/
def freeChange : Free I k →+* Free I k' :=
  letI : Algebra k k' := f.toAlgebra
  (FreeAlgebra.lift k (FreeAlgebra.ι k') : Free I k →ₐ[k] Free I k').toRingHom

theorem freeChange_algebraMap (r : k) :
    freeChange I f (algebraMap k _ r) = algebraMap k' _ (f r) := by
  let _ : Algebra k k' := f.toAlgebra
  exact AlgHom.commutes (FreeAlgebra.lift k (FreeAlgebra.ι k') : Free I k →ₐ[k] Free I k') r

@[simp]
theorem freeChange_ι (x : I ⊕ I ⊕ I) :
    freeChange I f (FreeAlgebra.ι k x) = FreeAlgebra.ι k' x :=
  let _ : Algebra k k' := f.toAlgebra
  FreeAlgebra.lift_ι_apply (R := k) _ x

@[simp]
theorem freeChange_freeH (i : I) : freeChange I f (freeH i) = freeH i := freeChange_ι f _

@[simp]
theorem freeChange_freeE (i : I) : freeChange I f (freeE i) = freeE i := freeChange_ι f _

@[simp]
theorem freeChange_freeF (i : I) : freeChange I f (freeF i) = freeF i := freeChange_ι f _

@[simp]
theorem freeChange_smul (r : k) (x : Free I k) :
    freeChange I f (r • x) = f r • freeChange I f x := by
  rw [Algebra.smul_def, map_mul, freeChange_algebraMap, Algebra.smul_def]

variable (I) in
/-- The change of coefficients of a tensor power of the symbols. -/
def powerChange (n : ℕ) : (⨂[k] _ : Fin n, Free I k) →+* ⨂[k'] _ : Fin n, Free I k' :=
  tensorPowerChange (freeChange I f) (freeChange_algebraMap f) n

variable (I) in
/-- The change of coefficients of series over a tensor power of the symbols. -/
def seriesChange (n : ℕ) :
    PowerSeries (⨂[k] _ : Fin n, Free I k) →+* PowerSeries (⨂[k'] _ : Fin n, Free I k') :=
  PowerSeries.map (powerChange I f n)

variable {f} {n : ℕ}

@[simp]
theorem seriesChange_legSeries (i : Fin n) (u : PowerSeries (Free I k)) :
    seriesChange I f n (legSeries i u) = legSeries i (PowerSeries.map (freeChange I f) u) :=
  map_tensorPowerChange_legSeries _ _ i u

/-- Changes of coefficients commute with placing legs. -/
theorem seriesChange_placeLegs {m : ℕ} (σ : Fin m ↪ Fin n)
    (u : PowerSeries (⨂[k] _ : Fin m, Free I k)) :
    seriesChange I f n (mapAlgHom (placeLegs σ) u) =
      mapAlgHom (placeLegs σ) (seriesChange I f m u) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [seriesChange, mapAlgHom_apply, coeff_map]
  exact tensorPowerChange_placeLegs _ _ σ _

theorem seriesChange_flip (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    seriesChange I f 2 (HAdic.flip u) = HAdic.flip (seriesChange I f 2 u) :=
  seriesChange_placeLegs _ u

/-- A map of tensor squares into series that agrees with one over the new coefficients on the two
legs agrees with it throughout. -/
theorem seriesChange_pair {m : ℕ}
    {α : (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin m, Free I k)}
    {α' : (⨂[k'] _ : Fin 2, Free I k') →ₐ[k'] PowerSeries (⨂[k'] _ : Fin m, Free I k')}
    (h : ∀ i x, seriesChange I f m
        (α (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) i x)) =
      α' (PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin 2 ↦ Free I k') i
        (freeChange I f x)))
    (u : ⨂[k] _ : Fin 2, Free I k) : seriesChange I f m (α u) = α' (powerChange I f 2 u) := by
  refine DFunLike.congr_fun (tensorPower_ringHom_ext (f := f)
    (F := (seriesChange I f m).comp α.toRingHom) (G := α'.toRingHom.comp (powerChange I f 2))
    (fun r ↦ ?_) (fun r ↦ ?_) fun i x ↦ ?_) u
  · show seriesChange I f m (α _) = _
    rw [AlgHom.commutes]
    simp only [seriesChange, PowerSeries.algebraMap_apply, PowerSeries.map_C, powerChange,
      tensorPowerChange_algebraMap]
  · exact (congrArg _ (tensorPowerChange_algebraMap _ _ r)).trans (AlgHom.commutes α' _)
  · simpa [powerChange, -PiTensorProduct.singleAlgHom_apply] using h i x

/-- Two ring maps out of the free algebra agree if they agree on the scalars and the symbols. -/
theorem free_ringHom_ext {B : Type*} [Ring B] [Algebra k' B] {F G : Free I k →+* B}
    (hF : ∀ r, F (algebraMap k _ r) = algebraMap k' B (f r))
    (hG : ∀ r, G (algebraMap k _ r) = algebraMap k' B (f r))
    (h : ∀ x, F (FreeAlgebra.ι k x) = G (FreeAlgebra.ι k x)) : F = G := by
  let _ : Algebra k B := ((algebraMap k' B).comp f).toAlgebra' fun r x ↦ Algebra.commutes (f r) x
  let F' : Free I k →ₐ[k] B := { F with commutes' := hF }
  let G' : Free I k →ₐ[k] B := { G with commutes' := hG }
  have e : F' = G' := FreeAlgebra.hom_ext (funext h)
  exact RingHom.ext fun x ↦ DFunLike.congr_fun e x

/-- A map of the symbols into series that agrees with one over the new coefficients on the
symbols agrees with it throughout. -/
theorem change_symbols {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k' B']
    (G : B →+* B') (hG : ∀ r, G (algebraMap k B r) = algebraMap k' B' (f r))
    {α : Free I k →ₐ[k] PowerSeries B} {α' : Free I k' →ₐ[k'] PowerSeries B'}
    (h : ∀ x, PowerSeries.map G (α (FreeAlgebra.ι k x)) = α' (FreeAlgebra.ι k' x))
    (u : Free I k) : PowerSeries.map G (α u) = α' (freeChange I f u) := by
  refine DFunLike.congr_fun (free_ringHom_ext (f := f)
    (F := (PowerSeries.map G).comp α.toRingHom) (G := α'.toRingHom.comp (freeChange I f))
    (fun r ↦ ?_) (fun r ↦ ?_) fun x ↦ ?_) u
  · show PowerSeries.map G (α _) = _
    rw [AlgHom.commutes]
    simp only [PowerSeries.algebraMap_apply, PowerSeries.map_C, hG]
  · exact (congrArg _ (freeChange_algebraMap f r)).trans (AlgHom.commutes α' _)
  · simpa using h x

theorem seriesChange_algebraMap (r : k) :
    powerChange I f n (algebraMap k _ r) = algebraMap k' _ (f r) :=
  tensorPowerChange_algebraMap _ _ r

section Series

variable {A A' : Type*} [Ring A] [Algebra k A] [Ring A'] [Algebra k' A'] (g : A →+* A')

theorem map_scalarSeries_change (hg : ∀ r, g (algebraMap k A r) = algebraMap k' A' (f r))
    (s : PowerSeries k) :
    PowerSeries.map g (scalarSeries (A := A) s) = scalarSeries (PowerSeries.map f s) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp [scalarSeries, hg]

theorem map_divX (u : PowerSeries A) : PowerSeries.map g (divX u) = divX (PowerSeries.map g u) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp [divX]

variable [Algebra ℚ k] [Algebra ℚ k']

theorem map_expSeries_change (hg : ∀ r, g (algebraMap k A r) = algebraMap k' A' (f r)) (x : A) :
    PowerSeries.map g (expSeries (k := k) x) = expSeries (k := k') (g x) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp [expSeries, Algebra.smul_def, hg, RingHom.map_rat_algebraMap]

variable {d : I → kˣ} {d' : I → k'ˣ}

theorem map_half (hd : ∀ i, f (d i : k) = d' i) (i : I) : f (half d i) = half d' i := by
  simp [half, map_mul, hd, RingHom.map_rat_algebraMap]

theorem map_q_change (hd : ∀ i, f (d i : k) = d' i) (i : I) :
    Units.map (PowerSeries.map f : PowerSeries k →* PowerSeries k') (q d i) = q d' i := by
  ext N
  simp [q, QuantumGroup.formalExp, coeff_rescale, coeff_exp, map_half hd,
    RingHom.map_rat_algebraMap]

theorem map_q_zpow_change (hd : ∀ i, f (d i : k) = d' i) (i : I) (z : ℤ) :
    PowerSeries.map f ((q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k) =
      ((q d' i ^ z : (PowerSeries k')ˣ) : PowerSeries k') := by
  rw [← map_q_change hd, ← map_zpow]
  rfl

theorem map_qDiff_change (hd : ∀ i, f (d i : k) = d' i) (i : I) :
    PowerSeries.map f (qDiff d i) = qDiff d' i := by
  rw [qDiff, qDiff, map_sub, ← zpow_one (q d i), ← zpow_one (q d' i), ← zpow_neg, ← zpow_neg,
    map_q_zpow_change hd, map_q_zpow_change hd]

variable (hd : ∀ i, f (d i : k) = d' i)
  (hg : ∀ r, g (algebraMap k A r) = algebraMap k' A' (f r))

include hd hg

theorem map_kSeries_change (i : I) (h : A) :
    PowerSeries.map g (kSeries (k := k) d i h) = kSeries (k := k') d' i (g h) := by
  rw [kSeries, map_expSeries_change g hg, kSeries, Algebra.smul_def, map_mul, hg, map_half hd,
    Algebra.smul_def]

theorem map_kRatio_change (i : I) (h : A) :
    PowerSeries.map g (kRatio (k := k) d i h) = kRatio (k := k') d' i (g h) := by
  have hinv : PowerSeries.map f (invOfUnit (divX (qDiff d i)) (d i)) =
      invOfUnit (divX (qDiff d' i)) (d' i) := by
    refine left_inv_eq_right_inv (a := divX (qDiff d' i)) ?_
      (mul_invOfUnit _ _ (constantCoeff_divX_qDiff d' i))
    rw [← map_qDiff_change hd, ← map_divX, ← map_mul, invOfUnit_mul _ _
      (constantCoeff_divX_qDiff d i), map_one]
  rw [kRatio, kRatio, ← qDiff, ← qDiff, map_mul, map_scalarSeries_change g hg, hinv, map_divX,
    map_sub, map_kSeries_change g hd hg, map_kSeries_change g hd hg, map_neg]

theorem map_serre_change (a : I → I → ℤ) (x : I → PowerSeries A) (i j : I) :
    PowerSeries.map g (serre (k := k) d a x i j) =
      serre (k := k') d' a (fun l ↦ PowerSeries.map g (x l)) i j := by
  simp only [serre, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_scalarSeries_change g hg, map_scalarSeries_change g hg, map_neg, map_one, map_qBinom,
    map_q_change hd]

end Series

section Objects

variable [Algebra ℚ k] [Algebra ℚ k'] {d : I → kˣ} {d' : I → k'ˣ} {a : I → I → ℤ}
  (hd : ∀ i, f (d i : k) = d' i)

include hd

/-- Changes of coefficients send relators to relators. -/
theorem Rel.change {r : PowerSeries (Free I k)} (h : Rel d a r) :
    Rel d' a (PowerSeries.map (freeChange I f) r) := by
  cases h with
  | H_H i j => simpa using Rel.H_H (d := d') (a := a) i j
  | H_E i j => simpa using Rel.H_E (d := d') (a := a) i j
  | H_F i j => simpa using Rel.H_F (d := d') (a := a) i j
  | E_F i j =>
    have := Rel.E_F (d := d') (a := a) i j
    rw [map_sub, apply_ite (PowerSeries.map (freeChange I f)), map_zero,
      map_kRatio_change _ hd (freeChange_algebraMap f), freeChange_freeH]
    simpa using this
  | serre_E i j h =>
    rw [map_serre_change _ hd (freeChange_algebraMap f)]
    simpa using Rel.serre_E (d := d') (a := a) i j h
  | serre_F i j h =>
    rw [map_serre_change _ hd (freeChange_algebraMap f)]
    simpa using Rel.serre_F (d := d') (a := a) i j h

/-- Changes of coefficients send the ideal of relations into the ideal of relations. -/
theorem seriesChange_mem_relationIdeal {u : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hu : u ∈ relationIdeal d a n) : seriesChange I f n u ∈ relationIdeal d' a n :=
  HAdic.map_mem_closedSpan_of_forall _ (by
    rintro _ ⟨i, r, hr, rfl⟩
    rw [show PowerSeries.map (powerChange I f n) (legSeries i r) =
      legSeries i (PowerSeries.map (freeChange I f) r) from seriesChange_legSeries i r]
    exact HAdic.subset_closedSpan _ ⟨i, _, hr.change hd, rfl⟩) hu

theorem seriesChange_comul (x : Free I k) :
    seriesChange I f 2 (comul d x) = comul d' (freeChange I f x) := by
  refine change_symbols (powerChange I f 2) seriesChange_algebraMap (fun y ↦ ?_) x
  rcases y with i | i | i <;>
    simp only [comul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, map_add, map_mul] <;>
    rw [← seriesChange] <;>
    simp [map_kSeries_change _ hd (freeChange_algebraMap f)]

theorem seriesChange_comulFirst (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    seriesChange I f 3 (HAdic.extend (comulFirst (comul d)) u) =
      HAdic.extend (comulFirst (comul d')) (seriesChange I f 2 u) := by
  refine HAdic.map_extend _ _ (seriesChange_pair fun i x ↦ ?_) u
  fin_cases i
  · simp [comulFirst, -PiTensorProduct.singleAlgHom_apply, seriesChange_placeLegs,
      seriesChange_comul hd]
  · simp [comulFirst, constSeries, -PiTensorProduct.singleAlgHom_apply]

theorem seriesChange_comulSecond (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    seriesChange I f 3 (HAdic.extend (comulSecond (comul d)) u) =
      HAdic.extend (comulSecond (comul d')) (seriesChange I f 2 u) := by
  refine HAdic.map_extend _ _ (seriesChange_pair fun i x ↦ ?_) u
  fin_cases i
  · simp [comulSecond, constSeries, -PiTensorProduct.singleAlgHom_apply]
  · simp [comulSecond, -PiTensorProduct.singleAlgHom_apply, seriesChange_placeLegs,
      seriesChange_comul hd]

theorem map_invFactorial (i : I) (m : ℕ) :
    PowerSeries.map f (invFactorial d i m) = invFactorial d' i m := by
  have hu : IsUnit (qFactorial (q d i) m) := by
    rw [isUnit_iff_constantCoeff, map_qFactorial]
    rw [show Units.map ((constantCoeff (R := k) : PowerSeries k →+* k) : PowerSeries k →* k)
        (q d i) = 1 from Units.ext (by
      simp [q, QuantumGroup.formalExp, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
        -coeff_zero_eq_constantCoeff])]
    refine IsUnit.prod_iff.2 fun j _ ↦ ?_
    rw [qInt_natCast]
    simpa [qNat] using (IsUnit.mk0 _ (Nat.cast_add_one_ne_zero (R := ℚ) j)).map (algebraMap ℚ k)
  rw [invFactorial, invFactorial, ← map_q_change hd i, ← map_qFactorial]
  refine (left_inv_eq_right_inv ?_ (Ring.mul_inverse_cancel _ (hu.map (PowerSeries.map f))))
  rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem change_braidSymmetry (i : I) (x : Free I k) :
    PowerSeries.map (freeChange I f) (braidSymmetry a d i x) =
      braidSymmetry a d' i (freeChange I f x) := by
  refine change_symbols (freeChange I f) (freeChange_algebraMap f) (fun y ↦ ?_) x
  rcases y with j | j | j <;>
    simp only [braidSymmetry, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
  · simp [Int.cast_smul_eq_zsmul]
  all_goals split_ifs
  · simp [map_kSeries_change _ hd (freeChange_algebraMap f)]
  · simp only [map_sum, map_mul, map_scalarSeries_change _ (freeChange_algebraMap f),
      map_pow, map_neg, map_one, map_invFactorial hd, map_q_zpow_change hd]
    simp
  · simp [map_kSeries_change _ hd (freeChange_algebraMap f)]
  · simp only [map_sum, map_mul, map_scalarSeries_change _ (freeChange_algebraMap f),
      map_pow, map_neg, map_one, map_invFactorial hd, map_q_zpow_change hd]
    simp

omit [Fintype I] in
theorem change_braidWord (w : List I) (x : Free I k) :
    PowerSeries.map (freeChange I f) (braidWord a d w x) =
      braidWord a d' w (freeChange I f x) := by
  induction w generalizing x with
  | nil => simp [braidWord, constSeries]
  | cons i w ih =>
    simp only [braidWord, List.foldr_cons, AlgHom.comp_apply] at ih ⊢
    rw [HAdic.map_extend _ _ (fun y ↦ change_braidSymmetry hd i y), ih]

omit [Fintype I] in
theorem seriesChange_quasiRTerm (w : List I) (m : Fin w.length → ℕ) :
    seriesChange I f 2 (quasiRTerm a d w m) = quasiRTerm a d' w m := by
  simp only [quasiRTerm, map_mul, seriesChange_legSeries, map_list_prod, List.map_reverse,
    List.map_ofFn, Function.comp_def, map_pow, change_braidWord hd, freeChange_freeE,
    freeChange_freeF]
  congr 1
  rw [seriesChange, map_scalarSeries_change _ seriesChange_algebraMap]
  simp only [map_prod, map_mul, map_pow, map_neg, map_one, map_invFactorial hd,
    map_q_zpow_change hd, map_sub, ← map_q_change hd]
  rfl

omit [Fintype I] in
/-- Changes of coefficients send the quasi-R-matrix to the quasi-R-matrix. -/
theorem seriesChange_quasiRMatrix (w : List I) :
    seriesChange I f 2 (quasiRMatrix a d w) = quasiRMatrix a d' w := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [quasiRMatrix, seriesChange, coeff_map, coeff_mk, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← seriesChange_quasiRTerm hd, seriesChange, coeff_map]

omit [DecidableEq I] hd in
theorem seriesChange_cartanFactor {C : Matrix I I k} {C' : Matrix I I k'}
    (hC : ∀ i j, f (C i j) = C' i j) :
    seriesChange I f 2 (cartanFactor C) = cartanFactor C' := by
  rw [seriesChange, cartanFactor, map_expSeries_change _ seriesChange_algebraMap, cartanFactor]
  congr 1
  rw [powerChange, tensorPowerChange_smul, RingHom.map_rat_algebraMap]
  simp only [map_sum, tensorPowerChange_smul, hC, map_mul, cartanPair, tensorPowerChange_single,
    freeChange_freeH]

end Objects

end Canon.FormalQuantumGroup

end
