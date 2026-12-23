import Canon.AlgebraicGeometry.IndScheme.FormallySmooth
import Mathlib.RingTheory.Bialgebra.Basic

noncomputable section

open Polynomial TensorProduct AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.IndScheme.FormallySmooth

section Ga

variable (R : Type*) [CommRing R]

/-- The comultiplication `t ↦ t ⊗ 1 + 1 ⊗ t` of `𝔾_a = Spec R[t]`. -/
def gaComul : R[X] →ₐ[R] R[X] ⊗[R] R[X] := aeval (X ⊗ₜ 1 + 1 ⊗ₜ X)

/-- The counit `t ↦ 0` of `𝔾_a`. -/
def gaCounit : R[X] →ₐ[R] R := aeval 0

/-- The antipode `t ↦ -t` of `𝔾_a`. -/
def gaAntipode : R[X] →ₐ[R] R[X] := aeval (-X)

/-- The bialgebra `R[t]` of `𝔾_a`, `t` primitive. -/
instance gaBialgebra : Bialgebra R R[X] :=
  Bialgebra.ofAlgHom (gaComul R) (gaCounit R)
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, gaComul, aeval_X, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, map_one]
      rw [Algebra.TensorProduct.one_def]
      simp only [add_tmul, tmul_add, map_add, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.assoc_tmul, add_assoc])
    (by
      apply Polynomial.algHom_ext
      simp [gaComul, gaCounit])
    (by
      apply Polynomial.algHom_ext
      simp [gaComul, gaCounit])

lemma ga_comul_X : Coalgebra.comul (R := R) (X : R[X]) = X ⊗ₜ 1 + 1 ⊗ₜ X := by
  change gaComul R X = _
  simp [gaComul]

lemma ga_counit_X : Coalgebra.counit (R := R) (X : R[X]) = 0 := by
  change gaCounit R X = _
  simp [gaCounit]

/-- The Hopf algebra `R[t]` of `𝔾_a`. -/
instance gaHopfAlgebra : HopfAlgebra R R[X] :=
  HopfAlgebra.ofAlgHom (gaAntipode R)
    (by
      apply Polynomial.algHom_ext
      simp [ga_comul_X, ga_counit_X, gaAntipode])
    (by
      apply Polynomial.algHom_ext
      simp [ga_comul_X, ga_counit_X, gaAntipode])

lemma ga_filtration_succ_ge (m : ℕ) :
    HopfAlgebra.unipotentFiltration R R[X] m ≤ HopfAlgebra.unipotentFiltration R R[X] (m + 1) := by
  induction m with
  | zero =>
    refine Submodule.span_le.2 ?_
    rintro _ rfl
    refine Submodule.mem_comap.2 ?_
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    refine Submodule.mem_sup_right ⟨(1 : R[X]) ⊗ₜ[R]
      (⟨1, Submodule.mem_span_singleton_self 1⟩ : Submodule.span R {(1 : R[X])}), ?_⟩
    simp
  | succ m ih =>
    intro x hx
    refine Submodule.mem_comap.2 (SetLike.le_def.1 (sup_le_sup_right ?_ _)
      (Submodule.mem_comap.1 hx))
    rintro _ ⟨w, rfl⟩
    refine ⟨TensorProduct.map (Submodule.inclusion ih) LinearMap.id w, ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, Submodule.subtype_comp_inclusion,
      LinearMap.id_comp]

lemma ga_filtration_mono {a b : ℕ} (h : a ≤ b) :
    HopfAlgebra.unipotentFiltration R R[X] a ≤ HopfAlgebra.unipotentFiltration R R[X] b :=
  monotone_nat_of_le_succ (ga_filtration_succ_ge R) h

lemma ga_X_pow_mem (j : ℕ) : (X : R[X]) ^ j ∈ HopfAlgebra.unipotentFiltration R R[X] j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero => exact Submodule.mem_span_singleton_self _
  | succ j =>
    refine Submodule.mem_comap.2 ?_
    rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, ga_comul_X,
      add_pow, Finset.sum_range_succ]
    refine add_mem (Submodule.sum_mem _ fun i hi => ?_) (Submodule.mem_sup_right ?_)
    · refine Submodule.mem_sup_left ?_
      have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      refine ⟨(Nat.choose (j + 1) i : R) • ((⟨X ^ i, ga_filtration_mono R hi'
        (ih i (by omega))⟩ : HopfAlgebra.unipotentFiltration R R[X] j) ⊗ₜ
        ((X : R[X]) ^ (j + 1 - i))), ?_⟩
      simp only [map_smul, TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply]
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm, Algebra.TensorProduct.tmul_pow,
        Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow,
        mul_one, one_mul]
    · refine ⟨((X : R[X]) ^ (j + 1)) ⊗ₜ[R]
        (⟨1, Submodule.mem_span_singleton_self 1⟩ : Submodule.span R {(1 : R[X])}), ?_⟩
      simp [Algebra.TensorProduct.tmul_pow]

lemma ga_unipotent (x : R[X]) : ∃ m, x ∈ HopfAlgebra.unipotentFiltration R R[X] m := by
  refine ⟨x.natDegree, ?_⟩
  generalize hd : x.natDegree = d
  rw [x.as_sum_range_C_mul_X_pow, hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (ga_filtration_mono R (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (ga_X_pow_mem R i))

end Ga

section Torsor

open Algebra.TensorProduct

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B'] (eB : B' ≃ₐ[B] B[X])

include eB in
lemma algHom_ext_of_equiv {C : Type*} [Semiring C] [Algebra B C] {f g : B' →ₐ[B] C}
    (h : f (eB.symm X) = g (eB.symm X)) : f = g := by
  have hc : f.comp eB.symm.toAlgHom = g.comp eB.symm.toAlgHom := Polynomial.algHom_ext h
  ext b
  simpa using AlgHom.congr_fun hc (eB b)

/-- The translation coaction `y ↦ y ⊗ 1 + 1 ⊗ t` of `𝔾_a` on `Spec B' ≅ 𝔸¹_B`. -/
def torsorCoact : B' →ₐ[B] B' ⊗[B] B[X] :=
  (aeval (eB.symm X ⊗ₜ[B] (1 : B[X]) + 1 ⊗ₜ X)).comp eB.toAlgHom

lemma torsorCoact_y : torsorCoact eB (eB.symm X) = eB.symm X ⊗ₜ[B] (1 : B[X]) + 1 ⊗ₜ X := by
  simp [torsorCoact]

/-- `𝔾_a` acting on `Spec B' ≅ 𝔸¹_B` by translation. -/
def torsorRightCoaction : RightCoaction B B[X] B' where
  coact := torsorCoact eB
  coassoc := by
    apply algHom_ext_of_equiv eB
    simp only [AlgHom.comp_apply, torsorCoact_y, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one, Bialgebra.comulAlgHom_apply, ga_comul_X]
    rw [Algebra.TensorProduct.one_def]
    simp only [add_tmul, tmul_add, map_add, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.assoc_tmul, add_assoc]
    rfl
  counit := by
    apply algHom_ext_of_equiv eB
    simp [torsorCoact_y, ga_counit_X]

lemma torsor_bijective : Function.Bijective
    (productMap includeLeft (torsorRightCoaction eB).coact) := by
  let y := eB.symm X
  let inv : B' ⊗[B] B[X] →ₐ[B] B' ⊗[B] B' :=
    productMap includeLeft (aeval ((1 : B') ⊗ₜ[B] y - y ⊗ₜ 1))
  have h1 : inv.comp (productMap includeLeft (torsorRightCoaction eB).coact) = AlgHom.id B _ := by
    apply Algebra.TensorProduct.ext
    · apply algHom_ext_of_equiv eB
      simp [inv]
    · apply algHom_ext_of_equiv eB
      simp [inv, y, torsorRightCoaction, torsorCoact_y, ← Algebra.TensorProduct.one_def]
  have h2 : (productMap includeLeft (torsorRightCoaction eB).coact).comp inv = AlgHom.id B _ := by
    apply Algebra.TensorProduct.ext
    · apply algHom_ext_of_equiv eB
      simp [inv]
    · apply Polynomial.algHom_ext
      simp [inv, y, torsorRightCoaction, torsorCoact_y, ← Algebra.TensorProduct.one_def]
  exact Function.bijective_iff_has_inverse.2
    ⟨inv, fun x => AlgHom.congr_fun h1 x, fun x => AlgHom.congr_fun h2 x⟩

end Torsor

section Coords

universe u

variable (k : Type u) [CommRing k]

/-- `k[x_0, …, x_{n-1}]`, the ring of `X^l_n`: the coefficients of a loop of `𝔸¹` in the degrees
`-l, …, n - 1 - l`. -/
def Coords (n : ℕ) : Type u := MvPolynomial (Fin n) k

instance (n : ℕ) : CommRing (Coords k n) := inferInstanceAs (CommRing (MvPolynomial (Fin n) k))

instance (n : ℕ) : Algebra k (Coords k n) := inferInstanceAs (Algebra k (MvPolynomial (Fin n) k))

instance [Nontrivial k] (n : ℕ) : Nontrivial (Coords k n) :=
  inferInstanceAs (Nontrivial (MvPolynomial (Fin n) k))

instance (n : ℕ) : Algebra.FiniteType k (Coords k n) :=
  inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin n) k))

/-- The transition `X^l_{n+1} → X^l_n` (forget the last coefficient), dually
`k[x_0, …, x_{n-1}] → k[x_0, …, x_n]`. -/
def coordsIncl (n : ℕ) : Coords k n →ₐ[k] Coords k (n + 1) := MvPolynomial.rename Fin.castSucc

instance (n : ℕ) : Algebra (Coords k n) (Coords k (n + 1)) := (coordsIncl k n).toRingHom.toAlgebra

instance (n : ℕ) : IsScalarTower k (Coords k n) (Coords k (n + 1)) :=
  IsScalarTower.of_algebraMap_eq fun r => ((coordsIncl k n).commutes r).symm

lemma coords_algebraMap_X (n : ℕ) (i : Fin n) :
    algebraMap (Coords k n) (Coords k (n + 1)) (MvPolynomial.X i) =
      (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (n + 1)) k) :=
  MvPolynomial.rename_X _ _

/-- `k[x_0, …, x_n] ≅ k[x_0, …, x_{n-1}][x_n]`: `X^l_{n+1} = X^l_n × 𝔸¹`. -/
def coordsEquiv (n : ℕ) : Coords k (n + 1) ≃ₐ[Coords k n] (Coords k n)[X] :=
  AlgEquiv.ofRingEquiv (f := ((MvPolynomial.renameEquiv k (finSuccEquiv' (Fin.last n))).trans
    (MvPolynomial.optionEquivLeft k (Fin n))).toRingEquiv) fun b => by
    have h : ((MvPolynomial.renameEquiv k (finSuccEquiv' (Fin.last n))).trans
        (MvPolynomial.optionEquivLeft k (Fin n))).toAlgHom.comp (coordsIncl k n) =
        IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)[X] :=
      MvPolynomial.algHom_ext fun i => by
        change MvPolynomial.optionEquivLeft k (Fin n) (MvPolynomial.rename
          (finSuccEquiv' (Fin.last n)) (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i))) = _
        simp [finSuccEquiv'_last_apply_castSucc]
    exact AlgHom.congr_fun h b

lemma coordsEquiv_symm_X (n : ℕ) :
    (coordsEquiv k n).symm X = (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) k) := by
  apply (coordsEquiv k n).injective
  rw [AlgEquiv.apply_symm_apply]
  change X = MvPolynomial.optionEquivLeft k (Fin n) (MvPolynomial.rename
    (finSuccEquiv' (Fin.last n)) (MvPolynomial.X (Fin.last n)))
  simp [finSuccEquiv'_at]

instance [Nontrivial k] (n : ℕ) : Module.FaithfullyFlat (Coords k n) (Coords k (n + 1)) :=
  Module.FaithfullyFlat.of_linearEquiv _ _ (coordsEquiv k n).toLinearEquiv

end Coords

section Loops

universe u

/-- The loop `Σ_m c_m t^{m-l} ∈ t^{-l} R[[t]]` with coefficients `c`. -/
def loopOf {R : Type*} [CommRing R] (l : ℕ) (c : ℕ → R) : LaurentSeries R :=
  HahnSeries.single (-(l : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk c)

lemma loopOf_coeff {R : Type*} [CommRing R] (l : ℕ) (c : ℕ → R) (n : ℤ) :
    (loopOf l c).coeff n = if n + l < 0 then 0 else c (n + l).natAbs := by
  rw [loopOf, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe,
    PowerSeries.coeff_mk]

/-- The coefficient of `t^j` of a class in `R[[t]]/(t^N)` (meaningful for `j < N`). -/
def quotCoeff {R : Type*} [CommRing R] (N j : ℕ)
    (q : PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ N}) : R :=
  PowerSeries.coeff j (Quotient.out q)

lemma quotCoeff_mk {R : Type*} [CommRing R] {N j : ℕ} (hj : j < N) (p : PowerSeries R) :
    quotCoeff N j (Ideal.Quotient.mk _ p) = PowerSeries.coeff j p := by
  have h := Ideal.Quotient.mk_out
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ N}) p)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  have h' := congrArg (PowerSeries.coeff j) hr
  rw [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at h'
  exact sub_eq_zero.1 h'

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]

/-- The `m`-th coordinate of a point of `X^l = lim_n X^l_n`: its coefficient of `t^{m-l}`. -/
def coord (x : proPoints k (Coords k) R) (m : ℕ) : R :=
  x.1 (m + 1) (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k)

lemma coord_spec (x : proPoints k (Coords k) R) (n : ℕ) (i : Fin n) :
    x.1 n (MvPolynomial.X i : MvPolynomial (Fin n) k) = coord x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [Fin.val_castSucc, ← ih j, ← x.2 n]
      change _ = x.1 (n + 1) (algebraMap (Coords k n) (Coords k (n + 1)) (MvPolynomial.X j))
      rw [coords_algebraMap_X]

/-- The point of `X^l` with coordinates `c`. -/
def ofCoords (c : ℕ → R) : proPoints k (Coords k) R :=
  ⟨fun n => (MvPolynomial.aeval fun i : Fin n => c i : MvPolynomial (Fin n) k →ₐ[k] R),
    fun n => MvPolynomial.algHom_ext fun i => by
    change (MvPolynomial.aeval fun i : Fin (n + 1) => c i : MvPolynomial (Fin (n + 1)) k →ₐ[k] R)
      (algebraMap (Coords k n) (Coords k (n + 1)) (MvPolynomial.X i)) = _
    rw [coords_algebraMap_X]
    simp⟩

lemma coord_ofCoords (c : ℕ → R) (m : ℕ) : coord (ofCoords (k := k) c) m = c m := by
  change (MvPolynomial.aeval fun i : Fin (m + 1) => c i : MvPolynomial (Fin (m + 1)) k →ₐ[k] R)
    (MvPolynomial.X (Fin.last m)) = c m
  simp

lemma ofCoords_coord (x : proPoints k (Coords k) R) : ofCoords (coord x) = x :=
  Subtype.ext <| funext fun n => MvPolynomial.algHom_ext fun i => by
    change (MvPolynomial.aeval fun i : Fin n => coord x i : MvPolynomial (Fin n) k →ₐ[k] R)
      (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
    exact (coord_spec x n i).symm

end Loops

section Model

universe u

variable (k : Type u) [CommRing k]

/-- `𝔾_a = Spec k[t]` acting on `𝔸¹ = Spec k[x]` by translation, `x ↦ x ⊗ 1 + 1 ⊗ t`. -/
def translation : RightCoaction k k[X] k[X] :=
  torsorRightCoaction (AlgEquiv.refl : k[X] ≃ₐ[k] k[X])

variable {k}

/-- `X^l(R) ⊆ X_F(R) = R((t))`: the point with coordinates `c` is the loop `Σ_m c_m t^{m-l}`. -/
def inclLoop (l : ℕ) (R : Type u) [CommRing R] [Algebra k R] (x : proPoints k (Coords k) R) :
    k[X] →ₐ[k] LaurentSeries R :=
  aeval (loopOf l (coord x))

lemma loopOf_injective {R : Type*} [CommRing R] (l : ℕ) {c c' : ℕ → R}
    (h : loopOf l c = loopOf l c') : c = c' := funext fun m => by
  have h' := congrArg (fun s : LaurentSeries R => s.coeff ((m : ℤ) - l)) h
  simpa [loopOf_coeff, (Int.natCast_nonneg m).not_gt] using h'

lemma inclLoop_injective (l : ℕ) (R : Type u) [CommRing R] [Algebra k R] :
    Function.Injective (inclLoop (k := k) l R) := fun x x' h => by
  have h' := loopOf_injective l (by simpa [inclLoop] using AlgHom.congr_fun h X)
  rw [← ofCoords_coord x, ← ofCoords_coord x', h']

/-- Shift coordinates up by one, inserting a zero coefficient of `t^{-l-1}`. -/
def shiftCoords {R : Type*} [Zero R] (c : ℕ → R) : ℕ → R
  | 0 => 0
  | m + 1 => c m

lemma loopOf_shiftCoords {R : Type*} [CommRing R] (l : ℕ) (c : ℕ → R) :
    loopOf (l + 1) (shiftCoords c) = loopOf l c := by
  ext n
  rw [loopOf_coeff, loopOf_coeff]
  by_cases h : n + l < 0
  · rw [if_pos h]
    by_cases h' : n + ↑(l + 1) < 0
    · rw [if_pos h']
    · rw [if_neg h', show (n + ↑(l + 1)).natAbs = 0 by omega]
      rfl
  · rw [if_neg h, if_neg (by omega), show (n + ↑(l + 1)).natAbs = (n + l).natAbs + 1 by omega]
    rfl

lemma inclLoop_mono (l : ℕ) (R : Type u) [CommRing R] [Algebra k R] :
    Set.range (inclLoop (k := k) l R) ⊆ Set.range (inclLoop (l + 1) R) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨ofCoords (shiftCoords (coord x)), Polynomial.algHom_ext ?_⟩
  simp only [inclLoop, aeval_X]
  rw [show coord (ofCoords (k := k) (shiftCoords (coord x))) = shiftCoords (coord x) from
    funext (coord_ofCoords _), loopOf_shiftCoords]

lemma inclLoop_exhaustive (R : Type u) [CommRing R] [Algebra k R]
    (φ : k[X] →ₐ[k] LaurentSeries R) : ∃ l, φ ∈ Set.range (inclLoop l R) := by
  set s := φ X
  refine ⟨s.order.natAbs, ofCoords fun m : ℕ => s.coeff ((m : ℤ) - s.order.natAbs),
    Polynomial.algHom_ext ?_⟩
  simp only [inclLoop, aeval_X]
  rw [show coord (ofCoords (k := k) fun m : ℕ => s.coeff ((m : ℤ) - s.order.natAbs)) =
    fun m : ℕ => s.coeff ((m : ℤ) - s.order.natAbs) from funext (coord_ofCoords _)]
  ext n
  rw [loopOf_coeff]
  split_ifs with h
  · exact (HahnSeries.coeff_eq_zero_of_lt_order (x := s) (by omega)).symm
  · congr 1
    omega

/-- The action of `G_N(R) = 𝔾_a(R[t]/t^N)` on `X^l_n(R) = R^n` (`N = n`): the coordinate of
`t^{i-l}` is translated by the coefficient of `t^{i-l}` of `g`, for `0 ≤ i - l < n`. -/
def translateAct (l n : ℕ) (R : Type u) [CommRing R] [Algebra k R]
    (g : HopfAlgebra.Points k k[X]
      (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}))
    (x : Coords k n →ₐ[k] R) : Coords k n →ₐ[k] R :=
  (MvPolynomial.aeval fun i : Fin n => x (MvPolynomial.X i : MvPolynomial (Fin n) k) +
    if l ≤ (i : ℕ) then quotCoeff n ((i : ℕ) - l) (g.val.ofConv X) else 0 :
      MvPolynomial (Fin n) k →ₐ[k] R)

lemma inclLoop_act (l : ℕ) (R : Type u) [CommRing R] [Algebra k R]
    (g : ArcGroup k k[X] R) (x : proPoints k (Coords k) R) : ∃ y,
    inclLoop l R y = (translation k).act (inclLoop l R x) (ArcGroup.toLoopGroup k k[X] R g) ∧
      ∀ n, y.1 n = translateAct l n R (HopfAlgebra.pointsMap k k[X]
        (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n})) g) (x.1 n) := by
  set a := g.val.ofConv X
  set c' : ℕ → R := fun m => coord x m + if l ≤ m then PowerSeries.coeff (m - l) a else 0
  have hc : coord (ofCoords (k := k) c') = c' := funext (coord_ofCoords _)
  refine ⟨ofCoords c', Polynomial.algHom_ext ?_, fun n => MvPolynomial.algHom_ext fun i => ?_⟩
  · have hX : (translation k).coact X = X ⊗ₜ[k] (1 : k[X]) + 1 ⊗ₜ X := torsorCoact_y _
    simp only [inclLoop, aeval_X, RightCoaction.act, AlgHom.comp_apply, hX, map_add,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul, hc]
    change loopOf l c' = loopOf l (coord x) + HahnSeries.ofPowerSeries ℤ R a
    ext n
    rw [HahnSeries.coeff_add, loopOf_coeff, loopOf_coeff, PowerSeries.coeff_coe]
    dsimp only [c']
    split_ifs <;> first
      | omega
      | (simp; done)
      | rw [add_zero]
      | (rw [show (n + ↑l).natAbs - l = n.natAbs by omega])
  · show (MvPolynomial.aeval fun i : Fin n => c' i : MvPolynomial (Fin n) k →ₐ[k] R)
        (MvPolynomial.X i) = (MvPolynomial.aeval (fun i : Fin n =>
          x.1 n (MvPolynomial.X i : MvPolynomial (Fin n) k) + if l ≤ (i : ℕ) then
            quotCoeff n ((i : ℕ) - l) ((HopfAlgebra.pointsMap k k[X] (Ideal.Quotient.mkₐ k
              (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n})) g).val.ofConv X) else 0) :
          MvPolynomial (Fin n) k →ₐ[k] R) (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, coord_spec]
    change c' i = coord x i + if l ≤ (i : ℕ) then quotCoeff n ((i : ℕ) - l)
      (Ideal.Quotient.mk _ a) else 0
    dsimp only [c']
    split_ifs with h
    · rw [quotCoeff_mk (by omega)]
    · rfl

lemma inclLoop_natural (l : ℕ) {R R' : CommAlgCat.{u} k} (ψ : R ⟶ R')
    (x : proPoints k (Coords k) R) :
    (LaurentSeries.mapAlgHom ψ.hom).comp (inclLoop l R x) =
      inclLoop l R' (proPoints.map k (Coords k) ψ.hom x) := by
  refine Polynomial.algHom_ext ?_
  simp only [AlgHom.comp_apply, inclLoop, aeval_X]
  ext n
  change ψ.hom ((loopOf l (coord x)).coeff n) =
    (loopOf l (coord (proPoints.map k _ ψ.hom x))).coeff n
  rw [loopOf_coeff, loopOf_coeff]
  split_ifs
  · exact map_zero _
  · rfl

lemma ofConv_X_one (N : ℕ) (R : Type u) [CommRing R] [Algebra k R] :
    ((1 : HopfAlgebra.Points k k[X]
      (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ N})).val.ofConv X) = 0 := by
  change (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k k[X]) X = 0
  simp [ga_counit_X]

lemma ofConv_X_mul {S : Type u} [CommRing S] [Algebra k S] (g h : HopfAlgebra.Points k k[X] S) :
    (g * h).val.ofConv X = g.val.ofConv X + h.val.ofConv X := by
  change (g.val * h.val).ofConv X = _
  rw [AlgHom.convMul_apply, ga_comul_X]
  simp

lemma quotCoeff_zero {R : Type*} [CommRing R] {N j : ℕ} (hj : j < N) :
    quotCoeff N j (0 : PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ N}) = 0 := by
  rw [← map_zero (Ideal.Quotient.mk _), quotCoeff_mk hj, map_zero]

lemma quotCoeff_add {R : Type*} [CommRing R] {N j : ℕ} (hj : j < N)
    (p q : PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ N}) :
    quotCoeff N j (p + q) = quotCoeff N j p + quotCoeff N j q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_add, quotCoeff_mk hj, quotCoeff_mk hj, quotCoeff_mk hj, map_add]

lemma quotCoeff_truncatedArcMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (ψ : R →ₐ[k] R') {N j : ℕ} (hj : j < N)
    (q : PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ N}) :
    quotCoeff N j (truncatedArcMap k N ψ q) = ψ (quotCoeff N j q) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  change quotCoeff N j (Ideal.Quotient.mk _ (PowerSeries.mapAlgHom ψ p)) = _
  rw [quotCoeff_mk hj, quotCoeff_mk hj, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

lemma translateAct_natural (l n : ℕ) {R R' : CommAlgCat.{u} k} (ψ : R ⟶ R') g
    (x : Coords k n →ₐ[k] R) :
    translateAct l n R' (HopfAlgebra.pointsMap k k[X] (truncatedArcMap k n ψ.hom) g)
      (ψ.hom.comp x) = ψ.hom.comp (translateAct l n R g x) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  change (MvPolynomial.aeval _ : MvPolynomial (Fin n) k →ₐ[k] R') (MvPolynomial.X i) =
    ψ.hom ((MvPolynomial.aeval _ : MvPolynomial (Fin n) k →ₐ[k] R) (MvPolynomial.X i))
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_add]
  congr 1
  split_ifs
  · change quotCoeff n _ (truncatedArcMap k n ψ.hom (g.val.ofConv X)) = _
    rw [quotCoeff_truncatedArcMap _ (by omega)]
  · exact (map_zero _).symm

lemma translateAct_one (l n : ℕ) (R : CommAlgCat.{u} k) (x : Coords k n →ₐ[k] R) :
    translateAct l n R 1 x = x := by
  refine MvPolynomial.algHom_ext fun i => ?_
  change (MvPolynomial.aeval _ : MvPolynomial (Fin n) k →ₐ[k] R) (MvPolynomial.X i) = _
  rw [MvPolynomial.aeval_X, ofConv_X_one]
  split_ifs
  · rw [quotCoeff_zero (by omega), add_zero]
    rfl
  · rw [add_zero]
    rfl

lemma translateAct_mul (l n : ℕ) (R : CommAlgCat.{u} k) g h (x : Coords k n →ₐ[k] R) :
    translateAct l n R (g * h) x = translateAct l n R h (translateAct l n R g x) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  change (MvPolynomial.aeval _ : MvPolynomial (Fin n) k →ₐ[k] R) (MvPolynomial.X i) =
    (MvPolynomial.aeval _ : MvPolynomial (Fin n) k →ₐ[k] R) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  change _ = (MvPolynomial.aeval _ : MvPolynomial (Fin n) k →ₐ[k] R) (MvPolynomial.X i) + _
  rw [MvPolynomial.aeval_X, ofConv_X_mul]
  split_ifs
  · rw [quotCoeff_add (by omega)]
    ring
  · simp

/-- `X^l ⊆ X^{l+1}` is closed: a point of `X^{l+1}(R)` lies in `X^l(R)` iff its lowest
coordinate `x_0` (the coefficient of `t^{-l-1}`) vanishes. -/
lemma inclLoop_closed (l : ℕ) : ∃ S : ∀ n, Set (Coords k n), ∀ (R : CommAlgCat.{u} k)
    (y : proPoints k (Coords k) R),
    inclLoop (l + 1) R y ∈ Set.range (inclLoop l R) ↔ ∀ n, ∀ s ∈ S n, y.1 n s = 0 := by
  refine ⟨fun n => {s | ∃ i : Fin n, (i : ℕ) = 0 ∧ s = MvPolynomial.X i}, fun R y => ?_⟩
  have hy : (∀ n, ∀ s ∈ {s : Coords k n | ∃ i : Fin n, (i : ℕ) = 0 ∧ s = MvPolynomial.X i},
      y.1 n s = 0) ↔ coord y 0 = 0 := by
    constructor
    · intro h
      exact h 1 _ ⟨Fin.last 0, rfl, rfl⟩
    · rintro h n s ⟨i, hi, rfl⟩
      rw [coord_spec, hi]
      exact h
  rw [hy]
  constructor
  · rintro ⟨x, hx⟩
    have h' := congrArg (fun φ : k[X] →ₐ[k] LaurentSeries R => (φ X).coeff (-((l : ℤ) + 1))) hx
    simp only [inclLoop, aeval_X] at h'
    rw [loopOf_coeff, loopOf_coeff, if_pos (by omega), if_neg (by omega),
      show (-((l : ℤ) + 1) + ↑(l + 1)).natAbs = 0 by omega] at h'
    exact h'.symm
  · intro h0
    refine ⟨ofCoords fun m => coord y (m + 1), Polynomial.algHom_ext ?_⟩
    simp only [inclLoop, aeval_X]
    rw [← loopOf_shiftCoords]
    congr 1
    funext m
    cases m with
    | zero => exact h0.symm
    | succ m => exact coord_ofCoords _ m

variable (k) in
/-- `𝔸¹ = Spec k[x]` with `𝔾_a` acting by translation is in the placid case: `X^l(R)` is the
loops `t^{-l}R[[t]]`, `X^l_n = Spec k[x_0, …, x_{n-1}]` (the coefficients of `t^{-l}, …,
t^{n-1-l}`), `X^l_{n+1} → X^l_n` forgets the last coefficient and is a torsor for `𝔾_a` over
`X^l_n` (translation of that coefficient), and `G_O = 𝔾_a(R[[t]])` acts on `X^l_n` through
`G_n = 𝔾_a(R[t]/t^n)`. -/
def placidAffineLine [Nontrivial k] : PlacidCase (translation k) where
  B _ n := Coords k n
  finiteType _ _ := inferInstance
  U _ n := (Coords k n)[X]
  unipotent _ n := ga_unipotent (Coords k n)
  coact _ n := torsorRightCoaction (coordsEquiv k n)
  faithfullyFlat _ _ := inferInstance
  isTorsor _ n := torsor_bijective (coordsEquiv k n)
  incl l R := inclLoop l R
  incl_natural l _ _ ψ x := inclLoop_natural l ψ x
  incl_injective l R := inclLoop_injective l R
  incl_mono l R := inclLoop_mono l R
  incl_closed l := inclLoop_closed l
  exhaustive R φ := inclLoop_exhaustive R φ
  level _ n := n
  act l n R := translateAct l n R
  act_natural l n _ _ ψ g x := translateAct_natural l n ψ g x
  act_one l n R x := translateAct_one l n R x
  act_mul l n R g h x := translateAct_mul l n R g h x
  incl_act l R g x := inclLoop_act l R g x

end Model

/-- The placid case for `X = 𝔸¹_ℚ` with `G = 𝔾_a` acting by translation (`placidAffineLine ℚ`):
`X^l_n = 𝔸^n_ℚ`, the transitions `𝔾_a`-torsors, `G_O` acting through `G_n`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.3.1, prose. Catalogue: rt-def-placid-case-x-f-g-o -/
def pcA1 : PlacidCase (translation ℚ) :=
  placidAffineLine ℚ

end RT.Witnesses.AlgebraicGeometry.IndScheme.FormallySmooth
