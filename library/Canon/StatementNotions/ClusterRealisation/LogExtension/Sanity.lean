/-
Tests for the extension of an algebra by logarithms and for quantum dilogarithms of series.
-/
import Canon.Lemmas.FurtherTheory.ClusterRealisation.RescaledValues
import Canon.Lemmas.PowerSeries.NoncommutativeDilogShift
import Canon.Lemmas.StatementNotions.ClusterRealisation.CartanFunction
import Canon.Lemmas.StatementNotions.ClusterRealisation.DilogInverse
import Canon.Lemmas.StatementNotions.ClusterRealisation.QuantumDilog
import Canon.QuantumGroup.BorelDouble.Coproduct
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix.Sanity
import Canon.Skein.Cluster.FockGoncharov.Dilogarithm
import Canon.StatementNotions.ClusterRealisation.LogExtension
import Mathlib.RingTheory.LaurentSeries

/-!
# Tests: extensions by logarithms

The extension has the universal property of its presentation.  For `q` no root of unity nothing is
lost in that of `D_q(𝔟) ⊗ D_q(𝔟)` and of `D_n ⊗ D_n`, before and after the flip, and the logarithms
`H i` act on the generators as the Cartan elements of `sl_(n+1)` do; for `q = 1` the extension is
trivial.  The quantum dilogarithm is that of the completion of `D_n ⊗ D_n`, has the coefficients of
that of Fock and Goncharov, and satisfies the difference equation of the infinite product, which
determines it, the quantum exponential property and the pentagon identity; its inverse is the one at
`1 / q`.
-/

namespace StatementNotions.ClusterRealisation.LogExtensionSanity

open QuantumGroup QuantumGroup.ClusterRealisation Matrix Cluster Skein TensorProduct

section General

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {A B C : Type*} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring C] [Algebra k C] {K K' : Fin n → A}

/-- Two algebra maps, of the algebra and of the functions, respect the relations exactly if `K i`
and `K' i` go to `q ^ H i` and `q ^ H' i` and an element with a weight shifts the functions by it.
-/
theorem respects_logRel_iff (T : A →ₐ[k] B) (F : ((Fin n → ℤ) × (Fin n → ℤ) → k) →ₐ[k] B) :
    (∀ ⦃a b⦄, LogRel q K K' a b → FreeAlgebra.lift k (Sum.elim T F) a =
        FreeAlgebra.lift k (Sum.elim T F) b) ↔
      (∀ i, T (K i) = F fun h => ((q ^ (CartanMatrix.A n *ᵥ h.1) i : kˣ) : k)) ∧
      (∀ i, T (K' i) = F fun h => ((q ^ (CartanMatrix.A n *ᵥ h.2) i : kˣ) : k)) ∧
      ∀ f x w, (∀ i, K i * x = ((q ^ (CartanMatrix.A n *ᵥ w.1) i : kˣ) : k) • (x * K i)) →
        (∀ i, K' i * x = ((q ^ (CartanMatrix.A n *ᵥ w.2) i : kˣ) : k) • (x * K' i)) →
        F f * T x = T x * F fun h => f (h + w) := by
  have hl : ∀ x, FreeAlgebra.lift k (Sum.elim T F) (FreeAlgebra.ι k (.inl x)) = T x :=
    fun x => FreeAlgebra.lift_ι_apply _ _
  have hr : ∀ f, FreeAlgebra.lift k (Sum.elim T F) (FreeAlgebra.ι k (.inr f)) = F f :=
    fun f => FreeAlgebra.lift_ι_apply _ _
  refine ⟨fun h => ⟨fun i => ?_, fun i => ?_, fun f x w hx hx' => ?_⟩,
    fun ⟨hK, hK', hF⟩ a b h => ?_⟩
  · simpa only [hl, hr] using h (.exp i)
  · simpa only [hl, hr] using h (.exp' i)
  · simpa only [map_mul, hl, hr] using h (.shift f x w hx hx')
  · cases h with
    | add x y => simp only [map_add, hl]
    | mul x y => simp only [map_mul, hl]
    | scalar c => simp only [hl, AlgHom.commutes]
    | add_fun f f' => simp only [map_add, hr]
    | mul_fun f f' => simp only [map_mul, hr]
    | scalar_fun c =>
      rw [hr, AlgHom.commutes]
      exact F.commutes c
    | exp i => rw [hl, hr, hK]
    | exp' i => rw [hl, hr, hK']
    | shift f x w h h' => simp only [map_mul, hl, hr, hF f x w h h']

/-- The universal property of the extension: an algebra map from it is one of the algebra and one of
the functions that fit together. -/
theorem existsUnique_lift (T : A →ₐ[k] B) (F : ((Fin n → ℤ) × (Fin n → ℤ) → k) →ₐ[k] B)
    (hK : ∀ i, T (K i) = F fun h => ((q ^ (CartanMatrix.A n *ᵥ h.1) i : kˣ) : k))
    (hK' : ∀ i, T (K' i) = F fun h => ((q ^ (CartanMatrix.A n *ᵥ h.2) i : kˣ) : k))
    (hF : ∀ f x w, (∀ i, K i * x = ((q ^ (CartanMatrix.A n *ᵥ w.1) i : kˣ) : k) • (x * K i)) →
      (∀ i, K' i * x = ((q ^ (CartanMatrix.A n *ᵥ w.2) i : kˣ) : k) • (x * K' i)) →
      F f * T x = T x * F fun h => f (h + w)) :
    ∃! φ : LogExtension q K K' →ₐ[k] B,
      φ.comp (LogExtension.of q K K') = T ∧ φ.comp (LogExtension.ofFun q K K') = F := by
  have hg := (respects_logRel_iff T F).2 ⟨hK, hK', hF⟩
  have hφ (x) : RingQuot.liftAlgHom k ⟨_, hg⟩ (RingQuot.mkAlgHom k (LogRel q K K')
      (FreeAlgebra.ι k x)) = Sum.elim T F x :=
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hg _).trans (FreeAlgebra.lift_ι_apply _ _)
  refine ⟨RingQuot.liftAlgHom k ⟨_, hg⟩, ⟨AlgHom.ext fun x => hφ (.inl x),
    AlgHom.ext fun f => hφ (.inr f)⟩, fun ψ hψ => ?_⟩
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext ?_))
  rintro (x | f)
  · exact (DFunLike.congr_fun hψ.1 x).trans (hφ (.inl x)).symm
  · exact (DFunLike.congr_fun hψ.2 f).trans (hφ (.inr f)).symm

/-- An element of `A` has the weight `w`: it commutes with the `K i` and `K' i` up to the powers of
`q` that `w` prescribes. -/
abbrev HasWeight (q : kˣ) (K K' : Fin n → A) (w : (Fin n → ℤ) × (Fin n → ℤ)) (x : A) : Prop :=
  (∀ i, K i * x = ((q ^ (CartanMatrix.A n *ᵥ w.1) i : kˣ) : k) • (x * K i)) ∧
    ∀ i, K' i * x = ((q ^ (CartanMatrix.A n *ᵥ w.2) i : kˣ) : k) • (x * K' i)

/-- An element with a weight shifts the functions of the logarithms by it. -/
theorem ofFun_mul_of {w : (Fin n → ℤ) × (Fin n → ℤ)} {x : A} (h : HasWeight q K K' w x)
    (f : (Fin n → ℤ) × (Fin n → ℤ) → k) :
    LogExtension.ofFun q K K' f * LogExtension.of q K K' x =
      LogExtension.of q K K' x * LogExtension.ofFun q K K' fun h => f (h + w) :=
  (map_mul _ _ _).symm.trans
    ((RingQuot.mkAlgHom_rel k (.shift f x w h.1 h.2)).trans (map_mul _ _ _))

/-- `K i` is the exponential of `H i`. -/
theorem of_K (i : Fin n) : LogExtension.of q K K' (K i) =
    LogExtension.ofFun q K K' fun h => ((q ^ (CartanMatrix.A n *ᵥ h.1) i : kˣ) : k) :=
  RingQuot.mkAlgHom_rel k (.exp i)

/-- `K' i` is the exponential of `H' i`. -/
theorem of_K' (i : Fin n) : LogExtension.of q K K' (K' i) =
    LogExtension.ofFun q K K' fun h => ((q ^ (CartanMatrix.A n *ᵥ h.2) i : kˣ) : k) :=
  RingQuot.mkAlgHom_rel k (.exp' i)

/-- The logarithm `H i` itself acts on an element of weight `w` by the number `⟨α_i, w⟩`:
`[H i, x] = (∑ j, a i j w j) x`, as the classical Cartan element does. -/
theorem commutator_logarithm {w : (Fin n → ℤ) × (Fin n → ℤ)} {x : A} (h : HasWeight q K K' w x)
    (i : Fin n) :
    LogExtension.ofFun q K K' (fun h => (((CartanMatrix.A n *ᵥ h.1) i : ℤ) : k)) *
        LogExtension.of q K K' x -
      LogExtension.of q K K' x *
        LogExtension.ofFun q K K' (fun h => (((CartanMatrix.A n *ᵥ h.1) i : ℤ) : k)) =
      (((CartanMatrix.A n *ᵥ w.1) i : ℤ) : k) • LogExtension.of q K K' x := by
  rw [ofFun_mul_of h, ← mul_sub, ← map_sub, show ((fun h : (Fin n → ℤ) × (Fin n → ℤ) =>
      (((CartanMatrix.A n *ᵥ (h + w).1) i : ℤ) : k)) -
        fun h => (((CartanMatrix.A n *ᵥ h.1) i : ℤ) : k)) =
      algebraMap k _ (((CartanMatrix.A n *ᵥ w.1) i : ℤ) : k) by
    ext h
    simp [mulVec_add], AlgHom.commutes, ← Algebra.commutes, Algebra.smul_def]

/-- For `q = 1` an element has every weight, and the extension is trivial. -/
theorem subsingleton_one [NeZero n] : Subsingleton (LogExtension (1 : kˣ) K K') := by
  have h : ∀ f, LogExtension.ofFun (1 : kˣ) K K' f =
      LogExtension.ofFun 1 K K' fun h => f (h + (Pi.single 0 1, 0)) := fun f => by
    have := ofFun_mul_of (q := 1) (K := K) (K' := K') (w := (Pi.single 0 1, 0)) (x := 1)
      ⟨fun i => by simp, fun i => by simp⟩ f
    rwa [map_one, mul_one, one_mul] at this
  classical
  let e : (Fin n → ℤ) × (Fin n → ℤ) → k := fun h => if Even (h.1 0) then 1 else 0
  have h1 : LogExtension.ofFun (1 : kˣ) K K' e = 0 := by
    rw [show e = e * e by ext h; by_cases h0 : Even (h.1 0) <;> simp [e, h0], map_mul]
    nth_rewrite 2 [h e]
    rw [← map_mul, show e * (fun h => e (h + (Pi.single 0 1, 0))) = 0 by
      ext h
      by_cases h0 : Even (h.1 0) <;> simp [e, h0], map_zero]
  refine subsingleton_of_zero_eq_one ?_
  rw [← add_zero 0, ← h1]
  nth_rewrite 2 [h e]
  rw [← map_add, ← map_one (LogExtension.ofFun (1 : kˣ) K K')]
  congr 1
  ext h
  by_cases h0 : Even (h.1 0) <;> simp [e, h0]

/-- The map of extensions is the given map on the algebra and keeps the functions of the logarithms.
-/
theorem map_values (φ : A →ₐ[k] B) (x : A) (f : (Fin n → ℤ) × (Fin n → ℤ) → k) :
    LogExtension.map φ (LogExtension.of q K K' x) = LogExtension.of q (φ ∘ K) (φ ∘ K') (φ x) ∧
      LogExtension.map φ (LogExtension.ofFun q K K' f) =
        LogExtension.ofFun q (φ ∘ K) (φ ∘ K') f :=
  ⟨(RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

/-- Two algebra maps from the extension agree if they do on the algebra and on the functions. -/
theorem hom_ext {φ ψ : LogExtension q K K' →ₐ[k] B}
    (h : ∀ x, φ (LogExtension.of q K K' x) = ψ (LogExtension.of q K K' x))
    (h' : ∀ f, φ (LogExtension.ofFun q K K' f) = ψ (LogExtension.ofFun q K K' f)) : φ = ψ := by
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext ?_))
  rintro (x | f)
  · exact h x
  · exact h' f

/-- A term `x f` of a series, `x` in the algebra and `f` a function of the logarithms, goes to
`φ x f` in the same degree. -/
theorem seriesMap_single (φ : A →ₐ[k] B) (d : ℤ) (x : A) (f : (Fin n → ℤ) × (Fin n → ℤ) → k) :
    LogExtension.seriesMap φ (HahnSeries.single d
        (LogExtension.of q K K' x * LogExtension.ofFun q K K' f)) =
      HahnSeries.single d (LogExtension.of q (φ ∘ K) (φ ∘ K') (φ x) *
        LogExtension.ofFun q (φ ∘ K) (φ ∘ K') f) := by
  refine HahnSeries.ext (funext fun e => ?_)
  show LogExtension.map φ ((HahnSeries.single d _).coeff e) = _
  by_cases he : e = d
  · rw [he, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, map_mul,
      (map_values φ x f).1, (map_values φ x f).2]
  · rw [HahnSeries.coeff_single_of_ne he, HahnSeries.coeff_single_of_ne he, map_zero]

/-- The maps of series compose as the algebra maps do. -/
theorem seriesMap_comp (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C)
    (u : HahnSeries ℤ (LogExtension q K K')) :
    LogExtension.seriesMap ψ (LogExtension.seriesMap φ u) =
      LogExtension.seriesMap (ψ.comp φ) u := by
  have h : (LogExtension.map ψ).comp (LogExtension.map φ) =
      LogExtension.map (q := q) (K := K) (K' := K') (ψ.comp φ) :=
    hom_ext (fun x => by
      rw [AlgHom.comp_apply, (map_values φ x 0).1, (map_values ψ _ 0).1]
      exact (map_values (ψ.comp φ) x 0).1.symm) fun f => by
      rw [AlgHom.comp_apply, (map_values φ 0 f).2, (map_values ψ 0 f).2]
      exact (map_values (ψ.comp φ) 0 f).2.symm
  exact HahnSeries.ext (funext fun d => DFunLike.congr_fun h (u.coeff d))

/-- The identity gives the identity. -/
theorem seriesMap_id (u : HahnSeries ℤ (LogExtension q K K')) :
    LogExtension.seriesMap (AlgHom.id k A) u = u := by
  have h : LogExtension.map (AlgHom.id k A) = AlgHom.id k (LogExtension q K K') :=
    hom_ext (fun x => (map_values _ x 0).1) fun f => (map_values _ 0 f).2
  exact HahnSeries.ext (funext fun d => DFunLike.congr_fun h (u.coeff d))

/-- The maps of series carry quantum dilogarithms to quantum dilogarithms, and so the product for
the R-matrix to that of the images. -/
theorem seriesMap_quantumDilog (φ : A →ₐ[k] B) (u : HahnSeries ℤ (LogExtension q K K')) :
    LogExtension.seriesMap φ (quantumDilog q u) = quantumDilog q (LogExtension.seriesMap φ u) :=
  hahnSeriesMap_quantumDilog _ u

end General

section Double

variable (k : Type*) [Field k] (q : kˣ) (n : ℕ)

/-- The elements `K i ⊗ 1` of the tensor square of `D_q(𝔟)`. -/
noncomputable abbrev leftK (i : Fin n) : BorelDouble k q n ⊗[k] BorelDouble k q n :=
  BorelDouble.K k q n i ⊗ₜ[k] 1

/-- The elements `1 ⊗ K' i` of the tensor square of `D_q(𝔟)`. -/
noncomputable abbrev rightK (i : Fin n) : BorelDouble k q n ⊗[k] BorelDouble k q n :=
  1 ⊗ₜ[k] BorelDouble.K' k q n i

/-- The weights of the generators: `E j ⊗ 1` has the weight `α_j` for the `K i ⊗ 1`, and `1 ⊗ E j`
the weight `-α_j` for the `1 ⊗ K' i`; for the `F j` the signs are the other ones. -/
theorem hasWeight_gen (j : Fin n) :
    HasWeight q (leftK k q n) (rightK k q n) (Pi.single j 1, 0) (BorelDouble.E k q n j ⊗ₜ[k] 1) ∧
      HasWeight q (leftK k q n) (rightK k q n) (0, -Pi.single j 1)
        (1 ⊗ₜ[k] BorelDouble.E k q n j) ∧
      HasWeight q (leftK k q n) (rightK k q n) (-Pi.single j 1, 0)
        (BorelDouble.F k q n j ⊗ₜ[k] 1) ∧
      HasWeight q (leftK k q n) (rightK k q n) (0, Pi.single j 1)
        (1 ⊗ₜ[k] BorelDouble.F k q n j) := by
  have rel {a b} (h : BorelDouble.Rel k q n a b) := BorelDouble.mk_rel k q n h
  have KE : ∀ i, BorelDouble.K k q n i * BorelDouble.E k q n j =
      ((q ^ CartanMatrix.A n i j : kˣ) : k) • (BorelDouble.E k q n j * BorelDouble.K k q n i) :=
    fun i => by simpa [BorelDouble.E, BorelDouble.K] using rel (.K_E i j)
  have KF : ∀ i, BorelDouble.K k q n i * BorelDouble.F k q n j =
      ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (BorelDouble.F k q n j * BorelDouble.K k q n i) :=
    fun i => by simpa [BorelDouble.F, BorelDouble.K] using rel (.K_F i j)
  have K'E : ∀ i, BorelDouble.K' k q n i * BorelDouble.E k q n j =
      ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) •
        (BorelDouble.E k q n j * BorelDouble.K' k q n i) :=
    fun i => by simpa [BorelDouble.E, BorelDouble.K'] using rel (.K'_E i j)
  have K'F : ∀ i, BorelDouble.K' k q n i * BorelDouble.F k q n j =
      ((q ^ CartanMatrix.A n i j : kˣ) : k) • (BorelDouble.F k q n j * BorelDouble.K' k q n i) :=
    fun i => by simpa [BorelDouble.F, BorelDouble.K'] using rel (.K'_F i j)
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩,
    fun i => ?_, fun i => ?_⟩ <;>
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE, KF, K'E, K'F,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, mulVec_neg, mulVec_zero,
    mulVec_single_one, Pi.neg_apply, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, col_apply]

/-- In the extension of the tensor square the logarithms act on the generators as the Cartan
elements of `sl_(n+1)` do: `[H i, E j ⊗ 1] = a i j E j ⊗ 1`, `[H i, F j ⊗ 1] = -a i j F j ⊗ 1`. -/
theorem commutator_gen (i j : Fin n) :
    let H := LogExtension.ofFun q (leftK k q n) (rightK k q n)
      fun h => (((CartanMatrix.A n *ᵥ h.1) i : ℤ) : k)
    let e := LogExtension.of q (leftK k q n) (rightK k q n) (BorelDouble.E k q n j ⊗ₜ[k] 1)
    let f := LogExtension.of q (leftK k q n) (rightK k q n) (BorelDouble.F k q n j ⊗ₜ[k] 1)
    H * e - e * H = (CartanMatrix.A n i j : k) • e ∧
      H * f - f * H = -(CartanMatrix.A n i j : k) • f := by
  refine ⟨(commutator_logarithm (hasWeight_gen k q n j).1 i).trans ?_,
    (commutator_logarithm (hasWeight_gen k q n j).2.2.1 i).trans ?_⟩
  · simp [col_apply]
  · simp [mulVec_neg, col_apply]

end Double

section Torus

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- The coefficients of a product with a monomial on the left. -/
theorem repr_e_mul {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} (a b : Λ)
    (x : QuantumTorus k v ω) :
    (QuantumTorus.basis v ω).repr (QuantumTorus.e v ω a * x) (a + b) =
      ((v ^ ω a b : kˣ) : k) * (QuantumTorus.basis v ω).repr x b := by
  classical
  refine LinearMap.congr_fun (f := (Finsupp.lapply (a + b)).comp
    ((QuantumTorus.basis v ω).repr.toLinearMap.comp (LinearMap.mulLeft k (QuantumTorus.e v ω a))))
    (g := ((v ^ ω a b : kˣ) : k) • (Finsupp.lapply b).comp
      (QuantumTorus.basis v ω).repr.toLinearMap) ((QuantumTorus.basis v ω).ext fun c => ?_) x
  simp only [QuantumTorus.basis_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    QuantumTorus.e_mul_e, map_smul, LinearEquiv.coe_coe, QuantumTorus.repr_e, Finsupp.lapply_apply,
    LinearMap.smul_apply, Finsupp.single_apply, smul_eq_mul, add_right_inj]
  split_ifs with h
  · rw [h]
  · simp

/-- The coefficients of a product with a monomial on the right. -/
theorem repr_mul_e {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} (a b : Λ)
    (x : QuantumTorus k v ω) :
    (QuantumTorus.basis v ω).repr (x * QuantumTorus.e v ω a) (a + b) =
      ((v ^ ω b a : kˣ) : k) * (QuantumTorus.basis v ω).repr x b := by
  classical
  refine LinearMap.congr_fun (f := (Finsupp.lapply (a + b)).comp
    ((QuantumTorus.basis v ω).repr.toLinearMap.comp (LinearMap.mulRight k (QuantumTorus.e v ω a))))
    (g := ((v ^ ω b a : kˣ) : k) • (Finsupp.lapply b).comp
      (QuantumTorus.basis v ω).repr.toLinearMap) ((QuantumTorus.basis v ω).ext fun c => ?_) x
  simp only [QuantumTorus.basis_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    QuantumTorus.e_mul_e, map_smul, LinearEquiv.coe_coe, QuantumTorus.repr_e, Finsupp.lapply_apply,
    LinearMap.smul_apply, Finsupp.single_apply, smul_eq_mul, add_comm c a, add_right_inj]
  split_ifs with h
  · rw [h]
  · simp

variable {v}

/-- The exponents of an element that commutes with a monomial up to a power of the parameter. -/
theorem form_eq_of_commutation {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (hω : ∀ a b, ω b a = -ω a b) {a b : Λ}
    {x : QuantumTorus k v ω} {m : ℤ}
    (h : QuantumTorus.e v ω a * x = (((v ^ 2) ^ m : kˣ) : k) • (x * QuantumTorus.e v ω a))
    (hb : (QuantumTorus.basis v ω).repr x b ≠ 0) : ω a b = m := by
  have h1 := repr_e_mul v a b x
  rw [h, map_smul, Finsupp.smul_apply, repr_mul_e, smul_eq_mul, ← mul_assoc] at h1
  have h2 := mul_right_cancel₀ hb h1
  rw [← Units.val_mul, Units.val_inj, hω, ← zpow_natCast, ← zpow_mul, ← zpow_add] at h2
  have h3 : v ^ (2 * m - 2 * ω a b) = 1 := by
    rw [show 2 * m - 2 * ω a b = (((2 : ℕ) : ℤ) * m + -ω a b) - ω a b by push_cast; ring, zpow_sub,
      h2, mul_inv_cancel]
  by_contra h0
  obtain ⟨j, hj⟩ := Int.eq_nat_or_neg (2 * m - 2 * ω a b)
  refine hv j (by omega) ?_
  have h4 : v ^ j = 1 := by
    rcases hj with hj | hj <;> rw [hj] at h3
    · rwa [zpow_natCast] at h3
    · rwa [zpow_neg, zpow_natCast, inv_eq_one] at h3
  rw [← Units.val_pow_eq_pow_val, h4, Units.val_one]

/-- `D_n ⊗ D_n` and all functions of the logarithms of its `K i` and `K' i` act faithfully on one
space. -/
theorem exists_faithful (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    ∃ (T : DoubleTorus k v n →ₐ[k] Module.End k
        ((DiscVertex n ⊕ DiscVertex n → ℤ) × (Bool × Bool × Fin n → ℤ) → k))
      (F : ((Bool × Bool × Fin n → ℤ) → k) →ₐ[k] Module.End k
        ((DiscVertex n ⊕ DiscVertex n → ℤ) × (Bool × Bool × Fin n → ℤ) → k)),
      Function.Injective T ∧ Function.Injective F ∧
      (∀ g a, F g * T (QuantumTorus.e v _ a) =
        T (QuantumTorus.e v _ a) * F fun w => g (w + logarithmShift n a)) ∧
      ∀ x, T (QuantumTorus.e v _ (cartanPath x)) =
        F fun w => (((v ^ 2) ^ logarithmValue x w : kˣ) : k) := by
  have hκ : ∀ x y : Bool × Bool × Fin n,
      quiverForm (doubleMatrix n) (cartanPath x) (cartanPath y) = 0 := form_cartanPath
  let f := monomialAction v (quiverForm (doubleMatrix n)) cartanPath (centralCoordinates n)
    (logarithmShift n) logarithmValue
  have h1 : f 0 = 1 := by
    ext g p
    show ((v ^ actionExponent _ _ _ _ 0 p : kˣ) : k) * g (p.1 - (0 - alongPart _ _ 0),
      p.2 - logarithmShift n 0) = g p
    simp [actionExponent]
  let T := QuantumTorus.lift f (monomialAction_mul form_doubleMatrix_swap hκ
    logarithmValue_logarithmShift) h1
  have hT : ∀ a, T (QuantumTorus.e v _ a) = f a := QuantumTorus.lift_e _ _ _
  refine ⟨T, functionAction, ?_, fun g g' h => ?_, fun g a => ?_, fun i => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => (QuantumTorus.basis v _).repr.injective ?_
    rw [map_zero]
    refine eq_zero_of_monomialAction (ω := quiverForm (doubleMatrix n)) (κ := cartanPath)
      (m := centralCoordinates n) (s := logarithmShift n) (ℓ := logarithmValue) hv
      logarithmShift_cartanPath
      (fun _ => eq_zero_of_sum_mul_logarithmValue) ?_
    rw [← hx]
    conv_rhs => rw [← (QuantumTorus.basis v _).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, QuantumTorus.basis_apply, hT]
  · ext w
    simpa [functionAction] using congrFun (DFunLike.congr_fun h 1) (0, w)
  · rw [hT]
    exact functionAction_mul_monomialAction g a
  · rw [hT]
    exact monomialAction_apply_self centralCoordinates_cartanPath logarithmShift_cartanPath i

/-- The values of two families of logarithms among those of all four. -/
abbrev twoFamilies (x y : Bool × Bool) (w : Bool × Bool × Fin n → ℤ) :
    (Fin n → ℤ) × (Fin n → ℤ) :=
  (fun i => w (x.1, x.2, i), fun i => w (y.1, y.2, i))

/-- The Cartan matrix determines a point of the root lattice by its pairings. -/
theorem eq_of_mulVec_eq {s t : Fin n → ℤ} (h : CartanMatrix.A n *ᵥ s = CartanMatrix.A n *ᵥ t) :
    s = t :=
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero (det_cartanA_ne_zero n)
    (by rw [mulVec_sub, h, sub_self]))

/-- In the extension of `D_n ⊗ D_n` by the logarithms of two of the families of its `K i` and `K' i`
nothing is lost: neither an element of `D_n ⊗ D_n` nor a function of the logarithms. -/
theorem injective_of_paths (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) {x y : Bool × Bool}
    (hxy : x ≠ y) {K K' : Fin n → DoubleTorus k v n}
    (hK : ∀ i, K i = QuantumTorus.e v _ (cartanPath (x.1, x.2, i)))
    (hK' : ∀ i, K' i = QuantumTorus.e v _ (cartanPath (y.1, y.2, i))) :
    Function.Injective (LogExtension.of (v ^ 2) K K') ∧
      Function.Injective (LogExtension.ofFun (v ^ 2) K K') := by
  obtain ⟨T, F, hT, hF, hs, he⟩ := exists_faithful (n := n) hv
  let r : ((Fin n → ℤ) × (Fin n → ℤ) → k) →ₐ[k] ((Bool × Bool × Fin n → ℤ) → k) :=
    { toFun := fun g w => g (twoFamilies x y w)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hr : Function.Injective r := fun g g' h => by
    ext p
    have e : twoFamilies x y (fun z => if (z.1, z.2.1) = x then p.1 z.2.2 else p.2 z.2.2) = p := by
      simp [twoFamilies, hxy.symm]
    exact (congrArg g e).symm.trans ((congrFun h _).trans (congrArg g' e))
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := existsUnique_lift (q := v ^ 2) (K := K) (K' := K') T (F.comp r)
    (fun i => by rw [hK, he]; rfl) (fun i => by rw [hK', he]; rfl) fun f a w ha ha' => by
      have hw : ∀ b ∈ ((QuantumTorus.basis v (quiverForm (doubleMatrix n))).repr a).support,
          twoFamilies x y (logarithmShift n b) = w := fun b hb => by
        have hb' := Finsupp.mem_support_iff.1 hb
        refine Prod.ext (eq_of_mulVec_eq (funext fun i => ?_))
          (eq_of_mulVec_eq (funext fun i => ?_))
        · exact (logarithmValue_logarithmShift (x.1, x.2, i) b).trans
            (form_eq_of_commutation hv form_doubleMatrix_swap (by rw [← hK]; exact ha i) hb')
        · exact (logarithmValue_logarithmShift (y.1, y.2, i) b).trans
            (form_eq_of_commutation hv form_doubleMatrix_swap (by rw [← hK']; exact ha' i) hb')
      rw [← (QuantumTorus.basis v (quiverForm (doubleMatrix n))).linearCombination_repr a,
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [map_smul, mul_smul_comm, smul_mul_assoc, QuantumTorus.basis_apply, AlgHom.comp_apply, hs,
        ← hw b hb]
      rfl
  constructor
  · exact Function.Injective.of_comp (f := φ) (by rw [← AlgHom.coe_comp, h1]; exact hT)
  · exact Function.Injective.of_comp (f := φ) (by rw [← AlgHom.coe_comp, h2]; exact hF.comp hr)

/-- The images of `K i ⊗ 1` and `1 ⊗ K' i` in `D_n ⊗ D_n` are the monomials of whole paths, in the
first and in the second factor, and the flip exchanges the factors. -/
theorem tensorEmbedding_K (z : kˣ) (i : Fin n) :
    let φ := tensorEmbedding v (FurtherTheory.ClusterRealisation.rescaledEmbedding v z).1
    (φ (leftK k (v ^ 2) n i) = QuantumTorus.e v _ (cartanPath (false, false, i)) ∧
      φ (rightK k (v ^ 2) n i) = QuantumTorus.e v _ (cartanPath (true, true, i))) ∧
      flip v (φ (leftK k (v ^ 2) n i)) = QuantumTorus.e v _ (cartanPath (true, false, i)) ∧
      flip v (φ (rightK k (v ^ 2) n i)) = QuantumTorus.e v _ (cartanPath (false, true, i)) := by
  obtain ⟨-, -, hK, hK'⟩ := FurtherTheory.ClusterRealisation.rescaledEmbedding_values v z i
  have h1 : tensorEmbedding v (FurtherTheory.ClusterRealisation.rescaledEmbedding v z).1
      (leftK k (v ^ 2) n i) = QuantumTorus.e v _ (cartanPath (false, false, i)) := by
    rw [leftK, UniversalRMatrixSanity.tensorEmbedding_tmul, map_one, map_one, mul_one, hK, imageK,
      firstFactor, QuantumTorus.map_e]
    rfl
  have h2 : tensorEmbedding v (FurtherTheory.ClusterRealisation.rescaledEmbedding v z).1
      (rightK k (v ^ 2) n i) = QuantumTorus.e v _ (cartanPath (true, true, i)) := by
    rw [rightK, UniversalRMatrixSanity.tensorEmbedding_tmul, map_one, map_one, one_mul, hK',
      imageK', secondFactor, QuantumTorus.map_e]
    rfl
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · rw [h1, QuantumGroup.ClusterRealisation.flip, QuantumTorus.map_e]
    congr 1
    ext (a | a) <;> rfl
  · rw [h2, QuantumGroup.ClusterRealisation.flip, QuantumTorus.map_e]
    congr 1
    ext (a | a) <;> rfl

/-- On the series over the extension of `D_n ⊗ D_n` the flip sends `(x ⊗ y) f(H, H')` to
`(y ⊗ x) f(H, H')`, where `H` and `H'` are now the logarithms of the flipped elements. -/
theorem seriesMap_flip (K K' : Fin n → DoubleTorus k v n) (d : ℤ) (x y : DiscTorus k v n)
    (f : (Fin n → ℤ) × (Fin n → ℤ) → k) :
    LogExtension.seriesMap (flip v) (HahnSeries.single d
        (LogExtension.of (v ^ 2) K K' (firstFactor v x * secondFactor v y) *
          LogExtension.ofFun (v ^ 2) K K' f)) =
      HahnSeries.single d
        (LogExtension.of (v ^ 2) (flip v ∘ K) (flip v ∘ K') (firstFactor v y * secondFactor v x) *
          LogExtension.ofFun (v ^ 2) (flip v ∘ K) (flip v ∘ K') f) := by
  rw [seriesMap_single, RMatrixSanity.flip_tensor, commute_firstFactor_secondFactor]

/-- Nothing is lost in the extension of `D_n ⊗ D_n` by the logarithms of the images of the `K i ⊗ 1`
and `1 ⊗ K' i`, before and after the flip. -/
theorem injective_image (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (z : kˣ) :
    let φ := tensorEmbedding (n := n) v (FurtherTheory.ClusterRealisation.rescaledEmbedding v z).1
    (Function.Injective (LogExtension.of (v ^ 2) (φ ∘ leftK k _ n) (φ ∘ rightK k _ n)) ∧
      Function.Injective (LogExtension.ofFun (v ^ 2) (φ ∘ leftK k _ n) (φ ∘ rightK k _ n))) ∧
      Function.Injective (LogExtension.of (v ^ 2) (flip v ∘ φ ∘ leftK k _ n)
        (flip v ∘ φ ∘ rightK k _ n)) ∧
      Function.Injective (LogExtension.ofFun (v ^ 2) (flip v ∘ φ ∘ leftK k _ n)
        (flip v ∘ φ ∘ rightK k _ n)) :=
  ⟨injective_of_paths hv (x := (false, false)) (y := (true, true)) (by decide)
      (fun i => (tensorEmbedding_K z i).1.1) fun i => (tensorEmbedding_K z i).1.2,
    injective_of_paths hv (x := (true, false)) (y := (false, true)) (by decide)
      (fun i => (tensorEmbedding_K z i).2.1) fun i => (tensorEmbedding_K z i).2.2⟩

/-- Nothing is lost in the extension of `D_q(𝔟) ⊗ D_q(𝔟)` by the logarithms of the `K i ⊗ 1` and
`1 ⊗ K' i`. -/
theorem injective_tensorSquare (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    Function.Injective (LogExtension.of (v ^ 2) (leftK k (v ^ 2) n) (rightK k (v ^ 2) n)) ∧
      Function.Injective (LogExtension.ofFun (v ^ 2) (leftK k (v ^ 2) n) (rightK k (v ^ 2) n)) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := injective_image (n := n) hv 1
  refine ⟨fun x y h => ?_, fun f g h => ?_⟩
  · have := congrArg (LogExtension.map (tensorEmbedding v
      (FurtherTheory.ClusterRealisation.rescaledEmbedding v 1).1)) h
    rw [(map_values _ x 0).1, (map_values _ y 0).1] at this
    exact UniversalRMatrixSanity.tensorEmbedding_injective v _
      (FurtherTheory.ClusterRealisation.rescaledEmbedding_injective_of_generic v 1 hv) (h1 this)
  · have := congrArg (LogExtension.map (tensorEmbedding v
      (FurtherTheory.ClusterRealisation.rescaledEmbedding v 1).1)) h
    rw [(map_values _ 0 f).2, (map_values _ 0 g).2] at this
    exact h2 this

/-- The generators do not vanish in the extension, neither in the first nor in the second factor. -/
theorem of_E_ne_zero (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (j : Fin n) :
    LogExtension.of (v ^ 2) (leftK k (v ^ 2) n) (rightK k (v ^ 2) n)
        (BorelDouble.E k (v ^ 2) n j ⊗ₜ 1) ≠ 0 ∧
      LogExtension.of (v ^ 2) (leftK k (v ^ 2) n) (rightK k (v ^ 2) n)
        (1 ⊗ₜ BorelDouble.E k (v ^ 2) n j) ≠ 0 := by
  have h0 : BorelDouble.E k (v ^ 2) n j ≠ 0 := fun h => by
    have h1 := (FurtherTheory.ClusterRealisation.rescaledEmbedding_values v 1 j).1
    rw [h, map_zero, Units.val_one, one_smul] at h1
    have h2 := congrArg (fun x => (QuantumTorus.basis v (quiverForm (discMatrix n))).repr x
      (pathExponent false j 1)) h1
    simp only [pathImage, map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply,
      QuantumTorus.repr_e, Finsupp.zero_apply] at h2
    rw [Finset.sum_eq_single 1 (fun i hi h' => ?_) (by simp), Finsupp.single_eq_same] at h2
    · exact one_ne_zero h2.symm
    · refine Finsupp.single_eq_of_ne fun e => ?_
      obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hi
      have h5 := form_pathExponent_self false j (J := 0) (J' := i - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel h3, zero_add, e] at h5
      have h6 := form_discMatrix_swap (pathExponent false j i) (pathExponent false j i)
      omega
  obtain ⟨h, -⟩ := injective_tensorSquare (n := n) hv
  have : Nontrivial (BorelDouble k (v ^ 2) n) := ⟨_, _, h0⟩
  exact ⟨(map_ne_zero_iff _ h).2 ((map_ne_zero_iff _ (Algebra.TensorProduct.includeLeft_injective
      (S := k) (algebraMap k (BorelDouble k (v ^ 2) n)).injective)).2 h0),
    (map_ne_zero_iff _ h).2 ((map_ne_zero_iff _ (Algebra.TensorProduct.includeRight_injective
      (algebraMap k (BorelDouble k (v ^ 2) n)).injective)).2 h0)⟩

end Torus

section CartanFunction

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ} {K K' : Fin n → DoubleTorus k v n}

/-- The invariant form is symmetric. -/
theorem mulVec_dotProduct_comm (s t : Fin n → ℤ) :
    CartanMatrix.A n *ᵥ s ⬝ᵥ t = CartanMatrix.A n *ᵥ t ⬝ᵥ s := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, CartanMatrix.A_transpose]

variable (hK : ∀ i, K i = QuantumTorus.e v _ (cartanPath (false, false, i)))
  (hK' : ∀ i, K' i = QuantumTorus.e v _ (cartanPath (true, true, i)))
include hK hK'

/-- The weight of a monomial. -/
theorem hasWeight_e (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    HasWeight (v ^ 2) K K' (twoFamilies (false, false) (true, true) (logarithmShift n a))
      (QuantumTorus.e v _ a) := by
  have h (x) : (QuantumTorus.e v _ (cartanPath x) : DoubleTorus k v n) * QuantumTorus.e v _ a =
      (((v ^ 2) ^ logarithmValue x (logarithmShift n a) : kˣ) : k) •
        (QuantumTorus.e v _ a * QuantumTorus.e v _ (cartanPath x)) := by
    rw [QuantumTorus.e_mul_e, QuantumTorus.e_mul_e, smul_smul, add_comm a,
      logarithmValue_logarithmShift, ← Units.val_mul, form_doubleMatrix_swap a, ← zpow_natCast,
      ← zpow_mul, ← zpow_add]
    congr 3
    push_cast
    ring
  exact ⟨fun i => by rw [hK]; exact h _, fun i => by rw [hK']; exact h _⟩

/-- The monomial of a combination of whole paths is the exponential of that of the logarithms. -/
theorem of_e_sum (s : Bool × Bool × Fin n → ℤ) :
    LogExtension.of (v ^ 2) K K'
        (QuantumTorus.e v _ (∑ x, shiftCoefficients s x • cartanPath x)) =
      LogExtension.ofFun (v ^ 2) K K' fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.2 ⬝ᵥ
        (fun i => s (false, false, i)) + CartanMatrix.A n *ᵥ h.1 ⬝ᵥ fun i => s (true, true, i)) :
          kˣ) : k) := by
  let f (s : Bool × Bool × Fin n → ℤ) : LogExtension (v ^ 2) K K' := LogExtension.of (v ^ 2) K K'
    (QuantumTorus.e v _ (∑ x, shiftCoefficients s x • cartanPath x))
  let g (s : Bool × Bool × Fin n → ℤ) : LogExtension (v ^ 2) K K' := LogExtension.ofFun (v ^ 2) K K'
    fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.2 ⬝ᵥ
        (fun i => s (false, false, i)) + CartanMatrix.A n *ᵥ h.1 ⬝ᵥ fun i => s (true, true, i)) :
          kˣ) : k)
  have hf : ∀ s t, f (s + t) = f s * f t := fun s t => by
    have h : shiftCoefficients (s + t) = shiftCoefficients s + shiftCoefficients t := by
      ext x
      by_cases hx : x.1 = x.2.1 <;> simp [shiftCoefficients, hx]
    simp only [f]
    rw [← map_mul, e_sum_cartanPath_mul, h]
  have hg : ∀ s t, g (s + t) = g s * g t := fun s t => by
    simp only [g]
    rw [← map_mul]
    congr 1
    ext h
    rw [Pi.mul_apply, ← Units.val_mul, ← zpow_add]
    congr 2
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hf0 : f 0 = 1 := by
    simp [f, shiftCoefficients, QuantumTorus.e_zero]
  have hg0 : g 0 = 1 := by
    simp only [g]
    rw [← map_one (LogExtension.ofFun (v ^ 2) K K')]
    congr 1
    ext h
    simp [dotProduct]
  let S : AddSubgroup (Bool × Bool × Fin n → ℤ) :=
    { carrier := {s | f s = g s}
      zero_mem' := hf0.trans hg0.symm
      add_mem' := fun {s t} (hs : f s = g s) (ht : f t = g t) => by
        show f _ = g _
        rw [hf, hg, hs, ht]
      neg_mem' := fun {s} (hs : f s = g s) => by
        show f _ = g _
        rw [← mul_one (f _), ← hg0, ← add_neg_cancel s, hg, ← mul_assoc, ← hs, ← hf, neg_add_cancel,
          hf0, one_mul] }
  have hS : ∀ x, Pi.single x 1 ∈ S := fun ⟨a, b, i⟩ => by
    show f _ = g _
    simp only [f, g, sum_shiftCoefficients]
    cases a <;> cases b <;>
    simp only [Pi.single_apply, Prod.mk.injEq, true_and, false_and, reduceCtorEq, if_false,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const_zero, add_zero, zero_add, dotProduct, mul_ite, mul_one, mul_zero, zpow_zero,
      Units.val_one, QuantumTorus.e_zero, map_one]
    · rw [← hK', of_K']
    · exact (map_one _).symm
    · exact (map_one _).symm
    · rw [← hK, of_K]
  have hs : s = ∑ x, s x • Pi.single x 1 := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  exact (hs ▸ S.sum_mem fun x _ => S.zsmul_mem (hS x) (s x) : s ∈ S)

/-- The function `q ^ (∑ c i j H i ⊗ H' j)` of the logarithms moves a monomial along the whole
paths. -/
theorem ofFun_cartan_mul_e (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    LogExtension.ofFun (v ^ 2) K K'
          (fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k)) *
        LogExtension.of (v ^ 2) K K' (QuantumTorus.e v _ a) =
      LogExtension.of (v ^ 2) K K' (QuantumTorus.e v _ (cartanShift a)) *
        LogExtension.ofFun (v ^ 2) K K'
          (fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k)) := by
  set s := logarithmShift n a with hs
  set b := ∑ x, shiftCoefficients s x • cartanPath x with hb
  set m := CartanMatrix.A n *ᵥ (fun i => s (false, false, i)) ⬝ᵥ fun i => s (true, true, i) with hm
  have h1 : quiverForm (doubleMatrix n) a b = -(2 * m) := by
    have h := sum_shiftCoefficients s fun x => logarithmValue x s
    simp only [smul_eq_mul] at h
    rw [form_doubleMatrix_swap, neg_inj, hb]
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
      Pi.smul_apply, ← logarithmValue_logarithmShift, ← hs, smul_eq_mul]
    have h3 : ∑ i, s (false, false, i) * logarithmValue (true, true, i) s = m := by
      rw [hm, mulVec_dotProduct_comm, dotProduct_comm]
      rfl
    have h4 : ∑ i, s (true, true, i) * logarithmValue (false, false, i) s = m := by
      rw [hm, dotProduct_comm]
      rfl
    rw [h, two_mul, h3, h4]
  have h2 : (QuantumTorus.e v _ (a + b) : DoubleTorus k v n) =
      (((v ^ 2) ^ m : kˣ) : k) • (QuantumTorus.e v _ a * QuantumTorus.e v _ b) := by
    rw [QuantumTorus.e_mul_e, smul_smul, h1, ← Units.val_mul, zpow_neg, zpow_mul, zpow_ofNat,
      mul_inv_cancel, Units.val_one, one_smul]
  rw [ofFun_mul_of (hasWeight_e hK hK' a), cartanShift_eq_add, ← hs, ← hb, h2, map_smul, map_mul,
    hb, of_e_sum hK hK', smul_mul_assoc, mul_assoc, ← map_mul, ← mul_smul_comm, ← map_smul]
  congr 2
  ext h
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← Units.val_mul, ← zpow_add, Prod.fst_add,
    Prod.snd_add, mulVec_add, add_dotProduct, dotProduct_add]
  rw [mulVec_dotProduct_comm (twoFamilies (false, false) (true, true) s).1 h.2]
  congr 2
  ring

/-- A function of the logarithms that moves the monomials in this way is `q ^ (∑ c i j H i ⊗ H' j)`
up to a scalar. -/
theorem exists_smul_of_conjugation (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    {g : (Fin n → ℤ) × (Fin n → ℤ) → k}
    (hg : ∀ a, LogExtension.ofFun (v ^ 2) K K' g * LogExtension.of (v ^ 2) K K'
        (QuantumTorus.e v _ a) =
      LogExtension.of (v ^ 2) K K' (QuantumTorus.e v _ (cartanShift a)) *
        LogExtension.ofFun (v ^ 2) K K' g) :
    ∃ c : k, ∀ h, g h = c * (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k) := by
  obtain ⟨-, hF⟩ := injective_of_paths hv (x := (false, false)) (y := (true, true)) (by decide)
    hK hK'
  let G : (Fin n → ℤ) × (Fin n → ℤ) → k :=
    fun h => (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k)
  have hG (h) : G h ≠ 0 := Units.ne_zero _
  have h1 (a h) : g (h + twoFamilies (false, false) (true, true) (logarithmShift n a)) * G h =
      G (h + twoFamilies (false, false) (true, true) (logarithmShift n a)) * g h := by
    have e1 := (ofFun_mul_of (hasWeight_e hK hK' a) g).symm.trans (hg a)
    have e2 := (ofFun_mul_of (hasWeight_e hK hK' a) G).symm.trans (ofFun_cartan_mul_e hK hK' a)
    have hu := (QuantumTorus.isUnit_e a).map (LogExtension.of (v ^ 2) K K')
    refine congrFun (hF (hu.mul_left_cancel
      (?_ : _ * LogExtension.ofFun (v ^ 2) K K' ((fun h => g (h + _)) * G) =
        _ * LogExtension.ofFun (v ^ 2) K K' ((fun h => G (h + _)) * g)))) h
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, e1, e2, mul_assoc, mul_assoc, ← map_mul,
      ← map_mul, mul_comm g]
  let S : AddSubgroup ((Fin n → ℤ) × (Fin n → ℤ)) :=
    { carrier := {w | ∀ h, g (h + w) / G (h + w) = g h / G h}
      zero_mem' := fun h => by rw [add_zero]
      add_mem' := fun {w w'} hw hw' h => by rw [← add_assoc, hw', hw]
      neg_mem' := fun {w} hw h => by rw [← hw, neg_add_cancel_right] }
  have hS (a) : twoFamilies (false, false) (true, true) (logarithmShift n a) ∈ S := fun h => by
    rw [div_eq_div_iff (hG _) (hG _), h1, mul_comm]
  have h2 (i : Fin n) : ((Pi.single i 1, 0) : (Fin n → ℤ) × (Fin n → ℤ)) ∈ S := by
    convert hS (Sum.elim (pathExponent false i 1) 0) using 2
    · ext j
      simp [logarithmShift, pathWeight_pathExponent, pieceWeight]
    · ext j
      simp [logarithmShift]
  have h3 (i : Fin n) : ((0, Pi.single i 1) : (Fin n → ℤ) × (Fin n → ℤ)) ∈ S := by
    convert hS (Sum.elim 0 (pathExponent true i.rev 1)) using 2
    · ext j
      simp [logarithmShift]
    · ext j
      simp [logarithmShift, pathWeight_pathExponent, pieceWeight]
  refine ⟨g 0 / G 0, fun h => ?_⟩
  have h4 : h = ∑ i, h.1 i • ((Pi.single i 1, 0) : (Fin n → ℤ) × (Fin n → ℤ)) +
      ∑ i, h.2 i • ((0, Pi.single i 1) : (Fin n → ℤ) × (Fin n → ℤ)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have h5 : h ∈ S := h4 ▸ S.add_mem (S.sum_mem fun i _ => S.zsmul_mem (h2 i) _)
    (S.sum_mem fun i _ => S.zsmul_mem (h3 i) _)
  have h6 := h5 0
  rw [zero_add] at h6
  rw [← h6]
  exact (div_mul_cancel₀ _ (hG h)).symm

end CartanFunction

section Dilog

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {A : Type*} [Ring A] [Algebra k A]

/-- Over `D_n ⊗ D_n` this is the quantum dilogarithm of its completion. -/
theorem quantumDilog_eq_dilogSeries (v q : kˣ) (u : Completion k v n) :
    quantumDilog q u = dilogSeries v q u := rfl

/-- The quantum dilogarithm of a single term of degree `1` has the coefficients of Euler's series:
`1`, then `-q / (1 - q²) x`, and so on. -/
theorem quantumDilog_single (x : A) (d : ℕ) :
    (quantumDilog q (HahnSeries.single 1 x)).coeff d =
      (∏ l ∈ Finset.range d, -(q : k) / (1 - (q : k) ^ (2 * (l + 1)))) • x ^ d := by
  have h : ∀ j : ℕ, (HahnSeries.single (1 : ℤ) x) ^ j = HahnSeries.single (j : ℤ) (x ^ j) :=
    fun j => by simp [HahnSeries.single_pow]
  have h' : (quantumDilog q (HahnSeries.single 1 x)).coeff d = ∑ j ∈ Finset.range (d + 1),
      dilogCoeff (q : k) j • ((HahnSeries.single (1 : ℤ) x) ^ j).coeff d :=
    if_pos (e := (0 : A)) (Int.natCast_nonneg d)
  rw [h', Finset.sum_eq_single d (fun j _ hj => by
    rw [h, HahnSeries.coeff_single_of_ne (by exact_mod_cast hj.symm), smul_zero]) (by simp), h,
    HahnSeries.coeff_single_same, dilogCoeff, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_range]

/-- Over the field of Laurent series in `q` the coefficients are those of the quantum dilogarithm
`PowerSeries.quantumDilogarithm` of Fock and Goncharov. -/
theorem quantumDilog_laurentSeries (F : Type*) [Field F] (d : ℕ) :
    let q : (LaurentSeries F)ˣ := Units.mk0 (HahnSeries.single 1 1) (by simp)
    (quantumDilog q (HahnSeries.single 1 (1 : LaurentSeries F))).coeff d =
      HahnSeries.ofPowerSeries ℤ F (PowerSeries.coeff d (PowerSeries.quantumDilogarithm F)) := by
  intro q
  have hX : HahnSeries.ofPowerSeries ℤ F PowerSeries.X = (q : LaurentSeries F) :=
    HahnSeries.ofPowerSeries_X
  have h0 : PowerSeries.constantCoeff
      (∏ l ∈ Finset.range d, (1 - (PowerSeries.X : PowerSeries F) ^ (2 * (l + 1)))) =
        ((1 : Fˣ) : F) := by
    simp [map_prod]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ F) (PowerSeries.mul_invOfUnit _ _ h0)
  rw [quantumDilog_single, one_pow, smul_eq_mul, mul_one, PowerSeries.coeff_quantumDilogarithm,
    map_mul, map_pow, map_neg, hX, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    div_eq_mul_inv]
  congr 1
  rw [map_mul, map_one, map_prod] at h
  simp only [map_sub, map_one, map_pow, hX] at h
  exact inv_eq_of_mul_eq_one_right h

/-- A Laurent series with terms of positive degree alone is a power series without constant term. -/
theorem exists_powerSeries {u : HahnSeries ℤ A} (hu : ∀ d ≤ 0, u.coeff d = 0) :
    ∃ x : PowerSeries A, PowerSeries.constantCoeff x = 0 ∧ HahnSeries.ofPowerSeries ℤ A x = u := by
  refine ⟨PowerSeries.mk fun m => u.coeff m, by simpa using hu 0 le_rfl,
    HahnSeries.ext (funext fun d => ?_)⟩
  rcases lt_or_ge d 0 with h | h
  · rw [hu d h.le, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    exact h.not_ge (hm ▸ Int.natCast_nonneg m)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (HahnSeries.ofPowerSeries_apply_coeff _ _).trans (PowerSeries.coeff_mk _ _)

/-- The difference equation `Ψ^q(q² u) = (1 + q u) Ψ^q(u)` of the infinite product. -/
theorem quantumDilog_sq_smul (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1) {u : HahnSeries ℤ A}
    (hu : ∀ d ≤ 0, u.coeff d = 0) :
    quantumDilog q ((q : k) ^ 2 • u) = (1 + (q : k) • u) * quantumDilog q u := by
  obtain ⟨x, hx, rfl⟩ := exists_powerSeries hu
  have hx' : PowerSeries.constantCoeff ((q : k) ^ 2 • x) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hx, smul_zero]
  rw [← QuasiRFactorisation.ofPowerSeries_smul, ← QuasiRFactorisation.ofPowerSeries_smul,
    quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ hx, quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ hx',
    NoncommutativeDilog.dilog_sq_smul hq hx, map_mul, map_add, map_one]

/-- The difference equation determines the quantum dilogarithm: a power series `f` with constant
term `1` and `f(q² X) = (1 + q X) f(X)` is the quantum dilogarithm of the variable. -/
theorem ofPowerSeries_eq_quantumDilog (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1)
    {f : PowerSeries k} (h0 : PowerSeries.constantCoeff f = 1)
    (hf : PowerSeries.rescale ((q : k) ^ 2) f = (1 + (q : k) • PowerSeries.X) * f) :
    HahnSeries.ofPowerSeries ℤ k f = quantumDilog q (HahnSeries.single 1 1) := by
  rw [← HahnSeries.ofPowerSeries_X, quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ (by simp)]
  congr 1
  ext n
  rw [PowerSeries.X_eq, NoncommutativeDilog.coeff_dilog_monomial _ one_pos, if_pos (one_dvd n),
    Nat.div_one, one_pow, smul_eq_mul, mul_one]
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h1 := congrArg (PowerSeries.coeff (n + 1)) hf
    rw [PowerSeries.coeff_rescale, add_mul, one_mul, map_add, smul_mul_assoc,
      PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul, ih, ← pow_mul, smul_eq_mul] at h1
    refine mul_left_cancel₀ (sub_ne_zero.2 (hq (n + 1) n.succ_pos)) ?_
    rw [NoncommutativeDilog.dilogCoeff_succ hq]
    linear_combination h1

/-- The inverse of the quantum dilogarithm is the one at `1 / q`. -/
theorem quantumDilog_inv_mul (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1) {u : HahnSeries ℤ A}
    (hu : ∀ d ≤ 0, u.coeff d = 0) : quantumDilog q⁻¹ u * quantumDilog q u = 1 := by
  obtain ⟨x, hx, rfl⟩ := exists_powerSeries hu
  rw [quantumDilog_ofPowerSeries ⟨q⁻¹.ne_zero, fun m hm => by simpa using hq m hm⟩ hx,
    quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ hx, Units.val_inv_eq_inv_val, ← map_mul,
    dilog_inv_mul_dilog q.ne_zero hq hx, map_one]

/-- The quantum exponential property `Ψ^q(u + w) = Ψ^q(u) Ψ^q(w)` for `w u = q² u w`. -/
theorem quantumDilog_add (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1) {u w : HahnSeries ℤ A}
    (hu : ∀ d ≤ 0, u.coeff d = 0) (hw : ∀ d ≤ 0, w.coeff d = 0)
    (h : w * u = (q : k) ^ 2 • (u * w)) :
    quantumDilog q (u + w) = quantumDilog q u * quantumDilog q w := by
  obtain ⟨x, hx, rfl⟩ := exists_powerSeries hu
  obtain ⟨y, hy, rfl⟩ := exists_powerSeries hw
  have h' : y * x = (q : k) ^ 2 • (x * y) := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
    rw [map_mul, h, QuasiRFactorisation.ofPowerSeries_smul, map_mul])
  rw [← map_add, quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ hx,
    quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ hy,
    quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ (by rw [map_add, hx, hy, add_zero]),
    NoncommutativeDilog.dilog_add hq hx hy h', map_mul]

/-- The pentagon identity `Ψ^q(w) Ψ^q(u) = Ψ^q(u) Ψ^q(q u w) Ψ^q(w)` for `w u = q² u w`. -/
theorem quantumDilog_pentagon (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1)
    {u w : HahnSeries ℤ A} (hu : ∀ d ≤ 0, u.coeff d = 0) (hw : ∀ d ≤ 0, w.coeff d = 0)
    (h : w * u = (q : k) ^ 2 • (u * w)) :
    quantumDilog q w * quantumDilog q u =
      quantumDilog q u * quantumDilog q ((q : k) • (u * w)) * quantumDilog q w := by
  obtain ⟨x, hx, rfl⟩ := exists_powerSeries hu
  obtain ⟨y, hy, rfl⟩ := exists_powerSeries hw
  have h' : y * x = (q : k) ^ 2 • (x * y) := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
    rw [map_mul, h, QuasiRFactorisation.ofPowerSeries_smul, map_mul])
  have hz : PowerSeries.constantCoeff ((q : k) • (x * y)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hx, zero_mul, smul_zero]
  rw [← map_mul, ← QuasiRFactorisation.ofPowerSeries_smul,
    quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ hx, quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ hy,
    quantumDilog_ofPowerSeries ⟨q.ne_zero, hq⟩ hz, ← map_mul, ← map_mul, ← map_mul,
    NoncommutativeDilog.dilog_pentagon (w := (q : k) • (x * y)) hq q.ne_zero hx hy hz ?_ ?_ ?_]
  · rw [h', smul_smul, sub_mul, inv_mul_cancel₀ q.ne_zero, sub_smul, one_smul, pow_two]
  · rw [mul_smul_comm, ← mul_assoc, h', smul_mul_assoc, smul_mul_assoc, smul_comm]
  · rw [smul_mul_assoc, mul_assoc, h', mul_smul_comm, mul_smul_comm, smul_comm]

end Dilog

end StatementNotions.ClusterRealisation.LogExtensionSanity
