import Canon.Other.Proofs.Algebra.AzumayaLocus
import Canon.Other.Proofs.Lemmas.Algebra.Azumaya.Fibre
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Functionals at an Azumaya point killing a left and a right ideal

At an Azumaya point of a central subalgebra with algebraically closed residue field the fibre is
a matrix algebra, and in a matrix algebra a proper left ideal and a proper right ideal have a
common non-zero annihilating functional: one kills a vector, the other a covector. The properness
is supplied by Nakayama's lemma for modules finite over the central subalgebra.

## Main results

* `Canon.exists_dual_eq_zero_of_left_right`: the matrix algebra;
* `Canon.exists_matrix_fibre_of_mem_azumayaLocus`: the fibre at a point of the Azumaya locus;
* `Canon.exists_matrix_fibre_eq_span`: the fibre with generators of its kernel;
* `Canon.exists_dual_of_mem_azumayaLocus`: the functional at such a point;
* `Canon.sup_smul_top_ne_top`: properness at the points supporting a finite quotient module.
-/

open scoped TensorProduct
open Module Matrix

namespace Canon

/-- In a matrix algebra a proper left ideal and a proper right ideal are killed by one non-zero
functional, so their sum is proper. -/
theorem exists_dual_eq_zero_of_left_right {k : Type*} [Field k] {n : Type*} [Fintype n]
    [DecidableEq n] (L R : Submodule k (Matrix n n k)) (hL : L ≠ ⊤) (hR : R ≠ ⊤)
    (hmulL : ∀ a, ∀ x ∈ L, a * x ∈ L) (hmulR : ∀ a, ∀ x ∈ R, x * a ∈ R) :
    ∃ φ : Matrix n n k →ₗ[k] k, φ ≠ 0 ∧ (∀ x ∈ L, φ x = 0) ∧ ∀ x ∈ R, φ x = 0 := by
  have key : ∀ L : Submodule k (Matrix n n k), L ≠ ⊤ → (∀ a, ∀ x ∈ L, a * x ∈ L) →
      ∃ v : n → k, v ≠ 0 ∧ ∀ x ∈ L, x *ᵥ v = 0 := by
    intro L hL hmul
    let U : Submodule k (n → k) := Submodule.span k {r | ∃ x ∈ L, ∃ i, r = x i}
    have hrow : ∀ (r : n → k), r ∈ U → ∀ j, Matrix.of (Pi.single j r) ∈ L := by
      intro r hr j
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨x, hx, i, rfl⟩ := hr
        convert hmul (Matrix.single j i (1 : k)) x hx using 1
        ext a b
        rcases eq_or_ne a j with rfl | h
        · simp [Pi.single_eq_same, Matrix.single_mul_apply_same]
        · simp [Matrix.single_mul_apply_of_ne, h]
      | zero => simp
      | add r s _ _ hr hs => simpa [Pi.single_add] using L.add_mem hr hs
      | smul c r _ hr => simpa [Pi.single_smul] using L.smul_mem c hr
    have hU : U ≠ ⊤ := fun h => hL <| eq_top_iff.2 fun x _ => by
      have hx : x = ∑ j, Matrix.of (Pi.single j (x j)) := by
        ext a b
        simp [Matrix.sum_apply, Pi.single_apply, ite_apply]
      rw [hx]
      exact L.sum_mem fun j _ => hrow _ (h ▸ Submodule.mem_top) j
    obtain ⟨f, hf, hUf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hU)
      inferInstance
    have hfr : ∀ r : n → k, f r = ∑ i, r i * f (Pi.single i 1) := fun r => by
      conv_lhs => rw [pi_eq_sum_univ' r, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    refine ⟨fun i => f (Pi.single i 1), fun h => hf <| LinearMap.ext fun r => ?_, fun x hx => ?_⟩
    · rw [hfr, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [show f (Pi.single i 1) = 0 from congrFun h i,
        mul_zero]
    · funext i
      have : f (x i) ∈ U.map f := ⟨x i, Submodule.subset_span ⟨x, hx, i, rfl⟩, rfl⟩
      rw [hUf, Submodule.mem_bot, hfr] at this
      exact this
  obtain ⟨v, hv, hLv⟩ := key L hL hmulL
  let t : Matrix n n k ≃ₗ[k] Matrix n n k := Matrix.transposeLinearEquiv n n k k
  obtain ⟨w, hw, hRw⟩ := key (R.map t.toLinearMap)
    (fun h => hR <| Submodule.map_injective_of_injective t.injective (h.trans (by simp))) (by
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨x * aᵀ, hmulR _ x hx, by simp [t, Matrix.transpose_mul]⟩)
  let φ : Matrix n n k →ₗ[k] k :=
    { toFun := fun x => w ⬝ᵥ x *ᵥ v
      map_add' := fun x y => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c x => by simp [smul_mulVec, dotProduct_smul] }
  refine ⟨φ, fun h => ?_, fun x hx => by simp [φ, hLv x hx], fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    have := LinearMap.congr_fun h (Matrix.single i j 1)
    simp [φ, Matrix.single_mulVec, dotProduct, Function.update_apply] at this
    exact this.elim hi hj
  · show w ⬝ᵥ x *ᵥ v = 0
    rw [dotProduct_mulVec, ← mulVec_transpose]
    simp [show xᵀ *ᵥ w = 0 from hRw _ ⟨x, hx, rfl⟩]

variable {k C S : Type*} [Field k] [CommRing C] [Algebra k C] [Ring S] [Algebra k S]
  [Algebra C S] [IsScalarTower k C S]

/-- At a point of the Azumaya locus with algebraically closed residue field the fibre is a matrix
algebra: a surjection onto matrices of positive size with kernel the point times the algebra. -/
theorem exists_matrix_fibre_of_mem_azumayaLocus [IsAlgClosed k] (χ : C →ₐ[k] k)
    (m : MaximalSpectrum C) (hm : RingHom.ker χ = m.asIdeal) (h : m ∈ azumayaLocus C S) :
    ∃ n : ℕ, 0 < n ∧ ∃ π : S →ₐ[k] Matrix (Fin n) (Fin n) k, Function.Surjective π ∧
      (∀ c s, π (c • s) = χ c • π s) ∧
        ∀ s, π s = 0 ↔ s ∈ m.asIdeal • (⊤ : Submodule C S) := by
  let _ : Algebra C k := χ.toRingHom.toAlgebra
  have hk : Function.Surjective (algebraMap C k) :=
    fun c => ⟨algebraMap k C c, χ.commutes c⟩
  let P := Localization.AtPrime m.asIdeal
  have hu : ∀ y : m.asIdeal.primeCompl, IsUnit (algebraMap C k y) := fun y =>
    IsUnit.mk0 _ fun h0 => y.2 (hm.le (RingHom.mem_ker.2 h0))
  let _ : Algebra P k := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower C P k :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq hu x).symm
  have hPk : Function.Surjective (algebraMap P k) := fun c => by
    obtain ⟨x, rfl⟩ := hk c
    exact ⟨algebraMap C P x, (IsScalarTower.algebraMap_apply C P k x).symm⟩
  let e : k ⊗[P] (P ⊗[C] S) ≃ₐ[k] k ⊗[C] S :=
    (AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange C P k k S).symm
      (by simp [Algebra.TensorProduct.one_def])
      (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ ↦ by simp)).symm
  have hA : IsAzumaya P (P ⊗[C] S) := mem_azumayaLocus.1 h
  have := hA.toFaithfulSMul
  have := Module.free_of_flat_of_isLocalRing (R := P) (P := P ⊗[C] S)
  have : Nontrivial (P ⊗[C] S) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro
    exact one_ne_zero (α := P)
      (FaithfulSMul.eq_of_smul_eq_smul (α := P ⊗[C] S) fun x => Subsingleton.elim _ _)
  have : Nontrivial (k ⊗[P] (P ⊗[C] S)) :=
    let b := Module.Free.chooseBasis P (P ⊗[C] S)
    ⟨⟨_, 0, (Algebra.TensorProduct.basis k b).ne_zero b.index_nonempty.some⟩⟩
  obtain ⟨n, ⟨f⟩⟩ := exists_algEquiv_matrix_of_surjective
    (surjective_fibre_of_isAzumaya (S := P) (T := P ⊗[C] S) hPk)
  let g : k ⊗[C] S ≃ₐ[k] Matrix (Fin n) (Fin n) k := e.symm.trans f
  let π : S →ₐ[k] Matrix (Fin n) (Fin n) k :=
    { g.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight (R := C) (A := k)).toRingHom
        with
      commutes' := fun c => by
        show g ((1 : k) ⊗ₜ[C] algebraMap k S c) = _
        rw [IsScalarTower.algebraMap_apply k C S, Algebra.algebraMap_eq_smul_one,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        exact (congrArg (fun d : k => g (d ⊗ₜ[C] (1 : S))) (χ.commutes c)).trans (g.commutes c) }
  have hπ : ∀ s, π s = g ((1 : k) ⊗ₜ[C] s) := fun _ => rfl
  have : Nontrivial (k ⊗[C] S) := e.injective.nontrivial
  refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, π, fun y => ?_, fun c s => ?_, fun s => ?_⟩
  · subst h0
    exact not_subsingleton (k ⊗[C] S) g.injective.subsingleton
  · obtain ⟨s, hs⟩ := exists_one_tmul hk (g.symm y)
    exact ⟨s, by rw [hπ, hs, g.apply_symm_apply]⟩
  · rw [hπ, hπ, ← map_smul, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
    rfl
  · have hker : LinearMap.ker (Algebra.linearMap C k) = m.asIdeal := hm
    let q : (C ⧸ m.asIdeal) ≃ₗ[C] k :=
      Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ
        (Algebra.linearMap C k).quotKerEquivOfSurjective hk
    have h1 : q (Submodule.Quotient.mk 1) = 1 := by
      rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
      exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ 1).trans (map_one (algebraMap C k))
    have : (1 : k) ⊗ₜ[C] s = TensorProduct.congr q (LinearEquiv.refl C S)
        (Submodule.Quotient.mk 1 ⊗ₜ s) := by
      rw [TensorProduct.congr_tmul, h1, LinearEquiv.refl_apply]
    rw [hπ, EmbeddingLike.map_eq_zero_iff, this, LinearEquiv.map_eq_zero_iff,
      ← (TensorProduct.quotTensorEquivQuotSMul S m.asIdeal).map_eq_zero_iff,
      ← Submodule.Quotient.mk_eq_zero]
    refine Eq.congr_left ?_
    exact (TensorProduct.quotTensorEquivQuotSMul_mk_tmul _ 1 s).trans (by rw [one_smul])

/-- A left and a right ideal that are proper at an Azumaya point are killed by one non-zero
functional on which the central subalgebra acts through the point. -/
theorem exists_dual_of_mem_azumayaLocus [IsAlgClosed k] (χ : C →ₐ[k] k) (m : MaximalSpectrum C)
    (hm : RingHom.ker χ = m.asIdeal) (h : m ∈ azumayaLocus C S) (L R : Submodule k S)
    (hmulL : ∀ a, ∀ x ∈ L, a * x ∈ L) (hmulR : ∀ a, ∀ x ∈ R, x * a ∈ R)
    (hL : L ⊔ (m.asIdeal • (⊤ : Submodule C S)).restrictScalars k ≠ ⊤)
    (hR : R ⊔ (m.asIdeal • (⊤ : Submodule C S)).restrictScalars k ≠ ⊤) :
    ∃ φ : S →ₗ[k] k, φ ≠ 0 ∧ (∀ x ∈ L, φ x = 0) ∧ (∀ x ∈ R, φ x = 0) ∧
      ∀ c s, φ (c • s) = χ c * φ s := by
  obtain ⟨n, -, π, hπ, hsmul, hker⟩ := exists_matrix_fibre_of_mem_azumayaLocus χ m hm h
  have hproper : ∀ X : Submodule k S,
      X ⊔ (m.asIdeal • (⊤ : Submodule C S)).restrictScalars k ≠ ⊤ → X.map π.toLinearMap ≠ ⊤ :=
    fun X hX h => hX <| eq_top_iff.2 fun s _ => by
      obtain ⟨x, hx, hxs⟩ := (h.ge (Submodule.mem_top : π s ∈ ⊤) : π s ∈ X.map π.toLinearMap)
      exact Submodule.mem_sup.2 ⟨x, hx, s - x,
        (hker _).1 (by rw [map_sub]; exact sub_eq_zero.2 hxs.symm), add_sub_cancel _ _⟩
  obtain ⟨φ, hφ, hφL, hφR⟩ := exists_dual_eq_zero_of_left_right (L.map π.toLinearMap)
    (R.map π.toLinearMap) (hproper L hL) (hproper R hR) (by
      rintro a _ ⟨x, hx, rfl⟩
      obtain ⟨b, rfl⟩ := hπ a
      exact ⟨b * x, hmulL b x hx, map_mul π b x⟩) (by
      rintro a _ ⟨x, hx, rfl⟩
      obtain ⟨b, rfl⟩ := hπ a
      exact ⟨x * b, hmulR b x hx, map_mul π x b⟩)
  refine ⟨φ ∘ₗ π.toLinearMap, fun h0 => hφ <| LinearMap.ext fun y => ?_,
    fun x hx => hφL _ ⟨x, hx, rfl⟩, fun x hx => hφR _ ⟨x, hx, rfl⟩, fun c s => ?_⟩
  · obtain ⟨s, rfl⟩ := hπ y
    exact LinearMap.congr_fun h0 s
  · simp [hsmul]

/-- Nakayama: a finite module keeps a non-zero fibre at every ideal containing its
annihilator, in particular at all maximal ideals when the action is injective. -/
theorem smul_top_ne_top_of_finite {V : Type*} [AddCommGroup V] [Module C V] [Module.Finite C V]
    {I : Ideal C} (hI : I ≠ ⊤) (hV : ∀ c : C, (∀ v : V, c • v = 0) → c ∈ I) :
    I • (⊤ : Submodule C V) ≠ ⊤ := fun h => by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤
    Module.Finite.fg_top h.ge
  refine hI ((Ideal.eq_top_iff_one I).2 ?_)
  simpa using I.sub_mem (hV r fun v => hr0 v Submodule.mem_top) hr

/-- An ideal killed by a surjection onto a module finite over the central subalgebra stays proper
at the ideals containing the annihilator of that module. -/
theorem sup_smul_top_ne_top {V : Type*} [AddCommGroup V] [Module C V] [Module.Finite C V]
    (q : S →ₗ[C] V) (hq : Function.Surjective q) {I : Ideal C} (hI : I ≠ ⊤)
    (hV : ∀ c : C, (∀ v : V, c • v = 0) → c ∈ I) (L : Submodule k S) (hL : ∀ x ∈ L, q x = 0) :
    L ⊔ (I • (⊤ : Submodule C S)).restrictScalars k ≠ ⊤ := fun h =>
  smul_top_ne_top_of_finite hI hV <| eq_top_iff.2 fun v _ => by
    obtain ⟨s, rfl⟩ := hq v
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top : s ∈ ⊤))
    rw [map_add, hL x hx, zero_add]
    have : q y ∈ (I • (⊤ : Submodule C S)).map q := ⟨y, hy, rfl⟩
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this

/-- At the Azumaya points over `φ` of a central homomorphism the fibre is a matrix algebra, with
kernel the ideal that the values at a generating set minus those of `φ` generate. -/
theorem exists_matrix_fibre_eq_span {B D : Type*} [CommRing B] [Algebra k B] [Ring D] [Algebra k D]
    [IsAlgClosed k] (f : B →ₐ[k] D) (hc : ∀ b a, f b * a = a * f b) (φ : B →ₐ[k] k)
    (h : letI : Algebra B D := f.toRingHom.toAlgebra' hc
      ∀ m : MaximalSpectrum B, m.asIdeal = RingHom.ker φ → m ∈ azumayaLocus B D)
    (G : Set B) (hG : Algebra.adjoin k G = ⊤) :
    ∃ n : ℕ, 0 < n ∧ ∃ π : D →ₐ[k] Matrix (Fin n) (Fin n) k, Function.Surjective π ∧
      (∀ b, π (f b) = algebraMap k _ (φ b)) ∧
      ∀ a, π a = 0 ↔ a ∈ Submodule.span k
        {z | ∃ b ∈ G, ∃ d, z = (f b - algebraMap k D (φ b)) * d} := by
  let _ : Algebra B D := f.toRingHom.toAlgebra' hc
  have : IsScalarTower k B D := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  let m : MaximalSpectrum B := ⟨RingHom.ker φ,
    RingHom.ker_isMaximal_of_surjective φ fun z => ⟨algebraMap k B z, φ.commutes z⟩⟩
  obtain ⟨n, hn, π, hπ, hπs, hker⟩ :=
    exists_matrix_fibre_of_mem_azumayaLocus φ m rfl (h m rfl)
  have hval : ∀ b, π (f b) = algebraMap k _ (φ b) := fun b => by
    rw [Algebra.algebraMap_eq_smul_one, ← map_one π, ← hπs]
    exact congrArg π (mul_one (f b)).symm
  set J := Submodule.span k {z | ∃ b ∈ G, ∃ d, z = (f b - algebraMap k D (φ b)) * d}
  refine ⟨n, hn, π, hπ, hval, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have hJ : ∀ z ∈ J, ∀ d, z * d ∈ J := fun z hz d => by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, hb, e, rfl⟩ := hz
        exact Submodule.subset_span ⟨b, hb, e * d, mul_assoc _ _ _⟩
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul]; exact J.add_mem hu hv
      | smul c u _ hu => rw [smul_mul_assoc]; exact J.smul_mem c hu
    have hgen : ∀ b, f b - algebraMap k D (φ b) ∈ J := fun b => by
      have hb : b ∈ Algebra.adjoin k G := hG ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem b hb => exact Submodule.subset_span ⟨b, hb, 1, (mul_one _).symm⟩
      | algebraMap c => simp
      | add u v _ _ hu hv =>
        convert J.add_mem hu hv using 1
        simp only [map_add]
        abel
      | mul u v _ _ hu hv =>
        convert J.add_mem (hJ _ hu (f v)) (hJ _ hv (algebraMap k D (φ u))) using 1
        rw [map_mul f, map_mul φ, sub_mul, sub_mul, ← Algebra.commutes (φ u) (f v),
          ← map_mul (algebraMap k D), mul_comm (φ v)]
        abel
    refine Submodule.smul_induction_on ((hker a).1 ha) (fun b hb r _ => ?_) fun u v => J.add_mem
    have h1 := hJ _ (hgen b) r
    rwa [show φ b = 0 from RingHom.mem_ker.1 hb, map_zero, sub_zero] at h1
  · induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, -, d, rfl⟩ := hz
      rw [map_mul, map_sub, hval, AlgHom.commutes, sub_self, zero_mul]
    | zero => exact map_zero π
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]

end Canon
